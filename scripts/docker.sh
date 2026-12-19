#!/usr/bin/env bash
# Optional Docker Desktop reproduction. Use a disposable local Docker VM.
# Start after 'lake exe cache get' in this exact checkout.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH" COPYFILE_DISABLE=1
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export BLIS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 NUMEXPR_NUM_THREADS=1 PYTHONHASHSEED=0
export JOBS=${VERIFY_JOBS:-2}
[[ $JOBS =~ ^[1-9][0-9]*$ ]] || { echo 'Invalid VERIFY_JOBS' >&2; exit 2; }
pack=(tar)
if [[ $(uname -s) == Darwin ]]; then
  pack+=(--no-xattrs --no-mac-metadata)
fi
cache=${MATHLIB_CACHE_DIR:-"$HOME/.cache/mathlib"}
if [[ ! -d .lake/packages/mathlib/.git || ! -d $cache ]]; then
  echo 'Run lake exe cache get in this project first.' >&2
  exit 2
fi
case $(nice -n 10 docker version --format '{{.Server.Arch}}') in
  arm64|aarch64)
    archive=lean-4.36.0-linux_aarch64.tar.zst
    lean_sha=35471998152191ef809418ce5bf61f8fc5f209e5e3be05b48bdc4949fdb3e726 ;;
  amd64|x86_64)
    archive=lean-4.36.0-linux.tar.zst
    lean_sha=2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb ;;
  *) echo 'Expected an arm64 or amd64 Linux engine' >&2; exit 2 ;;
esac

mkdir -p .scratch/linux
run=$(mktemp -d .scratch/linux/run.XXXXXXXX)
fetch_xy_dependency() {
  if [[ -s $2 ]]; then
    printf '%s  %s\n' "$3" "$2" | nice -n 10 shasum -a 256 --check
  else
    local part="$run/part"
    nice -n 10 curl --proto '=https' -fsSL --retry 3 -o "$part" "$1"
    printf '%s  %s\n' "$3" "$part" | nice -n 10 shasum -a 256 --check
    mv "$part" "$2"
  fi
}
fetch_xy_dependency "https://github.com/leanprover/lean4/releases/download/v4.36.0/$archive" \
  ".scratch/linux/$archive" "$lean_sha"
fetch_xy_dependency 'https://raw.githubusercontent.com/moby/profiles/8c7b0d245fcc96dcb12ded02e1c2a976933cda90/seccomp/default.json' \
  ".scratch/linux/default.json" 3320527d4568265ac97a077609b1bfd4cfd0d789eeb9239b7e094b1526675406
fetch_xy_dependency 'https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json' \
  ".scratch/linux/v0.4.schema.json" 25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce

# Bubblewrap needs to create its own namespaces and mount its own /proc.
nice -n 10 python3 -B - "$run" <<'PY'
from pathlib import Path
import json, sys
p = Path(sys.argv[1])
policy = json.loads((p.parent / "default.json").read_text())
if policy["defaultAction"] != "SCMP_ACT_ERRNO":
    raise SystemExit("Unexpected baseline policy")
policy["syscalls"].append(dict(
    names=["clone", "unshare", "mount", "umount2", "pivot_root", "chroot", "setns"],
    action="SCMP_ACT_ALLOW"))
(p / "bwrap.json").write_text(json.dumps(policy))
PY

nice -n 10 docker build --iidfile "$run/image" - < scripts/Dockerfile
container=$(nice -n 10 docker run --rm --pull=never --network=none --init -di \
  --user=1000:1000 --security-opt=no-new-privileges --cap-drop=ALL \
  --security-opt "seccomp=$run/bwrap.json" --security-opt systempaths=unconfined \
  --pids-limit=256 --cpuset-cpus=0,1 --cpus=2 --memory=7040m --memory-swap=7936m \
  -e "VERIFY_JOBS=$JOBS" "$(cat "$run/image")")
stop_xy_checker() {
  nice -n 10 docker stop -t 3 "$container" >/dev/null || true
}
trap stop_xy_checker EXIT
in_xy_checker() {
  nice -n 10 docker exec -i "$container" nice -n 10 "$@"
}

in_xy_checker bwrap --unshare-all --ro-bind / / --dev /dev --proc /proc -- /bin/true
in_xy_checker tar --zstd -xf - -C /opt/lean --strip-components=1 < ".scratch/linux/$archive"
in_xy_checker lean --version
nice -n 10 "${pack[@]}" -cf - lean-toolchain lakefile.toml lake-manifest.json Challenge.lean \
  Solution.lean Axioms.lean XY comparator.json formalization.yaml \
  scripts/verify.sh scripts/check.py scripts/Interface.lean | in_xy_checker tar -xf -

in_xy_checker python3 -B -c 'import json, jsonschema, sys
jsonschema.validate(json.load(open("formalization.yaml")), json.load(sys.stdin))
print("v0.4 schema OK")' < .scratch/linux/v0.4.schema.json

# Keep native build products and developer-specific Git settings off the guest.
nice -n 10 "${pack[@]}" --exclude='*/.lake' --exclude='*/.git/config' --exclude='*/.git/hooks' \
  --exclude='*/.git/logs' --exclude='*/.git/FETCH_HEAD' -cf - .lake/packages |
  in_xy_checker tar -xf -
in_xy_checker python3 -B - <<'PY'
from pathlib import Path
import json, subprocess
for pkg in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    path = Path(".lake/packages") / pkg["name"]
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
    if rev != pkg["rev"]:
        raise SystemExit(f"Revision mismatch for {path}")
    subprocess.run(["git", "remote", "add", "origin", pkg["url"]], cwd=path, check=True)
PY
in_xy_checker mkdir -p /home/proof/.cache/mathlib
(
  cd "$cache"
  nice -n 10 find . -maxdepth 1 -type f -name '*.ltar' -print0 |
    nice -n 10 "${pack[@]}" -cf - --null -T -
) | in_xy_checker tar -C /home/proof/.cache/mathlib -xf -
in_xy_checker lake exe cache get
nice -n 10 docker exec "$container" /usr/bin/time -v ./scripts/verify.sh
in_xy_checker sh -c '
if test -r /sys/fs/cgroup/memory.peak; then
  echo "Container memory.peak in bytes, including file cache"
  cat /sys/fs/cgroup/memory.peak
  cat /sys/fs/cgroup/memory.events
fi'
