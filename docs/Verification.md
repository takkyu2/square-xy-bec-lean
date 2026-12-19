# Verification and reproduction

All commands below start in the repository root containing [lakefile.toml](../lakefile.toml).
The entire repository is a self-contained Lean 4 project and requires no
external data files or numerical scripts.

## Checked inputs

| Component | Pin |
| --- | --- |
| Lean | `leanprover/lean4:v4.36.0`, compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Other packages | Full Git revisions in [lake-manifest.json](../lake-manifest.json) |
| Public interface | [Challenge.lean](../Challenge.lean), 284 lines, Mathlib only |
| Proof | [Solution.lean](../Solution.lean) and 34 modules in [XY](../XY) |
| Targets | All 12 names, in the order of [comparator.json](../comparator.json) |

The independent statement file has one deliberate proof slot per declaration.
Warnings on those twelve lines are expected. The solution has no such slots.
Its source audit also excludes unproved declarations, compiler-based decisions,
external implementations, and imports of the statement file.
Each [axiom query](../Axioms.lean) and each fresh restatement must report
exactly `propext`, `Classical.choice` and `Quot.sound`.

## Local check on macOS or Linux

Use Git, elan, Python 3.10 or newer, and a clean checkout. To export a fresh
working copy from Git, run the following from the repository root. The new
directory can also serve as a build root.

```sh
dest=$(mktemp -d)
nice -n 10 git archive HEAD . | nice -n 10 tar -xf - -C "$dest"
cd "$dest"
```

A compressed source bundle can be produced with the following command
from the repository root after committing. This copies tracked
files, including the pinned manifest and the verification record.

```sh
mkdir -p output
nice -n 10 git archive --format=zip --prefix=square-xy-bec-lean-v1.0.0/ \
  --output=output/square-xy-bec-lean-v1.0.0.zip HEAD
```

Prepare the dependencies once per checkout. The scripts set the thread limits
again before starting Lean.

```sh
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1 BLIS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export NUMEXPR_NUM_THREADS=1 PYTHONHASHSEED=0
export VERIFY_JOBS=2
nice -n 10 lake exe cache get
```

For the single local pass run

```sh
./scripts/verify.sh --lean
```

[check.py](../scripts/check.py) builds the import graph into a new temporary
directory. It removes the project's usual build directory from `LEAN_PATH`,
checks that every proof module is reachable and schedules each source once.
The default is `JOBS=${VERIFY_JOBS:-2}` with `lean -j1` in each worker.
Independent jobs run concurrently, and their reports are processed in fixed
order. There is no second serial pass.

The driver compares the source of the definitions in Challenge and
[XY.Model](../XY/Model.lean), then separately elaborates the definitions
and theorem statements in namespace `Restated`. The proofs in that namespace
apply the corresponding solution declarations directly. The axiom audit
checks all 24 reports. [Interface.lean](../scripts/Interface.lean) forks
two separate full environments from the same Mathlib imports and calls
`Lake.Check.compareAt` and `Lake.Check.checkAxioms`. This diagnostic reads
trusted local build products. It does not serialize or replay the proof.

## Full check on Linux

Use a non-root account with unprivileged user namespaces and bubblewrap.
In a clean Linux checkout, run the dependency preparation above and then

```sh
nice -n 10 bwrap --unshare-all --ro-bind / / --dev /dev --proc /proc -- /bin/true
./scripts/verify.sh
```

The default mode performs the local checks once and then executes
`nice -n 10 lake comparator --paranoid`. Comparator builds and exports both
sides in its own sandbox and rechecks the solution. A zero exit from
`--lean` alone carries no external kernel result.

## Docker Desktop on a Mac

Use a dedicated local Linux VM with two or more CPUs, at least 8 GiB RAM,
and free disk space for Lean, dependency caches and two proof exports.
The host needs Docker, curl, shasum and Python. After the dependency
preparation run

```sh
./scripts/docker.sh
```

[The Docker script](../scripts/docker.sh) selects the Linux archive for the
engine architecture, checks the SHA-256 digests of the Lean archive, seccomp
profile and metadata schema, and builds [a Debian image](../scripts/Dockerfile).
The host fetches missing inputs and the image build installs packages.
The verification container itself has no network and no host mounts.
The script copies the selected sources, Git dependencies without native
builds or local Git settings, and the compressed Mathlib cache. It verifies
the Git revisions, validates the JSON-form YAML against the
[upstream schema](https://github.com/mathlib-initiative/formalization.yaml/blob/main/schema/v0.4.schema.json),
runs `lake exe cache get` inside Linux, and calls the default verification
script. The container is removed on exit.

The container runs as UID 1000 with all capabilities dropped and
`no-new-privileges`. Its CPU set is 0 and 1, its memory limit is 7,040 MiB
and the combined memory and swap limit is 7,936 MiB. To allow bubblewrap
to create its own namespaces and mount procfs, this helper extends the
[pinned Moby seccomp profile](https://github.com/moby/profiles/blob/8c7b0d245fcc96dcb12ded02e1c2a976933cda90/seccomp/default.json)
for `clone`, `unshare`, `mount`, `umount2`, `pivot_root`, `chroot` and
`setns`. It uses `systempaths=unconfined`, which relaxes Docker's masking
of system paths for this container. Use the helper only with trusted
inputs in a dedicated VM. Comparator's own bubblewrap isolation remains
enabled. Native Linux with working user namespaces needs no Docker options.

## Observed results

The [recorded output](verified.txt) is a short extract from the two runs.
The results refer to the exact input digest below. Elapsed times exclude
installation and cache preparation.

| Run | Environment | Elapsed | Result |
| --- | --- | ---: | --- |
| `./scripts/verify.sh --lean` | macOS 27.2.1, arm64, Python 3.15.3 | 2 min 41.82 s | Exit 0 |
| `./scripts/verify.sh` via Docker Desktop | Debian 12.15, arm64, Python 3.11.2, bubblewrap 0.8.0 | 11 min 34.79 s | Exit 0 |

On macOS, `/usr/bin/time -l` reported 5,411,717,120 bytes maximum
resident set size. The Docker engine reported version 29.8.0.
On Linux, GNU time reported 5,769,084 KiB maximum resident set size.
The container's peak cgroup usage reached 7,381,975,040 bytes including
file cache. Both `oom` and `oom_kill` were zero. Per-process RSS and
container-wide memory usage measure different things.
The six successful checks were Lean paranoid, lean4lean, nanoda,
con-leche, con-ron and Lean default. The extract includes the con-leche
and con-ron messages about their handling of the `Lean.Syntax` inductive block.
The only platform exercised with the full checker was Linux arm64.
These are measurements on this machine. Future runs depend on the
host, caches, hypervisor and installed system packages.

## Identifying the checked tree

The 47 paths below cover every Lean module, all verification and container
scripts, the version pins, the project and comparison settings, and the
metadata. The digest is independent of Git commit IDs.
Run this in the repository root.

```sh
nice -n 10 python3 -B - <<'PY'
from hashlib import sha256
from pathlib import Path
paths = [Path(f) for f in (
    "lean-toolchain", "lakefile.toml", "lake-manifest.json", "Challenge.lean",
    "Solution.lean", "Axioms.lean", "comparator.json", "formalization.yaml",
    "scripts/verify.sh", "scripts/check.py", "scripts/Interface.lean",
    "scripts/docker.sh", "scripts/Dockerfile")]
paths.extend(Path("XY").rglob("*.lean"))
h = sha256()
for p in sorted(paths, key=str):
    h.update(f"{sha256(p.read_bytes()).hexdigest()}  {p}\n".encode("utf-8"))
print(len(paths), h.hexdigest())
PY
```

Expected output

```text
47 12d8234ad3f71303410a1456fb348fdb2b4faa749f4517dd9208ce94568d0df8
```

## Registry checks and limits

We compared the inputs with the public PalomarSubmission snapshot
[`caa497978142027688f3644be6a876fc0a797180`](https://github.com/PalomarRegistry/PalomarSubmission/tree/caa497978142027688f3644be6a876fc0a797180).
The [minimum toolchain](https://github.com/PalomarRegistry/PalomarSubmission/blob/caa497978142027688f3644be6a876fc0a797180/toolchains.json)
was v4.35.0-rc2. All four subject codes in the metadata occur in the
[arXiv and MSC lists](https://github.com/PalomarRegistry/PalomarSubmission/tree/caa497978142027688f3644be6a876fc0a797180/taxonomies).
For v4.36.0 the [renderer configuration](https://github.com/PalomarRegistry/PalomarSubmission/blob/caa497978142027688f3644be6a876fc0a797180/verso-toolchains.json)
pins [Verso](https://github.com/PalomarRegistry/verso/blob/6674cf83c82a2c260bf5827d44e58f26568f7cbe/lake-manifest.json)
at `6674cf83c82a2c260bf5827d44e58f26568f7cbe`. The two shared dependencies,
Cli and plausible, have identical Git revisions. This Lean release fell outside
the snapshot's guaranteed rendering window. The [submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
distinguishes version eligibility from rendering support.

The local checks do not replace Palomar's hosted verification, rendering, or
editorial review. Repository authorship, responsible maintainer metadata, and
the root [Apache-2.0 `LICENSE`](../LICENSE) are configured for submission;
once the repository is public, [`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml)
can be triggered manually to run Palomar's full mechanical workflow on
`palomar-standard-v1`.

## Typesetting the guide

The [single TeX source](Guide.tex) builds with pdfLaTeX. TeX Live 2026
was used for the local rendering. The date setting makes the build stamp
independent of the time of compilation.

```sh
mkdir -p .scratch/tmp/pdfs
export SOURCE_DATE_EPOCH=1797638400 FORCE_SOURCE_DATE=1
for pass in 1 2; do
  nice -n 10 pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error \
    -file-line-error -output-directory=.scratch/tmp/pdfs docs/Guide.tex || exit 1
done
```

The output is `.scratch/tmp/pdfs/Guide.pdf`. Build products and the
optional reading copy under `output/pdf/` stay outside version control.
