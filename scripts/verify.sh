#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# -gt 1 || ( $# -eq 1 && ${1:-} != --lean ) ]]; then
  echo 'usage: scripts/verify.sh [--lean]' >&2
  exit 2
fi
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export BLIS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export LC_ALL=C PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1
export JOBS=${VERIFY_JOBS:-2}
[[ $JOBS =~ ^[1-9][0-9]*$ ]] || { echo 'Invalid VERIFY_JOBS' >&2; exit 2; }
if [[ $# == 0 ]]; then
  command -v bwrap >/dev/null || { echo 'Full replay needs Linux with bubblewrap' >&2; exit 2; }
  nice -n 10 bwrap --unshare-all --ro-bind / / --dev /dev --proc /proc -- /bin/true
fi
nice -n 10 lake env python3 -B scripts/check.py
if [[ $# == 0 ]]; then
  exec nice -n 10 lake comparator --paranoid
fi
