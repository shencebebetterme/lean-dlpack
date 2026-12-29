#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if (( $# > 1 )) || [[ ${1:-} != "" && ${1:-} != --numpy ]]; then
    echo 'Usage: scripts/check.sh [--numpy]' >&2
    exit 2
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
export OPENBLAS_NUM_THREADS="${OPENBLAS_NUM_THREADS:-1}"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-1}"
export PYTHONOPTIMIZE=0
PYTHON="${PYTHON:-python3}"
lake --wfail build
lake env lean -DwarningAsError=true tests/Examples.lean
lake env lean --trust=0 -DwarningAsError=true tests/Lifetime.lean
lake env lean -DwarningAsError=true tests/Audit.lean
lake env leanchecker DLPack Main
"$PYTHON" -W error tests/test_cli.py
"$PYTHON" -W error tests/test_capsules.py
"$PYTHON" -W error tests/test_certificates.py
"$PYTHON" -W error tests/test_handoff.py
"$PYTHON" -W error tests/test_lifetime.py
"$PYTHON" -W error tests/lifetime_model.py
if [[ ${1:-} == --numpy ]]; then
    "$PYTHON" -W error tests/numpy_diff.py
    "$PYTHON" -W error tests/handoff_differential.py
    "$PYTHON" -W error tests/lifetime_differential.py
fi
