#!/bin/bash
# Standalone proof. No numerical data file is needed by Lean.
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${USE_LAKE:-0}" == "1" ]]; then
  export LEAN_PATH="$PWD/build:$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
else
  source ./env.sh
fi
mkdir -p build/index41
export LEAN_PATH="$PWD/build/index41:${LEAN_PATH#*:}"
lean --version
lean --trust=0 -s 65536 -o build/index41/Index41.olean Index41.lean 2>&1 | tee build/index41/compile.log
grep -F "'E307.Index41.exclude_index41' depends on axioms: [propext, Classical.choice, Quot.sound]" build/index41/compile.log >/dev/null
leanchecker -v Index41 2>&1 | tee build/index41/replay.log
if [[ "${FRESH:-0}" == "1" ]]; then
  leanchecker -v --fresh Index41 2>&1 | tee build/index41/fresh.log
fi
