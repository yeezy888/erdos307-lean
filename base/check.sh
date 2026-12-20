#!/bin/bash
# Run from any directory. By default use the existing local installation.
# To use Lake instead, set USE_LAKE=1 and run lake update / lake exe cache get first.
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
mkdir -p build/verified
if [[ "${USE_LAKE:-0}" == "1" ]]; then
  export LEAN_PATH="$PWD/build:$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
else
  source ./env.sh
fi
export LEAN_PATH="$PWD/build/verified:${LEAN_PATH#*:}"
lean --version
python3 generate.py --check >build/verified/certificates.txt
python3 fixed/genpratt.py --check
python3 fixed/gencore.py --check
python3 candidate41/generate41.py --check
python3 bundle.py --check
if grep -nE '(^|[[:space:]])(sorry|admit|native_decide|unsafe|sorryAx)([^a-zA-Z0-9_]|$)|^[[:space:]]*axiom[[:space:]]' Erdos307.lean; then
  echo 'unexpected unchecked proof feature' >&2
  exit 1
fi
echo 'Generated sources match. Compiling the standalone file.'
lean --trust=0 -j3 -s 65536 -o build/verified/Erdos307.olean Erdos307.lean 2>&1 | tee build/verified/compile.log
python3 - <<'PY'
from pathlib import Path
import re
s=Path('build/verified/compile.log').read_text()
a=re.findall(r"'E307\.([\w.]+)' depends on axioms: \[(.*?)\]",s)
target=set('three_symmetric four_symmetric exclude_1087 exclude_1471 huge_pair bound213_of_gap necessary61 bracket second_bound_of_complete_check height61 height263_of_complete_check height259_of_complete_check Index41.identify Index41.no_partner Index41.no_reciprocal_partner Index41.exclude_index41 Index41.via_sieve'.split())
assert set(x for x,_ in a)==target
assert all(set(t.split(', '))<={'propext','Classical.choice','Quot.sound'} for _,t in a)
PY
leanchecker -v Erdos307 2>&1 | tee build/verified/replay.log
if [[ "${QUICK:-0}" != "1" ]]; then
  leanchecker -v --fresh Erdos307 2>&1 | tee build/verified/fresh.log
fi
if [[ "${BRIDGE:-0}" == "1" ]]; then
  if [[ "${REUSE_DEPS:-0}" == "1" ]]; then opts=""; else opts="--clean"; fi
  python3 bridge/compile_deps.py $opts 2>&1 | tee build/verified/upstream.log
  cp build/verified/Erdos307.olean build/qobj/Erdos307.olean
  export LEAN_PATH="$PWD/build/qobj:$LEAN_PATH"
  lean --trust=0 -s 65536 --root=bridge -o build/qobj/Above1500.olean bridge/Above1500.lean 2>&1 | tee build/verified/bridge.log
  grep -F "'E307.above1500' depends on axioms: [propext, Classical.choice, Quot.sound]" build/verified/bridge.log >/dev/null
  leanchecker -v Above1500 2>&1 | tee build/verified/bridge-replay.log
fi
echo "Checks completed."
