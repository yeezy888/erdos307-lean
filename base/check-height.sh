#!/bin/bash
# Full kernel verification of the conditional-on-cardinality height theorem.
# No external enumeration, olean from the author, or GitHub file is required.
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
mkdir -p build/cfverify
if [[ "${USE_LAKE:-0}" == 1 ]]; then
  export LEAN_PATH="$PWD/build:$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
else
  source ./env.sh
fi
export LEAN_PATH="$PWD/build/cfverify:${LEAN_PATH#*:}"
lean --version
python3 bundle.py --check
python3 cf61/make.py --check
if grep -nE '(^|[[:space:]])(sorry|admit|native_decide|unsafe|sorryAx)([^a-zA-Z0-9_]|$)|^[[:space:]]*axiom[[:space:]]' Erdos307.lean cf61/*.lean | cut -c1-180 ; then
  echo "unexpected unchecked proof feature" >&2
  exit 1
fi
for name in Erdos307 Approx Quadratic Connector Tests Height346 ; do
  root=cf61
  if [[ "$name" == Erdos307 ]]; then root=.; fi
  echo "Checking $name..."
  lean --trust=0 -j 2 -s 65536 --root="$root" -o "build/cfverify/$name.olean" "$root/$name.lean" 2>&1 | tee "build/cfverify/$name.log"
done
grep -F "'E307.height346' depends on axioms: [propext, Classical.choice, Quot.sound]" build/cfverify/Height346.log >/dev/null
if [[ "${QUICK:-0}" != 1 ]]; then
  leanchecker -v --fresh Height346 2>&1 | tee build/cfverify/replay.log
fi
echo "Height346 checks completed."
