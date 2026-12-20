#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${USE_LAKE:-0}" == "1" ]] || [[ ! -f env.sh ]]; then
  export LEAN_PATH="$PWD/build:$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
else
  source ./env.sh
fi
lean --version
# Replay the exact signed-deletion and height certificates from source.
modules=(Erdos307 Checks Coverage Radius Period LocalGap Collect Gap HeightCore Deletion Short ModPair Signed Data01 Data02 Data03 Data04 Data05 Data06 Data07 Data08 Height300)
mkdir -p build/detverify
export LEAN_PATH="$PWD/build/detverify:${LEAN_PATH#*:}"
for n in "${modules[@]}"; do
  root=det61
  if [[ "$n" == Erdos307 ]]; then root=.; fi
  echo "Checking $n"
  if grep -nE '(^|[[:space:]])(sorry|admit|native_decide|unsafe|sorryAx)([^a-zA-Z0-9_]|$)|^[[:space:]]*axiom[[:space:]]' "$root/$n.lean" | cut -c1-180 ; then
    echo "unexpected unchecked proof feature" >&2
    exit 1
  fi
  lean --trust=0 -j "${JOBS:-2}" -s 65536 --root="$root" -o "build/detverify/$n.olean" "$root/$n.lean" 2>&1 | tee "build/detverify/$n.log"
done
for t in gap59 gap59_rat height300 no_short61 no_signed61; do
  grep -F "'E307.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" build/detverify/Height300.log >/dev/null
done
if [[ "${FRESH:-1}" == 1 ]]; then
  leanchecker -v --fresh Height300 >build/detverify/replay.log 2>&1 || { tail -20 build/detverify/replay.log; exit 1; }
  tail -n 4 build/detverify/replay.log
fi
echo "Height300 checks completed."

