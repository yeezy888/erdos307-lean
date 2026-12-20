#!/bin/bash
# Compile all the proofs from source and replay them in a new process.
set -euo pipefail
cd "$(dirname "$0")"
here="$PWD"
if [[ "${USE_LAKE:-0}" == "1" || ! -f ../env.sh ]]; then
  deps="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
else
  cd ..
  source ./env.sh
  deps="${LEAN_PATH#*:}"
  cd "$here"
fi
mkdir -p .check
work="$(mktemp -d "$here/.check/run-XXXXXX")"
export LEAN_PATH="$work:$deps"
sources=(PrimeMass Count8 Signs Block8 Blocks Growth Weighted Window Packing LineBound Cycles UnionCover PairTags Hyperbola Slices Results)
echo "Verification directory $work"
lean --version
for name in "${sources[@]}"; do
  echo "Compiling $name"
  lean --trust=0 -s 65536 -j2 --root=. -o "$work/$name.olean" "$name.lean" 2>&1 | tee "$work/$name.log"
  if grep -Eq 'warning:|sorryAx|Lean.ofReduce(Bool|Nat)|error:' "$work/$name.log"; then exit 1; fi
done
for result in Splice.alternatives Shift.sqrt_bound Shift.uniform_slices; do
  grep -F "'E307.$result' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/Results.log" >/dev/null
done
leanchecker -v Results > "$work/replay.log" 2>&1 || { tail -30 "$work/replay.log"; exit 1; }
tail -3 "$work/replay.log"
if [[ "${FRESH:-1}" == "1" ]]; then
  leanchecker -v --fresh Results > "$work/fresh.log" 2>&1 || { tail -30 "$work/fresh.log"; exit 1; }
  tail -4 "$work/fresh.log"
fi
echo 'All checks passed.'
