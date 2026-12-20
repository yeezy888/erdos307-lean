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
sources=(PrimeMass Kernel Tensor Weights Symbols Sieve Heights Primes SquareBound Energy Incidence Relation Gap Scale BoxBound Smooth Large Total Power Affine AffineGap AffineBox AffineSmooth AffineLarge AffineCount Roots RootLines RootCover RootCount Gates)
echo "Verification directory $work"
lean --version
for name in "${sources[@]}"; do
  echo "Compiling $name"
  lean --trust=0 -s 65536 -j2 --root=. -o "$work/$name.olean" "$name.lean" 2>&1 | tee "$work/$name.log"
  if grep -Eq 'warning:|sorryAx|Lean.ofReduce(Bool|Nat)|error:' "$work/$name.log"; then exit 1; fi
done
for result in PS.Gate.mem_hits PS.Gate.mem_both PS.Gate.cycle_both PS.Gate.shifts_repeat PS.Gate.all_shifts PS.Gate.both_count; do
  grep -F "'E307.$result' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/Gates.log" >/dev/null
done
leanchecker -v Gates > "$work/replay.log" 2>&1 || { tail -30 "$work/replay.log"; exit 1; }
tail -3 "$work/replay.log"
if [[ "${FRESH:-1}" == "1" ]]; then
  leanchecker -v --fresh Gates > "$work/fresh.log" 2>&1 || { tail -30 "$work/fresh.log"; exit 1; }
  tail -4 "$work/fresh.log"
fi
echo 'All checks passed.'
