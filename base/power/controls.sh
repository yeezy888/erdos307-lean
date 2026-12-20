#!/bin/bash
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
work="$(mktemp -d "$here/.check/control-XXXXXX")"
good="$(ls -dt "$here"/.check/run-*/Power.olean | head -1)"
export LEAN_PATH="${good%/*}:$deps"
echo 'Original build is not modified.'
python3 - "$work" <<'PY'
import sys
from pathlib import Path
blocks=[
("BadSign","Kernel","(if a = b then (Fintype.card F:ℤ) else 0) - 1","(if a = b then (Fintype.card F:ℤ) else 0) + 1"),
("BadPower","Energy","ds.card * Y + 2*(J*Y^2/W^2)","ds.card * Y + 2*(J*Y^2/W^3)"),
("BadTarget","Relation","(d : ZMod (d^2)) * (N d.primeFactors","(d+1 : ZMod (d^2)) * (N d.primeFactors"),
("BadExponent","Power","F.card^48 ≤ (2^80 * (Nat.log 2 X+52)^8)^48 * X^47","F.card^48 ≤ (2^80 * (Nat.log 2 X+52)^8)^48 * X^46"),
("BadScope","Power","z ∈ solutions X ↔ Primes z.1 ∧ Primes z.2 ∧ mass z.1 * mass z.2 = 1 ∧","z ∈ solutions X ↔ Primes z.1 ∧ Primes z.2 ∧"),
]
for name,src,a,b in blocks:
    s=Path(src+".lean").read_text()
    if s.count(a)!=1: raise ValueError(a)
    (Path(sys.argv[1])/(name+".lean")).write_text(s.replace(a,b))
PY
for test in BadSign BadPower BadTarget BadExponent BadScope; do
  if lean --trust=0 --root="$work" "$work/$test.lean" > "$work/$test.log" 2>&1; then
    echo "Unexpected acceptance of mutation $test"; exit 1
  fi
  if grep -Eq 'unknown module|no such file|could not resolve import|object file.*does not exist' "$work/$test.log"; then exit 1; fi
  echo "$test rejected"
  grep -m1 'error' "$work/$test.log" | sed 's|.*/Bad|Bad|'
done
echo 'Five negative controls passed.'
