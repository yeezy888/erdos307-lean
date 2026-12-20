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
good="$(ls -dt "$here"/.check/run-*/Results.olean | head -1)"
export LEAN_PATH="${good%/*}:$deps"
echo 'Original build is not modified.'
python3 - "$work" <<'PY'
import sys
from pathlib import Path
blocks=[
("BadGap","Packing","n ≡ m [MOD (D T)^2]","n ≡ m [MOD (D T)^3]"),
("BadWeight","Weighted","z.natAbs.factorization p + 1","z.natAbs.factorization p + 2"),
("BadBlock","Results","A.card%8=6 ∧ B.card%8=0","A.card%8=4 ∧ B.card%8=0"),
("BadWindow","Cycles","S.card ≤ max (t+4*j) (2*z.natAbs) + t","S.card ≤ max (t+4*j) (2*z.natAbs)"),
]
for name,src,a,b in blocks:
    s=Path(src+".lean").read_text()
    if s.count(a)!=1: raise ValueError(a)
    (Path(sys.argv[1])/(name+".lean")).write_text(s.replace(a,b))
PY
for test in BadGap BadWeight BadBlock BadWindow; do
  if lean --trust=0 --root="$work" "$work/$test.lean" > "$work/$test.log" 2>&1; then
    echo "Unexpected acceptance of mutation $test"; exit 1
  fi
  if grep -Eq 'unknown module|no such file|could not resolve import|object file.*does not exist' "$work/$test.log"; then exit 1; fi
  echo "$test rejected"
  grep -m1 'error' "$work/$test.log" | sed 's|.*/Bad|Bad|'
done
echo 'Four negative controls passed.'
