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
good="$(ls -dt "$here"/.check/run-*/Layers.olean | head -1)"
export LEAN_PATH="${good%/*}:$deps"
echo 'Original build is not modified.'
python3 - "$work" <<'PY'
import sys
from pathlib import Path
blocks=[
("BadShift","LayerSymbols","chi p (slope p A - (-(c:ZMod p.val)-slope p B)","chi p (slope p A - ((c:ZMod p.val)-slope p B)"),
("BadRatio","RectSieve","F.card * P.card^2 ≤ 2*R*","F.card * P.card^2 ≤ 1*R*"),
("BadLinear","LayerLarge","((N (S.erase p):ℤ)+c*D (S.erase p))*p + D (S.erase p)","((N (S.erase p):ℤ)+c*D (S.erase p))*p - D (S.erase p)"),
("BadPower","Layers","(layerSet c X).card^6 ≤ (2^25*(Nat.log 2 X+13)^6)^6 * X^5","(layerSet c X).card^6 ≤ (2^25*(Nat.log 2 X+13)^6)^6 * X^4"),
("BadSign","Layers","x.1 ∪ x.2 ∈ layerSet (-2) X","x.1 ∪ x.2 ∈ layerSet (-3) X"),
]
for name,src,a,b in blocks:
    s=Path(src+".lean").read_text()
    if s.count(a)!=1: raise ValueError(a)
    (Path(sys.argv[1])/(name+".lean")).write_text(s.replace(a,b))
PY
for test in BadShift BadRatio BadLinear BadPower BadSign; do
  if lean --trust=0 --root="$work" "$work/$test.lean" > "$work/$test.log" 2>&1; then
    echo "Unexpected acceptance of mutation $test"; exit 1
  fi
  if grep -Eq 'unknown module|no such file|could not resolve import|object file.*does not exist' "$work/$test.log"; then exit 1; fi
  echo "$test rejected"
  grep -m1 'error' "$work/$test.log" | sed 's|.*/Bad|Bad|'
done
echo 'Five negative controls passed.'
