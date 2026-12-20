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
good="$(ls -dt "$here"/.check/run-*/Gates.olean | head -1)"
export LEAN_PATH="${good%/*}:$deps"
echo 'Original build is not modified.'
python3 - "$work" <<'PY'
import sys
from pathlib import Path
blocks=[
    ('BadCenter', 'Affine', 'k.u*k.v * target d', 'k.u*k.v + target d'),
    ('BadCore', 'AffineGap', 'h*(a*b-(a-r)*(b-s)) < 1', 'h*(a*b-(a-r)*(b-s)) < 1/2'),
    ('BadParity', 'Roots', 'g ≤ 4 ∧ g.Coprime n', 'g ≤ 3 ∧ g.Coprime n'),
    ('BadAssignment', 'RootCover', 'z.2.2.1^2,z.2.1^2', 'z.2.1^2,z.2.2.1^2'),
    ('BadExponent', 'RootCount', 'M.card^96 ≤ (2^143*L^13)^96 * X^47', 'M.card^96 ≤ (2^143*L^13)^96 * X^46'),
    ('BadShift', 'Gates', 'δ n=2*n+z^2', 'δ n=3*n+z^2'),
]
for name,src,a,b in blocks:
    s=Path(src+".lean").read_text()
    if s.count(a)!=1: raise ValueError(a)
    (Path(sys.argv[1])/(name+".lean")).write_text(s.replace(a,b))
PY
for test in BadCenter BadCore BadParity BadAssignment BadExponent BadShift; do
  if lean --trust=0 --root="$work" "$work/$test.lean" > "$work/$test.log" 2>&1; then
    echo "Unexpected acceptance of mutation $test"; exit 1
  fi
  if grep -Eq 'unknown module|no such file|could not resolve import|object file.*does not exist' "$work/$test.log"; then exit 1; fi
  echo "$test rejected"
  grep -m1 'error' "$work/$test.log" | sed 's|.*/Bad|Bad|'
done
echo 'Six negative controls passed.'
