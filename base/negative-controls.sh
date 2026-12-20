#!/bin/bash
# Isolated negative controls, NEVER edit the original proofs or their oleans.
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${USE_LAKE:-0}" == 1 ]]; then
  export LEAN_PATH="$PWD/build:$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
else
  source ./env.sh
fi
out="$PWD/build/negative"
mkdir -p "$out"
export LEAN_PATH="$out:${LEAN_PATH#*:}"
python3 -B - <<'PY'
from pathlib import Path
import re
d=Path('build/negative')
s=Path('Index41.lean').read_text()
s,count=re.subn(r'(def witnessMinusOne : ℕ := )([0-9]+)',lambda m:m[1]+str(int(m[2])+1),s)
assert count==1
(d/'BadWitness.lean').write_text(s)
s=Path('cf61/Tests.lean').read_text()
m=re.search('theorem branch[0-9]+ : Pass [^\\n]+\\n  leaf 0x([0-9a-f]{3500,}) .*\\n',s)
assert m
w=m[1]
for k,number in [('CorrectLeaf',w),('BadLeaf',w[:-1]+format(int(w[-1],16)^1,'x'))]:
    (d/(k+'.lean')).write_text(s[:s.index('theorem branch')]+m[0].replace(w,number)+'end E307.CF\n')
PY
lean --trust=0 -s 65536 -j2 -o "$out/Erdos307.olean" Erdos307.lean >"$out/Er.log" 2>&1
lean --trust=0 -s 65536 --root=cf61 -o "$out/Approx.olean" cf61/Approx.lean
lean --trust=0 -s 65536 --root="$out" "$out/CorrectLeaf.lean"
echo 'Unmodified certificate batch accepted.'
for item in BadLeaf BadWitness ; do
  if lean --trust=0 -s 65536 --root="$out" "$out/$item.lean" >"$out/$item.log" 2>&1 ; then
    echo "unexpected success on $item" >&2
    exit 1
  fi
  grep -Ei 'error:.*(decide|kernel|false|mismatch|not a proof|fail)' "$out/$item.log" | cut -c1-175
  echo "$item rejected."
done
