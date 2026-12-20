#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ "${USE_LAKE:-0}" == "1" ]] || [[ ! -f env.sh ]]; then
  export LEAN_PATH="$PWD/build:$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
else
  source ./env.sh
fi
dir=build/detverify
test -s "$dir/Coverage.olean" || { echo "run check-det61.sh first" >&2; exit 1; }
export LEAN_PATH="$PWD/$dir:${LEAN_PATH#*:}"
python3 -B - <<'PY'
from pathlib import Path
import re
out = Path('build/detverify')
source=Path('det61/Data01.lean').read_text()
p=source.split('theorem ',2)
block=p[0]+'theorem '+p[1]+'\nend E307.Det\n'
m=re.search(r'leaf 0x([a-f0-9]+) \(by decide \+kernel\)',block)
a=int(m[1],16)
assert a.bit_length()>2048
for label,value in [('Original',a),('Changed',a^1),('Lost',a>>2048)]:
    (out/(label+'.lean')).write_text(block[:m.start(1)]+format(value,'x')+block[m.end(1):])
PY
lean --trust=0 -j1 -s65536 --root="$dir" "$dir/Original.lean"
echo 'Original first block accepted'
for n in Changed Lost; do
  if lean --trust=0 -j1 -s65536 --root="$dir" "$dir/$n.lean" >"$dir/$n.log" 2>&1; then
    echo "unexpected success for $n" >&2
    exit 1
  fi
  grep -F 'proved that the proposition' "$dir/$n.log" | cut -c1-156
  grep -F 'is false' "$dir/$n.log" | cut -c1-156
  echo "$n block rejected"
done
