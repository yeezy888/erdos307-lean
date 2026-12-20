#!/bin/bash
# External, exact-integer searches. A full run is expensive (several GB RAM).
# Use "verify" to recheck existing hit lists without repeating the search.
set -euo pipefail
cd "$(dirname "$0")/.."
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
mode="${1:-full}"
[[ "$mode" == full || "$mode" == verify ]] || { echo "use full or verify" >&2; exit 2; }
out=build/s61
mkdir -p "$out"
python3 level61/cores.py | tee "$out/cores.log"
python3 level61/targets.py 10 20
if [[ "$mode" == full ]]; then
  "${CXX:-c++}" -O3 -std=c++17 -DDISCARD=10 -pthread level61/project.cpp -o "$out/project20"
  nice -n 15 "$out/project20" "$out/targets-10-20.txt" "${JOBS:-4}" >"$out/u20.hit.part" 2>"$out/u20.progress.part"
  mv "$out/u20.hit.part" "$out/u20.hit"
  mv "$out/u20.progress.part" "$out/u20.progress"
fi
python3 level61/finish.py "$out/u20.hit" 10 27 20 | tee "$out/final20.log"
python3 level61/alt_bounds.py | tee "$out/alt.log"
if [[ "$mode" == full ]]; then
  "${CXX:-c++}" -O3 -std=c++17 -pthread level61/buckets.cpp -o "$out/buckets"
  nice -n 15 "$out/buckets" "$out/targets-9-18.txt" "${JOBS:-5}" >"$out/u18.hit.part" 2>"$out/u18.progress.part"
  mv "$out/u18.hit.part" "$out/u18.hit"
  mv "$out/u18.progress.part" "$out/u18.progress"
fi
python3 level61/check18.py "$out/u18.hit" --cross | tee "$out/final18.log"
grep -q '03811f7a421cc6f1e6d4376c454f0b695f7f6389f389118b92a9cd059d55c709' "$out/final18.log"
echo "Both exact checks completed."
