#!/usr/bin/env bash
# Rebuild the two integer counts in each interval of the k=61 high tail.
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
mkdir -p build
"${CXX:-c++}" -std=c++17 -O3 src/check_large61.cpp -o build/check_large61
python3 -B src/audit126.py --ranges | build/check_large61 > build/segments126.log
cmp evidence/segments126.log build/segments126.log
echo "Independent recount matches all 65 segments."
