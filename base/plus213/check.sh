#!/bin/bash
# Keep C/C++ and Python assertions enabled.
set -euo pipefail
cd "$(dirname "$0")/.."
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
mkdir -p build
python3 plus213/arithmetic.py
"${CXX:-c++}" -O3 -std=c++17 -pthread plus213/gap.cpp -o build/gap
nice -n 16 build/gap "${JOBS:-2}" | tee build/gap.log.part
mv build/gap.log.part build/gap.log
"${CXX:-c++}" -O3 -std=c++17 plus213/independent.cpp -o build/independent
nice -n 16 build/independent | tee build/independent.log.part
mv build/independent.log.part build/independent.log
python3 plus213/arithmetic.py --logs
