#!/bin/bash
# Optional second obstruction. It is not used in the independent Lean proof.
set -euo pipefail
cd "$(dirname "$0")/.."
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
mkdir -p build/c41
flags=()
if [[ -n "${GMP_PREFIX:-}" ]]; then
  flags=(-isystem "$GMP_PREFIX/include" -L"$GMP_PREFIX/lib")
elif [[ -e /opt/homebrew/include/gmpxx.h ]]; then
  flags=(-isystem /opt/homebrew/include -L/opt/homebrew/lib)
fi
if [[ "$(uname)" == Linux ]]; then flags+=(-ldl); fi
"${CXX:-c++}" -O3 -std=c++17 candidate41/wheel.cpp ${flags[@]+"${flags[@]}"} -lgmpxx -lgmp -o build/c41/wheel
python3 candidate41/generate41.py --check --write-modulus
nice -n 14 build/c41/wheel build/c41/residualV.txt 32340 512 107521 | tee build/c41/proof.log.part
grep -q '^inclusive upper bound=28485204464640$' build/c41/proof.log.part
grep -q '^gcd=1$' build/c41/proof.log.part
mv build/c41/proof.log.part build/c41/proof.log
