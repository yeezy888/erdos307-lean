#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/high16/recheck
out=build/high16/recheck
cc="${CXX:-c++}"
flags=(-O3 -std=c++17 -Wall -Wextra -pthread)
if [[ -z "${GMP_PREFIX:-}" ]] && [[ -f /opt/homebrew/include/gmpxx.h ]]; then
  GMP_PREFIX=/opt/homebrew
fi
if [[ -n "${GMP_PREFIX:-}" ]]; then flags+=(-isystem "$GMP_PREFIX/include" -L"$GMP_PREFIX/lib"); fi
jobs="${JOBS:-3}"
run_checked () {
  local dir="$1" name="$2" log="$3"
  shift 3
  "$cc" "${flags[@]}" "$dir/$name.cpp" -lgmpxx -lgmp -o "$out/$log"
  nice -n 8 "$out/$log" "$@" | tee "$out/$log.log"
}
python3 -B high16/audit.py
run_checked high16 reverse reverse 797 "${HASH_JOBS:-1}"
run_checked high16 union f1000000 0 1000000 "$jobs"
run_checked high16 fine iall "$jobs"
grep -F "rows 1533005 max 194101" "$out/reverse.log"
grep -F "stored 4374589867 probes 10042761857 hit 90 subset 66 survivors 0" "$out/reverse.log"
grep -F "supports 4409318834" "$out/f1000000.log"
grep -F "exceptions 0" "$out/f1000000.log"
grep -F "eligible 968780517322 fine-window 17559896299 integral-window 758551 positive 758486 survivors 0" "$out/iall.log"
echo "All requested checks passed."
