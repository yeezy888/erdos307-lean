#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/high13/recheck
out=build/high13/recheck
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
python3 -B high13/audit.py
run_checked high13 reverse r13 797 "${HASH_JOBS:-2}"
run_checked high14 reverse r14 797 1
run_checked high13 union f1000000 0 1000000 "$jobs"
run_checked high14 fine a14 "$jobs"
run_checked high13 fine a13 "$jobs"
grep -F "rows 1533005 max 194101" "$out/r13.log"
grep -F "rows 1533005 max 194101" "$out/r14.log"
grep -F "subset 3695401 survivors 0" "$out/r13.log"
grep -F "subset 984 survivors 0" "$out/r14.log"
grep -F "supports 4409318834" "$out/f1000000.log"
grep -F "exceptions 0" "$out/f1000000.log"
grep -F "eligible 1121506195348 fine-window 20326377378 integral-window 880051 positive 879991 survivors 0" "$out/a13.log"
grep -F "eligible 15876341644 fine-window 287789947 integral-window 12474 positive 12472 survivors 0" "$out/a14.log"
if [[ "${SECOND:-0}" == "1" ]]; then
  run_checked high13 verify60 g1000000 1000000 "$jobs"
  grep -F "checked 4409318834" "$out/g1000000.log"
  grep -F "failures 0" "$out/g1000000.log"
fi
echo "All requested checks passed."

