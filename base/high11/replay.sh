#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/high11/recheck
out=build/high11/recheck
cc="${CXX:-c++}"
flags=(-O3 -std=c++17 -Wall -Wextra -pthread)
if [[ -z "${GMP_PREFIX:-}" ]] && [[ -f /opt/homebrew/include/gmpxx.h ]]; then
  GMP_PREFIX=/opt/homebrew
fi
if [[ -n "${GMP_PREFIX:-}" ]]; then flags+=(-isystem "$GMP_PREFIX/include" -L"$GMP_PREFIX/lib"); fi
jobs="${JOBS:-3}"
run_checked () {
  local name="$1" log="$2"
  shift 2
  "$cc" "${flags[@]}" "high11/$name.cpp" -lgmpxx -lgmp -o "$out/$name"
  nice -n 8 "$out/$name" "$@" | tee "$out/$log.log"
}
python3 -B high11/audit.py
run_checked reverse reverse 797 "$jobs"
run_checked union f300000 0 300000 "$jobs"
run_checked integer iexact "$jobs"
grep -F "rows 1532310 max 190409" "$out/reverse.log"
grep -F "subset 101327248 survivors 0" "$out/reverse.log"
grep -F "supports 1772799060" "$out/f300000.log"
grep -F "exceptions 0" "$out/f300000.log"
grep -F "eligible 102859782539 integral-window 558212921 positive 558212918 survivors 0" "$out/iexact.log"
if [[ "${SECOND:-0}" == "1" ]]; then
  run_checked verify60 g300000 300000 "$jobs"
  run_checked infinite iall "$jobs"
  grep -F "checked 1772799060" "$out/g300000.log"
  grep -F "failures 0" "$out/g300000.log"
  grep -F "eligible 102859782539 integral-window 720679013 positive 720679010 survivors 0" "$out/iall.log"
fi
echo "All requested checks passed."
