#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${USE_LAKE:-0}" == "1" ]] || [[ ! -f env.sh ]]; then
  export LEAN_PATH="$PWD/build:$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
else
  source ./env.sh
fi
lean --version
check_modules () {
  local dir="$1" target="$2" n
  shift 2
  mkdir -p "build/$dir"
  export LEAN_PATH="$PWD/build/$dir:${LEAN_PATH#*:}"
  for n in "$@"; do
    echo "Compiling $dir/$n"
    lean --trust=0 -j2 -s 65536 --root="$dir" -o "build/$dir/$n.olean" "$dir/$n.lean"
  done
  if [[ "${FRESH:-1}" == "1" ]]; then
    leanchecker -v --fresh "$target" > "build/$dir/replay.txt" 2>&1
    tail -n 3 "build/$dir/replay.txt"
  fi
}
check_modules high11 Check11 PrimeMass Reference Bounds11 Split11 Ten11 Gap11 High11 Far11 Witness11 Reduce11 Check11
check_modules joint Obstructions PrimeMass Recurrence Residues Obstructions
