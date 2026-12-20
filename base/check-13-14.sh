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
check_modules high13 Check14 PrimeMass Reference Bounds13 Split13 High13 Front Dyadic Block Gap13 Far13 Reduce13 Witness13 Check13 Odd14 Split14 Check14
