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
out=build/level16verify
mkdir -p "$out"
export LEAN_PATH="$PWD/$out:${LEAN_PATH#*:}"
compile_set () {
    local dir="$1" n
    shift
    for n in "$@"; do
        echo "Checking $dir/$n"
        if grep -nE '(^|[[:space:]])(sorry|admit|native_decide|unsafe|sorryAx)([^a-zA-Z0-9_]|$)|^[[:space:]]*axiom[[:space:]]' "$dir/$n.lean" | cut -c1-160 ; then
            echo "unexpected unchecked proof feature" >&2
            exit 1
        fi
        lean --trust=0 -j "${JOBS:-2}" -s 65536 --root="$dir" -o "$out/$n.olean" "$dir/$n.lean" 2>&1 | tee "$out/$n.log"
    done
}
compile_set high13 PrimeMass Reference Bounds13 Split13 Front Dyadic Block Gap13 Far13 Witness13
compile_set high16 Odd16 Split16 Price16 Reduce16 Check16
grep -F "'E307.Level16.conditional' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/Check16.log" >/dev/null
if [[ "${FRESH:-1}" == "1" ]]; then
    leanchecker -v --fresh Check16 > "$out/replay.log" 2>&1 || { tail -20 "$out/replay.log"; exit 1; }
    tail -n 4 "$out/replay.log"
fi
echo "Check16 reduction completed."
