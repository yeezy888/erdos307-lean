#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
cd ../base
source ./env.sh
cd ../latest
export LEAN_PATH="$PWD/build/replay:$LEAN_PATH"
mkdir -p build/replay
lean --version
for module in Weights19 Select19 Weights13 Numeric13 Select13 Core19 Terminal19 Leaves601 Leaves613 Leaves2000000000 Range12 SquareTail19 Frontier19 Half19 Kloosterman19 Range10 Triple19 Mark19 Gap19 Weights9 Slices9 Margins9 Select9 Graph19 Witness19; do
  echo "Compiling $module"
  lean --trust=0 -j"${LEAN_NUM_THREADS:-2}" -s 65536 --root=lean -o "build/replay/$module.olean" "lean/$module.lean"
done
echo "Kernel replay"
for module in Weights19 Select19 Weights13 Numeric13 Select13 Core19 Terminal19 Leaves601 Leaves613 Leaves2000000000 Range12 SquareTail19 Frontier19 Half19 Kloosterman19 Range10 Triple19 Mark19 Gap19 Weights9 Slices9 Margins9 Select9 Graph19 Witness19; do
  leanchecker -v --fresh "$module"
  echo "PASS $module"
done

