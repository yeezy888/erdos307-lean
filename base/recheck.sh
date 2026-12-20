#!/usr/bin/env bash
# Reuse one dependency installation. No network download or long C++ search is triggered here.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
export USE_LAKE=0
if [[ "$#" == 0 ]]; then
  echo "Usage: bash recheck.sh {audit|power|joint|height|main|index|general|layers|gates|oldheight|start15|branches|all} ..."
  exit 0
fi
run_section() {
  local key="$1"
  echo "== $key =="
  case "$key" in
    audit)
      python3 -B verify_sources.py
      python3 -B bundle.py --check
      python3 -B joint/check.py
      python3 -B high11/audit.py
      python3 -B high13/audit.py
      python3 -B high15/check.py
      python3 -B high16/audit.py
      python3 -B cf61/verify_data.py
      echo "Source and arithmetic diagnostics passed. Full enumerations were not run." ;;
    main) bash check.sh ;;
    index) bash check-index41.sh ;;
    power|general|layers|gates) bash "$key/check.sh" ;;
    joint) bash check-joint.sh ;;
    start15) bash check-15.sh ;;
    height) bash check-det61.sh ;;
    oldheight) bash check-height.sh ;;
    branches) bash check-branches.sh; bash check-13-14.sh; bash check-16.sh ;;
    all)
      local part
      for part in audit power joint height main index general layers gates oldheight start15 branches; do
        run_section "$part"
      done ;;
    *) echo "Unknown section: $key" >&2; exit 2 ;;
  esac
}
for section in "$@"; do run_section "$section"; done
echo "Selected checks completed."
