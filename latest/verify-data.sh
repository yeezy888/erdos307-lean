#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
python3 -B src/certificate.py
python3 -B src/audit_volume.py --lower 0 123 'z123*_*_*.log' 'zlow123_*_*.log'
python3 -B src/audit_volume.py --lower 0 124
python3 -B src/audit_pair.py
python3 -B src/wide61.py evidence/w125.log
python3 -B src/audit_frontier.py
python3 -B src/audit126.py
python3 -B src/chen_constants.py
python3 -B src/chen80.py
python3 -B src/chen50.py
python3 -B src/density_check.py
python3 -B src/verify_graph.py
echo "All 12 data checks passed."
