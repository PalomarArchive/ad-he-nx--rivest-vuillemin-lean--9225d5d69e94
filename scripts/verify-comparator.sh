#!/usr/bin/env bash
# Local Lean kernel comparison on Linux. Palomar runs independent replays in CI.
set -euo pipefail
cd "$(dirname "$0")/.."
for tool in bwrap lake lean python3; do
  command -v "$tool" >/dev/null || { echo "Missing command $tool" >&2; exit 1; }
done
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
lake comparator --config comparator.json
