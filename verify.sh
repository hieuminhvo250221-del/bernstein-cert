#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

python3 -m unittest discover -s tests -v
python3 -m certbench --check
lake build
lake env lean tests/Examples.lean
lake env lean tests/Reject.lean
python3 tests/audit.py
python3 -m certbench.tasks --references
