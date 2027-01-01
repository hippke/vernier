#!/bin/bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Render all paper figures and tables from the staged data (matplotlib with LaTeX text; a TeX installation with txfonts
# is needed). Usage: scripts/make_all.sh [OUTDIR]   (default ../figures)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
export VERNIER_PAPER_OUT="${1:-${VERNIER_PAPER_OUT:-$HERE/../figures}}"
export MPLBACKEND=Agg
PY="${PYTHON:-python3}"
cd "$HERE"
for f in fig_vernier_sensitivity_speed fig_structure fig_loop fig_ladders fig_velajr fig_g347 fig_casa \
         fig_compute_census fig_dhv_paths fig_dhv_efficiency; do
  echo "== $f"; "$PY" "$f.py"
done
"$PY" make_ul_tables.py
