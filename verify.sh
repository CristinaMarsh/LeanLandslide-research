#!/usr/bin/env bash
set -eu
export PYTHONDONTWRITEBYTECODE=1
python check_examples.py
python check_interface.py
python check_figures.py
python check_article.py
cd lean
python scripts/check_axiom_audit.py docs/Audit.lean ../axioms.txt
python -m unittest discover -s scripts
python scripts/casebook.py --check
python scripts/check_flank_permutation.py
python scripts/check_exchange_unloading.py
