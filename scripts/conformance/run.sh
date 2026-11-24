#!/usr/bin/env bash
# Runs the regression-new conformance driver. Usage: run.sh [--jobs N] [--cases name...]
set -u
cd "$(dirname "$0")"
# krust reads KCore's parameters strictly in every run and proof the driver spawns
# (scripts/conformance-ratchet.sh).
export KRUST_READING_MODE=strict
exec python3 run.py "$@"
