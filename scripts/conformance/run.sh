#!/usr/bin/env bash
# Runs the regression-new conformance driver. Usage: run.sh [--jobs N] [--cases name...]
set -u
cd "$(dirname "$0")"
# Every krust run and proof the driver spawns reads KCore's parameters in the default mode: gates
# compare decided answers (scripts/conformance-ratchet.sh). Exported so that an inherited
# KRUST_READING_MODE=strict does not make the gate strict again.
export KRUST_READING_MODE=default
exec python3 run.py "$@"
