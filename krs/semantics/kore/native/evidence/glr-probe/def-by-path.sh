#!/usr/bin/env bash
# A krun parser for $DEF given by path: krun hands a parser the file holding -cDEF's value; here
# that value is a path (relative to krun's working directory), and the generated GLR parser
# `parsers/KoreDefinition` of the same directory parses the file it names. This lets a $DEF text
# over Linux's 128 KiB single-argument limit reach krun, which takes -cNAME's value as text.
set -euo pipefail
exec parsers/KoreDefinition "$(cat "$1")"
