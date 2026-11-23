#!/usr/bin/env bash
# Row KORE in K, tied (DONE-0 C14 part 3): test/kk-tie.toml records, per class of the account of
# kore.k's user module, the count and how many sentences are kernel-checked on kore.k's text in the
# class's direction, at values, under a named condition on H, refuted or without direction, and the
# remainder with its reason. test/imp-tie.sh's checks, read on this record (its header lists them);
# nothing is run as Lean.
#
# First, that the record is of the pinned text: the record's `text` is the text test/kk-kompile.toml
# records (its `text`), the file has the SHA-256 both record (`text_sha256` here, `sha256` there), and
# every file of the tie (the files kk/tie-data.py writes, kk-tie.toml's `files`) reads that text and
# no other. A moved pin (a new kompiled text) turns this row red until the tie is redone on the text:
# its files' data regenerated (kk/tie-data.py) and the record re-counted.
# Usage: test/kk-tie.sh   (from anywhere)
set -u
K=$(cd "$(dirname "$0")/.." && pwd); cd "$K"
python3 -I - <<'PY' || { echo "kk-tie: FAIL (the record is not of the pinned text)"; exit 1; }
import hashlib, re, sys, tomllib
rec = tomllib.load(open("test/kk-tie.toml", "rb"))
pin = tomllib.load(open("test/kk-kompile.toml", "rb"))
bad = []
if rec.get("text") != pin["text"]:
    bad.append(f"kk-tie.toml's text {rec.get('text')} is not kk-kompile.toml's {pin['text']}")
try:
    h = hashlib.sha256(open(pin["text"], "rb").read()).hexdigest()
except OSError as e:
    h = None; bad.append(f"{pin['text']}: {e}")
if h is not None and h != pin["sha256"]:
    bad.append(f"{pin['text']} does not have the SHA-256 kk-kompile.toml records")
if rec.get("text_sha256") != pin["sha256"]:
    bad.append(f"kk-tie.toml's text_sha256 {rec.get('text_sha256')} is not the pinned text's {pin['sha256']}")
files = rec.get("files", [])
if not files:
    bad.append("kk-tie.toml names no files of the tie (`files`)")
for f in files:
    try:
        t = open(f).read()
    except OSError as e:
        bad.append(f"{f}: {e}"); continue
    reads = set(re.findall(r'^(?:kore_term|definition_of|user_axioms) \S+ from "([^"]+)"', t, re.M))
    if t.count("import RefKk") == 0 and not reads:
        bad.append(f"{f} reads no text")
    if reads - {rec.get("text")}:
        bad.append(f"{f} reads {sorted(reads - {rec.get('text')})}, not the record's text")
for b in bad:
    print("kk-tie: " + b)
if bad:
    sys.exit(1)
print(f"kk-tie: the record and its {len(files)} files are of the pinned text ({pin['text']}, {pin['sha256'][:8]}…)")
PY
exec "$(dirname "$0")/imp-tie.sh" test/kk-tie.toml
