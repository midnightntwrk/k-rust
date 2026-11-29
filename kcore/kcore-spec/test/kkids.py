"""The full-id check (lane L18a): every catalogue id KCore emits, stores or cites names its entry by
the full slug, kk:<dir> or kk:<dir>#<reading>, with <dir> a directory of the catalogue
(krs/semantics/kore/texts or cases) and <reading> one of that entry's [[reading]] names; and the
open-point registry (kcore/open-points.toml) meets the checks its header states.

Plumbing only: it reads TOML (entry.toml, the registry), the tab-separated list test/KkIds.lean
prints, and `kk:` ids in source text. It reads no KORE and no K.

A finding is one line `KIND<TAB>ID<TAB>WHERE`. The findings must be exactly those of the expected
file: a new one fails, and so does a listed one that no longer occurs (the list only shrinks).
Kinds:
  short          kk:<dir> where <dir> is the number of one entry, not its directory
  no-entry       no catalogue directory is named <dir> or starts with it
  no-reading     the entry defines no [[reading]] of that name
  reg-entry      a registry parameter's entry is no full id of an entry
  reg-default    a decided default (or a policy pick) is no [[reading]] of the entry, other than, on a departure
                 row, rest or an outcome a measured kompile, haskell or llvm column shows and agrees with
  reg-status     status and default/policy disagree (decided without either, undecided with one)
  reg-name       a parameter name repeats, or contains "kk:" or a t<digits> id
  reg-unlisted   a reading id KCore's Lean emits whose entry has no parameter
  reg-bare       a reason or note cites an entry by a bare t<digits>/c<digits>, not by kk:<dir>
  reg-rule       a reason decides by citing a rule instead of arguing: a numbered rule ("rule 3"),
                 "a8's rule", the backend's measured sense deciding, "no measured sense", "shared
                 ground", "Common-value" or "the evaluating backend" in any wording, matched without
                 regard to case (owner, 2026-11-29: correctness from first principles; a
                 backend's behaviour is evidence, never the reason). Rows landed before the rule
                 was withdrawn are listed in the expected file and stand until re-argued.
  reg-kind       kind and columns do not occur together, or kind is unknown
  reg-depart-status    a departure lacks a decided default or policy with picks
  reg-columns    columns is not an array of tables, or a column has an unknown field
  reg-source     a column's source is missing, unknown or repeated
  reg-outcome    a column has no nonempty string outcome
  reg-unmeasured an unmeasured column carries a relation, mutant or evidence
  reg-relation   a measured column lacks a recognized relation
  reg-evidence   a measured column lacks an existing repo-relative evidence file (optionally :line)
  reg-mutant     a departure lacks a mutant id, or a supplied id is not a nonempty string
  reg-no-departure    no measured column departs from the decision
  no-point       kk:<dir>/<point>#<reading> names a point no registry row of that entry carries
  reg-point      rows of one entry without distinct points (an entry of several points has one row
                 per point, each with `point`, never two of one point; SCHEMA.md 2.4 "Several
                 points"), or a point that is not lower-case words joined by hyphens or that holds
                 "kk:" or a t<digits> id
An entry of several points spells a reading id kk:<dir>/<point>#<reading>; a single-point entry
keeps kk:<dir>#<reading>.

Usage: kkids.py CATALOGUE REGISTRY EMITTED EXPECTED SCANNED-FILE...
"""
import os
import re
import sys
import tomllib
from pathlib import Path

catalogue, registry, emitted_path, expected_path, *scanned = sys.argv[1:]

with open(registry, "rb") as f:
    reg = tomllib.load(f)
# The points the registry decides, per entry directory.
reg_points = {}
for p in reg.get("parameter", []):
    e = p.get("entry", "")
    if e.startswith("kk:") and "point" in p:
        reg_points.setdefault(e[3:], set()).add(p["point"])

dirs = {}
for sub in ("texts", "cases"):
    root = os.path.join(catalogue, sub)
    for d in sorted(os.listdir(root)):
        if os.path.isfile(os.path.join(root, d, "entry.toml")):
            dirs[d] = os.path.join(root, d, "entry.toml")

_readings = {}


def readings(d):
    if d not in _readings:
        with open(dirs[d], "rb") as f:
            _readings[d] = [r["name"] for r in tomllib.load(f).get("reading", [])]
    return _readings[d]


# kk:<dir>, optionally /<point> (not followed by ":", so "kk:a/kk:b" is two ids), optionally #<reading> or #{a,b,...}. A reading ending in '-' before '{' is a template
# (s!"kk:...#priority-{n}"), whose instances test/KkIds.lean prints. A one-letter name is a
# metavariable (an open kind's `kk:e`), not an id.
ID = re.compile(r"kk:([A-Za-z][A-Za-z0-9]+(?:-[A-Za-z0-9]+)*)(?:/([a-z0-9]+(?:-[a-z0-9]+)*)(?![\w:-]))?(?:#(\{[^}]*\}|[A-Za-z0-9]+(?:-[A-Za-z0-9]+)*-?))?")


def ids_in(text):
    for m in ID.finditer(text):
        d, pt, r = m.group(1), m.group(2), m.group(3)
        if r is None:
            yield d, pt, None
        elif r.startswith("{"):
            for x in r[1:-1].split(","):
                yield d, pt, x.strip().lstrip("#")
        elif r.endswith("-"):
            continue
        else:
            yield d, pt, r


def check_id(d, pt, r):
    """The finding for kk:d[/pt][#r], or None."""
    full = f"kk:{d}" + (f"/{pt}" if pt is not None else "") + (f"#{r}" if r is not None else "")
    if d not in dirs:
        if any(x.startswith(d + "-") for x in dirs):
            return ("short", full)
        return ("no-entry", full)
    if pt is not None and pt not in reg_points.get(d, ()):
        return ("no-point", full)
    if r is not None and r not in readings(d):
        return ("no-reading", full)
    return None


findings = set()

REPO = Path(__file__).resolve().parents[3]


def nonempty(value):
    return isinstance(value, str) and bool(value.strip())


def evidence_file(locator):
    """Check a repo-relative file locator without opening the evidence."""
    if not nonempty(locator):
        return False
    path, sep, line = locator.partition(":")
    if sep and not re.fullmatch(r"[1-9][0-9]*", line):
        return False
    if Path(path).is_absolute():
        return False
    try:
        target = (REPO / path).resolve(strict=True)
        return target.is_relative_to(REPO) and target.is_file()
    except (OSError, RuntimeError, ValueError):
        return False


def depart_findings(row, where):
    """Yield the finding and location for each departure-schema violation."""
    if "kind" not in row and "columns" not in row:
        return
    if row.get("kind") != "depart" or "columns" not in row:
        yield "reg-kind", where
        return
    if "policy" in row:
        picks = row.get("picks")
        choice = ("default" not in row and nonempty(row["policy"])
                  and isinstance(picks, list) and bool(picks) and all(map(nonempty, picks)))
    else:
        choice = nonempty(row.get("default")) and "picks" not in row
    if row.get("status") != "decided" or not choice:
        yield "reg-depart-status", where
    columns = row["columns"]
    if not isinstance(columns, list):
        yield "reg-columns", where
        return
    seen = set()
    departs = False
    for index, column in enumerate(columns):
        place = f"{where}.columns[{index}]"
        if not isinstance(column, dict):
            yield "reg-columns", place
            continue
        if column.keys() - {"source", "relation", "outcome", "mutant", "evidence"}:
            yield "reg-columns", place
        source = column.get("source")
        if source not in ("text", "kompile", "haskell", "llvm", "krust") or source in seen:
            yield "reg-source", place
        else:
            seen.add(source)
        outcome = column.get("outcome")
        if not nonempty(outcome):
            yield "reg-outcome", place
            continue
        if outcome == "unmeasured":
            if column.keys() & {"relation", "mutant", "evidence"}:
                yield "reg-unmeasured", place
            continue
        relation = column.get("relation")
        if relation not in ("agrees", "departs", "unsettled"):
            yield "reg-relation", place
        if not evidence_file(column.get("evidence")):
            yield "reg-evidence", place
        if relation == "departs":
            departs = True
        if ("mutant" in column or relation == "departs") and not nonempty(column.get("mutant")):
            yield "reg-mutant", place
    if not departs:
        yield "reg-no-departure", where


def implementation_outcomes(row):
    """The outcomes a departure row's measured kompile, haskell or llvm columns show and agree with.

    krust is left out: krust is no evidence where it picks for itself."""
    if row.get("kind") != "depart" or not isinstance(row.get("columns"), list):
        return set()
    return {c["outcome"] for c in row["columns"]
            if isinstance(c, dict) and c.get("source") in ("kompile", "haskell", "llvm")
            and c.get("relation") == "agrees" and nonempty(c.get("outcome"))
            and c.get("outcome") != "unmeasured" and evidence_file(c.get("evidence"))}


# The ids test/KkIds.lean prints.
lean_readings = set()
with open(emitted_path) as f:
    for line in f:
        line = line.rstrip("\n")
        if not line:
            continue
        where, text = line.split("\t", 1)
        for d, pt, r in ids_in(text):
            bad = check_id(d, pt, r)
            if bad:
                findings.add((*bad, "lean:" + where))
            elif r is not None:
                lean_readings.add((d, pt, r))

# The ids written in the sources.
for p in scanned:
    with open(p, encoding="utf-8") as f:
        text = f.read()
    for d, pt, r in ids_in(text):
        bad = check_id(d, pt, r)
        if bad:
            findings.add((*bad, p))

# The registry.
names = set()
param_entries = set()
TID = re.compile(r"\bt\d+")
BARE = re.compile(r"(?<![\w:#/.-])[tc]\d+\b")
# A reason that decides by citing a rule (reg-rule). The phrases are those the withdrawn rules were
# written in (kcore/designs, DECISIONS "Repairing the withdrawn rule", 2026-11-29); a reason that
# only reports a backend's behaviour as evidence does not match.
RULE = re.compile(r"\b[Rr]ule \d+\b|a8's (?:departure )?rule|\(a8, 2026-11-28\b|measured sense|backends?'s? sense|"
                  r"sense of the evaluating backend|sense the evaluating backend|the default is the evaluating backend's|"
                  r"by the rule of the evaluating backend|shared ground|[Cc]ommon-value|"
                  r"where the text (?:itself )?leaves a choice, take|evaluating backends?\b", re.IGNORECASE)
for p in reg.get("parameter", []):
    name = p.get("name", "")
    where = f"{os.path.basename(registry)}:{name}"
    if name in names or "kk:" in name or TID.search(name):
        findings.add(("reg-name", name, where))
    names.add(name)
    entry = p.get("entry", "")
    for kind, place in depart_findings(p, where):
        findings.add((kind, entry, place))
    d = entry[3:] if entry.startswith("kk:") else None
    if d is None or "#" in entry or d not in dirs:
        findings.add(("reg-entry", entry, where))
        continue
    param_entries.add(d)
    status = p.get("status")
    picks = [p["default"]] if "default" in p else []
    if isinstance(p.get("picks", []), list):
        picks.extend(p.get("picks", []))
    else:
        findings.add(("reg-default", entry, where))
    if status == "decided" and not ("default" in p or "policy" in p):
        findings.add(("reg-status", entry, where))
    if status == "undecided" and ("default" in p or "policy" in p):
        findings.add(("reg-status", entry, where))
    if status not in ("decided", "undecided"):
        findings.add(("reg-status", entry, where))
    shown = implementation_outcomes(p)
    for x in picks:
        # rest is the decision's reserved outcome (a8, 2026-11-28): a departure row may name it with no
        # [[reading]] of that name, where the text gives a value and the decision is rest. A departure row
        # may also name an alternative that a measured implementation column shows and agrees with (a8,
        # 2026-11-28, kk:t142's nearest-even): implementation-only alternatives live in the registry, and
        # the catalogue holds them only as a [[note]].
        if x not in readings(d) and not (p.get("kind") == "depart" and (x == "rest" or x in shown)):
            findings.add(("reg-default", f"{entry}#{x}", where))
    if "point" in p:
        pt = p["point"]
        if not isinstance(pt, str) or not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", pt) or TID.search(pt):
            findings.add(("reg-point", f"{entry}/{pt}", where))
    for field in ("reason", "differs"):
        if field in p:
            rest = ID.sub("", p[field])
            for m in BARE.finditer(rest):
                findings.add(("reg-bare", m.group(0), f"{where}.{field}"))
    if isinstance(p.get("reason"), str) and RULE.search(p["reason"]):
        findings.add(("reg-rule", entry, f"{where}.reason"))
by_entry = {}
for p in reg.get("parameter", []):
    e = p.get("entry", "")
    if e.startswith("kk:"):
        by_entry.setdefault(e[3:], []).append(p)
for d, rows in sorted(by_entry.items()):
    pts = [p.get("point") for p in rows]
    if len(rows) > 1 and (None in pts or len(set(pts)) != len(pts)):
        findings.add(("reg-point", f"kk:{d}", "rows: " + ", ".join(p.get("name", "") for p in rows)))
for d, pt, r in sorted(lean_readings, key=lambda x: (x[0], x[1] or "", x[2])):
    if d not in param_entries:
        findings.add(("reg-unlisted", f"kk:{d}" + (f"/{pt}" if pt else "") + f"#{r}", "lean"))

lines = sorted("\t".join(x) for x in findings)
with open(expected_path) as f:
    expected = sorted(l.rstrip("\n") for l in f if l.strip() and not l.startswith("#"))
new = sorted(set(lines) - set(expected))
gone = sorted(set(expected) - set(lines))
for l in new:
    print("new finding:", l, file=sys.stderr)
for l in gone:
    print("listed finding gone (remove it from the expected file):", l, file=sys.stderr)
print(f"kk-ids: {len(lean_readings)} reading ids emitted, {len(scanned)} files scanned, "
      f"{len(reg.get('parameter', []))} parameters, {len(lines)} findings "
      f"({len(new)} new, {len(gone)} gone)")
if "--print" in os.environ.get("KKIDS_FLAGS", ""):
    print("\n".join(lines))
sys.exit(1 if new or gone else 0)
