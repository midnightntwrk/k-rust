"""Compare the base, default and default-minus-token tiecount JSONL by indexed catalogue id."""

import argparse
import json
from pathlib import Path
import subprocess
import tomllib

# K10-4 (34bb764435) moves exactly these two from reader refusal to acceptance under their settled
# rulings (isFoo is the text's function when no sort Foo is declared); allowed only once it is in HEAD.
K10_4_MOVES = {"c95-user-is-function", "t280-user-is-predicate"}
K10_4_LANDED = subprocess.run(["git", "merge-base", "--is-ancestor", "34bb764435", "HEAD"]).returncode == 0

TOKEN = "kk:t440-hookless-token-dv#distinct-elements"


def census(path, by_path):
    rows = {}
    for line in path.read_text().splitlines():
        row = json.loads(line)
        id_ = by_path.get(Path(*Path(row["file"]).parts[-3:]))
        if id_ is None or id_ in rows:
            raise SystemExit(f"{path}: unexpected or duplicate file {row['file']}")
        rows[id_] = row
    if rows.keys() != set(by_path.values()):
        raise SystemExit(f"{path}: census does not cover the index")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--commit", required=True, help="head revision used for both selections")
    for name in ("base", "default", "without"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    index = tomllib.loads(Path("../../krs/semantics/kore/kompiled.toml").read_text())
    root = Path(index["pin"])
    by_path = {
        root / e["key"] / "definition.kore": e["id"]
        for e in index["entry"] if e["exit"] == 0
    }
    base, default, without = (census(p, by_path) for p in (args.base, args.default, args.without))
    accepted = []
    refusals = 0
    accepted_without = 0
    print(f"Domain reading claims at {args.commit}")
    for id_, row in default.items():
        prev, sans = base[id_], without[id_]
        if prev["readings"] + [TOKEN] != row["readings"] or sans["readings"] != prev["readings"]:
            raise SystemExit(f"{id_}: unexpected selections")
        moved = id_ in K10_4_MOVES and K10_4_LANDED
        if (row["read"] != prev["read"] and not moved) or row["read"] != sans["read"]:
            raise SystemExit(f"{id_}: changed reader verdict")
        if row.get("accepted") != prev.get("accepted") and not (moved and row.get("accepted") is True):
            raise SystemExit(f"{id_}: default acceptance moved")
        if row["read"] != "ok":
            print(f"{id_}\tread={row['read']}")
            continue
        claims = row["domain_readings"]
        if claims != sans["domain_readings"]:
            raise SystemExit(f"{id_}: changed domain obligations")
        needs = TOKEN in claims
        if sans["accepted"] != (row["accepted"] and not needs):
            raise SystemExit(f"{id_}: unexpected acceptance without token reading")
        if needs:
            reject = {"part": "SchemaDomains", "what": f"needs reading {TOKEN}"}
            if any(sans[v]["reject"] != reject for v in ("sound", "complete")):
                raise SystemExit(f"{id_}: missing needs-reading diagnostic")
            refusals += 1
        if row["accepted"]:
            accepted.append(claims)
        if sans["accepted"]:
            accepted_without += 1
        print(f"{id_}\tdefault={row['accepted']}\twithout={sans['accepted']}\t{', '.join(claims)}")
    qualifier = f", all under {TOKEN}" if accepted and all(TOKEN in c for c in accepted) else ""
    print(f"{args.commit}: {len(accepted)} of {len(default)} accepted{qualifier}")
    print("0 default accepts moved by id")
    print(f"Without the reading, {accepted_without} accepted and {refusals} refuse with 'needs reading {TOKEN}'")


if __name__ == "__main__":
    main()
