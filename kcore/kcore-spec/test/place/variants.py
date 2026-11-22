"""Variants of a KORE text whose user sentences carry `Source(src/lib.rs)` and no `Location`
(KRS's native KORE), for test/place-optional.sh. Usage: variants.py TEXT OUTDIR

Writes OUTDIR/NAME.kore for each variant:
  asis       the text
  located    a `Location` beside each `Source`: the module's spans the whole module, each sentence's
             its own line, nested in the module's
  repeated   the same `Location` beside each sentence's `Source` (one place repeated), the module's
             spanning them
  placeless  no `Source` at all (sentences, the module, the definition): every user sort, symbol
             and rule written without any place, KItem's and KResult's sorts among them
  loconly    `located` without its `Source`s: every user sentence with a `Location` alone
  twoloc     `located` with a second `Location` on the first user sentence (a sort): a place
             written twice, which cannot be written back (refused)
"""
import os, re, sys

SRC = "org'Stop'kframework'Stop'attributes'Stop'Source{}(\"Source(src/lib.rs)\")"
LOC = "org'Stop'kframework'Stop'attributes'Stop'Location{}(\"Location(%d,%d,%d,%d)\")"

text = open(sys.argv[1]).read()
out = sys.argv[2]
os.makedirs(out, exist_ok=True)
lines = text.split("\n")
mstart = next(i for i, l in enumerate(lines) if l.startswith("module ") and i > 0 and
              not any(l2.startswith("module ") for l2 in lines[i + 1:]))
mend = max(i for i, l in enumerate(lines) if l.startswith("endmodule"))

def write(name, t):
    open(os.path.join(out, name + ".kore"), "w").write(t)

def locate(fixed):
    res = []
    for i, l in enumerate(lines):
        if SRC in l:
            if l.startswith("endmodule"):
                loc = LOC % (mstart + 1, 1, mend + 1, 10)
            elif fixed:
                loc = LOC % (mstart + 2, 1, mstart + 2, 5)
            elif i < mstart:
                res.append(l); continue  # the definition's attributes: no Location there
            else:
                loc = LOC % (i + 1, 3, i + 1, 40)
            if i < mstart:
                res.append(l); continue
            l = l.replace(SRC, loc + ", " + SRC)
        res.append(l)
    return "\n".join(res)

write("asis", text)
write("located", locate(False))
write("repeated", locate(True))
def strip(t):
    t = re.sub(r",\s*" + re.escape(SRC), "", t)
    t = re.sub(re.escape(SRC) + r",\s*", "", t)
    return t.replace(SRC, "")

write("placeless", strip(text))
write("loconly", strip(locate(False)))
loc = locate(False).split("\n")
for i, l in enumerate(loc):
    if i > mstart and ", " + SRC in l and not l.startswith("endmodule"):
        loc[i] = l.replace(", " + SRC, ", " + LOC % (1, 1, 1, 2) + ", " + SRC, 1); break
write("twoloc", "\n".join(loc))
