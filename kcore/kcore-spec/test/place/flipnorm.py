"""`kcore account`'s output without what says where a sentence was written, for test/place-flip.sh.
Usage: flipnorm.py ACCOUNT-OUTPUT

Kept: every class, refusal, reason and count. Dropped: the origin labels (`[user]`, `[generated]`,
`[builtin]`, `[own builtin]`, which name the file a sentence's `Source` names, and what a class
line says after its label, which reads the label), the class counts summed over them, the lines
that print a sentence with its attributes (`e.g. …`, `[user] … at FILE:LINE: …`, a sentence
listed under a count), a place in a message (`at FILE:LINE`, `no source location`) and the text's
path.
"""
import re, sys

LABEL = re.compile(r" \[(?:user|generated|builtin|own builtin)\](?::.*)?$")
COUNT = re.compile(r"^(\s+)(\d+) (.+?)$")
out, counts, order = [], {}, []
for line in open(sys.argv[1]).read().split("\n"):
    if (re.match(r"^\s+e\.g\. ", line) or re.match(r"^\s+\[(?:user|generated|builtin|own builtin)\] ", line)
            or re.match(r"^\s+(?:axiom|symbol|hooked-symbol|sort|hooked-sort|import|claim|alias)\b", line)):
        continue
    m = COUNT.match(line)
    if m and LABEL.search(line):
        key = (m.group(1), LABEL.sub("", m.group(3)))
        if key not in counts:
            counts[key] = 0
            order.append(key)
            out.append(("count", key))
        counts[key] += int(m.group(2))
        continue
    line = re.sub(r"^\S*\.kore: ", "TEXT: ", line)
    line = re.sub(r" at [^ :]*:\d+", " at PLACE", line)
    line = line.replace("no source location", "PLACE")
    out.append(("line", line))
# the class lines in one order: which label comes first depends on the places
first = True
for kind, x in out:
    if kind == "count":
        if first:
            for k in sorted(counts):
                print(f"{k[0]}{counts[k]} {k[1]}")
            first = False
    else:
        print(x)
