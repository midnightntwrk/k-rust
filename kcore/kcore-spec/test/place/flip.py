"""Variants of a KORE text that differ from it in their places only, for test/place-flip.sh.
Usage: flip.py TEXT OUTDIR

A place (`Source`, `Location`) says where a sentence was written and nothing of what it states, so
the reader must give every variant the text's verdicts and reading. The places changed are the
user module's (its sentences', its imports' and its own): the modules before it are compared with
K's prelude as a whole text (`Parse.parse`, `preludeModules`). Writes OUTDIR/NAME.kore:
  asis    the text, its placeholders `BUILTIN/` and `FIXTURE/` (test/constructs/kfix.py's cache)
          written as a K installation's builtin directory and a user's directory
  strip   no `Source` and no `Location` in the user module
  swap    every place of another kind: a sentence without a `Source` gets a user's file and a
          `Location`; a user's file's sentence a K installation's `domains.md`; a K installation's
          krust's `krust-builtin://domains.md`; krust's a user's file. Every `Location` moved by
          7000 lines (and one added where there was none); an import gets a place too
  kinst   every place of the user module a K installation's `domains.md` at line 1
The sentences are found by their keyword at the start of a line (kompile's and krust's layout); a
sentence's attribute list is its last bracket list outside string literals.
"""
import os, re, sys

SRC = "org'Stop'kframework'Stop'attributes'Stop'Source"
LOC = "org'Stop'kframework'Stop'attributes'Stop'Location"
KW = re.compile(r"^(\s*)(sort|hooked-sort|symbol|hooked-symbol|axiom|claim|import|alias|module|endmodule)\b")
PLACE = re.compile(r"(?:,\s*)?(?:" + re.escape(SRC) + r"|" + re.escape(LOC) + r")\{\}\(\s*\"(?:[^\"\\]|\\.)*\"\s*\)")
KINST = "/flip/k/include/kframework/builtin/"
USER = "/flip/user/"


def chunks(text):
    """The text cut at each line that starts a sentence or a module: (keyword or None, chunk)."""
    out, cur, kw = [], [], None
    for line in text.split("\n"):
        m = KW.match(line)
        if m:
            if cur:
                out.append((kw, "\n".join(cur)))
            cur, kw = [line], m.group(2)
        else:
            cur.append(line)
    out.append((kw, "\n".join(cur)))
    return out


def attr_span(s):
    """The span (start, end) of the last bracket list of `s` outside string literals, or None."""
    depth, start, last, i, n = 0, None, None, 0, len(s)
    while i < n:
        c = s[i]
        if c == '"':
            i += 1
            while i < n and s[i] != '"':
                i += 2 if s[i] == "\\" else 1
        elif c == "/" and s[i:i + 2] == "//":
            while i < n and s[i] != "\n":
                i += 1
            continue
        elif c == "[":
            if depth == 0:
                start = i
            depth += 1
        elif c == "]":
            depth -= 1
            if depth == 0 and start is not None:
                last = (start, i + 1)
        i += 1
    return last


def places(attrs):
    """The `Source` path and `Location` numbers an attribute list holds, and the list without them."""
    src = re.search(re.escape(SRC) + r"\{\}\(\s*\"Source\(([^)]*)\)\"\s*\)", attrs)
    loc = re.search(re.escape(LOC) + r"\{\}\(\s*\"Location\((\d+),(\d+),(\d+),(\d+)\)\"\s*\)", attrs)
    rest = PLACE.sub("", attrs)
    rest = re.sub(r"\[\s*,\s*", "[", rest)
    return (src.group(1) if src else None), (tuple(int(x) for x in loc.groups()) if loc else None), rest


def with_places(rest, src, loc):
    """The attribute list `rest` (without places) with the place `src`, `loc` (either None)."""
    add = []
    if loc is not None:
        add.append(f'{LOC}{{}}("Location({loc[0]},{loc[1]},{loc[2]},{loc[3]})")')
    if src is not None:
        add.append(f'{SRC}{{}}("Source({src})")')
    if not add:
        return rest
    inner = rest[1:-1].strip()
    return "[" + ", ".join(([inner] if inner else []) + add) + "]"


def kind(src):
    if src is None:
        return "none"
    if src.startswith("krust-builtin://"):
        return "krust"
    if "/include/kframework/builtin/" in src:
        return "kinst"
    return "user"


def swap(src, loc):
    k = kind(src)
    base = src.rsplit("/", 1)[-1] if src else "flip.k"
    new = {"none": USER + "flip.k", "user": KINST + "domains.md", "kinst": "krust-builtin://domains.md",
           "krust": USER + base}[k]
    l = (loc[0] + 7000, loc[1], loc[2] + 7000, loc[3]) if loc else (7001, 1, 7001, 2)
    return new, l


def variant(text, how):
    out = []
    cs = chunks(text)
    last = max(i for i, (kw, _) in enumerate(cs) if kw == "module")
    for i, (kw, ch) in enumerate(cs):
        # the user module's sentences and its attributes, which follow its `endmodule`
        sp = attr_span(ch) if kw not in (None, "module") and i > last else None
        if sp is None:
            out.append(ch)
            continue
        a, b = sp
        src, loc, rest = places(ch[a:b])
        if how == "strip":
            new = rest
        elif how == "swap":
            new = with_places(rest, *swap(src, loc))
        else:
            new = with_places(rest, KINST + "domains.md", (1, 1, 1, 2))
        out.append(ch[:a] + new + ch[b:])
    return "\n".join(out)


text = open(sys.argv[1]).read()
text = text.replace("Source(BUILTIN/", "Source(" + KINST).replace("Source(FIXTURE/", "Source(" + USER)
out = sys.argv[2]
os.makedirs(out, exist_ok=True)
for name in ("asis", "strip", "swap", "kinst"):
    t = text if name == "asis" else variant(text, name)
    open(os.path.join(out, name + ".kore"), "w").write(t)
