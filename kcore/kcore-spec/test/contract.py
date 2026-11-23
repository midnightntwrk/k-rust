"""The end-to-end contract of a text, generated (statement review SR-01): for one concrete KORE
text, what the theorems KCore obtains are about and what they are not. One file per tie record:
kcore/contracts/imp.md from test/imp-tie.toml, kcore/contracts/kore-in-k.md from test/kk-tie.toml.

A contract is written from, and from nothing else:
  the record       RECORD.toml (the row's tie record, checked against its Lean files by
                   test/imp-tie.sh): the text, its sentences, per class of the account the count and
                   the parts (proved in the class's direction, at values, under a named condition on
                   the interpretation, refuted, without direction, remainder), the declarations, the
                   record's own notes (printed as written, never read for a number), and the table
                   [contract] below;
  the account      `def classes` of the record's [layer1] file: the sentence numbers of each class
                   (the list imp-tie.sh reads); where a class is split between parts, the lists its
                   `hypothesis_indices` and `refuted_indices` name (a theorem `NAME : … = [list]`, or
                   a `def NAME : List AxiomDecl := [U.axN, …]`; FILE::NAME for another file);
  the pins         the file the record's [consistent] names as `pinned`, and test/Pins.lean: each
                   statement is quoted as the pin writes it, found by its proof term
                   (`example : STATEMENT := NAME`), and the definitions a statement names that are
                   pinned by body (`example … : NAME … = BODY := rfl`) are quoted beside it. The
                   theories a statement is about (Γ, Γc, Γstep, ΓTotal) and its interpretation
                   (every H, HookParams.none, or the semantics as generated) are read from that text;
  the directions   `inductive TieDir` of KcoreSpec/TieDefs.lean: what each direction says, as its
                   docstring says it;
  the carried forms `inductive CarriedForm` of KcoreSpec/Carried.lean: the sentences a definition
                   carries as written, which no part of Γ reads, each as its docstring says it;
  the families     `inductive GammaFamily` and the table `gammaFamily` of test/Guards.lean: the
                   pieces of the theory with their status (stated: the translation of the text holds
                   the piece as well; guarded: no sentence states it) and their notes.
The table [contract] of a record:
  row              the row's name
  out              the contract's file, kcore-spec-relative
  headline         the proof terms pinned in the record's pins file, in the order printed
  also             optional: FILE::NAME of theorems stated in a file of the repository and not
                   pinned; each is quoted from its declaration and marked not pinned
  closure_file, closure_theorem
                   optional: the theorem `closure_theorem : c.readsConfined = false` of
                   `closure_file`, under which Γc is Γ on this text
The script fails (exit 1) where a name is not found, a list is missing or the parts do not add up;
it never falls back to a number written in prose. The output holds no date, commit or path of the
machine, so equal inputs give equal bytes.

Usage (from kcore-spec):
  python3 -I test/contract.py [write] [RECORD.toml ...]
      write each record's contract (default records: test/imp-tie.toml test/kk-tie.toml)
  python3 -I test/contract.py check [RECORD.toml ...]
      exit 1 when a committed contract differs from what write would write (test/constructs.sh
      runs it); the fix is to run write, also after a merge that changes a file read here
  python3 -I test/contract.py --self-test
      the readers on small texts written here: each as expected
A new text (a KRS witness) gets a contract by a tie record of this form with a [contract] table.
"""
import os, re, sys, tomllib

K = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RECORDS = ["test/imp-tie.toml", "test/kk-tie.toml"]
PINS = "test/Pins.lean"
TIEDEFS = "KcoreSpec/TieDefs.lean"
CARRIED = "KcoreSpec/Carried.lean"
GUARDS = "test/Guards.lean"
PARTS = ["proved", "at_values", "hypothesis", "refuted", "no_direction", "remainder"]
PART_WORDS = {"proved": "in the class's direction", "at_values": "at values",
              "hypothesis": "under a named condition on H", "refuted": "refuted and recorded",
              "no_direction": "no direction", "remainder": "remainder (not tied)"}
THEORIES = ["Γ", "Γc", "Γstep", "Γcl", "ΓTotal"]
NOTE_CUT = 400
ID = r"[\w.'₀-₉«»?!-]"


class Fail(Exception):
    pass


def read(path):
    try:
        return open(os.path.join(K, path), encoding="utf-8").read()
    except OSError:
        raise Fail(f"{path}: cannot be read")


def split(default, name):
    return tuple(name.split("::", 1)) if "::" in name else (default, name)


def mentions(name, text):
    return re.search(rf"(?<!{ID}){re.escape(name)}(?!{ID})", text) is not None


def names(name, text):
    """Whether the text names the declaration `name`, also qualified (`CExec.outOfFuel`); a field of
    a variable of that name (`x.outOfFuel`) is read as naming it too, which errs toward printing."""
    return re.search(rf"(?<![\w'₀-₉«»?!-]){re.escape(name)}(?!{ID})", text) is not None


def strip_comments(src):
    """Lean source without `--` line comments and (nested) block comments; strings kept."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and src.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            if src[i] == "\n":
                out.append("\n")
            i += 1; continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(src[i:j + 1]); i = j + 1; continue
        if src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
            continue
        out.append(src[i]); i += 1
    return "".join(out)


def examples(src):
    """[(statement, proof)] of the `example` commands of a pins file: the text from `example` to its
    last `:=`, and what follows it, up to the next command at column 0."""
    lines, out, cur = strip_comments(src).split("\n"), [], None
    for line in lines + ["end"]:
        if re.match(r"(example|theorem|def|noncomputable|abbrev|open|end|namespace|section|#|set_option|import|"
                    r"variable|instance|private|@\[)", line):
            if cur is not None:
                body = "\n".join(cur).rstrip()
                k = body.rfind(":=")
                if k >= 0:
                    out.append((body[len("example"):k].strip(), body[k + 2:].strip()))
            cur = [line] if line.startswith("example") else None
        elif cur is not None:
            cur.append(line)
    return out


def pinned_theorems(src):
    """{proof term: statement} of the examples pinned by a proof term that is one name (`@` and
    `_root_.` dropped), the statement after its first top-level `:`."""
    out = {}
    for st, pf in examples(src):
        m = re.fullmatch(rf"@?(?:_root_\.)?({ID}+)", pf)
        if not m or m[1] == "rfl":
            continue
        b, ty = split_type(st)
        if ty is not None:
            out.setdefault(m[1], (b + " : " if b else "") + ty)
    return out


def split_type(text):
    """(binders, type) of a statement: the text before and after its first `:` at bracket depth 0."""
    depth = 0
    for i, ch in enumerate(text):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth == 0 and ch == ":" and not text.startswith(":=", i):
            return text[:i].strip(), text[i + 1:].strip()
    return text.strip(), None


def pinned_defs(src):
    """{name: statement} of the examples that pin a definition by its body: `example BINDERS : NAME
    ARGS = BODY := rfl`, NAME no field of a bound variable (`c.plain`)."""
    out = {}
    for st, pf in examples(src):
        if pf != "rfl":
            continue
        b, ty = split_type(st)
        m = re.match(rf"({ID}+)((?:[ \t]+{ID}+)*)\s*=", ty or "")
        if not m or re.match(r"[a-zα-ω]\w?\.", m[1]) or not re.match(r"[A-Za-zΓ«]", m[1]) or "." in m[2]:
            continue
        if m[1] in re.findall(r"[\w']+", " ".join(re.findall(r"[({]([^:(){}]*):", b))):
            continue  # an equation at a bound variable (`H = ⟨H.app⟩`) pins a structure, not a name
        out.setdefault(m[1], (b + " : " if b else "") + ty)
    return out


def declared(path, name):
    """The statement of `theorem NAME` in a file: from the name to the top-level `:=`."""
    src = strip_comments(read(path))
    m = re.search(rf"^theorem {re.escape(name)}(?!{ID})(.*?):=", src, re.M | re.S)
    if not m:
        raise Fail(f"{path}: no theorem {name}")
    return " ".join(m[1].split())


def index_list(default, name):
    """The sentence numbers a name states: `theorem NAME : … = [list] :=`, or the `U.axN` of
    `def NAME : List AxiomDecl := […]`."""
    f, n = split(default, name)
    src = read(f)
    m = re.search(r"^theorem " + re.escape(n) + r"\b.*?=\s*\[([\d,\s]*)\] :=", src, re.M | re.S)
    if m:
        return [int(x) for x in re.findall(r"\d+", m[1])]
    m = re.search(r"^(?:noncomputable\s+)?def " + re.escape(n) + r"\s*:\s*List\s+\S*AxiomDecl\s*:=\s*\[([^\]]*)\]",
                  src, re.M)
    if m and re.fullmatch(r"\s*(?:U\.ax\d+\s*,?\s*)+", m[1]):
        return [int(x) for x in re.findall(r"U\.ax(\d+)", m[1])]
    raise Fail(f"{f}: no list of sentences stated by {n}")


def class_lists(path):
    src = read(path)
    m = re.search(r"def classes : List \(String × List Nat\) :=(.*?)\n\n", src, re.S)
    if not m:
        raise Fail(f"{path}: no `def classes`")
    return {a: [int(x) for x in re.findall(r"\d+", b)]
            for a, b in re.findall(r'\("([^"]+)",\s*\[([^\]]*)\]\)', m[1])}


def runs(ns):
    """Sorted numbers with runs of three or more written A to B."""
    ns, out, i = sorted(ns), [], 0
    while i < len(ns):
        j = i
        while j + 1 < len(ns) and ns[j + 1] == ns[j] + 1:
            j += 1
        out.append(f"{ns[i]} to {ns[j]}" if j - i >= 2 else ", ".join(str(x) for x in ns[i:j + 1]))
        i = j + 1
    return ", ".join(out)


def directions():
    """[(name, docstring)] of TieDir's constructors."""
    src = read(TIEDEFS)
    m = re.search(r"inductive TieDir where(.*?)\n  deriving", src, re.S)
    if not m:
        raise Fail(f"{TIEDEFS}: no `inductive TieDir`")
    out = [(n, " ".join(d.split())) for d, n in re.findall(r"/--(.*?)-/\s*\|\s*(\w+)", m[1], re.S)]
    if not out:
        raise Fail(f"{TIEDEFS}: TieDir's constructors have no docstrings")
    return out


def carried_forms():
    """[(name, docstring)] of CarriedForm's constructors."""
    src = read(CARRIED)
    m = re.search(r"inductive CarriedForm where(.*?)\n  deriving", src, re.S)
    if not m:
        raise Fail(f"{CARRIED}: no `inductive CarriedForm`")
    out = [(n, " ".join(d.split())) for d, n in re.findall(r"/--(.*?)-/\s*\|\s*(\w+)", m[1], re.S)]
    if not out:
        raise Fail(f"{CARRIED}: CarriedForm's constructors have no docstrings")
    return out


def families():
    """[(piece, status, note)] of the table gammaFamily, in the order of GammaFamily."""
    src = read(GUARDS)
    m = re.search(r"inductive GammaFamily where(.*?)\n  deriving", src, re.S)
    names = re.findall(r"\|\s*(\w+)", m[1]) if m else []
    m = re.search(r"def gammaFamily : GammaFamily → GuardEntry\n(.*?)\n\n", src, re.S)
    if not names or not m:
        raise Fail(f"{GUARDS}: no GammaFamily or no table gammaFamily")
    rows = {n: (st, note) for n, st, note in re.findall(
        r'\|\s*\.(\w+)\s*=>\s*\{\s*status\s*:=\s*\.(\w+).*?note\s*:=\s*"((?:[^"\\]|\\.)*)"\s*\}', m[1], re.S)}
    miss = [n for n in names if n not in rows]
    if miss:
        raise Fail(f"{GUARDS}: gammaFamily has no entry read for {miss}")
    return [(n,) + rows[n] for n in names]


def cut(s, n=NOTE_CUT):
    s = " ".join(str(s).split())
    return s if len(s) <= n else s[:n].rstrip() + "…"


def lean(st):
    return ["```lean", st.rstrip(), "```"]


def interpretation(texts):
    t = "\n".join(texts)
    if "HookParams.none" in t:
        return "`HookParams.none`"
    if re.search(r"\w+\s*:\s*(?:KCore\.)?HookParams(?![\w.])", t):
        return "every H"
    return "the semantics as generated (no H is bound: the interpretation is the one the parsed data carries)"


def generate(recf):
    rec = tomllib.loads(read(recf))
    ct = rec.get("contract")
    if not isinstance(ct, dict) or not all(k in ct for k in ("row", "out", "headline")):
        raise Fail(f"{recf}: no table [contract] with row, out and headline")
    classes = rec["class"]
    lists = class_lists(rec["layer1"]["file"])
    pinsf = rec["consistent"]["pinned"]
    own_src, core_src = read(pinsf), read(PINS)
    thms = pinned_theorems(own_src)
    defs = dict(pinned_defs(core_src))
    defs.update(pinned_defs(own_src))
    short = {}
    for n in defs:
        short.setdefault(n.split(".")[-1] if "«" not in n else n, n)
        short.setdefault(n, n)

    # the parts of each class, with their sentence numbers
    tot = {k: 0 for k in PARTS}
    rows, numbered = [], {k: [] for k in PARTS}
    for c in classes:
        name, ls = c["name"], lists.get(c["name"], [])
        parts = {k: c.get(k, 0) for k in PARTS}
        if len(ls) != c["count"]:
            raise Fail(f"{recf}: {name}: count {c['count']}, and {len(ls)} sentences in `classes`")
        if sum(parts.values()) != c["count"]:
            raise Fail(f"{recf}: {name}: the parts do not sum to the count")
        nums = {}
        for k in ("hypothesis", "refuted", "no_direction", "remainder"):
            if not parts[k]:
                continue
            if parts[k] == c["count"]:
                nums[k] = ls
            else:
                src = c.get(f"{k}_indices")
                if not src:
                    raise Fail(f"{recf}: {name}: {parts[k]} of its {c['count']} sentences are {PART_WORDS[k]}, and "
                               f"the class names no `{k}_indices`")
                nums[k] = [i for n in src for i in index_list(c.get("file", ""), n)]
            if len(nums[k]) != parts[k] or not set(nums[k]) <= set(ls) or len(set(nums[k])) != len(nums[k]):
                raise Fail(f"{recf}: {name}: its {k} sentences are not {parts[k]} sentences of the class")
            numbered[k].append((name, nums[k], c))
        if len({i for v in nums.values() for i in v}) != sum(len(v) for v in nums.values()):
            raise Fail(f"{recf}: {name}: a sentence is in two parts")
        for k in PARTS:
            tot[k] += parts[k]
        rows.append((c, parts))
    if sum(tot.values()) != rec["sentences"]:
        raise Fail(f"{recf}: the classes hold {sum(tot.values())} sentences, the record {rec['sentences']}")

    # the statements
    heads = []
    for n in ct["headline"]:
        if n not in thms:
            raise Fail(f"{pinsf}: no example pinned by the proof term {n}")
        heads.append((n, thms[n], True, pinsf))
    for n in ct.get("also", []):
        f, th = split("", n)
        heads.append((th, declared(f, th), False, f))
    used, info = [], []
    for n, st, pinned, f in heads:
        ds = [short[k] for k in sorted(short) if mentions(k, st) and short[k] not in THEORIES]
        ds = sorted(set(ds))
        texts = [st] + [defs[d] for d in ds]
        th = [x for x in THEORIES if any(mentions(x, t) for t in texts)]
        info.append((n, st, pinned, f, ds, th, interpretation(texts), texts))
        used += [d for d in ds if d not in used]
    cons_names = rec["consistent"]["theorems"]
    cons = [i for i in info if i[0] in cons_names or i[0].split(".")[-1] in cons_names]
    if not cons:
        raise Fail(f"{recf}: the [consistent] theorems {cons_names} are not among [contract].headline")
    cons_at = cons[0][6]
    all_texts = "\n".join(t for i in info for t in i[7])

    o = [f"# Contract of row {ct['row']}: `{rec['text']}`", "",
         f"Generated by `test/contract.py` from `{recf}`, `{pinsf}`, `{PINS}`, `{rec['layer1']['file']}`, "
         f"`{TIEDEFS}`, `{CARRIED}` and `{GUARDS}` (paths from `kcore-spec`); do not edit it. `python3 -I test/contract.py` "
         "writes it and `test/constructs.sh` fails (through `contract.py check`) when it differs from what those "
         "files give. Every number below is read from the record or counted from the lists the record's Lean "
         "files state; every statement is quoted from the file that pins or declares it; the record's own notes "
         "are printed as written.", "",
         "This file says, for this one text, which theory each theorem is about and at which interpretations of "
         "the hooks, what the text's sentences are to that theory, and what is not claimed. A theorem about the "
         "theory is a theorem about the text only through the directions of section 3.", ""]

    o += ["## 1. The theories and the interpretations", "",
          "A package holds a Lean value `c : Semantics` read from the text. The statements are about these "
          "sets of matching-logic premises, each built from `c` and not from the text:", "",
          "- **Γ**: the theory of `c`, the union of the parts its pinned body names (signature, constructors, "
          "domains, collections, function equations, rule axioms, and what the interpretation decides where the "
          "text is silent). Pinned:", ""]
    for n in ("Γ", "Γc", "Γcl"):
        if n not in defs:
            raise Fail(f"{PINS}: no example pins {n} by its body")
    o += lean(defs["Γ"])
    o += ["", "- **Γc**: Γ with Γcl, the closure item of Bool (every element of Bool is true or false), which Γcl "
          "holds only under the two conditions its body writes. Pinned:", ""]
    o += lean(defs["Γc"]) + [""] + lean(defs["Γcl"])
    o += ["", "- **Γstep**: the step's closure, one more premise set: every successor of a configuration is one a "
          "rule gives. It is stated by no sentence of a text; the statements that need it name it.",
          "- **ΓTotal**: the functional axiom of each function declared total, a premise set of its own "
          "(`KcoreSpec/ModelFunctional.lean`). Γ holds no functional axiom of a function, so a statement about Γ "
          "or Γc reads no `total` declaration."
          + (" No statement of section 5 names ΓTotal." if not names("ΓTotal", all_texts) else ""), ""]
    cf, cth = ct.get("closure_file"), ct.get("closure_theorem")
    if cf and cth:
        if not re.search(rf"^theorem {re.escape(cth)} : c\.readsConfined = false :=", read(cf), re.M):
            raise Fail(f"{cf}: no `theorem {cth} : c.readsConfined = false`")
        o += [f"On this text Γc is Γ: the definition reads no confined sort (`{cth}`, `{cf}`), so the theory holds "
              "no closure item of Bool.", ""]
    else:
        o += ["Whether Γc is Γ on this text is not recorded.", ""]
    o += ["An interpretation of the hooks, H, gives the parameter symbols their values and the interpreted "
          "symbols their values at silent points; `c.withHooks H` is the semantics under H. A statement is for "
          "**every H** where it binds `H : HookParams`, and at **`HookParams.none`** (no parameter has a value) "
          "where it names that interpretation. A statement at one interpretation says nothing of another.", ""]

    o += ["## 2. The text and its account", "",
          f"The text is `{rec['text']}`: {rec['sentences']} sentences of its user module, each in exactly one "
          f"class of the account (`{rec['layer1']['file']}`: "
          + ", ".join(f"`{t}`" for t in rec["layer1"]["theorems"]) + ").", ""]
    for k in sorted(rec["layer1"]):
        if k.endswith("_file"):
            o += [f"- `{rec['layer1'][k]}`: " + ", ".join(f"`{t}`" for t in rec["layer1"].get(k[:-5] + "_theorems", []))]
    for k in ("note", "totals_note"):
        if rec["layer1"].get(k):
            o += ["", f"The record's `{k}`: {rec['layer1'][k]}"]
    o += ["", "A definition read from a text carries some of the text's sentences as written "
          f"(`Presentation.carried`, `CarriedForm`, `{CARRIED}`): no part of Γ reads them, and `emit` writes each "
          "back unchanged, so the generated tie (`Tied`: the text is `emit` of its reading up to the order of its "
          "sentences) holds of a text that has them. They are of these forms, each as its docstring says what it "
          "is to the theory:", ""]
    o += [f"- **{n}**: {d}" for n, d in carried_forms()]
    o += ["", "On a row's text these sentences are in its account as well: a lemma in one of the lemma classes "
          "of section 3, with that class's direction; a macro symbol's declaration among the declarations of "
          "section 4 and its `functional` axiom among the sentences without direction. A claim is no axiom and is "
          "in no class.", ""]

    o += ["## 3. The sentences, by class", "",
          "The directions a tie may show of a sentence `s` (`TieDir`, " + f"`{TIEDEFS}`" + "; `tr s` is its "
          "translation):", ""]
    o += [f"- **{n}**: {d}" for n, d in directions()]
    o += ["", "Per class: its count, the direction `tieClasses` gives the class, and what is obtained on this "
          "text, each sentence in one column. \"In the class's direction\" is for every H. \"At values\" is: the "
          "sentence holds in every model of the theory at the valuations that send its variables to values, for "
          "every H. \"Under a named condition\" is at values for every H meeting the condition; at an H that "
          "does not meet it nothing is shown by the tie either way (the record's note says where more is known). A class whose direction is hypothesis may be obtained at values on a text (the column says "
          "which).", "",
          "| class | count | class's direction | " + " | ".join(PART_WORDS[k] for k in PARTS) + " |",
          "|---|---|---|" + "---|" * len(PARTS)]
    for c, parts in rows:
        o += [f"| {c['name']} | {c['count']} | {c['direction']} | " + " | ".join(str(parts[k]) for k in PARTS) + " |"]
    o += [f"| all | {rec['sentences']} | | " + " | ".join(str(tot[k]) for k in PARTS) + " |", ""]
    labels = {"hypothesis": "Tied only under a named condition on H",
              "refuted": "Refuted and recorded", "no_direction": "Without direction",
              "remainder": "Not tied (remainder)"}
    told = []
    for k in ("refuted", "hypothesis", "no_direction", "remainder"):
        o += [f"**{labels[k]}: {tot[k]}.**" + ("" if tot[k] else " None."), ""]
        for name, nums, c in numbered[k]:
            o += [f"- {name}: {runs(nums)}." + (f" Condition: {c['condition']}." if k == "hypothesis" else "")
                  + (f" Reason: {c['reason']}." if k == "remainder" and c.get("reason") else "")]
            if name in told:
                o += ["  Its theorems and the record's note are above, under this class."]
                continue
            told.append(name)
            if c.get("theorems"):
                o += [f"  Theorems (`{c['file']}`): " + ", ".join(f"`{t}`" for t in c["theorems"]) + "."]
            if c.get("note"):
                o += [f"  The record's note: {c['note']}"]
            for g in c.get("groups", []):
                o += [f"  - {g}"]
        if numbered[k]:
            o += [""]
    notes = [(c["name"], c["note"]) for c, parts in rows
             if c.get("note") and c["count"] and not any(c is x[2] for k in numbered for x in numbered[k])]
    if notes:
        o += ["The record's notes on the other classes that hold sentences:", ""]
        o += [f"- {n}: {t}" for n, t in notes] + [""]

    d = rec["declarations"]
    rest = d["sorts"] + d["symbols"] - d["proved"]
    o += ["## 4. The declarations and the premises no sentence states", "",
          f"The text declares {d['sorts']} sorts and {d['symbols']} symbols; a declaration is no sentence of the "
          f"account. The item of {d['proved']} of them is an item of Γ's signature, so Γ entails it for every H; "
          f"the other {rest} have no direction (`{d['file']}`: " + ", ".join(f"`{t}`" for t in d["theorems"]) + ").",
          "", f"The record's note: {d['note']}", "",
          "Γ, Γcl and Γstep are split into the pieces below (`GammaFamily` and the table `gammaFamily`, "
          f"`{GUARDS}`; the split is for every semantics, not for this text). A piece marked **stated** is one the "
          "translation of a text holds as well. Every other piece is one the theory adds: the translation of the "
          "text does not hold it as the theory writes it, its note says what in it no sentence states, and the "
          "table names a guard for it. The theorems of section 5 are about the theory with all the pieces. Notes "
          f"are cut at {NOTE_CUT} characters; the table holds each whole.", "",
          "| piece | status | note |", "|---|---|---|"]
    fams = families()
    for n, st, note in fams:
        o += [f"| `{n}` | {st} | {cut(note).replace('|', chr(92) + '|')} |"]
    added = [n for n, st, _ in fams if st != "stated"]
    o += ["", f"Added by the theory: {len(added)} of the {len(fams)} pieces ("
          + ", ".join(f"`{n}`" for n in added) + ").", ""]
    if rec["layer1"].get("registry_theorems"):
        o += [f"The registry family on this text (`{rec['layer1']['registry_file']}`): "
              + ", ".join(f"`{t}`" for t in rec["layer1"]["registry_theorems"]) + ".", ""]

    o += ["## 5. The theorems obtained", "",
          "Each statement as its file writes it, with every hypothesis it takes. The theories and the "
          "interpretation are read from the statement and from the pinned definitions it names (quoted after "
          "the list).", ""]
    for n, st, pinned, f, ds, th, at, _ in info:
        o += [f"### `{n}`", "",
              f"- {'Pinned' if pinned else 'Not pinned; declared'} in `{f}`.",
              "- Theories named: " + (", ".join(th) if th else "none (the statement is not about a set of "
                                      "premises)") + ".",
              f"- Interpretation: {at}.", ""]
        o += lean(st) + [""]
    if used:
        o += ["### The pinned definitions these statements name", ""]
        for dn in used:
            o += lean(defs[dn]) + [""]
    c = rec["consistent"]
    o += ["### Consistency on this text", "",
          f"`Consistent` (`{c['file']}`: " + ", ".join(f"`{t}`" for t in c["theorems"]) + f"; pinned in `{c['pinned']}`) "
          f"is obtained at: {cons_at}. It is the existence of a model of Γc with Γstep, the theory of section 1, "
          "not of the text's sentences.", "", f"The record's note: {c['reached']}", ""]
    if c.get("reach_theorems"):
        o += [f"Reach theorems (`{c['reach_file']}`): " + ", ".join(f"`{t}`" for t in c["reach_theorems"]) + ".", ""]

    o += ["## 6. What is not claimed", ""]
    nc = []
    allnums = lambda k: runs([i for _, ns, _ in numbered[k] for i in ns])
    if tot["refuted"]:
        nc += [f"**That the whole text has a model, or that the theory's model is one of the text.** {tot['refuted']} "
               f"sentences of the text ({allnums('refuted')}) are refuted against the theory, each as its theorem of "
               "section 3 states it (at sets of values, or jointly with another sentence, where the theorem says "
               "so): no model of the theory satisfies it there. `Consistent` is about the theory, which holds none "
               "of them. Whether the text's own sentences, without the premises the theory adds, have a model is "
               "not stated either way."]
    else:
        nc += ["**That the whole text has a model.** No sentence of this text is refuted, and no theorem states "
               "that the text's sentences together have a model: `Consistent` is about the theory."]
    if tot["hypothesis"]:
        nc += [f"**That sentences {allnums('hypothesis')} hold at values for every H.** Each is tied only at the "
               "interpretations meeting its class's condition (section 3)."
               + (f" `Consistent` is obtained at {cons_at} only; whether that interpretation meets the condition is "
                  "for the record's note under Consistency to say." if cons_at != "every H" else "")]
    if cons_at != "every H":
        nc += [f"**A model at another interpretation.** `Consistent` is obtained at {cons_at}; no model of the theory "
               "is shown at any other interpretation of the hooks."]
    if tot["no_direction"] or rest:
        nc += [f"**Anything about the {tot['no_direction']} sentences and the {rest} declarations without direction.** "
               "They apply or declare symbols the theory does not have; no statement relates them to the theory, and "
               "what a package holds of them rests on the reader."]
    if tot["remainder"]:
        nc += [f"**A tie for the {tot['remainder']} sentences of the remainder** ({allnums('remainder')}): for them "
               "the reader and the hook interpretations are trusted."]
    weak = [c["name"] for c, parts in rows if c["direction"] == "weaker" and parts["proved"]]
    if weak:
        nc += ["**That the theory entails the sentences of direction weaker** (" + ", ".join(weak) + "): the "
               "sentence entails the theory's item, which adds a premise or a disjunct; the converse is not stated."]
    if tot["at_values"] or tot["hypothesis"]:
        nc += [f"**That the {tot['at_values'] + tot['hypothesis']} sentences tied at values hold at every valuation.** "
               "They are stated at the valuations that send their variables to values (the set-variable ones at sets "
               "of values where the record says so)."]
    nc += ["**That the models of the theory are the models of the text.** The directions are per sentence and one "
           "way each; no statement equates the two classes of models, and the theory holds the premises of section "
           "4 that no sentence states."]
    if not names("ΓTotal", all_texts):
        nc += ["**Anything about ΓTotal.** No statement above names the functional axioms of the functions declared "
               "total, nor a theory that holds them."]
    if names("ExactC", all_texts):
        nc += ["**That every model has every step.** `ExactC` says that a step of `Step` is a step some model of "
               "the theory has, the model chosen per pair of configurations."]
    if names("famEx", all_texts):
        closed = pinned_theorems(core_src).get("famEx_closed")
        if closed is None:
            raise Fail(f"{PINS}: no example pinned by the proof term famEx_closed")
        nc += ["**That every model has each step of a rule with existential variables.** `SoundC` entails, for a "
               "step by a rule under a substitution, a successor among the instances of that application (`famEx`) "
               "and that the step's target is one of them; a model may choose among the instances. The edge to the "
               "target itself is entailed where a statement above writes `sNext` of the target's pattern, and "
               f"where the family is the target, which `famEx_closed` (`{PINS}`) states under its hypotheses: `"
               + " ".join(closed.split()) + "`."]
    if any(names(x, all_texts) for x in ("outOfFuel", "OutIs", "SuccsAt", "allNext")):
        nc += ["**That a run ends, or that a list of successors exists.** A completeness statement takes the list "
               "(the outcome function, the fuel at which nothing ran out, the value of the call) as a hypothesis; "
               "no statement above gives a fuel, a terminating runner or a result of every call."]
    if names("AllPath", all_texts):
        nc += ["**Termination or liveness of the claim.** `AllPath` ranges over the finite complete paths, those "
               "that end at a configuration without a successor; a path that never ends is not constrained."]
    if names("FnHyp", all_texts):
        nc += ["**That `FnHyp` is necessary.** Where a statement takes `FnHyp` it is a sufficient hypothesis on "
               "the functions; a text whose functions do not meet it is not thereby shown to have no model."]
    if names("RegistryConservative", all_texts) or names("ExactOwn", all_texts):
        nc += ["**Registry conservativity beyond its hypotheses.** `registry_conservative` takes `coreOK`, `FnDet` "
               "and the decided check `detachedB`, whatever the clause predicates are; `exact_own` takes `coreOK`, "
               "`FnHyp`, `detachedB` and that every clause predicate is top (`clausesPreTop`); the statement above "
               "is under the hypotheses it writes."]
    o += [f"{i}. {x}" for i, x in enumerate(nc, 1)] + [""]
    return ct["out"], "\n".join(o)


def self_test():
    ok = True
    def expect(what, got, want):
        nonlocal ok
        if got != want:
            ok = False
            print(f"self-test {what}: got {got!r}, expected {want!r}")
    src = ('/- example : X := y -/\nexample (c : Semantics) : Consistent c =\n    (∃ M, M ⊧ (Γc c ∪ Γstep c)) := rfl\n\n'
           'example (c : Semantics) : c.plain = true := rfl\n'
           '/-- doc -/\nexample : ∀ H : HookParams, Consistent (d.withHooks H) := consistent\n'
           'example : Consistent (d.withHooks HookParams.none) := _root_.KK.consistent\n'
           'example : A →\n    B :=\n  @run_exact\n\nend X\n')
    expect("theorems", pinned_theorems(src),
           {"consistent": "∀ H : HookParams, Consistent (d.withHooks H)",
            "KK.consistent": "Consistent (d.withHooks HookParams.none)", "run_exact": "A →\n    B"})
    expect("defs", pinned_defs(src), {"Consistent": "(c : Semantics) : Consistent c =\n    (∃ M, M ⊧ (Γc c ∪ Γstep c))"})
    expect("every H", interpretation(["∀ H : HookParams, P (d.withHooks H)"]), "every H")
    expect("none", interpretation(["(H : HookParams) : P", "Q HookParams.none"]), "`HookParams.none`")
    expect("no H", interpretation(["FnHyp defn.sem → SoundC defn.sem"]),
           "the semantics as generated (no H is bound: the interpretation is the one the parsed data carries)")
    expect("runs", runs([5, 1, 2, 3, 9, 10]), "1 to 3, 5, 9, 10")
    expect("mentions", (mentions("Γ", "Γc c ∪ Γ c"), mentions("Γ", "Γc c"), mentions("FnHyp", "x.FnHyp")), (True, False, False))
    expect("names", (names("outOfFuel", "CExec.outOfFuel c n x = false"), names("allNext", "KoreAML.allNext φ"),
                     names("SuccsAt", "KK.SuccsAt S E x r"), names("AllPath", "AllPathX r"), names("OutIs", "notOutIs c")),
           (True, True, True, False, False))
    print("contract self-test: " + ("each as expected" if ok else "some not as expected"))
    return ok


def main(argv):
    if argv[:1] == ["--self-test"]:
        return 0 if self_test() else 1
    mode = "write"
    if argv[:1] and argv[0] in ("write", "check"):
        mode, argv = argv[0], argv[1:]
    bad = 0
    for recf in argv or RECORDS:
        try:
            out, text = generate(recf)
        except Fail as e:
            print(f"contract: {e}"); bad += 1
            continue
        path = os.path.normpath(os.path.join(K, out))
        shown = os.path.relpath(path, K)
        if mode == "write":
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(text)
            print(f"contract: wrote {shown} ({text.count(chr(10))} lines)")
            continue
        have = open(path, encoding="utf-8").read() if os.path.isfile(path) else None
        if have != text:
            a, b = (have or "").split("\n"), text.split("\n")
            n = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b))) + 1
            print(f"contract: {shown} " + ("is missing" if have is None else
                  f"differs from what {recf} and the files it names give, first at line {n}")
                  + "; run python3 -I test/contract.py")
            bad += 1
        else:
            print(f"contract: {shown} is what {recf} and the files it names give")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
