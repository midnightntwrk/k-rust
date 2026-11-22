#!/usr/bin/env bash
# DONE-0 C7, check 1: the evidence theorems rows.toml names (field `derived`, rows-header.toml) carry
# their form and kind, are stated for every hook interpretation, and are none of the AtNone ones; and
# the theorems of field `tie_theorems` that state a step, a value, a rule's instances or an entailment
# (Step, Eval, EvalTerm, Holds, StepBy, famEx, Γ, Γc) are stated for every hook interpretation too,
# and no theorem it names is an AtNone one.
#
# An entry is any table of rows.toml with a key `derived`: a row of a list (E1 to E8, C3) or a table
# nested in one (`cases`, `also_refused`, `split`). `derived` is a list of tables, one per derivation:
#   form       "a", "b", "c" or "r" (C7: (a) a Lean proof from the translated text's sentences, Γ's
#              items of a W-class sentence with their W1 theorem, and named families; (b) a derivation
#              written step by step, by hand; (c) "the text's sentences entail no value here", with
#              the pair of models that shows it; (r) "the text's sentences have no model": a Lean
#              proof that the premise set form (a) would use, built the same way, has no model)
#   kind       form (a): "from sentences" (a defined value, a step that exists), "through the
#              reading" (no value where an `ensures` fails, no successor, an exact successor set) or
#              "in a model" (the sentences of a symbol Γ lacks, of the no-direction class, hold at
#              values in a model of Γ whose steps are Step's: owed-sentence rule item 7);
#              form (r), optional: "through the reading" (the refutation is of the reading's theory,
#              the sentence-level statement owed) or "sentence against the reading" (one sentence of
#              the text against a reading that has a model; the text's own sentences may have a
#              model where a premise of the refutation is the reading's alone, named in `family`:
#              for every H no model of the theory the statements are
#              about (`Γc (c.withHooks H)`; `Γ` where the proof reads no `boolClosed`, which is the
#              stronger form) satisfies the one sentence named first in `sentences`, as written; the
#              reading is consistent, `consistent`) or "with the reading's families" (the premise
#              set holds families of the reading that no sentence of the text states, and the
#              reading has no model either, `inconsistent`: the text has no model with those
#              families; its own sentences are not shown to have none). A new table without kind is
#              a refutation from the text's sentences and the signature only (rows-header.toml)
#   family     kind "through the reading": the family the expectation goes through (`Γstep`, the
#              premise ⌈rhs ∧ ens⌉, ...); form (r): the families of the reading the refutation uses
#              beside the sentences, each named (always required: no refutation is from sentences
#              alone where a family carries a fact no sentence states); a refutation stated over `Γc`
#              and not `Γ` names `Γcl` (`boolClosed`, which no sentence of the text states)
#   sentences  forms (a) and (r): the indices of the text's sentences that determine the
#              expectation (that the refutation uses); `[]` on a form (a) table, kind "through the
#              reading", of a supported E6 `hook:` row itself (not a nested table): a hook has no
#              defining sentence, its in-domain value is stated from the builtin prose at a
#              semantics, not at a text, and goes through Γ's graph of the symbol (its `family`)
#   theorem    the theorem's full name (namespaces included); required for forms (a), (c) and (r)
#   file       the Lean file holding it, relative to kcore-spec; required with `theorem`
#   derivation form (b): the file holding the derivation, relative to kcore-spec
#   owed_refuted  form (r) only, optional: the full name of a theorem of `file` refuting the fact
#              the package names as owed for the construct (it is false of this text)
#   consistent kind "sentence against the reading" only, required: the full name of a theorem of
#              `file` stating `Consistent` of the reading for every H (Γ has a model)
#   owed_statement  kind "sentence against the reading" only, required: in words, the sentence-level
#              statement left owed (no model of the translated sentences and the named families,
#              with no other item of Γ)
#   inconsistent  kind "with the reading's families" only, required: the full name of a theorem of
#              `file` stating `¬ Consistent` of the reading for every H
#   from_sentences  kind "with the reading's families" only, optional: the full name of a theorem of
#              `file` over the translated sentences and the signature alone (what the sentences give,
#              which the named families refute)
#   fixture    optional, on a table whose sentences are another fixture's text than the entry's (its
#              `fixture`): that fixture, a directory of test/constructs/fixtures/. The indices of
#              `sentences` are axioms of that fixture's kompiled text, and the entry is listed under
#              it where its tables are listed by fixture (the form (r) tables below, K-coverage.md).
#              Without it the table's sentences are taken to be the entry's fixture's (not checked).
# The checks, each on the text of the named file (no Lean is run):
# - `form` is one of the four, `kind` one of the three for form (a) and absent, "through the
#   reading", "sentence against the reading" or "with the reading's families" for form (r), `family` given for "through the
#   reading" and for form (r), `sentences` a non-empty list of indices for forms (a) and (r)
#   (`[]` admitted on the supported `hook:` row's own form (a) table of kind "through the reading"),
#   `derivation` an existing file for form (b), `theorem` and `file` given for forms (a), (c) and
#   (r), `owed_refuted` on form (r) only, `consistent` and `owed_statement` given for kind
#   "sentence against the reading" and on no other table, `inconsistent` given for kind "with the
#   reading's families" and, like `from_sentences`, on no other table;
# - the theorem (and `owed_refuted`) is declared in the file, once, under that full name
#   (`namespace`/`section`/`mutual`/`end` tracked; comments removed);
# - neither the file's path nor a namespace of the theorem's name contains `AtNone`: such a theorem
#   may exist (a statement at the interpretation `HookParams.none`), and is never a row's evidence;
# - its statement (the text from the name to the top-level `:=`) is for every H, and so is that of
#   `owed_refuted`: it mentions H (a name bound in it at type `HookParams`, by a binder, `∀` or `∃`,
#   and used past its binder, or a `variable` of that type in scope that the statement mentions);
#   or, naming no `HookParams` and no `withHooks`, it is over every Semantics (a name bound in it at
#   type `Semantics` and used past its binder, or a `variable` of that type in scope that the
#   statement mentions; `c.withHooks H` is a Semantics, so the statement holds
#   at it for every H); or it reads no semantics at all (it names no `Semantics`, no `HookParams`,
#   no `withHooks`, no `⊧`, no judgement that takes a semantics: SEM_READERS below). Under the last two,
#   it names no semantics the file declares (`def`/`abbrev NAME : Semantics`, or `….sem`), which
#   would make it a statement at that semantics' own H;
# - a form (a) statement does not mention `FnShape` (C7: no form (a) theorem is stated under
#   `FnShape` or a hypothesis of that kind);
# - a form (r) statement, and that of `owed_refuted`, has no hypothesis `FnHyp`: it mentions `FnHyp`
#   only as its whole conclusion `¬ FnHyp …` (the refutation of that owed fact), and nowhere else; a
#   hypothesis on the hook interpretation makes it a statement at some H, not for every H;
# - a kind "in a model" statement states an interpretation satisfying the theory with Step's steps:
#   it has an `∃`, a satisfaction of a theory (`⊧ᴵP`, or `InitModel`, whose field `sat` is one) and
#   mentions `Step`;
# - kind "sentence against the reading": the theorem's statement mentions Γ or Γc, a satisfaction
#   of a theory (`⊧ᴵP`) and a negation (`¬`): no model of that theory satisfies the sentence; one
#   that mentions Γc and not Γ names `Γcl` in `family`; `consistent` is
#   declared once in `file`, mentions H and `Consistent` and negates nothing (`¬`); the entry claims
#   no inconsistency: none of its `tie_theorems` is named `inconsistent` or, declared in a file of its
#   `tie`, states `¬ Consistent`.
# - kind "with the reading's families": `inconsistent` is declared once in `file`, is for every H and
#   states `¬ Consistent`; `from_sentences`, where given, is declared once in `file`, is for every H,
#   has no hypothesis `FnHyp`, and states a satisfaction (`⊧ᴵP`) of a premise set written as
#   `TiePair.Texts … ∪ ΓSig …`, in the statement itself or as the body of the one `def` or `abbrev`
#   of the file the statement names in its place (the check reads that body: the name of a defined
#   set alone would pass anything); neither the statement nor that body mentions another part of the
#   reading (Γ, Γc, ΓDomains, ΓCons, ΓColls, ΓFns, ΓRules, ΓFallback, Γstep, Γcl, TiePair.Pre,
#   TiePair.Families).
# - `match_refuted` (rows-header.toml; rest.py checks its fixture, fields and file): a table, or a
#   non-empty list of tables, on any table of rows.toml; `owed_refuted` and `consistent` each
#   declared once in `file` (no AtNone file or namespace), its statement for every H as above, with
#   no binder beside H's, no `→` and no `FnHyp` (a hypothesis on H makes it a statement at some H);
#   `owed_refuted`'s type is `¬ MatchIndependent …` and `consistent`'s `Consistent …`, negating
#   nothing; the entry claims no inconsistency (its `tie_theorems` as for kind "sentence against the
#   reading"). The tables accepted are listed on a line of their own, where there are any.
# - `silent_statement` (rows-header.toml), on a supported E6 `hook:` row, or a supported E6 `symbol:`
#   row of a key of silentTable without a registry hook (the keys as test/constructs/silentkeys.py
#   reads them from the sources), only: a non-empty list of tables { theorem, file }, each checked
#   as a form (c) table's theorem (declared once, no AtNone, for every H as above). Each supported
#   row of a key has one, and one of its theorems states the region: its statement applies `hook`
#   or `hookRes` (a statement of `silent f vs = true` or of `silentKey` alone is the predicate).
# - a table's `fixture`: a directory of test/constructs/fixtures/, not the entry's own `fixture`, on a
#   table with `file` and non-empty `sentences`; the file reads that fixture's text (a `from "PATH"`
#   with PATH f2-examples/FIXTURE.kompile.kore, or a text that carries the Source of the fixture's own
#   fixtures/FIXTURE/FIXTURE.k), and each index of `sentences` is an axiom of each such text (1 to
#   its number of axioms, as AxiomDecl.index counts them).
# - `tie_premise` (rows-header.toml; rest.py checks its fields and sentences): a non-empty list of
#   tables naming a `premise`; each of its theorems `theorem`, `converse`, `needed`, `at_values`,
#   `consistent` that it names is declared in a file of the entry's `tie` (the first declaring it),
#   once, in no AtNone namespace, its statement for every H as above; `theorem`'s statement mentions
#   the premise (Γ's item from the sentence under it); `needed`'s has a ¬ and does not mention it (the
#   item does not follow without it); `consistent`'s mentions Consistent and negates nothing;
#   `at_values`'s mentions EntailsAtValues (or EntailsAtValuesΓc) and not the premise; `converse`'s
#   mentions Γ or Γc and ⊧; with `in_gamma = false`, a file of `tie` states `theorem readsConfined_c :
#   c.readsConfined = false` (the definition reads no confined sort, so Γc is Γ, which does not hold
#   the premise). The tables are counted on a line of their own.
# - `tie_theorems` (rows-header.toml; rest.py checks that each is declared in a file of `tie`), on
#   any table of rows.toml: a list; each name, read in the first file of the entry's `tie` declaring
#   it once, is in no AtNone file or namespace, and where its statement applies Step, Eval, EvalTerm,
#   Holds, StepBy, famEx, Γ or Γc (JUDGEMENTS) it is for every H as above (C7: a theorem named as a
#   row's evidence uses H; a statement of a step, a value, a rule's instances or what Γ or Γc
#   entails at one interpretation, at a parsed `defn.sem` with no H or at one named H such as
#   HookParams.none, is never a row's evidence: its for-every-H form goes in `derived` or
#   `tie_theorems`, and a statement at one H showing that an owed fact or sentence fails there, which
#   is no expectation, goes in `reader_tests`; rows-header.toml, tie_theorems). So is a statement
#   applying paramVal, hookRes or hookResWith (a value the interpretation gives: at one H it is a
#   reader test), and one applying FnHyp, OpenDecided, CondDecided, MatchIndependent, ClausesAgree
#   or SoundC (an owed fact, or soundness) at a parsed definition with no H or negated at one
#   interpretation; an owed fact stated, not negated, at one named H (a `def` of the file of type
#   HookParams: the witness H the class parameter lemma asks for) is not read for H. At
#   HookParams.none it is refused (findings/GATE-DONE.md F6): a statement that writes
#   `HookParams.none`, is not for every H, has no `¬` and applies FnHyp, OpenDecided, CondDecided,
#   MatchIndependent, ClausesAgree, SoundC, OpenTotal, FnLaws, ParamsTotal or a name starting OvlFn
#   (AT_NONE below) states an owed fact where the hooks have no parameter value; a row's evidence
#   is the fact for every H, or at the witness H a class asks for. It is accepted only where the
#   entry's `at_none_reason` (rows-header.toml), a list of tables { theorem, reason }, names it
#   with a non-empty reason; a table of that list whose `theorem` is no such name of the entry's
#   `tie_theorems` is refused. The lint reads the statement's text: an interpretation equal to
#   HookParams.none behind a `def` is not seen. A statement applying none of these (an account, a decision on the text, `Consistent`, a
#   hypothesis on H the file defines) is not read for H. The names read are counted on a line of
#   their own, with those declared in no file of `tie` (or twice), which are rest.py check's.
# Prints the entries by form and kind (the counts C7 asks for: forms (b), (r) and "through the
# reading" counted apart), the fixtures of the form (r) entries (a text without a model, one without a
# model with the reading's families, or a sentence against the reading: the table's `fixture`, else
# the entry's), and every failure. Exit 1 on a
# failure.
#
# Usage (from anywhere): test/provenance.sh [ROWS.toml]   (default test/constructs/rows.toml)
#                        test/provenance.sh --self-test   (the checks on cases written to a scratch
#                                                          directory under .lake: each is accepted or
#                                                          refused as expected)
set -u
K=$(cd "$(dirname "$0")/.." && pwd); cd "$K"
exec python3 -I - "$K" "${1:-test/constructs/rows.toml}" <<'PY'
import importlib.util, json, os, re, sys, tempfile, tomllib

K, arg = sys.argv[1], sys.argv[2]
_sk = importlib.util.spec_from_file_location("silentkeys", os.path.join(K, "test/constructs/silentkeys.py"))
silentkeys = importlib.util.module_from_spec(_sk)
_sk.loader.exec_module(silentkeys)
_, KEY_HOOKS, KEY_KORE = silentkeys.key_names()
APPLIES_HOOK = re.compile(r"(?<![\w'₀-₉])(?:hook|hookRes)(?![\w'₀-₉!?])")
FORMS = {"a", "b", "c", "r"}
KINDS = {"from sentences", "through the reading", "in a model"}
AGAINST = "sentence against the reading"
FAMILIES = "with the reading's families"
R_KINDS = (None, "through the reading", AGAINST, FAMILIES)
READING_PARTS = ("Γ", "Γc", "ΓDomains", "ΓCons", "ΓColls", "ΓFns", "ΓRules", "ΓFallback", "Γstep", "Γcl",
                 "TiePair.Pre", "TiePair.Families")
TP_KEY = "tie_premise"
TT_KEY = "tie_theorems"
TT_UNREAD = "tie_theorems unread"
JUDGEMENTS = ("Step", "Eval", "EvalTerm", "Holds", "StepBy", "famEx", "Γ", "Γc")
# a value the interpretation gives, and an owed fact or soundness: heads of `tie_theorems` read for H too
TT_VALUES = ("paramVal", "hookRes", "hookResWith")
TT_OWED = ("FnHyp", "OpenDecided", "CondDecided", "MatchIndependent", "ClausesAgree", "SoundC")
TT_WIDE = "tie_theorems values and owed facts"
# the heads of an owed fact a statement at HookParams.none is refused for (GATE-DONE F6): TT_OWED and
# what the classes owe on the interpretation; a name starting OvlFn is one too (AT_NONE_OVL)
AT_NONE = TT_OWED + ("OpenTotal", "FnLaws", "ParamsTotal")
AT_NONE_OVL = re.compile(r"(?<![\w.'₀-₉])(?:KCore\.)?OvlFn[\w']*")
AT_NONE_KEY = "at_none_reason"
TT_AT_NONE = "tie_theorems at HookParams.none with a reason"
HP = r"(?:KCore\.)?HookParams"
SEMT = r"(?:KCore\.)?Semantics"
SEM_READERS = ("Γ", "Γc", "Γstep", "Γcl", "Eval", "EvalTerm", "Step", "Holds", "hookRes", "sortOf", "sortsOf",
               "Consistent", "coreOK", "shapesOK", "floatShapeOK", "params", "fns", "lib", "sem",
               "withHooks", "HookParams", "Semantics", "FnHyp", "InitModel", "Config")
IDENT = r"[^\s(){}\[\]:,.⟨⟩]+"
MR_KEY = "match_refuted"
MR_SEEN = []   # (where, fixture, owed_refuted) of each match_refuted table the last check accepted


def strip_comments(src):
    """Lean source without `--` line comments and (nested) `/- -/` block comments, string literals kept."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(src[i:j + 1]); i = j + 1
        elif src.startswith("/-", i):
            depth += 1; i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1; i += 2
        elif depth:
            out.append("\n" if src[i] == "\n" else ""); i += 1
        elif src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(src[i]); i += 1
    return "".join(out)


def statement(src, start):
    """The text from `start` to the first `:=` (or `where`, or a line starting `|`) at bracket depth 0."""
    depth, i = 0, start
    while i < len(src):
        ch = src[i]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth == 0:
            if src.startswith(":=", i):
                return src[start:i]
            if re.match(r"\swhere\b", src[i:i + 7]) or (ch == "\n" and re.match(r"\n\s*\|", src[i:i + 40])):
                return src[start:i]
        i += 1
    return src[start:]


def hook_binders(text):
    """(names bound at type HookParams, the text with those binders removed)."""
    names, rest = [], text
    for pat in (rf"[({{]\s*((?:{IDENT}\s+)*{IDENT})\s*:\s*{HP}\s*[)}}]",
                rf"[∀∃]\s*((?:{IDENT}\s+)*{IDENT})\s*:\s*{HP}\s*,"):
        for m in re.finditer(pat, rest):
            names += m.group(1).split()
        rest = re.sub(pat, " ", rest)
    return names, rest


def sem_binders(text):
    """(names bound at type Semantics, the text with those binders removed)."""
    names, rest = [], text
    for pat in (rf"[({{]\s*((?:{IDENT}\s+)*{IDENT})\s*:\s*{SEMT}\s*[)}}]",
                rf"[∀∃]\s*((?:{IDENT}\s+)*{IDENT})\s*:\s*{SEMT}\s*,"):
        for m in re.finditer(pat, rest):
            names += m.group(1).split()
        rest = re.sub(pat, " ", rest)
    return names, rest


def reads(name, text):
    """Whether `text` names `name`, also as a field or method (`c.sortOf`)."""
    return re.search(rf"(?<![\w'₀-₉]){re.escape(name)}(?![\w'₀-₉!?])", text) is not None


def every_h(stmt, var, fixed, svar=()):
    """How the statement is for every H: "H" (it mentions a HookParams name), "every Semantics",
    "reads no semantics", or None. `fixed`: the names the file declares at type Semantics; `svar`:
    the `variable`s of type Semantics in scope (each a binder of the statement that mentions it)."""
    names, rest = hook_binders(stmt)
    if any(mentions(h, rest) for h in names) or any(mentions(v, stmt) for v in var):
        return "H"
    sn, srest = sem_binders(stmt)
    sn += [x for x in svar if x not in sn]
    if reads("HookParams", stmt) or reads("withHooks", stmt) or any(mentions(x, stmt) for x in fixed if x not in sn) \
            or re.search(r"\.sem(?![\w'₀-₉!?])", stmt):
        return None
    if any(mentions(x, srest) for x in sn if x not in svar) or any(mentions(x, stmt) for x in svar):
        return "every Semantics"
    if "⊧" not in stmt and not any(reads(x, stmt) for x in SEM_READERS):
        return "reads no semantics"
    return None


def mentions(name, text):
    return re.search(rf"(?<![\w.'₀-₉]){re.escape(name)}(?![\w'₀-₉!?])", text) is not None


def split_type(text):
    """(binders, type) of a statement: the text before and after its first `:` at bracket depth 0."""
    depth = 0
    for i, ch in enumerate(text):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth == 0 and ch == ":" and not text.startswith(":=", i):
            return text[:i], text[i + 1:]
    return text, ""


def fn_hyp(stmt):
    """Whether the statement has `FnHyp` as a hypothesis: it mentions FnHyp other than as the head of
    its whole conclusion `¬ FnHyp …`."""
    binders, typ = split_type(stmt)
    m = re.match(r"\s*¬\s*\(?\s*FnHyp(?![\w'₀-₉!?])", typ)
    if m:
        depth, top = 0, []
        for ch in typ[m.end():]:
            depth += ch in "([{⟨"
            depth -= ch in ")]}⟩"
            top.append(ch if depth <= 0 else " ")
        if "→" in "".join(top):
            m = None
    rest = typ[m.end():] if m else typ
    return mentions("FnHyp", binders) or mentions("FnHyp", rest)


def declarations(path):
    """{full name: (namespaces, statement, HookParams variables in scope, Semantics variables in scope)} of
    the file's theorems and lemmas."""
    src = strip_comments(open(path, encoding="utf-8").read())
    scopes = []          # (kind, name parts, HookParams variable names, Semantics variable names)
    decls = {}
    tok = re.compile(r"^[ \t]*(?:(namespace)\s+(\S+)|(section)(?:[ \t]+(\S+))?[ \t]*$|(end)(?:[ \t]+(\S+))?[ \t]*$|"
                     r"(variable)\b|(?:@\[[^\]\n]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*"
                     r"(?:open\s[^\n]*?\bin\s+)?(theorem|lemma)\s+(\S+)|(mutual)[ \t]*$)", re.M)
    for m in tok.finditer(src):
        if m.group(10):
            scopes.append(("mutual", [], [], []))  # closed by a bare `end`; adds no namespace
        elif m.group(1):
            scopes.append(("namespace", m.group(2).split("."), [], []))
        elif m.group(3):
            scopes.append(("section", [], [], []))
        elif m.group(5):
            if scopes:
                scopes.pop()
        elif m.group(7):
            line = src[m.end():src.find("\n", m.end())]
            names, _ = hook_binders(line)
            sems, _ = sem_binders(line)
            if scopes:
                scopes[-1][2].extend(names)
                scopes[-1][3].extend(sems)
            else:
                scopes.append(("file", [], names, sems))
        elif m.group(8):
            name = m.group(9)
            ns = [p for s in scopes for p in s[1]]
            full = name[len("_root_."):] if name.startswith("_root_.") else ".".join(ns + [name])
            var = [v for s in scopes for v in s[2]]
            svar = [v for s in scopes for v in s[3]]
            decls.setdefault(full, []).append((ns + name.split(".")[:-1], statement(src, m.end()), var, svar))
    return decls


def entries(node, where):
    if isinstance(node, dict):
        if "derived" in node:
            yield where, node
        for k, v in node.items():
            if k != "derived":
                yield from entries(v, f"{where} {k}" if where else k)
    elif isinstance(node, list):
        for i, v in enumerate(node):
            yield from entries(v, f"{where}[{i}]")


def check(rows, base):
    t = tomllib.load(open(rows, "rb"))
    cache, fixed, named, bad, counts, nomodel = {}, {}, {}, [], {}, []
    MR_SEEN.clear()
    hookrows = {f"E6 {k}" for k, v in (t.get("E6") or {}).items()
                if k.startswith("hook:") and isinstance(v, dict) and v.get("status") == "supported"}
    keyrows = {f"E6 {k}" for k, v in (t.get("E6") or {}).items()
               if isinstance(v, dict) and v.get("status") == "supported" and silentkeys.keyed(k, KEY_HOOKS, KEY_KORE)}

    def theorem_ok(at, th, fl, path, what, form, kind=None, family=None):
        """The checks on a named theorem of `fl`: declared once, in no AtNone namespace, its statement
        mentioning H (for form (a), not FnShape; for form (r), not FnHyp). Returns its statement, or None."""
        if path not in cache:
            cache[path] = declarations(path)
        found = cache[path].get(th, [])
        if len(found) != 1:
            bad.append(f"{at}: {len(found)} theorems named {th} in {fl}, not one"); return None
        ns, stmt, var, svar = found[0]
        if any("AtNone" in p for p in ns):
            bad.append(f"{at}: {th} is in a namespace named AtNone: never a row's evidence")
        if path not in fixed:
            fixed[path] = re.findall(r"^[ \t]*(?:noncomputable\s+)?(?:abbrev|def)\s+(\S+)\s*:\s*" + SEMT + r"\b",
                                     strip_comments(open(path, encoding="utf-8").read()), re.M)
        if every_h(stmt, var, fixed[path], svar) is None:
            bad.append(f"{at}: the statement of {what}{th} is not for every H (no name of type HookParams it"
                       " uses; not over every Semantics; reads a semantics)")
        if form == "a" and mentions("FnShape", stmt):
            bad.append(f"{at}: the form (a) theorem {th} is stated under FnShape")
        if form == "r" and what != "consistent " and fn_hyp(stmt):
            bad.append(f"{at}: the form (r) statement of {what}{th} mentions FnHyp other than as its"
                       " conclusion ¬ FnHyp (a hypothesis on H)")
        if kind == "in a model" and not ("∃" in stmt and ("⊧ᴵP" in stmt or mentions("InitModel", stmt))
                                         and mentions("Step", stmt)):
            bad.append(f"{at}: the kind 'in a model' theorem {th} states no interpretation satisfying the"
                       " theory with Step's steps (an ∃, ⊧ᴵP or InitModel, and Step)")
        if kind == AGAINST:
            if not ((mentions("Γ", stmt) or mentions("Γc", stmt)) and "⊧ᴵP" in stmt and "¬" in stmt):
                bad.append(f"{at}: the kind '{AGAINST}' theorem {th} states no refutation against Γ or Γc"
                           " (Γ or Γc, ⊧ᴵP and ¬)")
            elif mentions("Γc", stmt) and not mentions("Γ", stmt) and not (isinstance(family, str) and mentions("Γcl", family)):
                bad.append(f"{at}: the kind '{AGAINST}' theorem {th} is a refutation against Γc: it names Γcl in `family`")
        return stmt

    def tie_statement(name, e):
        """The statement of the theorem `name` in a file of the entry's `tie`, where one declares it once."""
        ts = e.get("tie")
        for fl in (ts if isinstance(ts, list) else [ts] if isinstance(ts, str) else []):
            path = os.path.join(base, fl) if isinstance(fl, str) else ""
            if not os.path.isfile(path):
                continue
            if path not in cache:
                cache[path] = declarations(path)
            found = cache[path].get(name, [])
            if len(found) == 1:
                return found[0][1]
        return None

    def against(at, d, e, fl, path):
        """Kind "sentence against the reading": `consistent` and `owed_statement`, and no claim of
        inconsistency among the entry's `tie_theorems`."""
        ow = d.get("owed_statement")
        if not (isinstance(ow, str) and ow.strip()):
            bad.append(f"{at}: kind '{AGAINST}' names no `owed_statement`, the sentence-level statement left owed")
        cs = d.get("consistent")
        if not isinstance(cs, str):
            bad.append(f"{at}: kind '{AGAINST}' names no `consistent`, the theorem that the reading has a model")
        elif path is not None:
            st = theorem_ok(at, cs, fl, path, "consistent ", "r")
            if st is not None and not (mentions("Consistent", st) and "¬" not in st):
                bad.append(f"{at}: the statement of consistent {cs} does not state Consistent (it mentions no"
                           " Consistent, or negates)")
        for n in claims_inconsistent(e):
            bad.append(f"{at}: kind '{AGAINST}' beside tie_theorems {n}, which claims the reading inconsistent")

    def families(at, d, fl, path):
        """Kind "with the reading's families": `inconsistent` states ¬ Consistent for every H;
        `from_sentences`, where given, is over the translated sentences and the signature alone."""
        ic = d.get("inconsistent")
        if not isinstance(ic, str):
            bad.append(f"{at}: kind '{FAMILIES}' names no `inconsistent`, the theorem that the reading has no model")
        elif path is not None:
            st = theorem_ok(at, ic, fl, path, "inconsistent ", "r")
            if st is not None and not re.match(r"\s*¬\s*\(?\s*(?:KCore\.)?Consistent(?![\w'₀-₉!?])", split_type(st)[1]):
                bad.append(f"{at}: the statement of inconsistent {ic} does not state ¬ Consistent")
        fs = d.get("from_sentences")
        if fs is None or path is None:
            return
        if not isinstance(fs, str):
            bad.append(f"{at}: `from_sentences` is not a theorem's full name"); return
        st = theorem_ok(at, fs, fl, path, "from_sentences ", "r")
        if st is None:
            return
        src = strip_comments(open(path, encoding="utf-8").read())
        texts = [st]
        if not (mentions("TiePair.Texts", st) and mentions("ΓSig", st)):
            defs = [(m.group(1), m.group(2)) for m in re.finditer(
                r"^[ \t]*(?:noncomputable\s+)?(?:abbrev|def)\s+(\S+)[^\n]*?:=(.*?)(?=\n[ \t]*\n|\Z)", src, re.M | re.S)]
            named = [b for n, b in defs if mentions(n, st) and mentions("TiePair.Texts", b) and mentions("ΓSig", b)]
            if len(named) != 1:
                bad.append(f"{at}: the statement of from_sentences {fs} is over no premise set of the sentences and"
                           " the signature (`TiePair.Texts … ∪ ΓSig …`, in it or as the body of the one definition it names)")
                return
            texts.append(named[0])
        if "⊧ᴵP" not in st:
            bad.append(f"{at}: the statement of from_sentences {fs} states no satisfaction of a premise set (⊧ᴵP)")
        got = [x for x in READING_PARTS if any(mentions(x, t) for t in texts)]
        if got:
            bad.append(f"{at}: from_sentences {fs} reads {', '.join(got)}: it is over the sentences and ΓSig alone")

    def claims_inconsistent(e):
        """The entry's `tie_theorems` that claim the reading inconsistent: named `inconsistent`, or
        stating ¬ Consistent in a file of its `tie`."""
        out = []
        for n in (e.get("tie_theorems") or []):
            if not isinstance(n, str):
                continue
            st = tie_statement(n, e)
            if n.split(".")[-1] == "inconsistent" or (st is not None and re.search(r"¬\s*\(?\s*Consistent\b", st)):
                out.append(n)
        return out

    def match_refuted(at, d, e):
        """A `match_refuted` table (rows-header.toml): `owed_refuted` states, for every H and with no
        hypothesis, ¬ MatchIndependent; `consistent` states Consistent, for every H, not negated, with
        no hypothesis; both declared once in `file`, in no AtNone namespace. Returns whether it holds."""
        n0 = len(bad)
        fl = d.get("file")
        if not isinstance(fl, str) or not os.path.isfile(os.path.join(base, fl)):
            bad.append(f"{at}: no file {fl!r}"); return False
        if "AtNone" in fl:
            bad.append(f"{at}: the file {fl} is named AtNone: never a row's evidence")
        path = os.path.join(base, fl)
        for n, head, what in (("owed_refuted", r"¬\s*\(?\s*(?:KCore\.)?MatchIndependent(?![\w'₀-₉!?])",
                               "¬ MatchIndependent (the owed fact refuted)"),
                              ("consistent", r"(?:KCore\.)?Consistent(?![\w'₀-₉!?])", "Consistent (not negated)")):
            th = d.get(n)
            if not isinstance(th, str):
                bad.append(f"{at}: names no `{n}`"); continue
            st = theorem_ok(at, th, fl, path, f"{n} ", None)
            if st is None:
                continue
            binders, typ = split_type(st)
            _, others = hook_binders(binders)
            if not re.match(r"\s*" + head, typ) or (n == "consistent" and "¬" in typ):
                bad.append(f"{at}: the statement of {n} {th} is not {what}")
            elif others.strip() or "→" in typ or mentions("FnHyp", st):
                bad.append(f"{at}: the statement of {n} {th} has a hypothesis (a binder beside H, an →, or FnHyp):"
                           " a statement at some H")
        for n in claims_inconsistent(e):
            bad.append(f"{at}: beside tie_theorems {n}, which claims the reading inconsistent")
        return len(bad) == n0

    def fixture_ok(at, d, e):
        """A table's `fixture`: another fixture than the entry's, whose text the table's `file` reads
        and whose axioms the indices of `sentences` are."""
        fx = d["fixture"]
        if not (isinstance(fx, str) and fx and "/" not in fx
                and os.path.isdir(os.path.join(base, "test/constructs/fixtures", fx))):
            bad.append(f"{at}: `fixture` {fx!r} names no directory of test/constructs/fixtures"); return
        if fx == e.get("fixture"):
            bad.append(f"{at}: `fixture` {fx} is the entry's own fixture; it names another"); return
        ss, fl = d.get("sentences"), d.get("file")
        if not (isinstance(fl, str) and isinstance(ss, list) and ss and all(isinstance(x, int) for x in ss)):
            bad.append(f"{at}: `fixture` on a table without `file` and non-empty `sentences`"); return
        path = os.path.join(base, fl)
        if not os.path.isfile(path):
            return  # reported as no file
        src = re.compile(r'Source\((?:[^()"]*/)?fixtures/' + re.escape(fx) + "/" + re.escape(fx) + r"\.k\)")
        texts = {}
        for p in sorted(set(re.findall(r'\bfrom\s+"([^"]+)"', strip_comments(open(path, encoding="utf-8").read())))):
            q = os.path.join(base, p)
            body = open(q, encoding="utf-8").read() if os.path.isfile(q) else None
            if body is not None and (p == f"f2-examples/{fx}.kompile.kore" or src.search(body)):
                texts[p] = sum(1 for l in body.split("\n") if re.match(r"\s*axiom\s*\{", l))
        if not texts:
            bad.append(f"{at}: `fixture` {fx}: {fl} reads no text of it (f2-examples/{fx}.kompile.kore, or a"
                       f" text carrying the Source of fixtures/{fx}/{fx}.k)"); return
        out = [(x, p, n) for p, n in texts.items() for x in ss if not 1 <= x <= n]
        if out:
            x, p, n = out[0]
            bad.append(f"{at}: `fixture` {fx}: sentence {x} is no axiom of {p} ({n} axioms)")

    for where, e in entries(t, ""):
        ds = e["derived"]
        if not isinstance(ds, list) or not ds:
            bad.append(f"{where}: `derived` is not a non-empty list of tables"); continue
        for i, d in enumerate(ds):
            at = f"{where}: derived[{i}]"
            if not isinstance(d, dict):
                bad.append(f"{at}: not a table"); continue
            form, kind = d.get("form"), d.get("kind")
            if form not in FORMS:
                bad.append(f"{at}: carries no form (form {form!r}, not one of a, b, c, r)"); continue
            key = f"({form})" + (f" {kind}" if form == "a" or (form == "r" and kind is not None) else "")
            counts[key] = counts.get(key, 0) + 1
            if form == "r":
                nomodel.append((where, d.get("fixture") or e.get("fixture"), d.get("theorem")))
            if "fixture" in d:
                fixture_ok(at, d, e)
            if form in ("a", "r"):
                if form == "a" and kind not in KINDS:
                    bad.append(f"{at}: form (a) with kind {kind!r}, not 'from sentences', 'through the reading' or 'in a model'")
                if form == "r" and kind not in R_KINDS:
                    bad.append(f"{at}: form (r) with kind {kind!r}, not absent, 'through the reading', '{AGAINST}'"
                               f" or \"{FAMILIES}\"")
                if (form == "r" or kind == "through the reading") and not (isinstance(d.get("family"), str) and d["family"].strip()):
                    bad.append(f"{at}: " + ("form (r)" if form == "r" else "kind 'through the reading'") + " names no family")
                ss = d.get("sentences")
                prose = form == "a" and kind == "through the reading" and where in hookrows and ss == []
                if not prose and not (isinstance(ss, list) and ss and all(isinstance(x, int) and x >= 0 for x in ss)):
                    bad.append(f"{at}: form ({form}) without `sentences`, the indices of the sentences that determine it")
            elif kind is not None:
                bad.append(f"{at}: kind {kind!r} on form ({form}); kinds are forms (a) and (r)'s")
            ow = d.get("owed_refuted")
            if ow is not None and form != "r":
                bad.append(f"{at}: `owed_refuted` on form ({form}); it is form (r)'s")
            for fld in ("consistent", "owed_statement"):
                if d.get(fld) is not None and (form, kind) != ("r", AGAINST):
                    bad.append(f"{at}: `{fld}` on form ({form})" + (f" kind {kind!r}" if kind else "")
                               + f"; it is kind '{AGAINST}''s")
            for fld in ("inconsistent", "from_sentences"):
                if d.get(fld) is not None and (form, kind) != ("r", FAMILIES):
                    bad.append(f"{at}: `{fld}` on form ({form})" + (f" kind {kind!r}" if kind else "")
                               + f"; it is kind \"{FAMILIES}\"'s")
            if form == "b":
                dv = d.get("derivation")
                if not (isinstance(dv, str) and os.path.isfile(os.path.join(base, dv))):
                    bad.append(f"{at}: form (b) without an existing `derivation` file ({dv!r})")
            th, fl = d.get("theorem"), d.get("file")
            if th is None and form in ("a", "c", "r"):
                bad.append(f"{at}: form ({form}) names no theorem"); continue
            if th is None:
                continue
            if not (isinstance(th, str) and isinstance(fl, str)):
                bad.append(f"{at}: `theorem` without `file`"); continue
            if "AtNone" in fl:
                bad.append(f"{at}: {th} is in the file {fl}, named AtNone: never a row's evidence")
            path = os.path.join(base, fl)
            if not os.path.isfile(path):
                bad.append(f"{at}: no file {fl}")
                if (form, kind) == ("r", AGAINST):
                    against(at, d, e, fl, None)
                if (form, kind) == ("r", FAMILIES):
                    families(at, d, fl, None)
                continue
            theorem_ok(at, th, fl, path, "", form, kind if form == "a" or (form, kind) == ("r", AGAINST) else None,
                       d.get("family"))
            if (form, kind) == ("r", AGAINST):
                against(at, d, e, fl, path)
            if (form, kind) == ("r", FAMILIES):
                families(at, d, fl, path)
            if ow is not None and form == "r":
                if not isinstance(ow, str):
                    bad.append(f"{at}: `owed_refuted` is not a theorem's full name")
                else:
                    theorem_ok(at, ow, fl, path, "owed_refuted ", form)

    def refuted_tables(node, where):
        if isinstance(node, dict):
            if MR_KEY in node:
                yield where, node
            for k, v in node.items():
                yield from refuted_tables(v, f"{where} {k}" if where else k)
        elif isinstance(node, list):
            for i, v in enumerate(node):
                yield from refuted_tables(v, f"{where}[{i}]")

    for where, e in refuted_tables(t, ""):
        mr = e[MR_KEY]
        mr = [mr] if isinstance(mr, dict) else mr
        if not (isinstance(mr, list) and mr and all(isinstance(x, dict) for x in mr)):
            bad.append(f"{where}: `{MR_KEY}` is not a table or a non-empty list of tables"); continue
        for i, d in enumerate(mr):
            at = f"{where}: {MR_KEY}" + (f"[{i}]" if len(mr) > 1 else "")
            if match_refuted(at, d, e):
                MR_SEEN.append((where, d.get("fixture"), d.get("owed_refuted")))
    def silent_tables(node, where):
        if isinstance(node, dict):
            if "silent_statement" in node:
                yield where, node
            for k, v in node.items():
                yield from silent_tables(v, f"{where} {k}" if where else k)
        elif isinstance(node, list):
            for i, v in enumerate(node):
                yield from silent_tables(v, f"{where}[{i}]")

    stated = set()
    for where, e in silent_tables(t, ""):
        ss = e["silent_statement"]
        if where not in hookrows | keyrows:
            bad.append(f"{where}: `silent_statement` on an entry that is no supported E6 hook: row and no"
                       " supported row of a key of silentTable"); continue
        if not (isinstance(ss, list) and ss and all(isinstance(x, dict) for x in ss)):
            bad.append(f"{where}: `silent_statement` is not a non-empty list of tables"); continue
        stated.add(where)
        stmts = []
        for i, d in enumerate(ss):
            at = f"{where}: silent_statement[{i}]"
            th, fl = d.get("theorem"), d.get("file")
            if not (isinstance(th, str) and isinstance(fl, str)):
                bad.append(f"{at}: names no `theorem` and `file`"); stmts.append(None); continue
            path = os.path.join(base, fl)
            if "AtNone" in fl or not os.path.isfile(path):
                bad.append(f"{at}: no file {fl}, or one named AtNone"); stmts.append(None); continue
            stmts.append(theorem_ok(at, th, fl, path, "", "c"))
        if where in keyrows and None not in stmts and not any(APPLIES_HOOK.search(x) for x in stmts):
            bad.append(f"{where}: the row of a key of silentTable cites no region: no theorem of its"
                       " silent_statement applies hook or hookRes (each states the predicate only)")
    for where in sorted(keyrows - stated):
        bad.append(f"{where}: the row of a key of silentTable has no `silent_statement`")

    def premise_tables(node, where):
        if isinstance(node, dict):
            if "tie_premise" in node:
                yield where, node
            for k, v in node.items():
                yield from premise_tables(v, f"{where} {k}" if where else k)
        elif isinstance(node, list):
            for i, v in enumerate(node):
                yield from premise_tables(v, f"{where}[{i}]")

    def tie_file_of(name, e):
        """(the file of the entry's `tie` declaring `name`, its path), the first such file, or None."""
        ts = e.get("tie")
        for fl in (ts if isinstance(ts, list) else [ts] if isinstance(ts, str) else []):
            path = os.path.join(base, fl) if isinstance(fl, str) else ""
            if os.path.isfile(path):
                if path not in cache:
                    cache[path] = declarations(path)
                if name in cache[path]:
                    return fl, path
        return None

    for where, e in premise_tables(t, ""):
        tp = e["tie_premise"]
        if not (isinstance(tp, list) and tp and all(isinstance(x, dict) for x in tp)):
            bad.append(f"{where}: `tie_premise` is not a non-empty list of tables"); continue
        for i, d in enumerate(tp):
            at = f"{where}: tie_premise[{i}]"
            counts[TP_KEY] = counts.get(TP_KEY, 0) + 1
            q = d.get("premise")
            if not (isinstance(q, str) and q.strip()):
                bad.append(f"{at}: names no `premise`"); continue
            stmts = {}
            for n in ("theorem", "converse", "needed", "at_values", "consistent"):
                th = d.get(n)
                if th is None:
                    continue
                got = tie_file_of(th, e) if isinstance(th, str) else None
                if got is None:
                    bad.append(f"{at}: `{n}` {th!r} is declared in no file of the entry's `tie`"); continue
                stmts[n] = theorem_ok(at, th, got[0], got[1], f"{n} ", None)
            st = stmts.get("theorem")
            if st is not None and not mentions(q, st):
                bad.append(f"{at}: the statement of `theorem` {d['theorem']} does not mention the premise {q}")
            st = stmts.get("needed")
            if st is not None and ("¬" not in st or mentions(q, st)):
                bad.append(f"{at}: the statement of `needed` {d['needed']} has no ¬ or mentions the premise {q}"
                           " (that the item does not follow without it)")
            st = stmts.get("consistent")
            if st is not None and not (mentions("Consistent", st) and "¬" not in st):
                bad.append(f"{at}: the statement of `consistent` {d['consistent']} does not state Consistent"
                           " (it mentions no Consistent, or negates)")
            st = stmts.get("at_values")
            if st is not None and (not (mentions("EntailsAtValues", st) or mentions("EntailsAtValuesΓc", st))
                                   or mentions(q, st)):
                bad.append(f"{at}: the statement of `at_values` {d['at_values']} states no EntailsAtValues, or"
                           f" mentions the premise {q}")
            st = stmts.get("converse")
            if st is not None and not ((mentions("Γ", st) or mentions("Γc", st)) and ("⊧" in st)):
                bad.append(f"{at}: the statement of `converse` {d['converse']} states no consequence of Γ or Γc")
            if d.get("in_gamma") is False:
                ts = e.get("tie")
                ts = ts if isinstance(ts, list) else [ts] if isinstance(ts, str) else []
                plain = re.compile(r"^theorem readsConfined_c : c\.readsConfined = false :=", re.M)
                if not any(isinstance(fl, str) and os.path.isfile(os.path.join(base, fl))
                           and plain.search(open(os.path.join(base, fl), encoding="utf-8").read()) for fl in ts):
                    bad.append(f"{at}: in_gamma = false, and no file of the entry's `tie` states"
                               " `readsConfined_c : c.readsConfined = false` (where the definition reads a confined"
                               " sort, Γc may hold the premise)")

    def tie_tables(node, where):
        if isinstance(node, dict):
            if TT_KEY in node:
                yield where, node
            for k, v in node.items():
                yield from tie_tables(v, f"{where} {k}" if where else k)
        elif isinstance(node, list):
            for i, v in enumerate(node):
                yield from tie_tables(v, f"{where}[{i}]")

    for where, e in tie_tables(t, ""):
        tt = e[TT_KEY]
        if not isinstance(tt, list):
            bad.append(f"{where}: `{TT_KEY}` is not a list"); continue
        why = e.get(AT_NONE_KEY, [])
        if not (isinstance(why, list) and all(isinstance(x, dict) and isinstance(x.get("theorem"), str) for x in why)):
            bad.append(f"{where}: `{AT_NONE_KEY}` is not a list of tables {{ theorem, reason }}"); why = []
        why = {x["theorem"]: x.get("reason") for x in why}
        at_none = set()
        for th in tt:
            got = tie_file_of(th, e) if isinstance(th, str) else None
            if got is None or len(cache[got[1]][th]) != 1:
                counts[TT_UNREAD] = counts.get(TT_UNREAD, 0) + 1
                continue  # a name declared in no file of `tie`, or twice: rest.py check reports it
            fl, path = got
            ns, stmt, var, svar = cache[path][th][0]
            at = f"{where}: {TT_KEY} {th}"
            if "AtNone" in fl or any("AtNone" in p for p in ns):
                bad.append(f"{at} is in a file or namespace named AtNone: never a row's evidence"); continue
            js = [j for j in JUDGEMENTS if reads(j, stmt)]
            vs = [j for j in TT_VALUES if reads(j, stmt)]
            ow = [j for j in TT_OWED if reads(j, stmt)]
            an = [j for j in AT_NONE if reads(j, stmt)] + sorted(set(AT_NONE_OVL.findall(stmt)))
            an = an if re.search(HP + r"\.none(?![\w'₀-₉!?])", stmt) and "¬" not in stmt else []
            if not (js or vs or ow or an):
                continue
            if path not in fixed or path not in named:
                src = strip_comments(open(path, encoding="utf-8").read())
                fixed[path] = re.findall(r"^[ \t]*(?:noncomputable\s+)?(?:abbrev|def)\s+(\S+)\s*:\s*" + SEMT + r"\b", src, re.M)
                named[path] = re.findall(r"^[ \t]*(?:noncomputable\s+)?(?:abbrev|def)\s+(\S+)\s*:\s*" + HP + r"\b", src, re.M)
            forall = every_h(stmt, var, fixed[path], svar) is not None
            if js or vs or ow:
                counts[TT_KEY if js else TT_WIDE] = counts.get(TT_KEY if js else TT_WIDE, 0) + 1
            if forall:
                continue
            if an and not js and not vs:
                # an owed fact stated, not negated, at HookParams.none: refused but with the entry's reason
                at_none.add(th)
                if isinstance(why.get(th), str) and why[th].strip():
                    counts[TT_AT_NONE] = counts.get(TT_AT_NONE, 0) + 1
                else:
                    bad.append(f"{at}: its statement applies {', '.join(an)} at HookParams.none and is not for every"
                               " H: an owed fact at the interpretation without parameter values is never a row's"
                               f" evidence, unless the entry's `{AT_NONE_KEY}` names it with the reason")
                continue
            if js:
                bad.append(f"{at}: its statement applies {', '.join(js)} and is not for every H (no name of type"
                           " HookParams it uses; not over every Semantics): a statement at one interpretation is"
                           " never a row's evidence")
            elif vs:
                bad.append(f"{at}: its statement applies {', '.join(vs)} and is not for every H: a value at one"
                           " interpretation is never a row's evidence (reader_tests)")
            elif "¬" in stmt or not (reads("HookParams", stmt) or any(mentions(h, stmt) for h in named[path])):
                # an owed fact stated, not negated, at one named H (the witness H of the class parameter
                # lemma) is not read for H; at a parsed definition with no H, or negated, it is
                bad.append(f"{at}: its statement applies {', '.join(ow)} and is not for every H (at a parsed"
                           " definition with no H, or negated at one interpretation): its for-every-H form is the"
                           " row's evidence, and a failure at one interpretation goes in reader_tests")
        for th in why:
            if th not in at_none:
                bad.append(f"{where}: `{AT_NONE_KEY}` names {th}, which is no name of `{TT_KEY}` stating an owed"
                           " fact at HookParams.none")
    return counts, bad, nomodel


def report(rows, base):
    counts, bad, nomodel = check(rows, base)
    tp = counts.pop(TP_KEY, 0)
    tt, tu, tw = counts.pop(TT_KEY, 0), counts.pop(TT_UNREAD, 0), counts.pop(TT_WIDE, 0)
    tn = counts.pop(TT_AT_NONE, 0)
    total = sum(counts.values())
    print(f"provenance: {total} derivations named" + (": " + ", ".join(f"{k} {v}" for k, v in sorted(counts.items())) if total else ""))
    if MR_SEEN:
        print(f"provenance: {len(MR_SEEN)} match_refuted table{'s' if len(MR_SEEN) > 1 else ''} (an owed"
              " MatchIndependent refuted for every H on a text whose reading is Consistent): "
              + "; ".join(f"{w} (fixture {x}, {th})" for w, x, th in MR_SEEN))
    if nomodel:
        print(f"provenance: {len(nomodel)} of form (r), a text without a model, one without a model with the reading's"
              " families, or a sentence against the reading: "
              + "; ".join(f"{w} (fixture {fx or 'none'}, {th})" for w, fx, th in nomodel))
    if tp:
        print(f"provenance: {tp} tie_premise table{'s' if tp > 1 else ''} (a sentence tied under a premise no sentence of the text is shown to state)")
    print(f"provenance: {tt} tie_theorems name{'s' if tt != 1 else ''} whose statement applies one of {', '.join(JUDGEMENTS)}"
          " (each for every H, in no AtNone file or namespace)"
          + f", {tw} more one of {', '.join(TT_VALUES + TT_OWED)} (each for every H, or an owed fact stated, not"
            f" negated, at one named H other than HookParams.none; {tn} at HookParams.none with the entry's reason)"
          + (f"; {tu} declared in no file of the entry's `tie`, or more than once, not read (rest.py check's)" if tu else ""))
    for b in bad[:40]:
        print(f"  {b}")
    if len(bad) > 40:
        print(f"  ... {len(bad) - 40} more")
    return bad


def self_test():
    d = tempfile.mkdtemp(prefix="provenance-", dir=os.path.join(K, ".lake"))
    lean = """namespace KCore.ProvT
-- theorem commented (H : HookParams) : True
/-- a docstring holding theorem nested (H : HookParams) -/
theorem good (H : HookParams) : ∀ y, ¬ Step (cH H) (XH H) y := sorry
theorem unused (H : HookParams) : Pre ⊧ φ := sorry
theorem atNoneOnly : Eval (c.withHooks HookParams.none) e none := sorry
theorem shape (hs : FnShape) (H : HookParams) : Pre H ⊧ φ := sorry
theorem pair : ∃ H₁ H₂ : HookParams, Eval (cH H₁) e v ∧ Eval (cH H₂) e w := sorry
theorem noModel (H : HookParams) : ¬ ∃ (M : Type) (_ : Inhabited M) (I : Interpretation Sym M), I ⊧ᴵP Pre H := sorry
theorem refuted (H : HookParams) : ¬ MatchIndependent (cH H) cl := sorry
theorem model (H : HookParams) : ∃ I : Interpretation KoreAML.Sym Elem, (I ⊧ᴵP (Γc (cH H) ∪ Γstep (cH H))) ∧
    (∀ x y : Config (cH H), Step (cH H) x y ↔ ¬ (I ⊧ᴵ (den x ⇒ ∼ den y))) ∧ I ⊧ᴵ φ := sorry
theorem modelInit (H : HookParams) : ∃ I, InitModel (cH H) N ar G I ∧ ∀ x y, Step (cH H) x y ↔ R I x y := sorry
theorem modelNoStep (H : HookParams) : ∃ I : Interpretation KoreAML.Sym Elem, I ⊧ᴵP (Γc (cH H)) ∧ I ⊧ᴵ φ := sorry
theorem against (H : HookParams) : ∀ (M : Type) (_ : Inhabited M) (I : Interpretation Sym M),
    I ⊧ᴵP Γ (cH H) → ¬ (I ⊧ᴵ (trS ax).pat) := sorry
theorem againstC (H : HookParams) : ∀ (M : Type) (_ : Inhabited M) (I : Interpretation Sym M),
    I ⊧ᴵP Γc (cH H) → ¬ (I ⊧ᴵ (trS ax).pat) := sorry
theorem againstFn (H : HookParams) (hf : FnHyp (cH H)) : ∀ (M : Type) (_ : Inhabited M) (I : Interpretation Sym M),
    I ⊧ᴵP Γ (cH H) → ¬ (I ⊧ᴵ (trS ax).pat) := sorry
theorem noModelFn (H : HookParams) (hf : FnHyp (cH H)) : ¬ ∃ (M : Type) (_ : Inhabited M) (I : Interpretation Sym M), I ⊧ᴵP Pre H := sorry
theorem refutedFn (H : HookParams) (hf : FnHyp (cH H)) : ¬ MatchIndependent (cH H) cl := sorry
theorem notFn (H : HookParams) : ¬ FnHyp (cH H) := sorry
theorem notFnImp (H : HookParams) : ¬ FnHyp (cH H) → ¬ MatchIndependent (cH H) cl := sorry
theorem consistent (H : HookParams) : Consistent (cH H) := sorry
theorem inconsistent (H : HookParams) : ¬ Consistent (cH H) := sorry
theorem noCons (H : HookParams) : ¬Consistent (cH H) := sorry
theorem fromS (H : HookParams) {M : Type} {I : Interpretation Sym M}
    (hI : I ⊧ᴵP TiePair.Texts [(trS ax).pat] ∪ ΓSig (cH H)) : ∀ m, P I m := sorry
noncomputable def PreS (H : HookParams) : Premises Sym :=
  TiePair.Texts [(trS ax).pat] ∪ ΓSig (cH H)

noncomputable def PreD (H : HookParams) : Premises Sym :=
  TiePair.Texts [(trS ax).pat] ∪ ΓSig (cH H) ∪ ΓDomains (cH H)

theorem fromNamed (H : HookParams) {M : Type} {I : Interpretation Sym M} (hI : I ⊧ᴵP PreS H) : ∀ m, P I m := sorry
theorem fromDom (H : HookParams) {M : Type} {I : Interpretation Sym M} (hI : I ⊧ᴵP PreD H) : ∀ m, P I m := sorry
theorem fromGamma (H : HookParams) {M : Type} {I : Interpretation Sym M}
    (hI : I ⊧ᴵP TiePair.Texts [(trS ax).pat] ∪ ΓSig (cH H) ∪ Γ (cH H)) : ∀ m, P I m := sorry
theorem fromFn (H : HookParams) (hf : FnHyp (cH H)) {M : Type} {I : Interpretation Sym M}
    (hI : I ⊧ᴵP TiePair.Texts [(trS ax).pat] ∪ ΓSig (cH H)) : ∀ m, P I m := sorry
theorem fromOpaque (H : HookParams) {M : Type} {I : Interpretation Sym M} (hI : I ⊧ᴵP Pre H) : ∀ m, P I m := sorry
theorem matchPos (H : HookParams) : MatchIndependent (cH H) cl := sorry
theorem refutedImp (H : HookParams) : ¬ MatchIndependent (cH H) cl → ¬ MatchIndependent (cH H) cl' := sorry
theorem refutedFixed : ¬ MatchIndependent cFix cl := sorry
theorem consistentHyp (H : HookParams) (h : OpenDecided (cH H)) : Consistent (cH H) := sorry
theorem overSem (c : Semantics) (i : Int) : c.sortOf (int i) = some Srt.int := sorry
theorem overSemImpl {c : Semantics} (hs : c.shapesOK = true) : ∀ f ∈ fs, ∃ v, hook f vs = some (some v) := sorry
theorem atConst (c : Semantics) : (c.withHooks (constH v)).sortOf x = some s := sorry
theorem atFixed (c : Semantics) : Γ c φ ∧ Γ cFix ψ := sorry
theorem atFixedSem : cDef.sem.sortOf x = some s := sorry
theorem semUnused (c : Semantics) : Γ cFix ψ := sorry
theorem noSem : ∀ f ∈ fs, ∀ vs : List GroundTerm, silent f vs = false := sorry
theorem readsFixed : ∀ f ∈ fs, silent f vs = false ∧ cFix.sortOf x = some s := sorry
theorem readsAnon : silentKey f = false ∧ Γ cX φ := sorry
theorem readsTheory : Pre ⊧ φ := sorry
theorem keyPred : ∀ f ∈ keys, ∀ vs : List GroundTerm, silent f vs = true := sorry
theorem keyRegion (p e b : Nat) : hook floatSqrt [fv p e b] = some none ↔ p < 2 := sorry
theorem keyCovered (c : Semantics) (H : HookParams) (hs : (c.withHooks H).shapesOK = true) {vs : List GroundTerm} :
    ∃ a, vs = [a] ∧ (c.withHooks H).hookRes floatAdd vs = some none := sorry
theorem shadows (cFix : Semantics) (i : Int) : cFix.sortOf (int i) = some Srt.int := sorry
noncomputable def cFix : Semantics := default
section S
variable (H : HookParams)
theorem viaVar : Eval (cH H) e v := sorry
end S
theorem closedW1 (H : HookParams) : ∀ it ∈ ruleItems (cH H), ∃ ad ∈ ruleText,
    TiePair.Texts ((trS ad).pat :: [boolClosed (cH H)]) ∪ ΓSig (cH H) ⊧ it.pat := sorry
theorem notWithout (H : HookParams) : ¬ ∀ it ∈ ruleItems (cH H), ∃ ad ∈ ruleText,
    TiePair.Texts [(trS ad).pat] ∪ ΓSig (cH H) ⊧ it.pat := sorry
theorem atVal (H : HookParams) : EntailsAtValues (cH H) U.ax157 (trS U.ax157).pat := sorry
theorem atValCl (H : HookParams) (h : boolClosed (cH H) = boolClosed (cH H)) :
    EntailsAtValues (cH H) U.ax157 (trS U.ax157).pat := sorry
theorem conv (H : HookParams) : Γ (cH H) ⊧ (trS U.ax157).pat := sorry
theorem convFixed : Γ cFix ⊧ (trS U.ax157).pat := sorry
theorem notWithCl (H : HookParams) : ¬ ∀ it ∈ ruleItems (cH H), TiePair.Texts [boolClosed (cH H)] ⊧ it.pat := sorry
theorem stepAtC : Step cFix x y := sorry
theorem stepByAtC : StepBy cFix r σ x y := sorry
theorem stepByH (H : HookParams) : StepBy (cH H) r σ x y := sorry
theorem famExAtC (y : Config cFix) : Γc cFix ⊧ (den cFix y.val ⇒ famEx cFix r σ) := sorry
theorem famExH (H : HookParams) (y : Config (cH H)) : Γc (cH H) ⊧ (den (cH H) y.val ⇒ famEx (cH H) r σ) := sorry
theorem gammaAtNone : ∀ (M : Type) (_ : Inhabited M) (I : Interpretation Sym M),
    I ⊧ᴵP Γ (cH HookParams.none) → ¬ (I ⊧ᴵ (trS ax).pat) := sorry
theorem gammaCAtC : ¬ ((Γc cFix ∪ Γstep cFix) ⊧ (den cFix x ⇒ KoreAML.sNext (den cFix y))) := sorry
theorem hypAtNamed : ¬ OvlFnHyp57 HookParams.none ∧ Consistent (cH HookParams.none) := sorry
theorem stepAtSem : Step defn.sem x y := sorry
theorem evalQual : KCore.Eval c e v := sorry
theorem accountAtC : cFix.coreOK = true := sorry
def Hwit : HookParams := default
theorem fnAtC : FnHyp cFix := sorry
theorem fnH (H : HookParams) : FnHyp (cH H) ∧ OpenDecided (cH H) := sorry
theorem fnAtWit : FnHyp (cH Hwit) ∧ Consistent (cH Hwit) := sorry
theorem fnAtNone : FnHyp (cH HookParams.none) ∧ Consistent (cH HookParams.none) := sorry
theorem ovlAtNone : OvlFnTotal (cH HookParams.none) o := sorry
theorem paramsAtNone : ParamsTotal c tp KCore.HookParams.none := sorry
theorem consAtNone : Consistent (cH HookParams.none) := sorry
theorem owedFalseAtC : ¬ cl.CondDecided cFix := sorry
theorem owedFalseAtNamed : ¬ FnHyp (cH HookParams.none) := sorry
theorem notSoundAtC : ¬ SoundC cFix := sorry
theorem valAtNamed : (cFix.withHooks Hwit).paramVal f vs = some v ∧
    hookResWith tbl (cFix.withHooks Hwit) f vs = some none := sorry
section SV
variable {c : Semantics} (hr : c.rules = [])
theorem stepSecVar (x y : Config c) : Step c x y ↔ Step c x y := sorry
end SV
mutual
  def mA : Nat → Nat
    | 0 => 0
    | n + 1 => mB n
  def mB : Nat → Nat
    | 0 => 0
    | n + 1 => mA n
end
theorem afterMutual (H : HookParams) : Step (cH H) x y := sorry
namespace AtNone
theorem hidden (H : HookParams) : Eval (cH H) e v := sorry
theorem hiddenRefuted (H : HookParams) : ¬ MatchIndependent (cH H) cl := sorry
theorem hiddenModel (H : HookParams) : ∃ I, InitModel (cH H) N ar G I ∧ ∀ x y, Step (cH H) x y ↔ R I x y := sorry
end AtNone
end KCore.ProvT
"""
    open(os.path.join(d, "T.lean"), "w").write(lean)
    open(os.path.join(d, "AtNoneT.lean"), "w").write("theorem KCore.q (H : HookParams) : Eval (cH H) e v := sorry\n")
    open(os.path.join(d, "hand.txt"), "w").write("step 1\n")
    f = os.path.relpath(os.path.join(d, "T.lean"), K)
    cases = [  # (derived table, the failure expected, or None)
        ({"form": "a", "kind": "through the reading", "family": "Γstep", "sentences": [155], "theorem": "KCore.ProvT.good", "file": f}, None),
        ({"form": "a", "kind": "from sentences", "sentences": [211], "theorem": "KCore.ProvT.viaVar", "file": f}, None),
        ({"form": "c", "theorem": "KCore.ProvT.pair", "file": f}, None),
        ({"form": "b", "derivation": os.path.relpath(os.path.join(d, "hand.txt"), K)}, None),
        ({"kind": "from sentences", "sentences": [1], "theorem": "KCore.ProvT.good", "file": f}, "carries no form"),
        ({"form": "a", "kind": "by eye", "sentences": [1], "theorem": "KCore.ProvT.good", "file": f}, "not 'from sentences'"),
        ({"form": "a", "kind": "through the reading", "sentences": [1], "theorem": "KCore.ProvT.good", "file": f}, "names no family"),
        ({"form": "a", "kind": "from sentences", "theorem": "KCore.ProvT.good", "file": f}, "without `sentences`"),
        ({"form": "a", "kind": "from sentences", "sentences": [1], "theorem": "KCore.ProvT.unused", "file": f}, "not for every H"),
        ({"form": "a", "kind": "from sentences", "sentences": [1], "theorem": "KCore.ProvT.atNoneOnly", "file": f}, "not for every H"),
        ({"form": "a", "kind": "from sentences", "sentences": [1], "theorem": "KCore.ProvT.shape", "file": f}, "under FnShape"),
        ({"form": "a", "kind": "from sentences", "sentences": [1], "theorem": "KCore.ProvT.AtNone.hidden", "file": f}, "namespace named AtNone"),
        ({"form": "c", "theorem": "KCore.q", "file": os.path.relpath(os.path.join(d, "AtNoneT.lean"), K)}, "named AtNone"),
        ({"form": "c", "theorem": "KCore.ProvT.commented", "file": f}, "0 theorems named"),
        ({"form": "c", "theorem": "KCore.ProvT.nested", "file": f}, "0 theorems named"),
        ({"form": "b", "derivation": "no/such/file"}, "without an existing `derivation`"),
        ({"form": "r", "sentences": [216, 217, 344], "family": "ΓDomains", "theorem": "KCore.ProvT.noModel", "file": f,
          "owed_refuted": "KCore.ProvT.refuted"}, None),
        ({"form": "r", "kind": "through the reading", "sentences": [344], "family": "ΓCons", "theorem": "KCore.ProvT.noModel", "file": f}, None),
        ({"form": "r", "sentences": [344], "theorem": "KCore.ProvT.noModel", "file": f}, "form (r) names no family"),
        ({"form": "r", "family": "ΓCons", "theorem": "KCore.ProvT.noModel", "file": f}, "form (r) without `sentences`"),
        ({"form": "r", "kind": "from sentences", "sentences": [344], "family": "ΓCons", "theorem": "KCore.ProvT.noModel", "file": f}, "form (r) with kind"),
        ({"form": "r", "sentences": [344], "family": "ΓCons"}, "form (r) names no theorem"),
        ({"form": "r", "sentences": [344], "family": "ΓCons", "theorem": "KCore.ProvT.unused", "file": f}, "not for every H"),
        ({"form": "r", "sentences": [344], "family": "ΓCons", "theorem": "KCore.ProvT.noModel", "file": f,
          "owed_refuted": "KCore.ProvT.unused"}, "statement of owed_refuted"),
        ({"form": "r", "sentences": [344], "family": "ΓCons", "theorem": "KCore.ProvT.noModel", "file": f,
          "owed_refuted": "KCore.ProvT.missing"}, "0 theorems named KCore.ProvT.missing"),
        ({"form": "a", "kind": "from sentences", "sentences": [1], "theorem": "KCore.ProvT.good", "file": f,
          "owed_refuted": "KCore.ProvT.refuted"}, "`owed_refuted` on form (a)"),
        ({"form": "a", "kind": "in a model", "sentences": [281, 283], "theorem": "KCore.ProvT.model", "file": f}, None),
        ({"form": "a", "kind": "in a model", "sentences": [93], "theorem": "KCore.ProvT.modelInit", "file": f}, None),
        ({"form": "a", "kind": "in a model", "sentences": [93], "theorem": "KCore.ProvT.modelNoStep", "file": f},
         "states no interpretation satisfying"),
        ({"form": "a", "kind": "in a model", "sentences": [93], "theorem": "KCore.ProvT.good", "file": f},
         "states no interpretation satisfying"),
        ({"form": "a", "kind": "in a model", "theorem": "KCore.ProvT.model", "file": f}, "without `sentences`"),
        ({"form": "a", "kind": "in a model", "sentences": [1], "theorem": "KCore.ProvT.AtNone.hiddenModel", "file": f},
         "namespace named AtNone"),
        ({"form": "c", "kind": "in a model", "theorem": "KCore.ProvT.pair", "file": f}, "kinds are forms (a) and (r)'s"),
    ]
    ag = {"form": "r", "kind": "sentence against the reading", "sentences": [78, 86, 142], "family": "ΓDomains",
          "theorem": "KCore.ProvT.against", "file": f, "consistent": "KCore.ProvT.consistent",
          "owed_statement": "no model of sentences 78, 86, 142 and the families named, with no other item of Γ"}
    agw = lambda **kw: {k: v for k, v in dict(ag, **kw).items() if v is not None}
    tie = {"tie": [f], "tie_theorems": ["KCore.ProvT.consistent"]}
    cases += [  # kind "sentence against the reading" (third item: fields of the entry beside `derived`)
        (agw(), None),
        (agw(), None, tie),
        (agw(owed_refuted="KCore.ProvT.refuted"), None),
        (agw(family=None), "form (r) names no family"),
        (agw(consistent=None), "names no `consistent`"),
        (agw(owed_statement=None), "names no `owed_statement`"),
        (agw(consistent="KCore.ProvT.inconsistent"), "does not state Consistent"),
        (agw(consistent="KCore.ProvT.missing"), "0 theorems named KCore.ProvT.missing"),
        (agw(theorem="KCore.ProvT.noModel"), "states no refutation against Γ"),
        (agw(theorem="KCore.ProvT.againstC", family="ΓDomains, Γcl"), None),
        (agw(theorem="KCore.ProvT.againstC"), "names Γcl in `family`"),
        (agw(theorem="KCore.ProvT.againstC", family="ΓDomains, Γclosed"), "names Γcl in `family`"),
        (agw(theorem="KCore.ProvT.againstFn"), "mentions FnHyp"),
        (agw(owed_refuted="KCore.ProvT.refutedFn"), "statement of owed_refuted KCore.ProvT.refutedFn mentions FnHyp"),
        ({"form": "r", "sentences": [344], "family": "ΓCons", "theorem": "KCore.ProvT.noModelFn", "file": f}, "mentions FnHyp"),
        ({"form": "r", "sentences": [344], "family": "ΓCons", "theorem": "KCore.ProvT.noModel", "file": f,
          "owed_refuted": "KCore.ProvT.notFn"}, None),
        ({"form": "r", "sentences": [344], "family": "ΓCons", "theorem": "KCore.ProvT.noModel", "file": f,
          "owed_refuted": "KCore.ProvT.notFnImp"}, "mentions FnHyp"),
        (agw(), "claims the reading inconsistent", {"tie": [f], "tie_theorems": ["KCore.ProvT.inconsistent"]}),
        (agw(), "claims the reading inconsistent", {"tie": [f], "tie_theorems": ["KCore.ProvT.noCons"]}),
        ({"form": "r", "sentences": [344], "family": "ΓCons", "theorem": "KCore.ProvT.noModel", "file": f,
          "consistent": "KCore.ProvT.consistent"}, "`consistent` on form (r)"),
        ({"form": "r", "kind": "through the reading", "sentences": [344], "family": "ΓCons", "theorem": "KCore.ProvT.noModel",
          "file": f, "owed_statement": "x"}, "`owed_statement` on form (r) kind"),
    ]
    fm = {"form": "r", "kind": "with the reading's families", "sentences": [207, 80], "family": "ΓDomains",
          "theorem": "KCore.ProvT.noModel", "file": f, "inconsistent": "KCore.ProvT.inconsistent"}
    fmw = lambda **kw: {k: v for k, v in dict(fm, **kw).items() if v is not None}
    cases += [  # kind "with the reading's families"
        (fm, None),
        (fmw(inconsistent="KCore.ProvT.noCons", owed_refuted="KCore.ProvT.notFn"), None),
        (fmw(from_sentences="KCore.ProvT.fromS"), None),
        (fmw(from_sentences="KCore.ProvT.fromNamed"), None),
        (fmw(inconsistent=None), "names no `inconsistent`"),
        (fmw(inconsistent="KCore.ProvT.consistent"), "does not state ¬ Consistent"),
        (fmw(inconsistent="KCore.ProvT.missing"), "0 theorems named KCore.ProvT.missing"),
        (fmw(family=None), "form (r) names no family"),
        (fmw(from_sentences="KCore.ProvT.fromDom"), "reads ΓDomains"),
        (fmw(from_sentences="KCore.ProvT.fromGamma"), "reads Γ:"),
        (fmw(from_sentences="KCore.ProvT.fromOpaque"), "is over no premise set of the sentences"),
        (fmw(from_sentences="KCore.ProvT.fromFn"), "mentions FnHyp"),
        (fmw(consistent="KCore.ProvT.consistent"), "`consistent` on form (r) kind"),
        ({"form": "r", "sentences": [344], "family": "ΓCons", "theorem": "KCore.ProvT.noModel", "file": f,
          "inconsistent": "KCore.ProvT.inconsistent"}, "`inconsistent` on form (r)"),
        (agw(from_sentences="KCore.ProvT.fromS"), "`from_sentences` on form (r) kind"),
    ]
    mrt = {"fixture": "e3-eq-exists-ml-in-or-int", "owed_refuted": "KCore.ProvT.refuted",
           "consistent": "KCore.ProvT.consistent", "file": f}
    mrw = lambda **kw: {MR_KEY: {k: v for k, v in dict(mrt, **kw).items() if v is not None}}
    mrg = cases[0][0]
    cases += [  # a match_refuted table (third item: the entry's fields)
        (mrg, None, mrw()),
        (mrg, None, {MR_KEY: [mrt, dict(mrt, fixture="e3-eq-exists-ml-in-or")]}),
        (mrg, "cases[0]: match_refuted: the statement of consistent KCore.ProvT.inconsistent is not Consistent",
         {"cases": [{"case": "n", "status": "supported", "derived": [mrg], **mrw(consistent="KCore.ProvT.inconsistent")}]}),
        (mrg, "match_refuted[1]: the statement of owed_refuted KCore.ProvT.notFn is not ¬ MatchIndependent",
         {MR_KEY: [mrt, dict(mrt, owed_refuted="KCore.ProvT.notFn")]}),
        (mrg, "the statement of owed_refuted KCore.ProvT.matchPos is not ¬ MatchIndependent",
         mrw(owed_refuted="KCore.ProvT.matchPos")),
        (mrg, "the statement of owed_refuted KCore.ProvT.refutedFn has a hypothesis", mrw(owed_refuted="KCore.ProvT.refutedFn")),
        (mrg, "the statement of owed_refuted KCore.ProvT.notFnImp is not ¬ MatchIndependent",
         mrw(owed_refuted="KCore.ProvT.notFnImp")),
        (mrg, "the statement of owed_refuted KCore.ProvT.refutedImp has a hypothesis", mrw(owed_refuted="KCore.ProvT.refutedImp")),
        (mrg, "the statement of owed_refuted KCore.ProvT.refutedFixed is not for every H",
         mrw(owed_refuted="KCore.ProvT.refutedFixed")),
        (mrg, "KCore.ProvT.AtNone.hiddenRefuted is in a namespace named AtNone",
         mrw(owed_refuted="KCore.ProvT.AtNone.hiddenRefuted")),
        (mrg, "0 theorems named KCore.ProvT.missing", mrw(owed_refuted="KCore.ProvT.missing")),
        (mrg, "the statement of consistent KCore.ProvT.noCons is not Consistent", mrw(consistent="KCore.ProvT.noCons")),
        (mrg, "the statement of consistent KCore.ProvT.consistentHyp has a hypothesis",
         mrw(consistent="KCore.ProvT.consistentHyp")),
        (mrg, "the statement of consistent KCore.ProvT.refuted is not Consistent", mrw(consistent="KCore.ProvT.refuted")),
        (mrg, "match_refuted: names no `consistent`", mrw(consistent=None)),
        (mrg, "match_refuted: no file None", mrw(file=None)),
        (mrg, "match_refuted: beside tie_theorems KCore.ProvT.inconsistent, which claims the reading inconsistent",
         dict(mrw(), tie=[f], tie_theorems=["KCore.ProvT.inconsistent"])),
        (mrg, "`match_refuted` is not a table or a non-empty list of tables", {MR_KEY: []}),
        (mrg, "`match_refuted` is not a table or a non-empty list of tables", {MR_KEY: "x"}),
    ]
    hk = ("E6", "hook:K.x:Lblx")
    pr = {"form": "a", "kind": "through the reading", "family": "ΓDomains", "sentences": [], "theorem": "KCore.ProvT.good", "file": f}
    cases += [  # a supported hook row's prose value (fourth item: the list and key of the row)
        (pr, None, {}, hk),
        (pr, "without `sentences`", {}),
        (pr, "cases[0]: derived[0]: form (a) without `sentences`", {"cases": [{"case": "n", "status": "supported", "derived": [pr]}]}, hk),
        (dict(pr, kind="from sentences"), "without `sentences`", {}, hk),
        (pr, "without `sentences`", {"status": "parameter"}, hk),
    ]
    open(os.path.join(d, "R.lean"), "w").write("namespace KCore.ProvR\ntheorem readsConfined_c : c.readsConfined = false := sorry\n"
                                               "end KCore.ProvR\n")
    fr = os.path.relpath(os.path.join(d, "R.lean"), K)
    tpok = {"sentences": [157], "premise": "boolClosed", "in_gamma": False, "ground": "g",
            "theorem": "KCore.ProvT.closedW1", "converse": "KCore.ProvT.conv", "needed": "KCore.ProvT.notWithout",
            "at_values": "KCore.ProvT.atVal", "consistent": "KCore.ProvT.consistent"}
    tpw = lambda **kw: {"tie": [f, fr], "tie_premise": [{k: v for k, v in dict(tpok, **kw).items() if v is not None}]}
    good = cases[0][0]
    cases += [  # a tie_premise table (third item: the entry's fields)
        (good, None, tpw()),
        (good, None, tpw(in_gamma=True, needed=None)),
        (good, None, dict(tpw(in_gamma=True), tie=[f])),
        (good, "no file of the entry's `tie` states `readsConfined_c", dict(tpw(), tie=[f])),
        (good, "does not mention the premise boolClosed", tpw(theorem="KCore.ProvT.conv")),
        (good, "the statement of `needed` KCore.ProvT.closedW1 has no ¬", tpw(needed="KCore.ProvT.closedW1")),
        (good, "the statement of `needed` KCore.ProvT.notWithCl has no ¬ or mentions the premise boolClosed",
         tpw(needed="KCore.ProvT.notWithCl")),
        (good, "the statement of `consistent` KCore.ProvT.inconsistent does not state Consistent",
         tpw(consistent="KCore.ProvT.inconsistent")),
        (good, "states no EntailsAtValues, or mentions the premise", tpw(at_values="KCore.ProvT.atValCl")),
        (good, "states no EntailsAtValues, or mentions the premise", tpw(at_values="KCore.ProvT.conv")),
        (good, "states no consequence of Γ or Γc", tpw(converse="KCore.ProvT.atVal")),
        (good, "is declared in no file of the entry's `tie`", tpw(converse="KCore.ProvT.missing")),
        (good, "the statement of converse KCore.ProvT.convFixed is not for every H", tpw(converse="KCore.ProvT.convFixed")),
        (good, "names no `premise`", tpw(premise=None)),
        (good, "`tie_premise` is not a non-empty list of tables", {"tie_premise": []}),
    ]
    sa = lambda th: {"form": "a", "kind": "from sentences", "sentences": [1], "theorem": f"KCore.ProvT.{th}", "file": f}
    cases += [  # statements for every H without a HookParams name
        (sa("overSem"), None),
        (sa("overSemImpl"), None),
        (sa("noSem"), None),
        (sa("atConst"), "not for every H"),
        (sa("atFixed"), "not for every H"),
        (sa("atFixedSem"), "not for every H"),
        (sa("semUnused"), "not for every H"),
        (sa("readsFixed"), "not for every H"),
        (sa("readsAnon"), "not for every H"),
        (sa("readsTheory"), "not for every H"),
        (sa("shadows"), None),
        (pr, None, {"silent_statement": [{"theorem": "KCore.ProvT.noSem", "file": f}]}, hk),
        (pr, None, {"silent_statement": [{"theorem": "KCore.ProvT.good", "file": f}]}, hk),
        (pr, "silent_statement[0]: the statement of KCore.ProvT.atFixed is not for every H",
         {"silent_statement": [{"theorem": "KCore.ProvT.atFixed", "file": f}]}, hk),
        (pr, "silent_statement[0]: 0 theorems named", {"silent_statement": [{"theorem": "KCore.ProvT.missing", "file": f}]}, hk),
        (pr, "not a non-empty list", {"silent_statement": []}, hk),
        (sa("good"), "no supported E6 hook: row", {"silent_statement": [{"theorem": "KCore.ProvT.noSem", "file": f}]}),
    ]
    kh = ("E6", "hook:FLOAT.add:Lblx")                   # a key's hook row
    ksym = ("E6", "symbol:FLOAT:" + KEY_KORE["floatSqrt"])  # a key's row without a registry hook
    cases += [  # the row of a key of silentTable cites a theorem that states its region
        (pr, "cites no region", {"silent_statement": [{"theorem": "KCore.ProvT.keyPred", "file": f}]}, kh),
        (pr, None, {"silent_statement": [{"theorem": "KCore.ProvT.keyPred", "file": f},
                                         {"theorem": "KCore.ProvT.keyRegion", "file": f}]}, kh),
        (pr, None, {"silent_statement": [{"theorem": "KCore.ProvT.keyCovered", "file": f}]}, kh),
        (pr, "has no `silent_statement`", {}, kh),
        (sa("good"), None, {"silent_statement": [{"theorem": "KCore.ProvT.keyRegion", "file": f}]}, ksym),
        (sa("good"), "cites no region", {"silent_statement": [{"theorem": "KCore.ProvT.keyPred", "file": f}]}, ksym),
        (sa("good"), "has no `silent_statement`", {}, ksym),
        (sa("good"), "no supported E6 hook: row", {"silent_statement": [{"theorem": "KCore.ProvT.keyRegion", "file": f}]},
         ("E6", "symbol:FLOAT:Lblx")),
    ]
    tt = lambda *ns: {"tie": [f], "tie_theorems": [f"KCore.ProvT.{n}" for n in ns]}
    cases += [  # tie_theorems: a statement applying Step, Eval, EvalTerm or Holds is for every H, in no AtNone
        (good, None, tt("good", "viaVar", "consistent", "accountAtC", "stepSecVar", "afterMutual", "missing")),
        (good, "tie_theorems KCore.ProvT.stepAtC: its statement applies Step and is not for every H", tt("good", "stepAtC")),
        (good, "tie_theorems KCore.ProvT.stepAtSem: its statement applies Step and is not for every H", tt("stepAtSem")),
        (good, "tie_theorems KCore.ProvT.evalQual: its statement applies Eval and is not for every H", tt("evalQual")),
        (good, "tie_theorems KCore.ProvT.atNoneOnly: its statement applies Eval and is not for every H", tt("atNoneOnly")),
        (good, "tie_theorems KCore.ProvT.AtNone.hidden is in a file or namespace named AtNone", tt("AtNone.hidden")),
        (good, "cases[0]: tie_theorems KCore.ProvT.stepAtC: its statement applies Step",
         {"cases": [{"case": "n", "status": "supported", "derived": [good], **tt("stepAtC")}]}),
        (good, "`tie_theorems` is not a list", {"tie": [f], "tie_theorems": "KCore.ProvT.good"}),
        # the heads StepBy, famEx, Γ, Γc: at a parsed definition or at one named H, refused; for every H, read
        (good, None, tt("stepByH", "famExH", "conv", "against", "hypAtNamed")),
        (good, "tie_theorems KCore.ProvT.stepByAtC: its statement applies StepBy and is not for every H",
         tt("stepByAtC")),
        (good, "tie_theorems KCore.ProvT.famExAtC: its statement applies famEx, Γc and is not for every H",
         tt("famExAtC")),
        (good, "tie_theorems KCore.ProvT.gammaAtNone: its statement applies Γ and is not for every H",
         tt("good", "gammaAtNone")),
        (good, "tie_theorems KCore.ProvT.convFixed: its statement applies Γ and is not for every H", tt("convFixed")),
        (good, "tie_theorems KCore.ProvT.gammaCAtC: its statement applies Γc and is not for every H",
         tt("gammaCAtC")),
        (good, "cases[0]: tie_theorems KCore.ProvT.gammaAtNone: its statement applies Γ",
         {"cases": [{"case": "n", "status": "supported", "derived": [good], **tt("gammaAtNone")}]}),
        (sa("stepSecVar"), None),
        (sa("afterMutual"), None),
        # a value the interpretation gives (paramVal, hookRes, hookResWith) and an owed fact or SoundC: for
        # every H, read; an owed fact stated, not negated, at one named H (the witness H), not read for H;
        # at a parsed definition with no H, negated at one interpretation, or a value at one H, refused
        (good, None, tt("fnH", "fnAtWit", "keyCovered", "refuted", "notFn")),
        (good, "tie_theorems KCore.ProvT.fnAtC: its statement applies FnHyp and is not for every H", tt("fnAtC")),
        (good, "tie_theorems KCore.ProvT.owedFalseAtC: its statement applies CondDecided and is not for every H",
         tt("good", "owedFalseAtC")),
        (good, "tie_theorems KCore.ProvT.owedFalseAtNamed: its statement applies FnHyp and is not for every H",
         tt("owedFalseAtNamed")),
        (good, "tie_theorems KCore.ProvT.notSoundAtC: its statement applies SoundC and is not for every H",
         tt("notSoundAtC")),
        (good, "tie_theorems KCore.ProvT.valAtNamed: its statement applies paramVal, hookResWith and is not for every H:"
               " a value at one interpretation", tt("valAtNamed")),
        # an owed fact stated, not negated, at HookParams.none (GATE-DONE F6): refused but with the entry's
        # reason; at the witness H (fnAtWit, above) and negated at none (owedFalseAtNamed, above) as before;
        # a statement at none of no owed fact (Consistent) is not read
        (good, "tie_theorems KCore.ProvT.fnAtNone: its statement applies FnHyp at HookParams.none", tt("fnAtNone")),
        (good, "tie_theorems KCore.ProvT.ovlAtNone: its statement applies OvlFnTotal at HookParams.none",
         tt("good", "ovlAtNone")),
        (good, "tie_theorems KCore.ProvT.paramsAtNone: its statement applies ParamsTotal at HookParams.none",
         tt("paramsAtNone", "fnAtWit")),
        (good, None, dict(tt("fnAtNone", "fnH"), at_none_reason=[{"theorem": "KCore.ProvT.fnAtNone", "reason": "the row's statement is at none"}])),
        (good, "tie_theorems KCore.ProvT.fnAtNone: its statement applies FnHyp at HookParams.none",
         dict(tt("fnAtNone"), at_none_reason=[{"theorem": "KCore.ProvT.fnAtNone", "reason": " "}])),
        (good, "`at_none_reason` names KCore.ProvT.fnAtWit, which is no name of `tie_theorems` stating an owed fact",
         dict(tt("fnAtWit"), at_none_reason=[{"theorem": "KCore.ProvT.fnAtWit", "reason": "a witness"}])),
        (good, "`at_none_reason` is not a list of tables", dict(tt("fnH"), at_none_reason="none")),
        (good, None, tt("consAtNone", "fnAtWit")),
    ]
    # a table's `fixture` (fixtures of test/constructs/fixtures, read by name; the text by its Source in S.kore)
    sk = os.path.relpath(os.path.join(d, "S.kore"), K)
    src = "Source(kcore-spec/test/constructs/fixtures/e3-ml-eq-rhs-or-total/e3-ml-eq-rhs-or-total.k)"
    open(os.path.join(d, "S.kore"), "w").write(
        f"[org'Stop'kframework'Stop'attributes'Stop'Source{{}}(\"{src}\")]\nmodule M\n"
        "  axiom{R} \\top{R}() []\n  axiom{R} \\top{R}() []\n\n  axiom{R} \\top{R}() []\nendmodule []\n")
    open(os.path.join(d, "F.lean"), "w").write(
        'namespace KCore.ProvF\n-- kore_term k0 from "f2-examples/c3-anywhere-ctor.kompile.kore"\n'
        'kore_term kore from "f2-examples/e5-ovl-fun.kompile.kore"\n'
        "theorem lit (H : HookParams) : Eval (cH H) e v := sorry\n"
        "theorem noModel (H : HookParams) : ¬ ∃ (M : Type) (_ : Inhabited M) (I : Interpretation Sym M), I ⊧ᴵP Pre H := sorry\n"
        "end KCore.ProvF\n")
    open(os.path.join(d, "G.lean"), "w").write(
        f'namespace KCore.ProvG\ndefinition_of defn from "{sk}"\n'
        "theorem src (H : HookParams) : Eval (cH H) e v := sorry\nend KCore.ProvG\n")
    ff, fg = (os.path.relpath(os.path.join(d, x), K) for x in ("F.lean", "G.lean"))
    fa = lambda fx, ss, th="KCore.ProvF.lit", fl=ff: {"form": "a", "kind": "from sentences", "sentences": ss,
                                                     "theorem": th, "file": fl, "fixture": fx}
    own = {"fixture": "c3-anywhere-ctor"}
    cases += [
        (fa("e5-ovl-fun", [1, 2]), None, own),
        (fa("e5-ovl-fun", [1]), None),
        (fa("e3-ml-eq-rhs-or-total", [1, 3], "KCore.ProvG.src", fg), None, own),
        (fa("e3-ml-eq-rhs-or-total", [3, 4], "KCore.ProvG.src", fg), "sentence 4 is no axiom of", own),
        (fa("e5-ovl-fun", [1, 100000]), "sentence 100000 is no axiom of f2-examples/e5-ovl-fun.kompile.kore", own),
        (fa("c3-anywhere-ctor", [1]), "reads no text of it"),
        (fa("e5-ovl-fun", [1], "KCore.ProvG.src", fg), "reads no text of it", own),
        (fa("c3-anywhere-ctor", [1]), "is the entry's own fixture", own),
        (fa("no-such-fixture", [1]), "names no directory of test/constructs/fixtures", own),
        (fa("../constructs", [1]), "names no directory of test/constructs/fixtures", own),
        ({"form": "c", "theorem": "KCore.ProvT.pair", "file": f, "fixture": "e5-ovl-fun"},
         "`fixture` on a table without `file` and non-empty `sentences`", own),
        ({"form": "r", "sentences": [105], "family": "ΓCons", "theorem": "KCore.ProvF.noModel", "file": ff,
          "fixture": "e5-ovl-fun"}, None, own),
    ]
    ok = True
    val = lambda v: (("true" if v else "false") if isinstance(v, bool) else
                     json.dumps(v, ensure_ascii=False) if isinstance(v, str) else
                     f"{v!r}" if not isinstance(v, (list, dict)) else
                     "[" + ", ".join(val(x) for x in v) + "]" if isinstance(v, list) else
                     "{ " + ", ".join(f"{k} = {val(x)}" for k, x in v.items()) + " }")
    for i, (dt, want, *more) in enumerate(cases):
        rp = os.path.join(d, f"rows{i}.toml")
        fields = dict(more[0]) if more else {}
        st = fields.pop("status", "supported")
        lst, key = more[1] if len(more) > 1 else ("E2", "row")
        extra = "".join(f", {k} = {val(v)}" for k, v in fields.items())
        with open(rp, "w") as o:
            o.write(f"[{lst}]\n\"{key}\" = {{ status = \"{st}\"" + extra + ", derived = [{ "
                    + ", ".join(f"{k} = {val(v)}" for k, v in dt.items())
                    + " }] }\n")
        _, bad, nomodel = check(rp, K)
        if (want is None and bad) or (want is not None and (len(bad) != 1 or want not in bad[0])):
            ok = False
            print(f"self-test case {i}: expected {want!r}, got {bad}")
        # a form (r) table is listed under its own `fixture`, else under the entry's
        fx = [dt.get("fixture") or fields.get("fixture")] if dt.get("form") == "r" else []
        if [x for _, x, _ in nomodel] != fx:
            ok = False
            print(f"self-test case {i}: form (r) listed under {[x for _, x, _ in nomodel]}, expected {fx}")
    # the match_refuted tables accepted are those the report lists, a nested one under its case
    rp = os.path.join(d, "rows-mr.toml")
    open(rp, "w").write('[E3]\n"row" = { status = "supported", cases = [{ case = "n", status = "supported", '
                        f'match_refuted = {{ fixture = "fx", owed_refuted = "KCore.ProvT.refuted", '
                        f'consistent = "KCore.ProvT.consistent", file = "{f}" }} }}, '
                        f'{{ case = "m", match_refuted = {{ owed_refuted = "KCore.ProvT.notFn", '
                        f'consistent = "KCore.ProvT.consistent", file = "{f}" }} }}] }}\n')
    _, bad, _ = check(rp, K)
    if MR_SEEN != [("E3 row cases[0]", "fx", "KCore.ProvT.refuted")] or len(bad) != 1:
        ok = False
        print(f"self-test match_refuted listing: {MR_SEEN}, failures {bad}")
    for x in os.listdir(d):
        os.remove(os.path.join(d, x))
    os.rmdir(d)
    print(f"provenance self-test: {len(cases)} cases, " + ("each as expected" if ok else "some not as expected"))
    return ok


if arg == "--self-test":
    sys.exit(0 if self_test() else 1)
sys.exit(1 if report(arg if os.path.isabs(arg) else os.path.join(K, arg), K) else 0)
PY
