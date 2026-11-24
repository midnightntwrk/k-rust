/-
  KCore refuses a text that is no valid KORE definition (`Kore.valid`, kore-lean's
  KoreParser/Validity.lean) before anything else (`Parse.parse`), naming the first violation's
  entry of the validity family in the entries' order (kk:t414-duplicate-declaration reason (5)):
  `noMeaning` where the entry argues no meaning, `invalid` where the text would have a definite
  theory. Every text below is the KORE reader's data (`Kore.Definition`), built from a parsed text
  where it is a mutation; no text is edited.
  - each entry's tracked text (t412, t414 to t419) is refused naming that entry, at its kind;
  - one mutation per condition whose case no tracked text shows, refused naming its entry, at its
    kind (and an alias whose left side has `X:S` and `@X:S`, two variables, not refused for 4a); one with two violations of different entries names the earlier entry;
  - two declarations of one name, refused `invalid` where they are the same declaration and as no
    meaning where they differ (kk:t414-duplicate-declaration (3)): symbols that differ in
    attributes or parameter names only, a hooked-symbol beside a symbol and a hooked-sort beside a
    sort, all the same; aliases whose sides are α-equivalent once their left side's variables are
    renamed (the same: a left variable renamed, an inner binder's variable renamed, an inner binder
    shadowing a left variable), or that differ in a variable's kind, a variable's sort, by a
    renaming that an inner binder would capture, or by an inner body that is a left variable where
    the other's is the bound one (each different);
  - t413's tracked text is valid, and not refused as no meaning or invalid;
  - base and bandctor read; every f2-examples text is valid but the three fixtures built ill-sorted
    (refused at L17 already): no text that read is newly refused.
  `lake env lean --run test/ValidityRefusal.lean DIR` also writes each text checked here to
  `DIR/NAME.kore` (the KORE printer's) with KCore's answer in `DIR/answers.json`, for a comparison
  with another implementation's validity.
  Run from kcore/kcore-spec: `lake env lean -j1 test/ValidityRefusal.lean`.
-/
import KcoreSpec.RefusalKind

set_option autoImplicit false

namespace ValidityRefusal

open Kore

/-! ## Building texts from parsed ones -/

def sid (n : String) : SortIdent := ⟨⟨n⟩⟩
def sym (n : String) : SymbolIdent := ⟨⟨n⟩⟩
def srt (n : String) (as : List KSort := []) : KSort := .ctor (sid n) as
def svar (n : String) : SortVar := ⟨sid n⟩
def evar (n : String) (s : KSort) : Pattern := .var (.evar ⟨⟨⟨n⟩⟩, s⟩)
def setVar (n : String) (s : KSort) : Pattern := .var (.svar ⟨⟨⟨n⟩⟩, s⟩)

/-- The definition with its last module's sentences replaced by `f` of them. -/
def onLast (d : Definition) (f : List Sentence → List Sentence) : Definition :=
  match d.modules.getLast? with
  | none => d
  | some m => { d with modules := d.modules.dropLast ++ [{ m with sentences := f m.sentences }] }

/-- The last module's first sentence that `f` changes, changed. -/
def editFirst (d : Definition) (f : Sentence → Option Sentence) : Option Definition := do
  let m ← d.modules.getLast?
  let i ← m.sentences.findIdx? fun s => (f s).isSome
  let s' ← m.sentences[i]? >>= f
  pure (onLast d fun ss => ss.set i s')

def lastName (d : Definition) : ModuleName := (d.modules.getLast?.map (·.name)).getD ⟨⟨""⟩⟩

def imp (n : String) : Sentence := Sentence.«import» ⟨⟨⟨n⟩⟩, []⟩

def symbolDecl (n : String) (args : List KSort) (res : KSort) : Sentence :=
  .symbol ⟨⟨⟨sym n, []⟩⟩, args, res, []⟩

def aliasDecl (n : String) (args : List KSort) (res : KSort) (lhs : List Pattern) (rhs : Pattern) : Sentence :=
  .alias ⟨⟨⟨sym n, []⟩⟩, args, res, ⟨sym n, [], lhs⟩, rhs, []⟩

def attr (n : String) (args : List Pattern := []) : AppPattern := ⟨sym n, [], args⟩
def hookAttr : AppPattern := attr "hook" [.string "X"]

/-- `symbol n{params}(args) : res [attrs]`, or a `hooked-symbol`. -/
def symbolWith (hooked : Bool) (n : String) (params : List String) (args : List KSort) (res : KSort)
    (attrs : List AppPattern) : Sentence :=
  let s : Symbol := ⟨⟨sym n, params.map svar⟩⟩
  if hooked then .hookedSymbol ⟨s, args, res, attrs⟩ else .symbol ⟨s, args, res, attrs⟩

def exists_ (s : KSort) (x : String) (p : Pattern) : Pattern := .exist s ⟨⟨⟨x⟩⟩, s⟩ p

/-- The tracked text's module with the sentences from position `keep` on replaced by `ss`. -/
def withPair (keep : Nat) (ss : List Sentence) (d : Definition) : Option Definition :=
  some (onLast d fun xs => xs.take keep ++ ss)

/-- The first sort the last module declares. -/
def firstOwnSort (d : Definition) : Option String :=
  d.modules.getLast? >>= fun m => m.sentences.findSome? fun
    | .sort x => some x.sort.ident.name
    | _ => none

/-- The first symbol the last module declares. -/
def firstOwnSymbol (d : Definition) : Option String :=
  d.modules.getLast? >>= fun m => m.sentences.findSome? fun
    | .symbol x => some x.symbol.ident.ident.name
    | _ => none

/-- `SortK{}` as `SortK{SortK{}}`, another number of sort parameters than its declaration's. -/
def kAtK (s : KSort) : KSort := if s = srt "SortK" then srt "SortK" [srt "SortK"] else s

/-- `axiom{R} \exists{R}(X:SortK{}, \equals{SortKItem{}, R}(X:SortKItem{}, X:SortKItem{}))`. -/
def binderAxiom : Sentence :=
  let ki := srt "SortKItem"
  Sentence.axiom ⟨[svar "R"], .exist (.var (svar "R")) ⟨⟨⟨"X"⟩⟩, srt "SortK"⟩
    (.equals ki (.var (svar "R")) (evar "X" ki) (evar "X" ki)), []⟩

/-! ## The answers -/

/-- An expected refusal: the entry's full id, whether it says no meaning, and the reason. -/
structure Expect where
  entry : String
  noMeaning : Bool
  reason : String

/-- A refusal that says the text has no meaning. -/
def noMeaning (entry reason : String) : Expect := ⟨entry, true, reason⟩

/-- A refusal that says the text is invalid KORE, with a definite theory. -/
def invalid (entry reason : String) : Expect := ⟨entry, false, reason⟩

/-- What `parse` and `Kore.valid` answer: `read`, or the refusal's reason, kind and ticket and the
violation's entry and kind. -/
def answer (d : Kore.Definition) : String :=
  let v := match valid d with
    | .ok () => "valid"
    | .error v => s!"{v.cond.entry.id} {if v.cond.noMeaning then "no-meaning" else "invalid"}"
  match KCore.Parse.parse d with
  | .ok _ => s!"read / {v}"
  | .error r => s!"{(reprStr r.reason).replace "KCore.Parse.RefusalReason." ""} {r.reason.kind.name} {r.reason.ticket} / {v}"

/-- The answer `e` asks for. -/
def Expect.answer (e : Expect) : String :=
  let k := if e.noMeaning then "no-meaning" else "invalid"
  s!"{e.reason} {k} kk:{e.entry} / {e.entry} {k}"

/-- The alias of kk:t419-alias-sentence's text replaced by `alias Lblg{}(args) : res where Lblg{}(lhs) := rhs`. -/
def withAlias (d : Definition) (args : List KSort) (res : KSort) (lhs : List Pattern) (rhs : Pattern) :
    Option Definition :=
  editFirst d fun
    | .alias _ => some (aliasDecl "Lblg" args res lhs rhs)
    | _ => none

/-- The mutations: a name, the text it is built from (`base`, or an entry's tracked text by its
id), how, and the expected answer (`none`: valid). -/
def mutations : List (String × String × (Definition → Option Definition) × Option Expect) :=
  let A := srt "SortA"; let B := srt "SortB"
  #[ -- definition 1b: an axiom's sort variable list naming R twice
    ("def-1b-repeated-sort-variable", "base", fun d => editFirst d fun
      | .axiom a => some (Sentence.axiom { a with sortVars := svar "R" :: svar "R" :: a.sortVars })
      | _ => none, some (invalid "t414-duplicate-declaration" "duplicateDeclaration")),
    -- definition 2a: a symbol declaring its sort parameter S twice
    ("def-2a-repeated-sort-parameter", "base", fun d => editFirst d fun
      | .symbol x => some (.symbol { x with symbol := { x.symbol with sortVars := [svar "S", svar "S"] } })
      | _ => none, some (noMeaning "t414-duplicate-declaration" "ambiguousName")),
    -- definition 3: the second declaration of Lbla differs from the first
    ("def-3-differing-duplicate", "t414-duplicate-declaration", fun d =>
      some (onLast d fun ss => ss.dropLast ++ [symbolDecl "Lbla" [srt "SortA"] (srt "SortA")]), some (noMeaning "t414-duplicate-declaration" "ambiguousName")),
    -- definition 3: a symbol of the name of the module's first sort
    ("def-3-shared-name", "base", fun d => do
      let n ← firstOwnSort d
      pure (onLast d (· ++ [symbolDecl n [] (srt n)])), some (invalid "t414-duplicate-declaration" "duplicateDeclaration")),
    -- definition 3: an alias of the name of the module's first symbol (a symbol and an alias of
    -- one name are two declarations of it that differ: read as no meaning)
    ("def-3-symbol-and-alias", "base", fun d => do
      let n ← firstOwnSymbol d
      pure (onLast d (· ++ [aliasDecl n [] (srt "SortK") [] (.app (sym "dotk") [] [])])), some (noMeaning "t414-duplicate-declaration" "ambiguousName")),
    -- definition 4a: the left side's two variables of one name
    ("def-4a-repeated-variable", "t419-alias-sentence", fun d =>
      withAlias d [A, A] A [evar "X" A, evar "X" A] (evar "X" A), some (noMeaning "t419-alias-sentence" "illFormedAlias")),
    -- definition 4a holds: an element variable X and a set variable @X of one name are two variables
    ("def-4a-element-and-set-variable", "t419-alias-sentence", fun d =>
      withAlias d [A, A] A [evar "X" A, setVar "X" A] (evar "X" A), none),
    -- definition 4a: the left side's argument no variable
    ("def-4a-not-a-variable", "t419-alias-sentence", fun d =>
      withAlias d [A] A [.app (sym "Lbla") [] []] (.app (sym "Lbla") [] []), some (noMeaning "t419-alias-sentence" "illFormedAlias")),
    -- definition 4b: the left side's variable of another sort than declared
    ("def-4b-variable-sort", "t419-alias-sentence", fun d =>
      withAlias d [A] B [evar "X" B] (evar "X" B), some (noMeaning "t419-alias-sentence" "illFormedAlias")),
    -- definition 4b: the left side with fewer variables than declared
    ("def-4b-variable-count", "t419-alias-sentence", fun d =>
      withAlias d [A] A [] (.app (sym "Lbla") [] []), some (noMeaning "t419-alias-sentence" "illFormedAlias")),
    -- definition 4d: a free variable of the right side the left side does not have
    ("def-4d-free-variable", "t419-alias-sentence", fun d =>
      withAlias d [A] B [evar "X" A] (evar "Y" B), some (noMeaning "t419-alias-sentence" "illFormedAlias")),
    -- the alias made valid: the text reads as valid
    ("def-4-valid-alias", "t419-alias-sentence", fun d =>
      withAlias d [A] A [evar "X" A] (evar "X" A), none),
    -- definition 5: the second module renamed to the first's name
    ("def-5-repeated-module", "base", fun d => match d.modules with
      | m₀ :: m₁ :: ms => some { d with modules := m₀ :: { m₁ with name := m₀.name } :: ms }
      | _ => none, some (noMeaning "t414-duplicate-declaration" "ambiguousName")),
    -- definition 6a: an import of a module the text does not define
    ("def-6a-undefined-import", "base", fun d => some (onLast d (imp "NO-SUCH-MODULE" :: ·)), some (noMeaning "t415-import-order" "undefinedImport")),
    -- definition 6a: the user module importing itself
    ("def-6a-self-import", "base", fun d => some (onLast d (Sentence.«import» ⟨lastName d, []⟩ :: ·)), some (invalid "t415-import-order" "importOrder")),
    -- definition 6b: an import after the module's other sentences
    ("def-6b-late-import", "base", fun d => some (onLast d (· ++ [imp "K"])), some (invalid "t415-import-order" "importOrder")),
    -- pattern 2: the first axiom that names SortK{} names SortK{SortK{}} in its place
    ("pattern-2-sort-arity", "base", fun d => editFirst d fun
      | .axiom a => if a.pattern.sorts.contains (srt "SortK") then
          some (Sentence.axiom { a with pattern := a.pattern.mapSorts kAtK }) else none
      | _ => none, some (noMeaning "t412-ill-sorted-application" "sortArity")),
    -- pattern 5: a binder of X:SortK{} whose body has X free at SortKItem{}
    ("pattern-5-binder-sort", "base", fun d => some (onLast d (· ++ [binderAxiom])),
      some (invalid "t418-variable-binding" "binderVariableSort")),
    -- definition 3, the same declaration: `symbol f{S}(S) : S [a{}()]` beside `symbol f{T}(T) : T []`,
    -- which differ in attributes and in the names of their sort parameters
    ("def-3-same-symbol-attributes-and-parameters", "t414-duplicate-declaration", withPair 1
      [symbolWith false "f" ["S"] [.var (svar "S")] (.var (svar "S")) [attr "a"],
       symbolWith false "f" ["T"] [.var (svar "T")] (.var (svar "T")) []],
      some (invalid "t414-duplicate-declaration" "duplicateDeclaration")),
    -- definition 3, the same declaration: the two differ in the names of their sort parameters only
    ("def-3-same-symbol-parameters", "t414-duplicate-declaration", withPair 1
      [symbolWith false "f" ["S"] [.var (svar "S")] (.var (svar "S")) [],
       symbolWith false "f" ["T"] [.var (svar "T")] (.var (svar "T")) []],
      some (invalid "t414-duplicate-declaration" "duplicateDeclaration")),
    -- definition 3, the same declaration: a hooked-symbol declares a symbol
    ("def-3-same-hooked-symbol", "t414-duplicate-declaration", withPair 1
      [symbolWith true "f" ["S"] [.var (svar "S")] (.var (svar "S")) [hookAttr],
       symbolWith false "f" ["S"] [.var (svar "S")] (.var (svar "S")) []],
      some (invalid "t414-duplicate-declaration" "duplicateDeclaration")),
    -- definition 3, the same declaration: a hooked-sort declares a sort
    ("def-3-same-hooked-sort", "t414-duplicate-declaration", withPair 0
      [.hookedSort ⟨sid "SortA", [], [hookAttr]⟩, .sort ⟨sid "SortA", [], []⟩],
      some (invalid "t414-duplicate-declaration" "duplicateDeclaration")),
    -- definition 3, aliases (kk:t414-duplicate-declaration (3)): the same declaration when their
    -- sides agree up to a renaming of the left side's variables, each to one of its kind and sort.
    -- `Lblf{}(X:SortA{}) := X:SortA{}` beside `Lblf{}(Y:SortA{}) := Y:SortA{}`: the same
    ("def-3-alias-variable-renamed", "t419-alias-sentence", withPair 3
      [aliasDecl "Lblf" [A] A [evar "X" A] (evar "X" A),
       aliasDecl "Lblf" [A] A [evar "Y" A] (evar "Y" A)],
      some (invalid "t414-duplicate-declaration" "duplicateDeclaration")),
    -- an element variable `X` beside a set variable `@X`: of another kind, different
    ("def-3-alias-element-and-set-variable", "t419-alias-sentence", withPair 3
      [aliasDecl "Lblf" [A] A [evar "X" A] (evar "X" A),
       aliasDecl "Lblf" [A] A [setVar "X" A] (setVar "X" A)],
      some (noMeaning "t414-duplicate-declaration" "ambiguousName")),
    -- `X:SortA{}` beside `X:SortB{}`, the declared sorts equal (the second fails 4b, which t414
    -- masks): a variable of another sort, different
    ("def-3-alias-variable-sort", "t419-alias-sentence", withPair 3
      [aliasDecl "Lblf" [A] A [evar "X" A] (.top A),
       aliasDecl "Lblf" [A] A [evar "X" B] (.top A)],
      some (noMeaning "t414-duplicate-declaration" "ambiguousName")),
    -- an inner binder shadows the left variable `X`: `\and(X, \exists X. X)` beside
    -- `\and(Y, \exists X. X)`, the renaming of X to Y reaching the free `X` only: the same, as
    -- kk:t414-duplicate-declaration (3) states ("so that \and(X, \exists X. X) with left variable X
    -- and \and(Y, \exists X. X) with left variable Y are the same declaration")
    ("def-3-alias-inner-binder-shadows", "t419-alias-sentence", withPair 3
      [aliasDecl "Lblf" [A] A [evar "X" A] (.and A [evar "X" A, exists_ A "X" (evar "X" A)]),
       aliasDecl "Lblf" [A] A [evar "Y" A] (.and A [evar "Y" A, exists_ A "X" (evar "X" A)])],
      some (invalid "t414-duplicate-declaration" "duplicateDeclaration")),
    -- kk:t414-duplicate-declaration (3)'s non-example: `\and(X, \exists X. X)` beside
    -- `\and(Y, \exists X. Y)`, whose inner body is the left variable Y, not the bound X; the sides
    -- are the same only "up to α-equivalence", by a renaming "that captures no other variable", and
    -- no such renaming takes one to the other: different
    ("def-3-alias-inner-body-left-variable", "t419-alias-sentence", withPair 3
      [aliasDecl "Lblf" [A] A [evar "X" A] (.and A [evar "X" A, exists_ A "X" (evar "X" A)]),
       aliasDecl "Lblf" [A] A [evar "Y" A] (.and A [evar "Y" A, exists_ A "X" (evar "Y" A)])],
      some (noMeaning "t414-duplicate-declaration" "ambiguousName")),
    -- `\exists X. X` beside `\exists Y. Y` under left variables X and Y: the two sides are
    -- α-equivalent, one pattern, the same
    ("def-3-alias-inner-binder-renamed", "t419-alias-sentence", withPair 3
      [aliasDecl "Lblf" [A] A [evar "X" A] (exists_ A "X" (evar "X" A)),
       aliasDecl "Lblf" [A] A [evar "Y" A] (exists_ A "Y" (evar "Y" A))],
      some (invalid "t414-duplicate-declaration" "duplicateDeclaration")),
    -- `Lblf(X) := \exists Y. X` beside `Lblf(Y) := \exists Y. Y`: the renaming of Y to X would be
    -- captured by the inner binder, so the second's right side is no renaming of the first's
    ("def-3-alias-renaming-captured", "t419-alias-sentence", withPair 3
      [aliasDecl "Lblf" [A] A [evar "X" A] (exists_ A "Y" (evar "X" A)),
       aliasDecl "Lblf" [A] A [evar "Y" A] (exists_ A "Y" (evar "Y" A))],
      some (noMeaning "t414-duplicate-declaration" "ambiguousName")),
    -- two violations: t412's ill-sorted axiom, and its symbol Lblb declared a second time, the same
    -- declaration: t414 comes first, and says invalid
    ("two-entries-t414-masks-t412", "t412-ill-sorted-application", fun d => do
      let m ← d.modules.getLast?
      let s ← m.sentences.find? fun
        | .symbol x => x.symbol.ident.ident.name == "Lblb"
        | _ => false
      pure (onLast d (· ++ [s])), some (invalid "t414-duplicate-declaration" "duplicateDeclaration"))
  ].toList

/-! ## The tracked texts -/

def entryText (e : String) : String := s!"../../krs/semantics/kore/texts/{e}/{e}.kore"
def base : String := "f2-examples/base.kompile.kore"

/-- Each entry's tracked text and its answer. -/
def tracked : List (String × Expect) :=
  [("t412-ill-sorted-application", noMeaning "t412-ill-sorted-application" "illSortedApplication"),
   ("t414-duplicate-declaration", invalid "t414-duplicate-declaration" "duplicateDeclaration"),
   ("t415-import-order", invalid "t415-import-order" "importOrder"),
   ("t416-undeclared-in-scope", noMeaning "t416-undeclared-in-scope" "undeclaredInScope"),
   ("t417-undeclared-use", noMeaning "t417-undeclared-use" "undeclaredUse"),
   ("t418-variable-binding", noMeaning "t418-variable-binding" "unboundSortVariable"),
   ("t419-alias-sentence", noMeaning "t419-alias-sentence" "illFormedAlias")]

def readKore (path : String) : IO Kore.Definition := do
  match Kore.parseDefinition (← IO.FS.readFile path) with
  | .ok k => pure k
  | .error e => throw (IO.userError s!"{path}: KORE read error {e}")

/-- Every text checked here: a name, the text, and the answer it asks for (`none`: read or valid). -/
def allTexts : IO (List (String × Kore.Definition × Option Expect)) := do
  let mut out := []
  for (e, x) in tracked do
    out := out ++ [(e, ← readKore (entryText e), some x)]
  for (n, src, f, x) in mutations do
    let d ← readKore (if src == "base" then base else entryText src)
    let some d' := f d | throw (IO.userError s!"{n}: the mutation does not apply")
    out := out ++ [(n, d', x)]
  pure out

def expectEq (what got want : String) : IO Unit :=
  unless got == want do throw (IO.userError s!"{what}: got\n  {got}\nwant\n  {want}")

/-! The tracked texts and the mutations, each refused naming its entry, at its kind. -/
#eval show IO Unit from do
  for (n, d, x) in ← allTexts do
    match x with
    | some e => expectEq n (answer d) e.answer
    | none => unless (answer d).endsWith "/ valid" do throw (IO.userError s!"{n}: {answer d}, want valid")

/-! t413's text: valid, and not refused as no meaning or invalid. -/
#eval show IO Unit from do
  let k ← readKore (entryText "t413-inj-no-subsort-pair")
  expectEq "t413 valid" (reprStr (valid k)) "Except.ok ()"
  match KCore.Parse.parse k with
  | .error r => expectEq "t413 not ruled" r.reason.kind.name "unsupported"
  | .ok _ => pure ()

/-! base and bandctor read; the f2-examples texts that are not valid are the three fixtures built
ill-sorted. -/
#eval show IO Unit from do
  expectEq "base reads" (answer (← readKore base)) "read / valid"
  expectEq "bandctor reads" (answer (← readKore "f2-examples/bandctor.kompile.kore")) "read / valid"
  let mut bad : Array String := #[]
  for e in ← System.FilePath.readDir "f2-examples" do
    unless e.fileName.endsWith ".kore" do continue
    let .ok k := Kore.parseDefinition (← IO.FS.readFile e.path) | continue
    if (valid k).toOption.isNone then bad := bad.push e.fileName
  expectEq "invalid f2-examples" (toString (bad.qsort (· < ·)).toList)
    "[rr-a-cell-shape.kore, rr-a-configuration.kore, rr-b-inj-shape.kore]"

end ValidityRefusal

/-- Write each text checked here, printed, to `DIR/NAME.kore`, and KCore's answers to
`DIR/answers.json`: one object per text, its name, and the entry and kind of its first violation
(`null` for a valid text). -/
def main (args : List String) : IO UInt32 := do
  let [dir] := args | IO.eprintln "usage: lake env lean --run test/ValidityRefusal.lean DIR"; return 2
  IO.FS.createDirAll dir
  let mut rows : Array Lean.Json := #[]
  for (n, d, _) in ← ValidityRefusal.allTexts do
    IO.FS.writeFile s!"{dir}/{n}.kore" (Kore.Printer.definition d)
    let v : Lean.Json := match Kore.valid d with
      | .ok () => .null
      | .error v => Lean.Json.mkObj [("entry", .str v.cond.entry.id),
          ("kind", .str (if v.cond.noMeaning then "no-meaning" else "invalid"))]
    rows := rows.push (Lean.Json.mkObj [("name", .str n), ("kcore", v)])
  IO.FS.writeFile s!"{dir}/answers.json" (Lean.Json.arr rows).compress
  return 0
