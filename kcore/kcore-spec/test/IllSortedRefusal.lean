/-
  The reader refuses a text one of whose axioms is no valid KORE pattern as having no meaning
  (kk:t412-ill-sorted-application), before anything else (`Parse.parse`, `Kore.wellSorted`,
  `Parse.illSortedRefusal`). Every mutation below is made on the KORE data the KORE reader returns
  (`Kore.Definition`); no text is edited.
  - base's own module, the first application of `Lbl'Unds'List'Unds'` (declared
    `(SortList, SortList) : SortList`) whose first argument is an element variable: the variable
    replaced with `dotk{}()`, of sort K (condition 1b): refused `illSortedApplication`, noMeaning,
    at that axiom, the symbol, argument 0, declared and found;
  - its first application given a sort argument, `SortK{}` (condition 1a): refused
    `illSortedApplication`;
  - the first `\equals{S1, S2}` of base's own module with S1 replaced by another declared sort
    (condition 4): refused `rhsOperandSort`, noMeaning;
  - t412's tracked text: refused `illSortedApplication`, noMeaning, at its axiom (the pass runs
    before the prelude check, so the text is refused for having no meaning, not for its prelude);
  - t413's tracked text: well sorted, not refused as noMeaning;
  - base and bandctor read; every text of f2-examples is well sorted but the three fixtures built
    ill-sorted to reach a later reason (`rr-a-cell-shape`, `rr-a-configuration`, `rr-b-inj-shape`,
    refused at main by `cellShape`, `configuration`, `injShape`): no valid text is newly refused.
  Run from kcore/kcore-spec: `lake env lean -j1 test/IllSortedRefusal.lean`.
-/
import KcoreSpec.RefusalKind

set_option autoImplicit false

open KCore KCore.Parse

def sortK : Kore.KSort := .ctor ⟨⟨"SortK"⟩⟩ []
def dotkP : Kore.Pattern := .app ⟨⟨"dotk"⟩⟩ [] []

/-- At the first application of `target`, depth-first, `edit` applied to its sort arguments and
arguments (`none`: not applicable). -/
partial def atApp (target : String) (edit : List Kore.KSort → List Kore.Pattern → Option Kore.Pattern) :
    Kore.Pattern → Option Kore.Pattern
  | .app h ss args =>
    if h.ident.name == target then edit ss args else (firstIn args).map (.app h ss ·)
  | .rewrites s l r => match atApp target edit l with
    | some l' => some (.rewrites s l' r)
    | none => (atApp target edit r).map (.rewrites s l ·)
  | .implies s a b => match atApp target edit a with
    | some a' => some (.implies s a' b)
    | none => (atApp target edit b).map (.implies s a ·)
  | .equals s t l r => match atApp target edit l with
    | some l' => some (.equals s t l' r)
    | none => (atApp target edit r).map (.equals s t l ·)
  | .and s ps => (firstIn ps).map (.and s ·)
  | _ => none
where
  firstIn : List Kore.Pattern → Option (List Kore.Pattern)
    | [] => none
    | a :: rest => match atApp target edit a with
      | some a' => some (a' :: rest)
      | none => (firstIn rest).map (a :: ·)

/-- List concatenation, `Lbl'Unds'List'Unds'{}(SortList, SortList) : SortList`. -/
def listConcat : String := "Lbl'Unds'List'Unds'"

/-- Its first argument, an element variable, replaced with `dotk{}()` (condition 1b). -/
def dotkForVar : Kore.Pattern → Option Kore.Pattern :=
  atApp listConcat fun ss args => match args with
    | .var (.evar x) :: rest => if x.sort != sortK then some (.app ⟨⟨listConcat⟩⟩ ss (dotkP :: rest)) else none
    | _ => none

/-- Given the sort argument `SortK{}` (condition 1a). -/
def sortArgAdded : Kore.Pattern → Option Kore.Pattern :=
  atApp listConcat fun ss args => some (.app ⟨⟨listConcat⟩⟩ (ss ++ [sortK]) args)

/-- The first `\equals{S1, S2}`, depth-first, with S1 replaced by `other`. -/
partial def equalsResorted (other : Kore.KSort) : Kore.Pattern → Option Kore.Pattern
  | .equals _ t l r => some (.equals other t l r)
  | .implies s a b => match equalsResorted other a with
    | some a' => some (.implies s a' b)
    | none => (equalsResorted other b).map (.implies s a ·)
  | .and s ps => (go ps).map (.and s ·)
  | _ => none
where
  go : List Kore.Pattern → Option (List Kore.Pattern)
    | [] => none
    | a :: rest => match equalsResorted other a with
      | some a' => some (a' :: rest)
      | none => (go rest).map (a :: ·)

/-- The definition with the first axiom of its last module that `f` changes changed, and the
axiom's position in the file. -/
def mutateFirst (k : Kore.Definition) (f : Kore.Pattern → Option Kore.Pattern) :
    Option (Kore.Definition × Nat) := do
  let m ← k.modules.getLast?
  let (i, p') ← m.sentences.zipIdx.findSome? fun (s, i) => match s with
    | .axiom a => (f a.pattern).map (i, ·)
    | _ => none
  let ss := m.sentences.modify i fun
    | .axiom a => .axiom { a with pattern := p' }
    | s => s
  pure ({ k with modules := k.modules.dropLast ++ [{ m with sentences := ss }] }, preludeLength k + i)

def readKore (path : String) : IO Kore.Definition := do
  match Kore.parseDefinition (← IO.FS.readFile path) with
  | .ok k => pure k
  | .error e => throw (IO.userError s!"{path}: KORE read error {e}")

/-- The refusal `parse` gives, as reason, kind, ticket, position, head and detail. -/
def refusalOf (k : Kore.Definition) : String :=
  match parse k with
  | .ok _ => "read"
  | .error r => s!"{reprStr r.reason} {r.reason.kind.name} {r.reason.ticket} {r.index} {r.head} {r.detail}"

def check (what : String) (got want : String) : IO Unit :=
  unless got == want do throw (IO.userError s!"{what}: got\n  {got}\nwant\n  {want}")

def base : String := "f2-examples/base.kompile.kore"
def t412 : String := "../../krs/semantics/kore/texts/t412-ill-sorted-application/t412-ill-sorted-application.kore"
def t413 : String := "../../krs/semantics/kore/texts/t413-inj-no-subsort-pair/t413-inj-no-subsort-pair.kore"

/-! The three mutations of base's own module (conditions 1b, 1a and 4). -/
#eval show IO Unit from do
  let k ← readKore base
  check "base reads" (refusalOf k) "read"
  let some (k1, i1) := mutateFirst k dotkForVar | throw (IO.userError "no 1b mutation")
  check "1b" (refusalOf k1)
    s!"KCore.Parse.RefusalReason.illSortedApplication no-meaning kk:t412-ill-sorted-application \
      (some {i1}) {headOf ((k1.sentencesFlat)[i1]!)} Lbl'Unds'List'Unds': argument 0 of sort SortK\{}, declared SortList\{}"
  let some (k2, i2) := mutateFirst k sortArgAdded | throw (IO.userError "no 1a mutation")
  check "1a" (refusalOf k2)
    s!"KCore.Parse.RefusalReason.illSortedApplication no-meaning kk:t412-ill-sorted-application \
      (some {i2}) {headOf ((k2.sentencesFlat)[i2]!)} Lbl'Unds'List'Unds': 1 sort arguments, declared with 0 sort parameters"
  let some (k4, i4) := mutateFirst k (equalsResorted (.ctor ⟨⟨"SortBool"⟩⟩ [])) | throw (IO.userError "no 4 mutation")
  let r4 ← match parse k4 with
    | .error r => pure r
    | .ok _ => throw (IO.userError "condition 4: read")
  check "4" s!"{reprStr r4.reason} {r4.reason.kind.name} {r4.index}"
    s!"KCore.Parse.RefusalReason.rhsOperandSort no-meaning (some {i4})"
  check "4 detail" (toString (r4.detail.splitOn ": operand 0 of sort ").length) "2"

/-! t412's text: no meaning, at its axiom; t413's: well sorted, not refused as no meaning. -/
#eval show IO Unit from do
  let k ← readKore t412
  check "t412" (refusalOf k)
    "KCore.Parse.RefusalReason.illSortedApplication no-meaning kk:t412-ill-sorted-application \
      (some 6) Lblb Lblf: argument 0 of sort SortC{}, declared SortA{}"
  let k ← readKore t413
  check "t413 well sorted" (reprStr (Kore.wellSorted k)) "Except.ok ()"
  match parse k with
  | .error r => check "t413 not no-meaning" r.reason.kind.name "unsupported"
  | .ok _ => pure ()

/-! base and bandctor read; the f2-examples texts that are not well sorted are the three fixtures
built so. -/
#eval show IO Unit from do
  check "bandctor reads" (refusalOf (← readKore "f2-examples/bandctor.kompile.kore")) "read"
  let mut bad : Array String := #[]
  for e in ← System.FilePath.readDir "f2-examples" do
    unless e.fileName.endsWith ".kore" do continue
    let .ok k := Kore.parseDefinition (← IO.FS.readFile e.path) | continue
    if (Kore.wellSorted k).toOption.isNone then bad := bad.push e.fileName
  check "ill-sorted f2-examples" (toString (bad.qsort (· < ·)).toList)
    "[rr-a-cell-shape.kore, rr-a-configuration.kore, rr-b-inj-shape.kore]"
