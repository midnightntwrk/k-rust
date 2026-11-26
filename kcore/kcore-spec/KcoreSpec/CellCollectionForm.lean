import KcoreSpec.RuleNumber

set_option autoImplicit false

namespace KCore.Spec

/-- A symbol declaration with its attributes as written (`SymbolDecl` keeps their names only). -/
structure SymDecl where
  name : String
  params : List Kore.SortVar
  args : List Kore.KSort
  result : Kore.KSort
  hooked : Bool
  attrs : List Kore.AppPattern
  deriving Repr, DecidableEq

def symDecls (k : Kore.Definition) : List SymDecl :=
  k.modules.flatMap fun m => m.sentences.filterMap fun
    | .symbol s => some ⟨s.symbol.ident.ident.name, s.symbol.sortVars, s.sorts, s.sort, false, s.attributes⟩
    | .hookedSymbol s => some ⟨s.symbol.ident.ident.name, s.symbol.sortVars, s.sorts, s.sort, true, s.attributes⟩
    | _ => none

/-- The string of an attribute `hook{}("H")`. -/
def hookAttr? (as : List Kore.AppPattern) : Option String :=
  as.findSome? fun a =>
    if a.head.ident.name = "hook" then
      match a.sorts, a.args with
      | [], [.string h] => some h
      | _, _ => none
    else none

/-- The attribute lists of every declaration of the sort named `C`, by either keyword, `sort` or
`hooked-sort`. t405 `[ruling.kore]` keys its conventions on the hook attribute whichever keyword
declares the sort ((3), entry.toml:376; (2), :375, says the same of symbols): kore-syntax.md gives
neither keyword a meaning. -/
def sortDeclAttrs (k : Kore.Definition) (C : String) : List (List Kore.AppPattern) :=
  k.modules.flatMap fun m => m.sentences.filterMap fun
    | .hookedSort s => if s.sort.ident.name = C then some s.attributes else none
    | .sort s => if s.sort.ident.name = C then some s.attributes else none
    | _ => none

/-- The symbol of an attribute `element{}(e{}())`. -/
def elementAttr? (as : List Kore.AppPattern) : Option String :=
  as.findSome? fun a =>
    if a.head.ident.name = "element" then
      match a.sorts, a.args with
      | [], [.app e [] []] => some e.ident.name
      | _, _ => none
    else none

/-- The sort hook the text gives the sort named `C`, by either keyword. -/
def sortHook? (k : Kore.Definition) (C : String) : Option String :=
  (sortDeclAttrs k C).findSome? hookAttr?

/-- The `element{}(e{}())` symbol the text gives the sort named `C`, by either keyword. -/
def elementSym? (k : Kore.Definition) (C : String) : Option String :=
  (sortDeclAttrs k C).findSome? elementAttr?

/-- A declaration carrying the marker `n{}()` as written. -/
private def hasMarker (ds : List Kore.AppPattern) (n : String) : Bool :=
  ds.any fun a => a.head.ident.name == n && a.sorts.isEmpty && a.args.isEmpty

/-- Element argument sorts witnessed by the collection cell and its instance under
t405 [ruling.kore] (5)(a,b). For a Map the instance constructor supplies the key sort. -/
def cellElementSorts (k : Kore.Definition) (S : Kore.KSort) : List (List Kore.KSort) := Id.run do
  let .ctor name [] := S | return []
  let some e := elementSym? k name.ident.name | return []
  let ds := symDecls k
  let cells := ds.filter (hasMarker ·.attrs "cell")
  unless cells.any (fun d => decide (d.args = [S])) do return []
  let dom := sortHook? k name.ident.name
  let args := cells.filterMap fun c => match dom, c.args with
    | some "SET.Set", _ => some [c.result]
    | some "MAP.Map", K :: _ => some [K, c.result]
    | _, _ => none
  return (args.filter fun es => ds.any fun d =>
    d.name == e && d.params.isEmpty && decide (d.result = S) && decide (d.args = es)).eraseDups

def cellCollSort (k : Kore.Definition) (S : Kore.KSort) : Bool :=
  !(cellElementSorts k S).isEmpty

inductive CellErratum where
  | cellCollectionNoJunk
  deriving Repr, DecidableEq, Inhabited

def CellErratum.key : CellErratum → String
  | .cellCollectionNoJunk => "kk:t446-cell-collection-nojunk-erratum"

/-- The complete two-disjunct form of t446 (1), up to the binder's name, at the
declared injection and the instance sort of the collection. The axiom's own attributes play no role.
The injection is identified by its declaration's `sortInjection` attribute. The test accepts any
declaration of that name carrying it, which is the same as asking for exactly one, because
declarations are unique by validity: a text declaring the symbol twice is refused as invalid
(kk:t414-duplicate-declaration; `RefusalKind.ambiguousName` / `.duplicateDeclaration`) before any
erratum is consulted. -/
def cellNoJunkErratum (k : Kore.Definition) : Kore.Axiom → Bool
  | ⟨[], .or Y [.exist B v (.app n [C,D] [.var (.evar w)]), .bottom Z], _⟩ =>
    decide (Y = B ∧ Y = D ∧ Y = Z ∧ v = w ∧ v.sort = C) &&
      (cellElementSorts k Y).any (fun es => es.getLast? == some C) &&
      (symDecls k).any fun d => d.name == n.ident.name && hasMarker d.attrs "sortInjection"
  | _ => false

end KCore.Spec
