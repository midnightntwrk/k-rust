/-
  `spec k` and `readings k`: the theory a KORE text states, and the open readings the statements
  assume (spike/Statements.lean, lanes L2a and L3). Both are functions of the KORE text
  (`Kore.Definition`) and of the catalogue's rulings only. Nothing here reads a `Semantics`: no
  import of `Parse`, `Faithful` or anything that builds one. (`KcoreSpec.Hooks` brings the
  declaration of `structure Semantics` from Core.lean into the import cone; no value of it is
  built or read here. Hooks.lean is imported for `hook` and `silent` only.)

  **`specSentences k`** (a list of items, `spec k` its premises):
  - the signature of `Theory.ofDefinition k`, as it is;
  - its axioms, translated by the same `trAxiom` at the same positions, minus
    - those whose attributes include `simplification`: claims, kk:t217-simp-ens;
    - the rewrite axioms as written: they enter restricted (kk:t02-step-successors (1), (3)), in `SpecConv.lean`;
    - the equation axioms as written (`eqnHead?`, the key of kk:t12-eq-priority-owise
      `[ruling.kore]`): they enter under the priority restriction of equations, in `SpecConv.lean`
      (`eqSpec`), each the written axiom where no equation axiom of its function has a smaller number;
    - those of a ruled erratum form (`errata`): kk:t35-set-concat-overlap. The drop is by the
      sentence's form, whoever wrote the text: KCore reads any KORE text, and no theorem rests on
      provenance. The evidence that a compiler writes the form is a field no definition reads.

  **`readings k R`** for the finite readings (`ReadingId`, keyed `kk:<dir>#<reading>`, the entry's directory and one of its `[[reading]]` names):
  - `kk:t396-ctor-attribute-alone#no-confusion`: for the symbols carrying `constructor`, the no confusion of each with
    itself and of two of one result sort, in the shape a kompiled text writes them;
  - `kk:t396-ctor-attribute-alone#constructors-for-sort`: no confusion of the sequence constructors and one-step coverage of SortK;
  - `kk:t397-functional-attribute-alone#functional-axiom`: for the symbols carrying `functional`, `∃Val. Val = f(X̄)`;
  - `kk:t35-set-concat-overlap#silent-hook` (placeholder until RULINGS-INJ names it): the axioms the t35 erratum
    form leaves out of `spec`, as sentences. `SpecConv.liveReadings` retires it: at the library Set
    t405 `[ruling.kore]` (4) (entry.toml:267) refutes it. It only ever gives back library-Set axioms: at a
    cell Set the idem sentence is no erratum: it is held open under kk:t207-hook-result-sort (`heldOpen`), and
    `kk:t207-hook-result-sort#dedup` (`cellSetDedup`) adds it back.

  `nilpotent-hook`, once a name under kk:t35-set-concat-overlap, is not a reading any more: t405 `[ruling.kore]` (4) states SET.concat's
  nilpotence in spec (below), in its exact form.

  **`hookSpec k`** (t405-hook-attribute and t34 (2)(c), settled): spec's addition, an infinite schema
  (premises), joined to `SpecConv.specFull`.
  - Reach, `[ruling.kore]` (2) (`hookReach?`): a symbol declared with `hook{}("H")`, by either
    keyword, `H` a registry hook with library signature `s̄ → s`, at text sorts `S̄ → S`, each of
    which passes: `SortK{}`/`SortKItem{}` where `s` is K/KItem; else a sort whose declaration, by
    either keyword, carries the sort hook of `s`'s domain, and for a collection domain the sort's `element{}()`
    symbol declared at "SortKItem{} for LIST.List and SET.Set, SortKItem{}, SortKItem{} for
    MAP.Map". A MAP or SET hook at a cell collection's sort (`cellCollSort`, (5)'s reader's test,
    entry.toml:270) is in reach (`.cellColl`), with no spec sentence: (5)'s convention is stated
    over values, and a cell Set's shared instance is kk:t207-hook-result-sort (5)'s (t405:272). A sort that fails puts
    the declaration under kk:t207-hook-result-sort (6), (7); a sort at which (2) names no test (Endianness, RangeMap)
    leaves it unread.
  - A and B at literal tuples (`hookLitAxiom?`), where the arguments and the result are literal
    sorts: "f(v1, ..., vn) = w" as `axiom{R} \equals{S,R}(f(\dv(v̄)), \dv{S}(w))`; "\not(\ceil(f(v1,
    ..., vn)))" as `axiom{R} \not{R}(\ceil{S,R}(f(\dv(v̄))))` where the model has no value and the
    point is not `silent`; at a silent point "it holds nothing".
  - SET.concat's nilpotence, (4)'s pattern (`nilpotentAxiom?`), `e` the sort's `element{}` symbol.
  - D at each sort declared with `hook{}("INT.Int")` by either keyword (`hookedSorts`, (3),
    entry.toml:376), at every literal of Int's token syntax (`intTok?`): each `\dv` one element
    (`dvOneAx`), literals of different integers apart (`dvApartAx`), literals of one integer equal
    (`dvSameAx`); the same first two at every String literal (`dvStringSentences`, :383).
  - RULINGS-T405D's finite sentences (`domainSentences`, joined to `SpecConv.convSentences`): Bool's
    four (:382), Int's `\mu` at each INT.add or INT.sub symbol (:381), and at each library
    collection (`collAts`) kk:t34-collection-values `[ruling.kore]` (2)(a)-(b), kk:t36-map-concat `[ruling.kore]` (2)-(3) and
    t405 (4)'s union at disjoint sets. What (3) leaves as a hypothesis or open is
    `DomainCondition`, with no sentence. Not written yet: Float's literal sentences (no reader of
    Float's token syntax in the Lean surface).
  - t34 (2)(c), distinct collections, a schema over n and m at each collection of `collAts`
    (`collDistinctSentences`, entry.toml:53). It is proved in the standard interpretation at a
    collection of the semantics, a `CollSig` (`CollDistinctModel.collDistinctModel`), and is not
    yet linked to `collAts` (ticket coll-text-link), as (2)(a) and (b) are not.

  **`hookPremises k .cellCollHookCarries`** (`kk:t207-hook-result-sort#hook-carries`): (4)'s nilpotence at a cell
  Set's concatenation (t207 (5)) and outside the reach (t207 (6), (7)); no literal sentence and no
  MAP.concat form (t405 (5) states the shared key over values, entry.toml:271, with no pattern).

  **In `SpecConv.lean` (L2b):** the restricted rule sentences and the step closure (t02, t03's two
  readings), injection coherence and injectivity (t399), injections apart (t401).
-/
import KcoreSpec.Kore.Gamma
import KcoreSpec.Hooks

set_option autoImplicit false

namespace KCore.Spec

open ML KoreAML

/-! ## Reading the text's declarations -/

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

/-- An attribute of that name is among `as` (at any arguments). -/
def hasAttr (as : List Kore.AppPattern) (n : String) : Bool := as.any (·.head.ident.name = n)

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

/-- A cell collection's sort, kk:t405-hook-attribute `[ruling.kore]` (5)'s reader's test (entry.toml:270), from the
written declarations: `S` is declared with `hook{}("SET.Set")` or `hook{}("MAP.Map")`; (a) `S` is the
argument sort of a symbol declared with `cell{}()`, its only argument (a `*` cell is the only child
of its parent, k-tutorial 17_cell_multiplicity/README.md:82-83); (b) the symbol `S`'s `element{}()` attribute names
is declared at `(C)` for SET.Set, and at `(K, C)` for MAP.Map, where `C` is the result sort of a
symbol declared with `cell{}()`, and for MAP.Map `K` is that symbol's first argument sort. -/
def cellCollSort (k : Kore.Definition) : Kore.KSort → Bool
  | S@(.ctor C []) =>
    let cells := (symDecls k).filter (hasAttr ·.attrs "cell")
    let elemAt (es : List Kore.KSort) : Bool :=
      match elementSym? k C.ident.name with
      | some e => (symDecls k).any fun d => decide (d.name = e) && decide (d.args = es)
      | none => false
    cells.any (fun c => decide (c.args = [S])) &&
      match sortHook? k C.ident.name with
      | some "SET.Set" => cells.any fun c => elemAt [c.result]
      | some "MAP.Map" => cells.any fun c => match c.args with
        | K :: _ => elemAt [K, c.result]
        | [] => false
      | _ => false
  | _ => false

/-- The translated item of an axiom of the text (as `Theory.ofDefinition` translates it). -/
def axiomItem (k : Kore.Definition) (ad : AxiomDecl) : Item :=
  trAxiom k.symbolDecls k.aliasNames ad

/-- The item of a sentence a reading states, labelled by the reading's key. -/
def readingItem (k : Kore.Definition) (key : String) (ax : Kore.Axiom) : Item :=
  axiomItem k ⟨0, key, ax⟩

theorem ofDefinition_axioms (k : Kore.Definition) :
    (Theory.ofDefinition k).axioms = k.axiomDecls.map (axiomItem k) := rfl

/-! ## The sorts at which t405 states a domain (kk:t405-hook-attribute (2)) -/

/-- The sort `Sort{N}{}`. -/
def namedSort (N : String) : Kore.KSort := .ctor ⟨⟨N⟩⟩ []

/-- The sort hook of each registry domain a reader can test (t405 `[ruling.kore]` (2): "a sort
declared with the sort hook of H's domain"). -/
def domainHooks : List (Srt × String) :=
  [(Srt.int, "INT.Int"), (Srt.bool, "BOOL.Bool"), (Srt.string, "STRING.String"),
   (Srt.bytes, "BYTES.Bytes"), (Srt.float, "FLOAT.Float"),
   (Srt.map, "MAP.Map"), (Srt.set, "SET.Set"), (Srt.list, "LIST.List")]

/-- The element sorts K's text gives each collection domain (t405 `[ruling.kore]` (2): "SortKItem{}
for LIST.List and SET.Set, SortKItem{}, SortKItem{} for MAP.Map, domains.md:205-207"). -/
def collElems : List (String × List Kore.KSort) :=
  [("LIST.List", [namedSort "SortKItem"]), ("SET.Set", [namedSort "SortKItem"]),
   ("MAP.Map", [namedSort "SortKItem", namedSort "SortKItem"])]

/-- t405 `[ruling.kore]` (2)'s test of one sort `S` of the text at the registry sort `s` of H's
declaration: `SortK{}` at K, `SortKItem{}` at KItem, else a sort whose declaration (either keyword)
carries the domain's sort hook, and at a collection domain whose `element{}()` symbol is declared at the
element sorts `collElems` gives. `none`: (2) names no test at `s` (Endianness, a range map). -/
def sortReach (k : Kore.Definition) (s : Srt) (S : Kore.KSort) : Option Bool :=
  if s = Srt.k then some (decide (S = namedSort "SortK"))
  else if s = Srt.kitem then some (decide (S = namedSort "SortKItem"))
  else (List.lookup s domainHooks).map fun dom => match S with
    | .ctor C [] =>
      decide (sortHook? k C.ident.name = some dom) &&
        match List.lookup dom collElems with
        | none => true
        | some es => match elementSym? k C.ident.name with
          | some e => (symDecls k).any fun d => decide (d.name = e) && decide (d.args = es)
          | none => false
    | _ => false

/-- A cell collection's sort declared with the sort hook of the registry domain `dom`
(t405 `[ruling.kore]` (5): a collection hook is at a cell collection's sort only for that sort's own
domain, SET.* at a sort hooked SET.Set, MAP.* at one hooked MAP.Map). -/
def cellCollAt (k : Kore.Definition) (dom : Srt) (S : Kore.KSort) : Bool :=
  cellCollSort k S && match S with
    | .ctor C [] => (List.lookup dom domainHooks).any (sortHook? k C.ident.name == some ·)
    | _ => false

/-! ## Errata and held-open sentences -/

/-- Where a form matches: at a sort t405 (2) states the domain at, at a cell collection's sort, or at
neither (t207 (7), a foreign sort). -/
inductive CollKind where
  | library
  | cell
  | foreign
  deriving Repr, DecidableEq

/-- The written-sentence forms a ruling names, matched exactly. -/
inductive SentenceForm where
  /-- The unconditional `axiom{R} \equals{S,R}(f{}(K:S,K:S), K:S)`, up to renaming of `R` and `K`,
  where `f`'s declaration carries `hook{}("H")`, under either keyword, at `f{}(S, S) : S`, and `S` is
  a sort of that `kind` at H's registry domain `dom`:
  - `.library`: `S` passes t405 `[ruling.kore]` (2)'s test at `dom` (`sortReach`: declared with the
    domain's sort hook, its `element{}()` symbol at `SortKItem{}`) and is no cell collection's sort;
  - `.cell`: `S` is declared with the domain's sort hook and is a cell collection's sort
    (`cellCollSort`, t405 (5)'s reader's test): kk:t207-hook-result-sort `[ruling.kore]` (3)'s held-open form.
  - `.foreign`: `S` passes neither t405 (2)'s test nor the cell form's (a signature of t207 (7)):
    t207 `[ruling.kore]` (3)'s second held-open form. The axiom's own attributes
  (`idem{}()` among them) are not part of the form. `f{}` applies no sort arguments, as the form
  writes. -/
  | idemAtHook (hook : String) (dom : Srt) (kind : CollKind)
  deriving Repr, DecidableEq

/-- An erratum: a form a ruling states a compiler writes and the K text does not. `spec` leaves it
out under the ruling's id. -/
structure Erratum where
  /-- The catalogue id of the ruling. -/
  ruling : String
  form : SentenceForm
  /-- Where the form was observed. No definition reads it: the drop is by form alone. -/
  evidence : List String
  deriving Repr

/-- The ruled errata. The hook list of t35 is data, so KRS may extend it. -/
def errata : List Erratum :=
  [{ ruling := "kk:t35-set-concat-overlap"
     form := .idemAtHook "SET.concat" Srt.set .library
     evidence := ["kompile k-7.1.337-4a46d1231473: the prelude of every text it writes \
        (texts/t398-hooked-algebraic-attribute/kore.txt:20)",
       "krust kcompile builds before 3f3f2ac9f (module_to_kore/axioms.rs)"] }]

/-- The symbol `f` and the sort `S` of an axiom of the form
`axiom{R} \equals{S,R}(f{}(K:S,K:S), K:S)`. -/
def idemHead? : Kore.Axiom → Option (String × Kore.KSort)
  | ⟨[R], .equals S (.var R') (.app f [] [.var (.evar x), .var (.evar y)]) (.var (.evar z)), _⟩ =>
    if R' = R ∧ x = y ∧ y = z ∧ x.sort = S then some (f.ident.name, S) else none
  | _ => none

/-- The ruled form exactly, nothing looser (a looser match would drop or hold out user text): kk:t35-set-concat-overlap
`[ruling.kore]` (4), entry.toml:46, "f is a symbol whose declaration carries hook{}("H") … S passes
kk:t405-hook-attribute [ruling.kore] (2)'s test … [and] is not a cell collection's sort", for the
erratum; t207 (5)'s cell Set for the held-open sentence. -/
def SentenceForm.matches (k : Kore.Definition) : SentenceForm → Kore.Axiom → Bool
  | .idemAtHook h dom kind, ax => match idemHead? ax with
    | some (f, S) =>
      let atKind := match kind with
        | .library => sortReach k dom S == some true && !cellCollSort k S
        | .cell => cellCollAt k dom S
        | .foreign => sortReach k dom S != some true && !cellCollAt k dom S
      atKind && (symDecls k).any fun d =>
        d.name = f && d.params.isEmpty && d.args = [S, S] && d.result = S && hookAttr? d.attrs == some h
    | none => false

/-- A held-open sentence: a written sentence whose standing rests on an open entry. `spec` holds it
out under the entry's id; a reading that holds it adds it back as its hypothesis, and no reading
takes a sentence away (NORTH-STAR, "Held-open sentences"). It is neither an erratum nor a refusal,
and it is matched by the exact form the entry's `[ruling.kore]` states. -/
structure HeldOpen where
  /-- The catalogue id of the open entry. -/
  entry : String
  form : SentenceForm
  /-- The keys of the entry's readings that hold the sentence and add it back; there may be none. -/
  heldBy : List String
  deriving Repr

/-- The held-open forms.
- kk:t207-hook-result-sort `[ruling.kore]` (3), at (5)'s point: SET.concat's idem equation at a cell Set. Under t207's
  reading `dedup` it holds and is added back; under `hook-carries` it is false; under `rest` it is
  unstated. Kept in spec with associativity it would fix `A·A = A` at an overlap: `dedup`, chosen by
  default.
- kk:t207-hook-result-sort `[ruling.kore]` (3), at (7)'s point: the same equation at a sort that passes neither t405
  (2)'s test nor the cell form's. Under `hook-carries` and `dedup` (hook-carries' at (7)) it is false, under
  `rest` unstated: no reading adds it back. Whether it is an erratum is t207 `[ruling]` (10), unruled.
The library Set's idem equation is erratum kk:t35-set-concat-overlap, matched at `.library`; with the two forms here the
three reach every such equation at a symbol hooked SET.concat. -/
def heldOpen : List HeldOpen :=
  [{ entry := "kk:t207-hook-result-sort", form := .idemAtHook "SET.concat" Srt.set .cell, heldBy := ["kk:t207-hook-result-sort#dedup"] },
   { entry := "kk:t207-hook-result-sort", form := .idemAtHook "SET.concat" Srt.set .foreign, heldBy := [] }]

/-- The held-open axioms a reading with key `key` adds back. -/
def heldBack (k : Kore.Definition) (key : String) : List AxiomDecl :=
  k.axiomDecls.filter fun ad =>
    (errata.find? (·.form.matches k ad.ax)).isNone &&
      (heldOpen.find? (·.form.matches k ad.ax)).any (·.heldBy.contains key)

/-! ## `spec` -/

/-- A written rewrite axiom `\rewrites{S}(L, R)`. -/
def isRewrite : Kore.Pattern → Bool
  | .rewrites .. => true
  | _ => false

/-- The function an equation axiom is of, by the key of kk:t12-eq-priority-owise `[ruling.kore]`,
"The priority restriction of equations": the axiom's pattern is
`\implies{R}(P, \equals{S,R}(f(T̄), Q))`, `f` declared with `function{}()`, and the axiom has no
`simplification` attribute. No other attribute is read. -/
def eqnHead? (k : Kore.Definition) (ax : Kore.Axiom) : Option SymDecl :=
  if hasAttr ax.attributes "simplification" then none else
  match ax.pattern with
  | .implies R _ (.equals _ R' (.app f _ _) _) =>
    if R' = R then
      (symDecls k).find? (fun d => d.name = f.ident.name && hasAttr d.attrs "function")
    else none
  | _ => none

/-- A bare `\equals` is no equation axiom: the errata's and the held-open forms (`idemHead?`) are
none, so `dropOf?`'s order between them and the equation axioms decides nothing. -/
theorem eqnHead?_equals (k : Kore.Definition) (ax : Kore.Axiom) {a b : Kore.KSort}
    {p q : Kore.Pattern} (h : ax.pattern = .equals a b p q) : eqnHead? k ax = none := by
  unfold eqnHead?; rw [h]; split <;> rfl

/-- Why `spec` leaves an axiom out: the id of the ruling, or `none` if it keeps it. A rewrite axiom
that is no claim is left out as written and enters restricted (kk:t02-step-successors (1), (3): `SpecConv.lean`).
So is an equation axiom (`eqnHead?`): it enters with its premise restricted to where no equation
axiom of its function of a smaller number applies (kk:t12-eq-priority-owise `[ruling.kore]`;
`SpecConv.lean`'s `eqSpec`), which is the written axiom where it has no such sibling
(`eqAxiom?_alone`). -/
def dropOf? (k : Kore.Definition) (ad : AxiomDecl) : Option String :=
  if hasAttr ad.ax.attributes "simplification" then some "kk:t217-simp-ens"
  else if isRewrite ad.ax.pattern then some "kk:t02-step-successors"
  else if (eqnHead? k ad.ax).isSome then some "kk:t12-eq-priority-owise"
  else match (errata.find? (·.form.matches k ad.ax)).map (·.ruling) with
    | some r => some r
    | none => (heldOpen.find? (·.form.matches k ad.ax)).map (·.entry)

def keptAxioms (k : Kore.Definition) : List AxiomDecl :=
  k.axiomDecls.filter fun ad => (dropOf? k ad).isNone

/-- The axioms left out, each with the ruling or open entry that leaves it out. -/
def droppedAxioms (k : Kore.Definition) : List (AxiomDecl × String) :=
  k.axiomDecls.filterMap fun ad => (dropOf? k ad).map (ad, ·)

/-- The written sentences the text's theory keeps: `Theory.ofDefinition k`'s signature and its kept
axioms. The conventions (the restricted rule sentences, the step closure, t399, t401) are added by
`SpecConv.lean`'s `specFull`. -/
def specSentences (k : Kore.Definition) : List Item :=
  (Theory.ofDefinition k).signature ++ (keptAxioms k).map (axiomItem k)

/-- Every sentence of `spec` is one of `Theory.ofDefinition k`. -/
theorem specSentences_sub (k : Kore.Definition) :
    ∀ it ∈ specSentences k, it ∈ (Theory.ofDefinition k).all := by
  intro it h
  simp only [specSentences, List.mem_append, List.mem_map] at h
  simp only [Theory.all, List.mem_append, ofDefinition_axioms, List.mem_map]
  rcases h with h | ⟨ad, had, rfl⟩
  · exact .inl h
  · exact .inr ⟨ad, (List.mem_filter.mp had).1, rfl⟩

/-! ## The finite readings -/

/-- The finite readings, by catalogue entry and reading name.

`nilpotent-hook`, once a name under kk:t35-set-concat-overlap, is not among them: t405 `[ruling.kore]` (4) rules the form,
`\forall E. \forall A. \forall B. \not(\ceil(f(f(e(E),A), f(e(E),B))))`, and states it at every
element, which (3)'s collection no-junk makes a statement at values; it is in `hookSpec`. -/
inductive ReadingId where
  | ctorNoConfusion
  | ctorsForSort
  | functionalAttr
  /-- placeholder until RULINGS-INJ names it; retired (`SpecConv.liveReadings`) -/
  | setIdemAsWritten
  /-- kk:t207-hook-result-sort's reading `dedup`: SET.concat at a cell Set is idempotent on overlap. It adds back the
  held-open written idem sentence at a cell Set (`heldOpen`). It and `kk:t207-hook-result-sort#hook-carries`
  (`HookReadingId.cellCollHookCarries`) are alternatives: together they have no model where a cell
  Set has an element. -/
  | cellSetDedup
  deriving Repr, DecidableEq

def ReadingId.key : ReadingId → String
  | .ctorNoConfusion => "kk:t396-ctor-attribute-alone#no-confusion"
  | .ctorsForSort => "kk:t396-ctor-attribute-alone#constructors-for-sort"
  | .functionalAttr => "kk:t397-functional-attribute-alone#functional-axiom"
  | .setIdemAsWritten => "kk:t35-set-concat-overlap#silent-hook"
  | .cellSetDedup => "kk:t207-hook-result-sort#dedup"

def ReadingId.placeholder : ReadingId → Bool
  | .setIdemAsWritten => true
  | _ => false

def evarK (n : String) (s : Kore.KSort) : Kore.EVar := ⟨⟨⟨n⟩⟩, s⟩

/-- The variables `p0:s₀, p1:s₁, …`. -/
def argVars (p : String) (ss : List Kore.KSort) : List Kore.Pattern :=
  (List.range ss.length).zip ss |>.map fun (i, s) => .var (.evar (evarK (p ++ toString i) s))

/-- `f{α₁,…,αₙ}(φ̄)` at the declaration's own sort parameters. -/
def appD (d : SymDecl) (ps : List Kore.Pattern) : Kore.Pattern :=
  .app ⟨⟨d.name⟩⟩ (d.params.map .var) ps

/-- `x₁ ∧ y₁, …` at the argument sorts. -/
def andArgs (ss : List Kore.KSort) (xs ys : List Kore.Pattern) : List Kore.Pattern :=
  (ss.zip (xs.zip ys)).map fun (s, x, y) => .and s [x, y]

/-- No confusion of `c` with itself: `c(X̄) ∧ c(Ȳ) → c(X̄ ∧ Ȳ)`. -/
def noConfusionSelf (c : SymDecl) : Kore.Axiom :=
  let xs := argVars "X" c.args; let ys := argVars "Y" c.args
  ⟨c.params, .implies c.result (.and c.result [appD c xs, appD c ys]) (appD c (andArgs c.args xs ys)), []⟩

/-- No confusion of two constructors: `¬(c(X̄) ∧ d(Ȳ))`. -/
def noConfusionPair (c d : SymDecl) : Kore.Axiom :=
  ⟨(c.params ++ d.params).eraseDups,
    .not c.result (.and c.result [appD c (argVars "X" c.args), appD d (argVars "Y" d.args)]), []⟩

/-- The unordered pairs of a list, by position. -/
def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: as => as.map (a, ·) ++ pairs as

/-- A sort variable not among `ps`: `R`, `R'`, `R''`, … -/
def freshR (ps : List Kore.SortVar) : Kore.SortVar :=
  let names := ps.map (·.ident.ident.name)
  let rec go : Nat → String → String
    | 0, s => s
    | n + 1, s => if names.contains s then go n (s ++ "'") else s
  ⟨⟨⟨go (names.length + 1) "R"⟩⟩⟩

/-- The functional sentence: `∃Val:s. Val = f(X̄)`. -/
def functionalAxiom (f : SymDecl) : Kore.Axiom :=
  let R := freshR f.params
  let v : Kore.Pattern := .var (.evar (evarK "Val" f.result))
  ⟨R :: f.params, .exist (.var R) (evarK "Val" f.result)
    (.equals f.result (.var R) v (appD f (argVars "X" f.args))), []⟩

/-- The one-step coverage sentence of SortK: every element is dotk or a kseq of a KItem and a K
(kk:t396-ctor-attribute-alone entry.toml:178-179, reading constructors-for-sort; t104 entry.toml:36).
It is not t104 (c) at entry.toml:88, whose μ states finiteness. -/
def seqNoJunkAx : Kore.Axiom :=
  let K := KoreAML.srt "K"
  let xs := numbered "X" 0 ["KItem", "K"]
  ⟨[], .or K [KoreAML.ap "dotk" [], KoreAML.existsAll K xs (KoreAML.ap "kseq" (vars xs))], []⟩

/-- Under t396's constructors-for-sort, t104 entry.toml:36 gives the sequence constructors
no confusion and the one-step no junk of introduction-to-matching-logic.tex:1002-1009.
Coverage by these two constructors requires that they exhaust the constructors at SortK. -/
def seqCtorAxioms (k : Kore.Definition) : List Kore.Axiom := Id.run do
  let K := KoreAML.srt "K"
  let cs := (symDecls k).filter fun d => d.attrs.any fun a => a.head.ident.name == "constructor" && a.sorts.isEmpty && a.args.isEmpty
  let some ks := cs.find? (fun d => d.name == "kseq" && d.params.isEmpty &&
      d.args = [KoreAML.srt "KItem", K] && d.result = K) | return []
  let some dk := cs.find? (fun d => d.name == "dotk" && d.params.isEmpty &&
      d.args.isEmpty && d.result = K) | return []
  let other := cs.any fun d => d != ks && d != dk && (d.result = K || d.result matches .var _)
  return [noConfusionPair ks dk, noConfusionSelf ks] ++ (if other then [] else [seqNoJunkAx])

/-- The sentences each finite reading states, as KORE axioms. -/
def readingAxioms (k : Kore.Definition) : ReadingId → List Kore.Axiom
  | .ctorNoConfusion =>
    let cs := (symDecls k).filter (hasAttr ·.attrs "constructor")
    cs.map noConfusionSelf ++
      ((pairs cs).filter fun (c, d) => c.name ≠ d.name && c.result = d.result).map
        fun (c, d) => noConfusionPair c d
  | .ctorsForSort => seqCtorAxioms k
  | .functionalAttr => ((symDecls k).filter (hasAttr ·.attrs "functional")).map functionalAxiom
  | .setIdemAsWritten => ((droppedAxioms k).filter (·.2 = "kk:t35-set-concat-overlap")).map (·.1.ax)
  | .cellSetDedup => (heldBack k ReadingId.cellSetDedup.key).map (·.ax)

/-- The items of a finite reading. `kk:t35-set-concat-overlap#silent-hook` gives back the axioms the erratum form
leaves out, and `kk:t207-hook-result-sort#dedup` the held-open ones, each translated exactly as `spec` would have. -/
def readings (k : Kore.Definition) : ReadingId → List Item
  | .setIdemAsWritten => ((droppedAxioms k).filter (·.2 = "kk:t35-set-concat-overlap")).map (axiomItem k ·.1)
  | .cellSetDedup => (heldBack k ReadingId.cellSetDedup.key).map (axiomItem k ·)
  | R => (readingAxioms k R).map (readingItem k R.key)

/-! ## The hook conventions (kk:t405-hook-attribute, settled) -/


/-- The registry hook and its library signature of a declaration with `hook{}("H")`, whatever the
sentence's keyword (t405 `[ruling.kore]` (2)). -/
def hookOf? (d : SymDecl) : Option (Sym × CtorSig) := do
  guard d.params.isEmpty
  let h ← regHookOf (← hookAttr? d.attrs)
  let sig ← hookSigs.find? (·.name == h)
  guard (sig.args.length = d.args.length)
  pure (h, sig)

/-- Where a hooked declaration's sentences go. -/
inductive HookReach where
  /-- every sort passes (2)'s test: t405's conventions, in spec -/
  | spec
  /-- some sort fails it: outside t405, kk:t207-hook-result-sort (6), (7) (`kk:t207-hook-result-sort#hook-carries`) -/
  | foreign
  /-- a MAP or SET hook at a cell collection's sort of its own domain (`cellCollAt`): in t405's reach
  by `[ruling.kore]` (5). A collection hook at a cell collection's sort of the other domain is at no
  sort at which K's text states it ((2)): `foreign`. Its convention is stated over values with no KORE form,
  and SET.concat at two collections sharing an instance is kk:t207-hook-result-sort (5)'s open point (t405:272), so
  spec holds no sentence here and nilpotence goes to `cellCollHookCarries`. -/
  | cellColl
  /-- no sort fails and (2) names no test at some sort: unread -/
  | unread
  deriving Repr, DecidableEq

def hookReach? (k : Kore.Definition) (d : SymDecl) : Option HookReach := do
  let (_, sig) ← hookOf? d
  let collDom? : Option Srt := (hookAttr? d.attrs).bind fun H =>
    if H.toList.take 4 = ['M', 'A', 'P', '.'] then some Srt.map
    else if H.toList.take 4 = ['S', 'E', 'T', '.'] then some Srt.set else none
  if let some dom := collDom? then
    let cs := (d.result :: d.args).filter (cellCollSort k)
    if !cs.isEmpty then
      return if cs.all (cellCollAt k dom) then .cellColl else .foreign
  let rs := (sig.args.zip d.args ++ [(sig.result, d.result)]).map fun (s, S) => sortReach k s S
  pure <| if rs.any (· = some false) then .foreign else if rs.all (· = some true) then .spec else .unread

/-- The registry sorts whose values the text writes as `\dv` literals. -/
def litSorts : List Srt := [Srt.int, Srt.bool, Srt.string, Srt.bytes, Srt.float]

/-- A literal of the registry sort `s` (`dvOK` at the sort, with no library). -/
def litOf (s : Srt) : Lit → Bool
  | .int _ => s == Srt.int
  | .bool _ => s == Srt.bool
  | .tok t => s == Srt.string || (s == Srt.bytes && t.toList.all (·.toNat < 256))
  | .float p e b => s == Srt.float && KFloat.ok p e b

def sortR : Kore.SortVar := ⟨⟨⟨"R"⟩⟩⟩

/-- The registry values of literals `ls` at the signature's argument sorts. -/
def litVals (sig : CtorSig) (ls : List Lit) : List GroundTerm :=
  (sig.args.zip ls).map fun (s, l) => GroundTerm.dv s l

/-- The pattern t405 A and B state of `lhs = f(v̄)` at the literals `ls` (`[ruling.kore]` (2)):
where the hook's model (`hook`) states the value `w`, `\equals{S,R}(lhs, w)`; where it states
none, at a point that is not silent, `\not{R}(\ceil{S,R}(lhs))`; at a silent point nothing. -/
def litRhs? (h : Sym) (sig : CtorSig) (S : Kore.KSort) (ls : List Lit) (lhs : Kore.Pattern) :
    Option Kore.Pattern :=
  match hook h (litVals sig ls) with
  | some (some (.dv _ w)) =>
    if litOf sig.result w then some (.equals S (.var sortR) lhs (.dv S w.text)) else none
  | some none =>
    if silent h (litVals sig ls) then none else some (.not (.var sortR) (.ceil S (.var sortR) lhs))
  | _ => none

/-- t405 A and B at a tuple of literals: `axiom{R} φ` with `φ` from `litRhs?`, where every argument
and the result are literal sorts. The reach is `hookReach?`'s. -/
def hookLitAxiom? (d : SymDecl) (ls : List Lit) : Option Kore.Axiom := do
  let (h, sig) ← hookOf? d
  guard (ls.length = d.args.length && (sig.result :: sig.args).all litSorts.contains &&
    (sig.args.zip ls).all fun (s, l) => litOf s l)
  let lhs : Kore.Pattern := .app ⟨⟨d.name⟩⟩ [] ((d.args.zip ls).map fun (S, l) => .dv S l.text)
  let φ ← litRhs? h sig d.result ls lhs
  pure ⟨[sortR], φ, []⟩

/-- t405 `[ruling.kore]` (4), SET.concat's nilpotence over values, at `f` hooked SET.concat at
`f(S, S) : S` with `e` the sort's `element{}` symbol, `e(Es) : S`:
`axiom{R} \forall{R}(E:Es, \forall{R}(A:S, \forall{R}(B:S,
  \not{R}(\ceil{S,R}(f(f(e(E), A), f(e(E), B)))))))`. -/
def nilpotentAxiom? (k : Kore.Definition) (d : SymDecl) : Option Kore.Axiom := do
  let (h, _) ← hookOf? d
  guard (h = setConcat)
  let S := d.result
  guard (d.args = [S, S])
  let C ← match S with | .ctor C [] => some C.ident.name | _ => none
  let e ← elementSym? k C
  let ed ← (symDecls k).find? (·.name = e)
  guard (ed.params.isEmpty && decide (ed.result = S))
  let Es ← match ed.args with | [Es] => some Es | _ => none
  let E := evarK "E" Es; let A := evarK "A" S; let B := evarK "B" S
  let f (x y : Kore.Pattern) : Kore.Pattern := .app ⟨⟨d.name⟩⟩ [] [x, y]
  let eE : Kore.Pattern := .app ⟨⟨e⟩⟩ [] [.var (.evar E)]
  let body : Kore.Pattern := f (f eE (.var (.evar A))) (f eE (.var (.evar B)))
  let R : Kore.KSort := .var sortR
  pure ⟨[sortR], .forall R E (.forall R A (.forall R B (.not R (.ceil S R body)))), []⟩

/-- The hook sentences of the declarations `hookReach?` puts in `b`, labelled `key`: the literal
tuples in `.spec` only (outside the reach no sort is a literal carrier the ruling names), and (4)'s
nilpotence in either. An infinite schema, so premises, not a list. -/
def hookSentences (k : Kore.Definition) (b : HookReach) (key : String) : Premises KoreAML.Sym := fun φ =>
  ∃ d ∈ symDecls k, hookReach? k d = some b ∧
    ((b = .spec ∧ ∃ ls ax, hookLitAxiom? d ls = some ax ∧ φ = (readingItem k key ax).pat) ∨
      ∃ ax, nilpotentAxiom? k d = some ax ∧ φ = (readingItem k key ax).pat)

/-! ### t405 D at Int -/

/-- The integer a literal of Int's token syntax writes, `r"[\\+\\-]?[0-9]+"` (domains.md:1215, K
7.1.337; t405 `[ruling.kore]` (3): "for every literal of Int's token syntax, whether or not the
text writes it"). -/
def intTok? (s : String) : Option Int :=
  let digits (cs : List Char) : Option Nat :=
    if !cs.isEmpty && cs.all Char.isDigit then some (cs.foldl (fun n c => 10 * n + (c.toNat - 48)) 0)
    else none
  match s.toList with
  | '+' :: cs => (digits cs).map Int.ofNat
  | '-' :: cs => (digits cs).map fun n => -(n : Int)
  | cs => (digits cs).map Int.ofNat

/-- The sorts the text declares with `hook{}("H")` and no sort parameter, by either keyword
(t405 `[ruling.kore]` (3), entry.toml:376: "whichever keyword declares the sort (hooked-sort or
sort) ..., at a sort with no sort parameter"). -/
def hookedSorts (k : Kore.Definition) (H : String) : List Kore.KSort :=
  k.modules.flatMap fun m => m.sentences.filterMap fun
    | .hookedSort s =>
      if s.sortVars.isEmpty && hookAttr? s.attributes = some H then some (.ctor s.sort []) else none
    | .sort s =>
      if s.sortVars.isEmpty && hookAttr? s.attributes = some H then some (.ctor s.sort []) else none
    | _ => none

/-- The sorts the text declares with `hook{}("INT.Int")`, by either keyword (t405 `[ruling.kore]` (3)). -/
def intSorts (k : Kore.Definition) : List Kore.KSort := hookedSorts k "INT.Int"

/-- "every \dv of the sort is one element of it", in the functional shape (`functionalAxiom`):
`axiom{R} \exists{R}(X:S, \equals{S,R}(X:S, \dv{S}("n")))`. -/
def dvOneAx (S : Kore.KSort) (n : String) : Kore.Axiom :=
  ⟨[sortR], .exist (.var sortR) (evarK "X" S)
    (.equals S (.var sortR) (.var (.evar (evarK "X" S))) (.dv S n)), []⟩

/-- "two \dv of different integers are different elements", in the no-confusion shape
(`noConfusionPair`): `axiom{} \not{S}(\and{S}(\dv{S}("n"), \dv{S}("m")))`. -/
def dvApartAx (S : Kore.KSort) (n m : String) : Kore.Axiom :=
  ⟨[], .not S (.and S [.dv S n, .dv S m]), []⟩

/-- "\dv{S}("n") denotes the integer n": two literals of one integer, one element,
`axiom{R} \equals{S,R}(\dv{S}("n"), \dv{S}("m"))`. -/
def dvSameAx (S : Kore.KSort) (n m : String) : Kore.Axiom :=
  ⟨[sortR], .equals S (.var sortR) (.dv S n) (.dv S m), []⟩

/-- t405 D's literal sentences at each Int sort, `[ruling.kore]` (3), entry.toml:376-380: at the
strings `intTok?` reads (an optional sign, then digits; :379 "007" and "7", "+7" and "7", "-0" and
"0" write one integer). Its "no other element" is `intMuAx` or the hypothesis `intNoOther`. -/
def dvIntSentences (k : Kore.Definition) : Premises KoreAML.Sym := fun φ =>
  ∃ S ∈ intSorts k, ∃ n m : String, ∃ i j : Int, intTok? n = some i ∧ intTok? m = some j ∧
    (φ = (readingItem k "kk:t405-hook-attribute" (dvOneAx S n)).pat ∨
     (i ≠ j ∧ φ = (readingItem k "kk:t405-hook-attribute" (dvApartAx S n m)).pat) ∨
     (i = j ∧ n ≠ m ∧ φ = (readingItem k "kk:t405-hook-attribute" (dvSameAx S n m)).pat))

/-! ### t405 D at Int's no junk, Bool and String; t34 and t36 at the collections -/

/-- `f{}(φ̄)`, no sort arguments, as the rulings' forms write the hooked symbols. -/
def app0 (f : String) (ps : List Kore.Pattern) : Kore.Pattern := .app ⟨⟨f⟩⟩ [] ps

def evP (n : String) (s : Kore.KSort) : Kore.Pattern := .var (.evar (evarK n s))

def kItemSort : Kore.KSort := namedSort "SortKItem"

/-- The declarations with `hook{}("H")`, no sort parameter, at `args → res`, by either keyword. -/
def hookedAt (k : Kore.Definition) (H : String) (args : List Kore.KSort) (res : Kore.KSort) :
    List SymDecl :=
  (symDecls k).filter fun d =>
    d.params.isEmpty && decide (hookAttr? d.attrs = some H) && decide (d.args = args) && decide (d.result = res)

/-- t405 `[ruling.kore]` (3), entry.toml:381, Int's "no other element" at a symbol `f` hooked
INT.add (or INT.sub) at `(S, S) : S`:
`axiom{} \mu{}(@X:S, \or{S}(\dv{S}("0"), \or{S}(f{}(@X:S, \dv{S}("1")), f{}(@X:S, \dv{S}("-1")))))`. -/
def intMuAx (S : Kore.KSort) (f : String) : Kore.Axiom :=
  let X : Kore.SVar := ⟨⟨⟨"X"⟩⟩, S⟩
  ⟨[], .mu X (.or S [.dv S "0", .or S [app0 f [.var (.svar X), .dv S "1"], app0 f [.var (.svar X), .dv S "-1"]]]), []⟩

/-- The symbols t405 (3) closes an Int sort `S` under (:381): those hooked INT.add or INT.sub at
`(S, S) : S`. -/
def intStepSyms (k : Kore.Definition) (S : Kore.KSort) : List SymDecl :=
  hookedAt k "INT.add" [S, S] S ++ hookedAt k "INT.sub" [S, S] S

/-- t405 `[ruling.kore]` (3), entry.toml:382, at a sort hooked BOOL.Bool: `true` and `false` each
one element, apart, and "no other element" as `axiom{} \or{S}(\dv{S}("true"), \dv{S}("false"))`. -/
def boolAxioms (S : Kore.KSort) : List Kore.Axiom :=
  [dvOneAx S "true", dvOneAx S "false", dvApartAx S "true" "false",
   ⟨[], .or S [.dv S "true", .dv S "false"], []⟩]

/-- A collection sort with its unit, element and concatenation, kk:t34-collection-values `[ruling.kore]` (2),
t34 entry.toml:50: `S` hooked `dom` passing t405 (2)'s test (`sortReach`, its element at
`SortKItem{}`, or `SortKItem{}, SortKItem{}` for MAP.Map), and symbols hooked with the unit, element
and concat hooks of `S`'s domain at `() : S`, `(SortKItem{}…) : S`, `(S, S) : S`; "every choice of
such symbols gives the sentences". A cell collection's sort (`cellCollSort`, t405 (5)) is left out:
its sentences are (5)'s, under the Set freeze. -/
structure CollAt where
  dom : String
  S : Kore.KSort
  unit : String
  elem : String
  concat : String
  deriving Repr, DecidableEq

/-- The collection domains: the registry sort, the sort hook, and the unit, element and concat hooks. -/
def collDomains : List (Srt × String × String × String × String) :=
  [(Srt.list, "LIST.List", "LIST.unit", "LIST.element", "LIST.concat"),
   (Srt.set, "SET.Set", "SET.unit", "SET.element", "SET.concat"),
   (Srt.map, "MAP.Map", "MAP.unit", "MAP.element", "MAP.concat")]

def collAts (k : Kore.Definition) : List CollAt :=
  collDomains.flatMap fun (s, dom, hu, he, hc) =>
    ((hookedSorts k dom).filter fun S => decide (sortReach k s S = some true) && !cellCollSort k S).flatMap
      fun S =>
        let es := (List.lookup dom collElems).getD []
        (hookedAt k hu [] S).flatMap fun u => (hookedAt k he es S).flatMap fun e =>
          (hookedAt k hc [S, S] S).map fun c => ⟨dom, S, u.name, e.name, c.name⟩

/-- kk:t34-collection-values `[ruling.kore]` (2)(a), entry.toml:51, no junk: LIST and SET
`axiom{} \mu{}(@X:S, \or{S}(UNIT{}(), \exists{S}(E:SortKItem{}, CONCAT{}(ELEM{}(E:SortKItem{}), @X:S))))`;
MAP the same with `\exists{S}(K:SortKItem{}, \exists{S}(V:SortKItem{}, CONCAT{}(ELEM{}(K, V), @X:S)))`. -/
def collMuAx (c : CollAt) : Kore.Axiom :=
  let X : Kore.SVar := ⟨⟨⟨"X"⟩⟩, c.S⟩
  let body : Kore.Pattern :=
    if c.dom = "MAP.Map" then
      .exist c.S (evarK "K" kItemSort) (.exist c.S (evarK "V" kItemSort)
        (app0 c.concat [app0 c.elem [evP "K" kItemSort, evP "V" kItemSort], .var (.svar X)]))
    else .exist c.S (evarK "E" kItemSort) (app0 c.concat [app0 c.elem [evP "E" kItemSort], .var (.svar X)])
  ⟨[], .mu X (.or c.S [app0 c.unit [], body]), []⟩

/-- `axiom{R} \equals{S,R}(l, r)`. -/
def eqAx (S : Kore.KSort) (l r : Kore.Pattern) : Kore.Axiom := ⟨[sortR], .equals S (.var sortR) l r, []⟩

/-- `axiom{R} \exists{R}(Z:S, \equals{S,R}(Z:S, φ))`: `φ` one element. -/
def oneAx (S : Kore.KSort) (φ : Kore.Pattern) : Kore.Pattern :=
  .exist (.var sortR) (evarK "Z" S) (.equals S (.var sortR) (evP "Z" S) φ)

/-- kk:t34-collection-values `[ruling.kore]` (2)(b), entry.toml:52, order: unit on the left and on the right,
associativity; commutativity for SET.Set and MAP.Map; for LIST.List a value at every two elements,
`axiom{R} \exists{R}(Z:S, \equals{S,R}(Z:S, CONCAT{}(A:S, B:S)))`. -/
def collOrderAxs (c : CollAt) : List Kore.Axiom :=
  let S := c.S
  let A := evP "A" S; let B := evP "B" S; let C := evP "C" S
  let f (x y : Kore.Pattern) : Kore.Pattern := app0 c.concat [x, y]
  let u := app0 c.unit []
  let last : Kore.Axiom :=
    if c.dom = "LIST.List" then ⟨[sortR], oneAx S (f A B), []⟩ else eqAx S (f A B) (f B A)
  eqAx S (f u A) A :: eqAx S (f A u) A :: eqAx S (f (f A B) C) (f A (f B C)) :: [last]

/-- kk:t36-map-concat `[ruling.kore]` (2), t36 entry.toml:50, no value at a key in common:
`axiom{R} \not{R}(\ceil{S,R}(CONCAT{}(CONCAT{}(ELEM{}(K, V1), A:S), CONCAT{}(ELEM{}(K, V2), B:S))))`,
`K`, `V1`, `V2` of `SortKItem{}`. -/
def mapSharedKeyAx (c : CollAt) : Kore.Axiom :=
  let S := c.S; let R : Kore.KSort := .var sortR
  let f (x y : Kore.Pattern) : Kore.Pattern := app0 c.concat [x, y]
  let e (v : String) : Kore.Pattern := app0 c.elem [evP "K" kItemSort, evP v kItemSort]
  ⟨[sortR], .not R (.ceil S R (f (f (e "V1") (evP "A" S)) (f (e "V2") (evP "B" S)))), []⟩

/-- kk:t36-map-concat `[ruling.kore]` (3), t36 entry.toml:52, a value at two maps with no key in common:
`axiom{R} \implies{R}(\not{R}(\exists{R}(W:SortKItem{}, \exists{R}(B:S, \equals{S,R}(A:S,
CONCAT{}(ELEM{}(K, W), B:S))))), \exists{R}(Z:S, \equals{S,R}(Z:S, CONCAT{}(ELEM{}(K, V), A:S))))`. -/
def mapDisjointAx (c : CollAt) : Kore.Axiom :=
  let S := c.S; let R : Kore.KSort := .var sortR
  let f (x y : Kore.Pattern) : Kore.Pattern := app0 c.concat [x, y]
  let e (v : String) : Kore.Pattern := app0 c.elem [evP "K" kItemSort, evP v kItemSort]
  ⟨[sortR], .implies R
    (.not R (.exist R (evarK "W" kItemSort) (.exist R (evarK "B" S)
      (.equals S R (evP "A" S) (f (e "W") (evP "B" S))))))
    (oneAx S (f (e "V") (evP "A" S))), []⟩

/-- t405 `[ruling.kore]` (4), entry.toml:387, SET.concat at two sets with no element in common
(not the common-element sentence, which stays `nilpotentAxiom?`):
`axiom{R} \implies{R}(\not{R}(\exists{R}(B:S, \equals{S,R}(A:S, CONCAT{}(ELEM{}(E:SortKItem{}), B:S)))),
\exists{R}(Z:S, \equals{S,R}(Z:S, CONCAT{}(ELEM{}(E:SortKItem{}), A:S))))`. At the library's sorts
only: (5)'s at a cell Set is under the Set freeze. -/
def setDisjointAx (c : CollAt) : Kore.Axiom :=
  let S := c.S; let R : Kore.KSort := .var sortR
  let f (x y : Kore.Pattern) : Kore.Pattern := app0 c.concat [x, y]
  let e : Kore.Pattern := app0 c.elem [evP "E" kItemSort]
  ⟨[sortR], .implies R
    (.not R (.exist R (evarK "B" S) (.equals S R (evP "A" S) (f e (evP "B" S)))))
    (oneAx S (f e (evP "A" S))), []⟩

/-- The finite sentences of t405 D, t34 and t36, each with its ruling's key: Bool's four at each
Bool sort; Int's `\mu` at each INT.add or INT.sub symbol of an Int sort; at each collection, t34
(a) and (b), t36 (2) and (3) at a MAP, t405 (4)'s disjoint union at a SET. -/
def domainAxioms (k : Kore.Definition) : List (String × Kore.Axiom) :=
  ((hookedSorts k "BOOL.Bool").flatMap fun S => (boolAxioms S).map ("kk:t405-hook-attribute", ·)) ++
  ((intSorts k).flatMap fun S => (intStepSyms k S).map fun d => ("kk:t405-hook-attribute", intMuAx S d.name)) ++
  ((collAts k).flatMap fun c =>
    (collMuAx c :: collOrderAxs c).map ("kk:t34-collection-values", ·) ++
    (if c.dom = "MAP.Map" then [("kk:t36-map-concat", mapSharedKeyAx c), ("kk:t36-map-concat", mapDisjointAx c)]
     else if c.dom = "SET.Set" then [("kk:t405-hook-attribute", setDisjointAx c)] else []))

def domainSentences (k : Kore.Definition) : List Item :=
  (domainAxioms k).map fun (key, ax) => readingItem k key ax

/-- t405 D's literal sentences at each String sort, `[ruling.kore]` (3), entry.toml:383: a `\dv`
holds its decoded string (the parser decodes it), so the first sentence at every string and the
second at every two different ones; the third has no instance. -/
def dvStringSentences (k : Kore.Definition) : Premises KoreAML.Sym := fun φ =>
  ∃ S ∈ hookedSorts k "STRING.String", ∃ L M : String,
    φ = (readingItem k "kk:t405-hook-attribute" (dvOneAx S L)).pat ∨
    (L ≠ M ∧ φ = (readingItem k "kk:t405-hook-attribute" (dvApartAx S L M)).pat)

/-! ### kk:t34-collection-values `[ruling.kore]` (2)(c): different collections, different elements

A schema over `n` and `m` (entry.toml:50, 53; the ruling's words are in
KcoreSpec/CollDistinct.lean, with tests of the forms). -/

/-- The `i`-th item variable of a side (`"E"` or `"F"`): `Ei:SortKItem{}`; for a map its key and
value variables are `collItemVar (side ++ "K") i` and `collItemVar (side ++ "V") i`. -/
def collItemVar (side : String) (i : Nat) : Kore.Pattern := evP s!"{side}{i}" kItemSort

/-- `ELEM{}(Ei)`, for MAP.Map `ELEM{}(Ki, Vi)`, at the side's `i`-th variables. -/
def collItemAt (c : CollAt) (side : String) (i : Nat) : Kore.Pattern :=
  if c.dom = "MAP.Map" then app0 c.elem [collItemVar (side ++ "K") i, collItemVar (side ++ "V") i]
  else app0 c.elem [collItemVar side i]

/-- `Tn` from the item `i` on: `collTermFrom c side i n` is `CONCAT{}(ELEM{}(Ei), … CONCAT{}(
ELEM{}(E(i+n-1)), UNIT{}()))`, and `UNIT{}()` at `n = 0`. -/
def collTermFrom (c : CollAt) (side : String) : Nat → Nat → Kore.Pattern
  | _, 0 => app0 c.unit []
  | i, n + 1 => app0 c.concat [collItemAt c side i, collTermFrom c side (i + 1) n]

/-- `Tn(E1, ..., En)` at a side's variables. -/
def collTerm (c : CollAt) (side : String) (n : Nat) : Kore.Pattern := collTermFrom c side 1 n

/-- "A conjunction or disjunction of one pattern below is that pattern." -/
def andOne (S : Kore.KSort) : List Kore.Pattern → Kore.Pattern
  | [p] => p
  | ps => .and S ps

def orOne (S : Kore.KSort) : List Kore.Pattern → Kore.Pattern
  | [p] => p
  | ps => .or S ps

/-- `Q`: the `i`-th item of side `a` is the `j`-th of side `b`, at the sort `S`. -/
def collSameItem (c : CollAt) (a : String) (i : Nat) (b : String) (j : Nat) : Kore.Pattern :=
  let q (x y : Kore.Pattern) : Kore.Pattern := .equals kItemSort c.S x y
  if c.dom = "MAP.Map" then
    .and c.S [q (collItemVar (a ++ "K") i) (collItemVar (b ++ "K") j),
              q (collItemVar (a ++ "V") i) (collItemVar (b ++ "V") j)]
  else q (collItemVar a i) (collItemVar b j)

/-- `P`: the two terms are one collection. -/
def collSame (c : CollAt) (n m : Nat) : Kore.Pattern :=
  let ix (k : Nat) : List Nat := (List.range k).map (· + 1)
  if n = 0 ∧ m = 0 then .top c.S
  else if n = 0 ∨ m = 0 then .bottom c.S
  else if c.dom = "LIST.List" then
    if n = m then andOne c.S ((ix n).map fun i => collSameItem c "E" i "F" i) else .bottom c.S
  else
    andOne c.S (((ix n).map fun i => orOne c.S ((ix m).map fun j => collSameItem c "E" i "F" j)) ++
      ((ix m).map fun j => orOne c.S ((ix n).map fun i => collSameItem c "F" j "E" i)))

/-- kk:t34-collection-values `[ruling.kore]` (2)(c), entry.toml:53, at `n` and `m`:
`axiom{} \implies{S}(\and{S}(Tn(E1, ..., En), Tm(F1, ..., Fm)), P)`. -/
def collDistinctAx (c : CollAt) (n m : Nat) : Kore.Axiom :=
  ⟨[], .implies c.S (.and c.S [collTerm c "E" n, collTerm c "F" m]) (collSame c n m), []⟩

/-- The schema: (c) at every collection of the text (`collAts`) and every `n` and `m`. -/
def collDistinctSentences (k : Kore.Definition) : Premises KoreAML.Sym := fun φ =>
  ∃ c ∈ collAts k, ∃ n m : Nat,
    φ = (readingItem k "kk:t34-collection-values" (collDistinctAx c n m)).pat

/-- What t405 `[ruling.kore]` (3) leaves as a condition on the models, or open. No sentence is
written for any of them; each names the sorts it is about (`domainConditionSorts`).
- `intNoOther` (:381): an Int sort with no symbol hooked INT.add or INT.sub at it: "S has no other
  element" is a hypothesis on the models, keyed on the attribute.
- `floatNoOther` (:384): Float's "no other element", a hypothesis.
- `stringCodePoints`, `stringNoOther` (:383): which code points are characters is open, and with it
  String's `\mu` sentence (placeholders).
- `bytesDomain` (:385): Bytes has no literal sentence (placeholder). -/
inductive DomainCondition where
  | intNoOther
  | floatNoOther
  | stringCodePoints
  | stringNoOther
  | bytesDomain
  deriving Repr, DecidableEq

def DomainCondition.key : DomainCondition → String
  | .intNoOther => "kk:t405-hook-attribute#int-no-other-hypothesis"
  | .floatNoOther => "kk:t405-hook-attribute#float-no-other-hypothesis"
  | .stringCodePoints => "kk:tPEND-t405d#string-code-points"
  | .stringNoOther => "kk:tPEND-t405d#string-no-other"
  | .bytesDomain => "kk:tPEND-t405d#bytes"

def DomainCondition.placeholder : DomainCondition → Bool
  | .intNoOther | .floatNoOther => false
  | _ => true

def domainConditionSorts (k : Kore.Definition) : DomainCondition → List Kore.KSort
  | .intNoOther => (intSorts k).filter fun S => (intStepSyms k S).isEmpty
  | .floatNoOther => hookedSorts k "FLOAT.Float"
  | .stringCodePoints | .stringNoOther => hookedSorts k "STRING.String"
  | .bytesDomain => hookedSorts k "BYTES.Bytes"

/-- The condition sort of a declaration of the KEQUAL.ite family.
Its branches and result must be the same bound sort variable. -/
def iteCondition? (k : Kore.Definition) (d : SymDecl) : Option Kore.KSort := do
  guard (hookAttr? d.attrs == some "KEQUAL.ite")
  let [v] := d.params | none
  let [B, X, Y] := d.args | none
  guard (X == .var v && Y == .var v && d.result == .var v && sortReach k Srt.bool B == some true)
  pure B

/-- The two equations of KEQUAL.ite at a carrier. The element variables range over
single elements of that carrier, including elements of a user sort. -/
def iteBranch (head : String) (B : Kore.KSort) (b : Bool) : P :=
  let S : P := .evar ⟨1⟩
  let x : P := .evar ⟨2⟩
  let y : P := .evar ⟨3⟩
  guarded [sortGuard ⟨1⟩, (⟨2⟩ : EVar) ∈∈ inhOf S, (⟨3⟩ : EVar) ∈∈ inhOf S]
    (appList (sym (.symbol head)) [S, sym (.dv (toString b)) ⬝ trSort [] B, x, y] ≡
      (if b then x else y))

/-- kk:t405-hook-attribute, ruling A and ruling.kore (2), assign the declared
operation its specified values at the sorts of its library signature. For KEQUAL.ite
that signature is sort-parametric (domains.md 2330), and the Boolean selects the
branch (2314–2316, 2357–2358). A text may write the equations at K alone or omit
both, as kk:t337-ite-pick-hook does at Foo. The hook supplies the graph at each
carrier of the declared family. -/
def iteSentences (k : Kore.Definition) : Premises KoreAML.Sym := fun φ =>
  ∃ d ∈ symDecls k, ∃ B, iteCondition? k d = some B ∧ ∃ b, φ = iteBranch d.name B b

/-- The additions to `spec` that are schemas. t405's: A and B at the hooks in reach, SET.concat's
nilpotence, the sorted conditional's branches, and D's literal sentences at Int and String. t34 (2)(c)'s: different collections,
different elements, at every collection of the text (`collDistinctSentences`). The finite ones are
`domainSentences`, in `SpecConv.lean`'s `convSentences`. -/
def hookSpec (k : Kore.Definition) : Premises KoreAML.Sym := fun φ =>
  hookSentences k .spec "kk:t405-hook-attribute" φ ∨ dvIntSentences k φ ∨ dvStringSentences k φ ∨
    (collDistinctSentences k φ ∨ iteSentences k φ)

/-- The text's kept written sentences alone, as premises. The text's theory is `SpecConv.specFull`:
these, the conventions' sentences, and t405's additions (`hookSpec`, an infinite schema). -/
def spec (k : Kore.Definition) : Premises KoreAML.Sym := itemsPremises (specSentences k)

/-- The hook readings: `kk:t207-hook-result-sort#hook-carries` (t207 `[ruling.kore]` (2), entry.toml:89): SET.concat's
nilpotence, (4)'s form, at a cell Set (t207 (5)) and at a declaration outside t405's reach (t207 (6),
(7)). No other sentence: t207's readings state the rest over values, with no KORE form. -/
inductive HookReadingId where
  | cellCollHookCarries
  deriving Repr, DecidableEq

def HookReadingId.key : HookReadingId → String
  | .cellCollHookCarries => "kk:t207-hook-result-sort#hook-carries"

def hookPremises (k : Kore.Definition) (H : HookReadingId) : Premises KoreAML.Sym := fun φ =>
  (match H with
    | .cellCollHookCarries => hookSentences k .cellColl H.key φ ∨ hookSentences k .foreign H.key φ) ∨
    ∃ x : EVar, φ = @definedness KoreAML.Sym _ x

/-- At a silent point (no value stated, `silent`) t405 states nothing (B's third kind). -/
theorem litRhs?_silent (h : Sym) (sig : CtorSig) (S : Kore.KSort) (ls : List Lit) (lhs : Kore.Pattern)
    (hn : hook h (litVals sig ls) = some none) (hs : silent h (litVals sig ls) = true) :
    litRhs? h sig S ls lhs = none := by
  simp only [litRhs?, hn, hs, ite_true]

/-- A silent point adds no sentence. -/
theorem hookLitAxiom?_silent (d : SymDecl) (ls : List Lit) (h : Sym) (sig : CtorSig)
    (hd : hookOf? d = some (h, sig)) (hn : hook h (litVals sig ls) = some none)
    (hs : silent h (litVals sig ls) = true) : hookLitAxiom? d ls = none := by
  simp only [hookLitAxiom?, hd, bind, Option.bind, litRhs?_silent h sig _ ls _ hn hs]
  split <;> rfl

/-! ## The readings, together -/

/-- The sentences of the chosen readings, for the M1 statements' `spec k ∪ readings k`. There is
no union of all of them: some are alternatives, so a statement names the readings it assumes.
(`kk:t35-set-concat-overlap#silent-hook` puts back the idem sentence, which `hookSpec`'s SET.concat nilpotence refutes
at the library Set wherever a concatenation `_Set_(e(E), A)` has a value; `SpecConv.readingsFull`
retires it.) -/
def readingsP (k : Kore.Definition) (Rs : List ReadingId) (Hs : List HookReadingId) :
    Premises KoreAML.Sym := fun φ =>
  (∃ R ∈ Rs, itemsPremises (readings k R) φ) ∨ ∃ H ∈ Hs, hookPremises k H φ

/-! ## Tests -/

section Tests

private def sv (n : String) : Kore.SortVar := ⟨⟨⟨n⟩⟩⟩
private def srt (n : String) : Kore.KSort := .ctor ⟨⟨n⟩⟩ []
private def ap (n : String) (args : List Kore.Pattern := []) : Kore.AppPattern := ⟨⟨⟨n⟩⟩, [], args⟩
private def kv (n : String) (s : Kore.KSort) : Kore.Pattern := .var (.evar (evarK n s))
private def cat (a b : Kore.Pattern) : Kore.Pattern := .app ⟨⟨"Lbl'Unds'Set'Unds'"⟩⟩ [] [a, b]

/-- `axiom{R} \equals{SortSet{},R}(_Set_(K,K), K) [idem{}()]`, K's name a parameter. -/
private def idemAx (x : String) : Kore.Axiom :=
  ⟨[sv "Q"], .equals (srt "SortSet") (.var (sv "Q")) (cat (kv x (srt "SortSet")) (kv x (srt "SortSet")))
    (kv x (srt "SortSet")), [ap "idem"]⟩

private def ctorA : Kore.SentenceSymbol :=
  ⟨⟨⟨⟨⟨"a"⟩⟩, []⟩⟩, [], srt "SortT", [ap "constructor", ap "functional"]⟩
private def ctorB : Kore.SentenceSymbol :=
  ⟨⟨⟨⟨⟨"b"⟩⟩, []⟩⟩, [srt "SortInt"], srt "SortT", [ap "constructor"]⟩

private def tdef (hookName : String) : Kore.Definition :=
  ⟨[], [⟨⟨⟨"M"⟩⟩, [
    .hookedSort ⟨⟨⟨"SortSet"⟩⟩, [], [ap "element" [.app ⟨⟨"LblSetItem"⟩⟩ [] []], ap "hook" [.string "SET.Set"]]⟩,
    .hookedSort ⟨⟨⟨"SortInt"⟩⟩, [], [ap "hook" [.string "INT.Int"]]⟩,
    .sort ⟨⟨⟨"SortT"⟩⟩, [], []⟩,
    .symbol ⟨⟨⟨⟨⟨"LblSetItem"⟩⟩, []⟩⟩, [srt "SortKItem"], srt "SortSet", []⟩,
    .hookedSymbol ⟨⟨⟨⟨⟨"Lbl'Unds'Set'Unds'"⟩⟩, []⟩⟩, [srt "SortSet", srt "SortSet"], srt "SortSet",
      [ap "hook" [.string hookName]]⟩,
    .hookedSymbol ⟨⟨⟨⟨⟨"plus"⟩⟩, []⟩⟩, [srt "SortInt", srt "SortInt"], srt "SortInt",
      [ap "hook" [.string "INT.add"]]⟩,
    .hookedSymbol ⟨⟨⟨⟨⟨"div"⟩⟩, []⟩⟩, [srt "SortInt", srt "SortInt"], srt "SortInt",
      [ap "hook" [.string "INT.tdiv"]]⟩,
    .symbol ctorA, .symbol ctorB,
    -- 1: the idem erratum
    .axiom (idemAx "K"),
    -- 2: a simplification
    .axiom ⟨[], .top (srt "SortT"), [ap "simplification"]⟩,
    -- 3: idem's shape with two different variables: not the form
    .axiom ⟨[sv "R"], .equals (srt "SortSet") (.var (sv "R"))
      (cat (kv "K" (srt "SortSet")) (kv "L" (srt "SortSet"))) (kv "K" (srt "SortSet")), []⟩,
    -- 4: a plain axiom
    .axiom ⟨[], .top (srt "SortT"), []⟩], []⟩]⟩

/-- The simplification and the idem erratum are left out, each citing its ruling. -/
example : (droppedAxioms (tdef "SET.concat")).map (fun p => (p.1.index, p.2)) =
    [(1, "kk:t35-set-concat-overlap"), (2, "kk:t217-simp-ens")] := by decide

example : (keptAxioms (tdef "SET.concat")).map (·.index) = [3, 4] := by decide

/-- The same sentence at a symbol hooked elsewhere is user text and stays. -/
example : (keptAxioms (tdef "SET.union")).map (·.index) = [1, 3, 4] := by decide

/-- The form is keyed on `hook{}`, not on the keyword: declared with `symbol`, it is dropped alike. -/
example : (keptAxioms { tdef "SET.concat" with modules := (tdef "SET.concat").modules.map fun m =>
    { m with sentences := m.sentences.map fun
      | .hookedSymbol s => .symbol ⟨s.symbol, s.sorts, s.sort, s.attributes⟩
      | x => x } }).map (·.index) = [3, 4] := by decide

/-- `silent-hook` gives back exactly the dropped erratum. -/
example : (readings (tdef "SET.concat") .setIdemAsWritten).length = 1 := by decide

/-- The constructors' no-confusion items: each with itself, and `a` with `b`. -/
example : readingAxioms (tdef "SET.concat") .ctorNoConfusion =
    [⟨[], .implies (srt "SortT") (.and (srt "SortT") [.app ⟨⟨"a"⟩⟩ [] [], .app ⟨⟨"a"⟩⟩ [] []])
        (.app ⟨⟨"a"⟩⟩ [] []), []⟩,
     ⟨[], .implies (srt "SortT")
        (.and (srt "SortT") [.app ⟨⟨"b"⟩⟩ [] [kv "X0" (srt "SortInt")], .app ⟨⟨"b"⟩⟩ [] [kv "Y0" (srt "SortInt")]])
        (.app ⟨⟨"b"⟩⟩ [] [.and (srt "SortInt") [kv "X0" (srt "SortInt"), kv "Y0" (srt "SortInt")]]), []⟩,
     ⟨[], .not (srt "SortT") (.and (srt "SortT") [.app ⟨⟨"a"⟩⟩ [] [], .app ⟨⟨"b"⟩⟩ [] [kv "Y0" (srt "SortInt")]]), []⟩] := by
  decide

/-- Only `a` carries `functional`. -/
example : readingAxioms (tdef "SET.concat") .functionalAttr =
    [⟨[sv "R"], .exist (.var (sv "R")) (evarK "Val" (srt "SortT"))
      (.equals (srt "SortT") (.var (sv "R")) (kv "Val" (srt "SortT")) (.app ⟨⟨"a"⟩⟩ [] [])), []⟩] := by
  decide

private def hsym (n : String) (as : List Kore.KSort) (r : Kore.KSort) (attrs : List Kore.AppPattern) :
    Kore.Sentence :=
  .hookedSymbol ⟨⟨⟨⟨⟨n⟩⟩, []⟩⟩, as, r, attrs⟩
private def psym (n : String) (as : List Kore.KSort) (r : Kore.KSort) : Kore.Sentence :=
  .symbol ⟨⟨⟨⟨⟨n⟩⟩, []⟩⟩, as, r, []⟩
private def coll (n hk e : String) : Kore.Sentence :=
  .hookedSort ⟨⟨⟨n⟩⟩, [], [ap "element" [.app ⟨⟨e⟩⟩ [] []], ap "hook" [.string hk]]⟩
private def hk (h : String) : List Kore.AppPattern := [ap "hook" [.string h]]

/-- The library's Int and Set, `^Int`, and two cell collections: a map whose element takes the
key cell and the instance (t39's AcctCellMap) and a set whose element takes a cell. -/
private def hdef : Kore.Definition :=
  ⟨[], [⟨⟨⟨"M"⟩⟩, [
    .hookedSort ⟨⟨⟨"SortInt"⟩⟩, [], hk "INT.Int"⟩,
    .sort ⟨⟨⟨"SortKItem"⟩⟩, [], []⟩,
    coll "SortSet" "SET.Set" "LblSetItem",
    psym "LblSetItem" [srt "SortKItem"] (srt "SortSet"),
    hsym "Lbl'Unds'Set'Unds'" [srt "SortSet", srt "SortSet"] (srt "SortSet") (hk "SET.concat"),
    hsym "plus" [srt "SortInt", srt "SortInt"] (srt "SortInt") (hk "INT.add"),
    hsym "div" [srt "SortInt", srt "SortInt"] (srt "SortInt") (hk "INT.tdiv"),
    -- the keyword does not matter (t405 `[ruling.kore]` (2))
    .symbol ⟨⟨⟨⟨⟨"pow"⟩⟩, []⟩⟩, [srt "SortInt", srt "SortInt"], srt "SortInt", hk "INT.pow"⟩,
    coll "SortAcctCellMap" "MAP.Map" "LblAcctCellMapItem",
    psym "LblAcctCellMapItem" [srt "SortIdCell", srt "SortAcctCell"] (srt "SortAcctCellMap"),
    hsym "Lbl'Unds'AcctCellMap'Unds'" [srt "SortAcctCellMap", srt "SortAcctCellMap"]
      (srt "SortAcctCellMap") (hk "MAP.concat"),
    coll "SortXCellSet" "SET.Set" "LblXCellSetItem",
    psym "LblXCellSetItem" [srt "SortXCell"] (srt "SortXCellSet"),
    hsym "Lbl'Unds'XCellSet'Unds'" [srt "SortXCellSet", srt "SortXCellSet"] (srt "SortXCellSet")
      (hk "SET.concat"),
    -- the cells, as t39 and t261 write them: <accts> at the map, <acct> at (IdCell, BalCell),
    -- <xs> at the set, <x> : XCell
    .symbol ⟨⟨⟨⟨⟨"Lbl'-LT-'accts'-GT-'"⟩⟩, []⟩⟩, [srt "SortAcctCellMap"], srt "SortAcctsCell", [ap "cell"]⟩,
    .symbol ⟨⟨⟨⟨⟨"Lbl'-LT-'acct'-GT-'"⟩⟩, []⟩⟩, [srt "SortIdCell", srt "SortBalCell"], srt "SortAcctCell",
      [ap "cell"]⟩,
    .symbol ⟨⟨⟨⟨⟨"Lbl'-LT-'xs'-GT-'"⟩⟩, []⟩⟩, [srt "SortXCellSet"], srt "SortXsCell", [ap "cell"]⟩,
    .symbol ⟨⟨⟨⟨⟨"Lbl'-LT-'x'-GT-'"⟩⟩, []⟩⟩, [srt "SortInt"], srt "SortXCell", [ap "cell"]⟩], []⟩]⟩

private def declOf (n : String) : SymDecl :=
  ((symDecls hdef).find? (·.name = n)).getD ⟨"", [], [], srt "", false, []⟩
private def iv (n : String) : Kore.Pattern := .dv (srt "SortInt") n

/-- `plus` (INT.add at Int) is in reach, and its model at literals is spec's: `plus(1, 2) = 3`. -/
example : hookReach? hdef (declOf "plus") = some .spec := by decide

example : hookLitAxiom? (declOf "plus") [.int 1, .int 2] =
    some ⟨[sv "R"], .equals (srt "SortInt") (.var (sv "R"))
      (.app ⟨⟨"plus"⟩⟩ [] [iv "1", iv "2"]) (iv "3"), []⟩ := by
  decide

/-- `/Int` by 0: no value, and the point is not silent, so `\not(\ceil(div(1, 0)))`. -/
example : hookLitAxiom? (declOf "div") [.int 1, .int 0] =
    some ⟨[sv "R"], .not (.var (sv "R"))
      (.ceil (srt "SortInt") (.var (sv "R")) (.app ⟨⟨"div"⟩⟩ [] [iv "1", iv "0"])), []⟩ := by
  decide

/-- `^Int` at a negative exponent: the model gives no value, and the point is silent, so nothing,
though `pow` is in reach (declared with `symbol`). -/
example : hookReach? hdef (declOf "pow") = some .spec ∧
    (hook intPow [.dv Srt.int (.int 2), .dv Srt.int (.int (-1))]).any Option.isNone ∧
    hookLitAxiom? (declOf "pow") [.int 2, .int (-1)] = none := by
  decide

/-- The library Set's concatenation is in reach; its nilpotence is spec's. -/
example : hookReach? hdef (declOf "Lbl'Unds'Set'Unds'") = some .spec := by decide

example : nilpotentAxiom? hdef (declOf "Lbl'Unds'Set'Unds'") =
    let S := srt "SortSet"; let R : Kore.KSort := .var (sv "R")
    let eE : Kore.Pattern := .app ⟨⟨"LblSetItem"⟩⟩ [] [kv "E" (srt "SortKItem")]
    let f (x y : Kore.Pattern) : Kore.Pattern := .app ⟨⟨"Lbl'Unds'Set'Unds'"⟩⟩ [] [x, y]
    some ⟨[sv "R"], .forall R (evarK "E" (srt "SortKItem")) (.forall R (evarK "A" S)
      (.forall R (evarK "B" S) (.not R (.ceil S R (f (f eE (kv "A" S)) (f eE (kv "B" S))))))), []⟩ := by
  decide

/-- t39's and t261's shapes are cell collections' sorts; the library Set is not. -/
example : cellCollSort hdef (srt "SortAcctCellMap") ∧ cellCollSort hdef (srt "SortXCellSet") ∧
    !cellCollSort hdef (srt "SortSet") := by
  decide

/-- A Set whose element takes a cell, held by a cell symbol among other arguments, is no cell
collection's sort: (5)'s test asks for the cell's only argument. -/
private def hdefWide : Kore.Definition :=
  { hdef with modules := hdef.modules.map fun m => { m with sentences := m.sentences ++
    [coll "SortYCellSet" "SET.Set" "LblYCellSetItem",
     psym "LblYCellSetItem" [srt "SortYCell"] (srt "SortYCellSet"),
     .symbol ⟨⟨⟨⟨⟨"Lbl'-LT-'ys'-GT-'"⟩⟩, []⟩⟩, [srt "SortYCellSet", srt "SortInt"], srt "SortYsCell",
       [ap "cell"]⟩,
     .symbol ⟨⟨⟨⟨⟨"Lbl'-LT-'y'-GT-'"⟩⟩, []⟩⟩, [srt "SortInt"], srt "SortYCell", [ap "cell"]⟩] } }

example : !cellCollSort hdefWide (srt "SortYCellSet") ∧ cellCollSort hdefWide (srt "SortXCellSet") := by
  decide

/-- A cell map's and a cell set's concatenation are in t405's reach by (5), with no spec sentence:
the cell set's nilpotence (its form exists) goes to `kk:t207-hook-result-sort#hook-carries`, not to `hookSpec`. -/
example : hookReach? hdef (declOf "Lbl'Unds'AcctCellMap'Unds'") = some .cellColl ∧
    hookReach? hdef (declOf "Lbl'Unds'XCellSet'Unds'") = some .cellColl ∧
    (nilpotentAxiom? hdef (declOf "Lbl'Unds'XCellSet'Unds'")).isSome := by
  decide

/-- hdef with the written idem axiom at the library Set, the cell Set and the cell map; then at a
foreign sort (SET.concat hooked at Int, t207 (7)) and at a SET.Set sort whose element takes an Int,
neither KItem nor a cell (t405 (2)'s test fails it, and it is no cell collection); then SET.concat at
the cell map's sort, a cell collection of the other domain. -/
private def idemAt (f S : String) : Kore.Sentence :=
  .axiom ⟨[sv "R"], .equals (srt S) (.var (sv "R")) (.app ⟨⟨f⟩⟩ [] [kv "K" (srt S), kv "K" (srt S)])
    (kv "K" (srt S)), [ap "idem"]⟩
private def hdefIdem : Kore.Definition :=
  { hdef with modules := hdef.modules.map fun m => { m with sentences := m.sentences ++
    [idemAt "Lbl'Unds'Set'Unds'" "SortSet", idemAt "Lbl'Unds'XCellSet'Unds'" "SortXCellSet",
     idemAt "Lbl'Unds'AcctCellMap'Unds'" "SortAcctCellMap",
     hsym "fcat" [srt "SortInt", srt "SortInt"] (srt "SortInt") (hk "SET.concat"),
     idemAt "fcat" "SortInt",
     coll "SortQSet" "SET.Set" "LblQSetItem",
     psym "LblQSetItem" [srt "SortInt"] (srt "SortQSet"),
     hsym "qcat" [srt "SortQSet", srt "SortQSet"] (srt "SortQSet") (hk "SET.concat"),
     idemAt "qcat" "SortQSet",
     hsym "mcat" [srt "SortAcctCellMap", srt "SortAcctCellMap"] (srt "SortAcctCellMap") (hk "SET.concat"),
     idemAt "mcat" "SortAcctCellMap"] } }

/-- The erratum matches at the library Set only. The cell Set's idem sentence is held open under
kk:t207-hook-result-sort (5), and `dedup` gives it back. MAP.concat is no hook of either form, so the cell map's stays;
the foreign sort's and the Int-element Set's are held open at t207 (7), and no reading adds them back. -/
example : (droppedAxioms hdefIdem).map (fun p => (p.1.index, p.2)) =
      [(1, "kk:t35-set-concat-overlap"), (2, "kk:t207-hook-result-sort"), (4, "kk:t207-hook-result-sort"), (5, "kk:t207-hook-result-sort"), (6, "kk:t207-hook-result-sort")] ∧
    (keptAxioms hdefIdem).map (·.index) = [3] ∧
    (readingAxioms hdefIdem .cellSetDedup).length = 1 ∧
    (readingAxioms hdefIdem .setIdemAsWritten).length = 1 := by
  decide

/-- A SET hook at a cell collection's sort hooked MAP.Map is at no sort at which K's text states it
(t405 `[ruling.kore]` (2), (5): only the sort's own domain's hooks): outside the reach, t207 (7). -/
example : (((symDecls hdefIdem).find? (·.name = "mcat")).map (hookReach? hdefIdem)) = some (some .foreign) := by
  decide

/-- Int's token syntax, signs and leading zeros included. -/
example : intTok? "-007" = some (-7) ∧ intTok? "+5" = some 5 ∧ intTok? "5a" = none ∧
    intTok? "-" = none ∧ intTok? "" = none := by
  decide

example : intSorts hdef = [srt "SortInt"] := by decide

/-! ### L2h: D under either keyword, Bool, Int's no junk, t34, t36 -/

private def psort (n : String) (as : List Kore.AppPattern) : Kore.Sentence := .sort ⟨⟨⟨n⟩⟩, [], as⟩

/-- Int and Bool declared with plain `sort`, a second Int with `hooked-sort` and INT.sub, the
library List, Set and Map with their unit, element and concatenation, and a plain-`sort` Set. -/
private def ddef : Kore.Definition :=
  let KI := srt "SortKItem"
  ⟨[], [⟨⟨⟨"M"⟩⟩, [
    psort "SortInt" (hk "INT.Int"), psort "SortBool" (hk "BOOL.Bool"),
    .hookedSort ⟨⟨⟨"SortJ"⟩⟩, [], hk "INT.Int"⟩, psort "SortStr" (hk "STRING.String"),
    hsym "minus" [srt "SortJ", srt "SortJ"] (srt "SortJ") (hk "INT.sub"),
    .sort ⟨⟨⟨"SortKItem"⟩⟩, [], []⟩,
    coll "SortList" "LIST.List" "LblListItem",
    hsym "Lbl'Stop'List" [] (srt "SortList") (hk "LIST.unit"),
    hsym "LblListItem" [KI] (srt "SortList") (hk "LIST.element"),
    hsym "Lbl'Unds'List'Unds'" [srt "SortList", srt "SortList"] (srt "SortList") (hk "LIST.concat"),
    coll "SortSet" "SET.Set" "LblSetItem",
    hsym "Lbl'Stop'Set" [] (srt "SortSet") (hk "SET.unit"),
    hsym "LblSetItem" [KI] (srt "SortSet") (hk "SET.element"),
    hsym "Lbl'Unds'Set'Unds'" [srt "SortSet", srt "SortSet"] (srt "SortSet") (hk "SET.concat"),
    coll "SortMap" "MAP.Map" "Lbl'UndsPipe'-'-GT-Unds'",
    hsym "Lbl'Stop'Map" [] (srt "SortMap") (hk "MAP.unit"),
    hsym "Lbl'UndsPipe'-'-GT-Unds'" [KI, KI] (srt "SortMap") (hk "MAP.element"),
    hsym "Lbl'Unds'Map'Unds'" [srt "SortMap", srt "SortMap"] (srt "SortMap") (hk "MAP.concat"),
    psort "SortPSet" [ap "element" [.app ⟨⟨"LblPSetItem"⟩⟩ [] []], ap "hook" [.string "SET.Set"]],
    hsym "LblPSetItem" [KI] (srt "SortPSet") (hk "SET.element"),
    hsym "Lbl'Unds'PSet'Unds'" [srt "SortPSet", srt "SortPSet"] (srt "SortPSet") (hk "SET.concat")],
    []⟩]⟩

private def ddecl (n : String) : SymDecl :=
  ((symDecls ddef).find? (·.name = n)).getD ⟨"", [], [], srt "", false, []⟩

/-- Either keyword keys D: the plain-`sort` Int and the `hooked-sort` one; Bool and String by `sort`. -/
example : intSorts ddef = [srt "SortInt", srt "SortJ"] ∧ hookedSorts ddef "BOOL.Bool" = [srt "SortBool"] ∧
    hookedSorts ddef "STRING.String" = [srt "SortStr"] := by
  decide

/-- (2)'s test reads either keyword too: the plain-`sort` Set's SET.concat is in reach, and (4)'s
common-element sentence reaches it. -/
example : sortReach ddef Srt.set (srt "SortPSet") = some true ∧
    (nilpotentAxiom? ddef (ddecl "Lbl'Unds'PSet'Unds'")).isSome := by
  decide

/-- INT.sub closes the `hooked-sort` Int (t405 :381's form); the plain Int, with neither hook, has the
hypothesis instead. -/
example : intStepSyms ddef (srt "SortJ") = [ddecl "minus"] ∧
    intMuAx (srt "SortJ") "minus" =
      ⟨[], .mu ⟨⟨⟨"X"⟩⟩, srt "SortJ"⟩ (.or (srt "SortJ") [.dv (srt "SortJ") "0", .or (srt "SortJ")
        [.app ⟨⟨"minus"⟩⟩ [] [.var (.svar ⟨⟨⟨"X"⟩⟩, srt "SortJ"⟩), .dv (srt "SortJ") "1"],
         .app ⟨⟨"minus"⟩⟩ [] [.var (.svar ⟨⟨⟨"X"⟩⟩, srt "SortJ"⟩), .dv (srt "SortJ") "-1"]]]), []⟩ ∧
    domainConditionSorts ddef .intNoOther = [srt "SortInt"] := by
  decide

/-- INT.add at `hdef`'s Int gives the `\mu` sentence there. -/
example : (domainAxioms hdef).map (·.2) = [intMuAx (srt "SortInt") "plus"] := by decide

/-- Int's spellings: 7, 07, +7 one integer; 0 and -0 one integer; 7 and -7 apart. -/
example : intTok? "07" = intTok? "+7" ∧ intTok? "7" = intTok? "07" ∧ intTok? "-0" = intTok? "0" ∧
    intTok? "7" ≠ intTok? "-7" := by
  decide

/-- Bool: the four sentences, the last `\or{S}(\dv{S}("true"), \dv{S}("false"))`. -/
example : (domainAxioms ddef).take 4 = (boolAxioms (srt "SortBool")).map ("kk:t405-hook-attribute", ·) ∧
    (boolAxioms (srt "SortBool")).drop 3 =
      [⟨[], .or (srt "SortBool") [.dv (srt "SortBool") "true", .dv (srt "SortBool") "false"], []⟩] := by
  decide

/-- The library List, Set and Map are collections at their symbols; the plain-`sort` Set has no
unit, so no t34 sentence. -/
example : (collAts ddef).map (·.S) = [srt "SortList", srt "SortSet", srt "SortMap"] := by decide

/-- t34 (a) at the Set, (b)'s commutativity at the Set and List's value sentence. -/
example : let S := srt "SortSet"; let KI := srt "SortKItem"
    let c : CollAt := ⟨"SET.Set", S, "Lbl'Stop'Set", "LblSetItem", "Lbl'Unds'Set'Unds'"⟩
    collMuAx c = ⟨[], .mu ⟨⟨⟨"X"⟩⟩, S⟩ (.or S [.app ⟨⟨"Lbl'Stop'Set"⟩⟩ [] [],
      .exist S (evarK "E" KI) (.app ⟨⟨"Lbl'Unds'Set'Unds'"⟩⟩ []
        [.app ⟨⟨"LblSetItem"⟩⟩ [] [kv "E" KI], .var (.svar ⟨⟨⟨"X"⟩⟩, S⟩)])]), []⟩ ∧
    (collOrderAxs c).drop 3 = [⟨[sv "R"], .equals S (.var (sv "R"))
      (.app ⟨⟨"Lbl'Unds'Set'Unds'"⟩⟩ [] [kv "A" S, kv "B" S])
      (.app ⟨⟨"Lbl'Unds'Set'Unds'"⟩⟩ [] [kv "B" S, kv "A" S]), []⟩] ∧
    (collOrderAxs ⟨"LIST.List", srt "SortList", "u", "e", "f"⟩).drop 3 =
      [⟨[sv "R"], .exist (.var (sv "R")) (evarK "Z" (srt "SortList")) (.equals (srt "SortList")
        (.var (sv "R")) (kv "Z" (srt "SortList")) (.app ⟨⟨"f"⟩⟩ [] [kv "A" (srt "SortList"), kv "B" (srt "SortList")])), []⟩] := by
  decide

/-- t36 at the Map: no value at a shared key, a value at disjoint keys; the SET's disjoint union. -/
example : let S := srt "SortMap"; let KI := srt "SortKItem"; let R : Kore.KSort := .var (sv "R")
    let f (x y : Kore.Pattern) : Kore.Pattern := .app ⟨⟨"Lbl'Unds'Map'Unds'"⟩⟩ [] [x, y]
    let e (v : String) : Kore.Pattern := .app ⟨⟨"Lbl'UndsPipe'-'-GT-Unds'"⟩⟩ [] [kv "K" KI, kv v KI]
    (domainAxioms ddef).filter (·.1 = "kk:t36-map-concat") =
      [("kk:t36-map-concat", ⟨[sv "R"], .not R (.ceil S R (f (f (e "V1") (kv "A" S)) (f (e "V2") (kv "B" S)))), []⟩),
       ("kk:t36-map-concat", ⟨[sv "R"], .implies R
          (.not R (.exist R (evarK "W" KI) (.exist R (evarK "B" S) (.equals S R (kv "A" S) (f (e "W") (kv "B" S))))))
          (.exist R (evarK "Z" S) (.equals S R (kv "Z" S) (f (e "V") (kv "A" S)))), []⟩)] ∧
    ((domainAxioms ddef).filter (·.1 = "kk:t405-hook-attribute")).length = 4 + 1 + 1 := by
  decide

/-- Cell collections get no t34, t36 or disjoint-union sentence here (frozen, (5)). -/
example : collAts hdef = [] := by decide

end Tests

end KCore.Spec
