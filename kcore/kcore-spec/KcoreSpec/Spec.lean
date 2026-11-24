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
    - the rewrite axioms as written: they enter restricted (kk:t02 (1), (3)), in `SpecConv.lean`;
    - those of a ruled erratum form (`errata`): kk:t35-set-concat-overlap. The drop is by the
      sentence's form, whoever wrote the text: KCore reads any KORE text, and no theorem rests on
      provenance. The evidence that a compiler writes the form is a field no definition reads.

  **`readings k R`** for the finite readings (`ReadingId`, keyed `kk:tNNN#name`):
  - `kk:t396#no-confusion`: for the symbols carrying `constructor`, the no confusion of each with
    itself and of two of one result sort, in the shape a kompiled text writes them;
  - `kk:t397#functional-axiom`: for the symbols carrying `functional`, `∃Val. Val = f(X̄)`;
  - `kk:t35#silent-hook` (placeholder until RULINGS-INJ names it): the axioms the t35 erratum
    form leaves out of `spec`, as sentences, so `spec k ∪ readings k` is a union and never a drop.

  `kk:t35#nilpotent-hook` is not a reading any more: t405 `[ruling.kore]` (4) states SET.concat's
  nilpotence in spec (below). `kk:t35#silent-hook` is kept as it is (t35 does not cite t405 yet).

  **`hookSpec k`** (t405-hook-attribute, settled): spec's addition, an infinite schema (premises),
  joined to `SpecConv.specFull`.
  - Reach, `[ruling.kore]` (2) (`hookReach?`): a symbol declared with `hook{}("H")`, by either
    keyword, `H` a registry hook with library signature `s̄ → s`, at text sorts `S̄ → S`, each of
    which passes: `SortK{}`/`SortKItem{}` where `s` is K/KItem; else a sort whose `hooked-sort`
    carries the sort hook of `s`'s domain, and for a collection domain the sort's `element{}()`
    symbol declared at "SortKItem{} for LIST.List and SET.Set, SortKItem{}, SortKItem{} for
    MAP.Map". A MAP or SET hook at a cell collection's sort (`cellCollSort`, (5)'s reader's test,
    entry.toml:270) is in reach (`.cellColl`), with no spec sentence: (5)'s convention is stated
    over values, and a cell Set's shared instance is kk:t207 (5)'s (t405:272). A sort that fails puts
    the declaration under kk:t207 (6), (7); a sort at which (2) names no test (Endianness, RangeMap)
    leaves it unread.
  - A and B at literal tuples (`hookLitAxiom?`), where the arguments and the result are literal
    sorts: "f(v1, ..., vn) = w" as `axiom{R} \equals{S,R}(f(\dv(v̄)), \dv{S}(w))`; "\not(\ceil(f(v1,
    ..., vn)))" as `axiom{R} \not{R}(\ceil{S,R}(f(\dv(v̄))))` where the model has no value and the
    point is not `silent`; at a silent point "it holds nothing".
  - SET.concat's nilpotence, (4)'s pattern (`nilpotentAxiom?`), `e` the sort's `element{}` symbol.
  - D at each `hooked-sort` with `hook{}("INT.Int")`, (3), at every literal of Int's token syntax
    (`intTok?`): each `\dv` one element (`dvOneAx`), literals of different integers apart
    (`dvApartAx`), literals of one integer equal (`dvSameAx`). (3)'s "and S has no other element"
    has no KORE form in the ruling and is not written; nor are the collections' "exactly
    kk:t34-collection-values's values" (t34 has no `[ruling.kore]`), nor hook values at collection,
    K or KItem points other than (4)'s ("stated over values", no form).

  **`hookPremises k .cellCollHookCarries`** (`kk:t207#hook-carries`): (4)'s nilpotence at a cell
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

/-- The hook a `hooked-sort` sentence of the text gives the sort named `C`. -/
def sortHook? (k : Kore.Definition) (C : String) : Option String :=
  k.modules.findSome? fun m => m.sentences.findSome? fun
    | .hookedSort s => if s.sort.ident.name = C then hookAttr? s.attributes else none
    | _ => none

/-- The symbol of the attribute `element{}(e{}())` of the `hooked-sort` sentence of `C`. -/
def elementSym? (k : Kore.Definition) (C : String) : Option String :=
  k.modules.findSome? fun m => m.sentences.findSome? fun
    | .hookedSort s =>
      if s.sort.ident.name = C then
        s.attributes.findSome? fun a =>
          if a.head.ident.name = "element" then
            match a.sorts, a.args with
            | [], [.app e [] []] => some e.ident.name
            | _, _ => none
          else none
      else none
    | _ => none

/-- A cell collection's sort, kk:t405 `[ruling.kore]` (5)'s reader's test (entry.toml:270), from the
written declarations: `S` is declared with `hook{}("SET.Set")` or `hook{}("MAP.Map")`; (a) `S` is an
argument sort of a symbol declared with `cell{}()`; (b) the symbol `S`'s `element{}()` attribute names
is declared at `(C)` for SET.Set, and at `(K, C)` for MAP.Map, where `C` is the result sort of a
symbol declared with `cell{}()`, and for MAP.Map `K` is that symbol's first argument sort. -/
def cellCollSort (k : Kore.Definition) : Kore.KSort → Bool
  | S@(.ctor C []) =>
    let cells := (symDecls k).filter (hasAttr ·.attrs "cell")
    let elemAt (es : List Kore.KSort) : Bool :=
      match elementSym? k C.ident.name with
      | some e => (symDecls k).any fun d => decide (d.name = e) && decide (d.args = es)
      | none => false
    cells.any (fun c => c.args.any (fun a => decide (a = S))) &&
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

/-! ## Errata -/

/-- The sentence forms a ruling states a compiler writes and the K text does not. -/
inductive ErratumForm where
  /-- kk:t35-set-concat-overlap, `[ruling.kore]` (1)-(5): the unconditional
  `axiom{R} \equals{S,R}(f{}(K:S,K:S), K:S)`, up to renaming of `R` and `K`, where `f`'s
  declaration carries `hook{}("H")` with `H` in `hooks`. The axiom's own attributes (`idem{}()`
  among them) are not part of the form. `f{}` applies no sort arguments, as the form writes. -/
  | idemAtHook (hooks : List String)
  deriving Repr, DecidableEq

structure Erratum where
  /-- The catalogue id of the ruling. -/
  ruling : String
  form : ErratumForm
  /-- Where the form was observed. No definition reads it: the drop is by form alone. -/
  evidence : List String
  deriving Repr

/-- The ruled errata. The hook list of t35 is data, so KRS may extend it. -/
def errata : List Erratum :=
  [{ ruling := "kk:t35"
     form := .idemAtHook ["SET.concat"]
     evidence := ["kompile k-7.1.337-4a46d1231473: the prelude of every text it writes \
        (texts/t398-hooked-algebraic-attribute/kore.txt:20)",
       "krust kcompile builds before 3f3f2ac9f (module_to_kore/axioms.rs)"] }]

/-- The symbol `f` and the sort `S` of an axiom of the form
`axiom{R} \equals{S,R}(f{}(K:S,K:S), K:S)`. -/
def idemHead? : Kore.Axiom → Option (String × Kore.KSort)
  | ⟨[R], .equals S (.var R') (.app f [] [.var (.evar x), .var (.evar y)]) (.var (.evar z)), _⟩ =>
    if R' = R ∧ x = y ∧ y = z ∧ x.sort = S then some (f.ident.name, S) else none
  | _ => none

/-- The ruled form exactly, nothing looser (a looser match would drop user text): `f` is declared
`hooked-symbol f{}(S, S) : S` with `hook{}("H")`, H in the ruling's list, and the axiom is the idem
equation at that `S`. -/
def ErratumForm.matches (k : Kore.Definition) : ErratumForm → Kore.Axiom → Bool
  | .idemAtHook hs, ax => match idemHead? ax with
    | some (f, S) => (symDecls k).any fun d =>
        d.name = f && d.hooked && d.params.isEmpty && d.args = [S, S] && d.result = S &&
          (hookAttr? d.attrs).any (hs.contains ·)
    | none => false

/-! ## `spec` -/

/-- A written rewrite axiom `\rewrites{S}(L, R)`. -/
def isRewrite : Kore.Pattern → Bool
  | .rewrites .. => true
  | _ => false

/-- Why `spec` leaves an axiom out: the id of the ruling, or `none` if it keeps it. A rewrite axiom
that is no claim is left out as written and enters restricted (kk:t02 (1), (3): `SpecConv.lean`). -/
def dropOf? (k : Kore.Definition) (ad : AxiomDecl) : Option String :=
  if hasAttr ad.ax.attributes "simplification" then some "kk:t217"
  else if isRewrite ad.ax.pattern then some "kk:t02"
  else (errata.find? (·.form.matches k ad.ax)).map (·.ruling)

def keptAxioms (k : Kore.Definition) : List AxiomDecl :=
  k.axiomDecls.filter fun ad => (dropOf? k ad).isNone

/-- The axioms left out, each with the ruling that leaves it out. -/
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

`kk:t35#nilpotent-hook` is not among them: t405 `[ruling.kore]` (4) rules the form,
`\forall E. \forall A. \forall B. \not(\ceil(f(f(e(E),A), f(e(E),B))))`, and states it at every
element, which (3)'s collection no-junk makes a statement at values; it is in `hookSpec`. -/
inductive ReadingId where
  | ctorNoConfusion
  | functionalAttr
  /-- placeholder until RULINGS-INJ names it -/
  | setIdemAsWritten
  deriving Repr, DecidableEq

def ReadingId.key : ReadingId → String
  | .ctorNoConfusion => "kk:t396#no-confusion"
  | .functionalAttr => "kk:t397#functional-axiom"
  | .setIdemAsWritten => "kk:t35#silent-hook"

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

/-- The sentences each finite reading states, as KORE axioms. -/
def readingAxioms (k : Kore.Definition) : ReadingId → List Kore.Axiom
  | .ctorNoConfusion =>
    let cs := (symDecls k).filter (hasAttr ·.attrs "constructor")
    cs.map noConfusionSelf ++
      ((pairs cs).filter fun (c, d) => c.name ≠ d.name && c.result = d.result).map
        fun (c, d) => noConfusionPair c d
  | .functionalAttr => ((symDecls k).filter (hasAttr ·.attrs "functional")).map functionalAxiom
  | .setIdemAsWritten => ((droppedAxioms k).filter (·.2 = "kk:t35")).map (·.1.ax)

/-- The items of a finite reading. `kk:t35#silent-hook` gives back the axioms the erratum form
leaves out, translated exactly as `spec` would have. -/
def readings (k : Kore.Definition) : ReadingId → List Item
  | .setIdemAsWritten => ((droppedAxioms k).filter (·.2 = "kk:t35")).map (axiomItem k ·.1)
  | R => (readingAxioms k R).map (readingItem k R.key)

/-! ## The hook conventions (kk:t405-hook-attribute, settled) -/

/-- The attributes of the `hooked-sort` sentence of the sort named `C`. -/
def sortAttrs? (k : Kore.Definition) (C : String) : Option (List Kore.AppPattern) :=
  k.modules.findSome? fun m => m.sentences.findSome? fun
    | .hookedSort s => if s.sort.ident.name = C then some s.attributes else none
    | _ => none

/-- The symbol of the attribute `element{}(e{}())` of the `hooked-sort` sentence of `C`. -/
def elementOf? (k : Kore.Definition) (C : String) : Option String := elementSym? k C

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
declaration: `SortK{}` at K, `SortKItem{}` at KItem, else a sort whose `hooked-sort` carries the
domain's sort hook, and at a collection domain whose `element{}()` symbol is declared at the
element sorts `collElems` gives. `none`: (2) names no test at `s` (Endianness, a range map). -/
def sortReach (k : Kore.Definition) (s : Srt) (S : Kore.KSort) : Option Bool :=
  if s = Srt.k then some (decide (S = namedSort "SortK"))
  else if s = Srt.kitem then some (decide (S = namedSort "SortKItem"))
  else (List.lookup s domainHooks).map fun dom => match S with
    | .ctor C [] =>
      decide (sortHook? k C.ident.name = some dom) &&
        match List.lookup dom collElems with
        | none => true
        | some es => match elementOf? k C.ident.name with
          | some e => (symDecls k).any fun d => decide (d.name = e) && decide (d.args = es)
          | none => false
    | _ => false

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
  /-- some sort fails it: outside t405, kk:t207 (6), (7) (`kk:t207#hook-carries`) -/
  | foreign
  /-- a MAP or SET hook at a cell collection's sort (`cellCollSort`): in t405's reach by
  `[ruling.kore]` (5), entry.toml:268-272. Its convention is stated over values with no KORE form,
  and SET.concat at two collections sharing an instance is kk:t207 (5)'s open point (t405:272), so
  spec holds no sentence here and nilpotence goes to `cellCollHookCarries`. -/
  | cellColl
  /-- no sort fails and (2) names no test at some sort: unread -/
  | unread
  deriving Repr, DecidableEq

def hookReach? (k : Kore.Definition) (d : SymDecl) : Option HookReach := do
  let (_, sig) ← hookOf? d
  if (hookAttr? d.attrs).any (fun H =>
        decide (H.toList.take 4 = ['M', 'A', 'P', '.']) || decide (H.toList.take 4 = ['S', 'E', 'T', '.'])) &&
      (d.result :: d.args).any (cellCollSort k) then
    return .cellColl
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
  let e ← elementOf? k C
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

/-- The sorts the text declares `hooked-sort S{} [hook{}("INT.Int")]` (t405 `[ruling.kore]` (3)). -/
def intSorts (k : Kore.Definition) : List Kore.KSort :=
  k.modules.flatMap fun m => m.sentences.filterMap fun
    | .hookedSort s =>
      if s.sortVars.isEmpty && hookAttr? s.attributes = some "INT.Int" then some (.ctor s.sort []) else none
    | _ => none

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

/-- t405 D at each Int sort, without its no-junk ("and S has no other element"), which
`[ruling.kore]` (3) states as a restriction of the models and gives no KORE form of. -/
def dvIntSentences (k : Kore.Definition) : Premises KoreAML.Sym := fun φ =>
  ∃ S ∈ intSorts k, ∃ n m : String, ∃ i j : Int, intTok? n = some i ∧ intTok? m = some j ∧
    (φ = (readingItem k "kk:t405" (dvOneAx S n)).pat ∨
     (i ≠ j ∧ φ = (readingItem k "kk:t405" (dvApartAx S n m)).pat) ∨
     (i = j ∧ n ≠ m ∧ φ = (readingItem k "kk:t405" (dvSameAx S n m)).pat))

/-- t405's additions to `spec`: A and B at the hooks in reach, SET.concat's nilpotence, and D at
Int. -/
def hookSpec (k : Kore.Definition) : Premises KoreAML.Sym := fun φ =>
  hookSentences k .spec "kk:t405" φ ∨ dvIntSentences k φ

/-- The text's kept written sentences, as before L2c. t405's additions (`hookSpec`) are an infinite
schema and join neither this list's premises nor `SpecConv.lean`'s `specFull` here: TieCheck.lean reads
`spec` as `itemsPremises` by position, and neither file is this lane's; the owner adds the union. -/
def spec (k : Kore.Definition) : Premises KoreAML.Sym := itemsPremises (specSentences k)

/-- The hook readings: `kk:t207#hook-carries` (t207 `[ruling.kore]` (2), entry.toml:89): SET.concat's
nilpotence, (4)'s form, at a cell Set (t207 (5)) and at a declaration outside t405's reach (t207 (6),
(7)). No other sentence: t207's readings state the rest over values, with no KORE form. -/
inductive HookReadingId where
  | cellCollHookCarries
  deriving Repr, DecidableEq

def HookReadingId.key : HookReadingId → String
  | .cellCollHookCarries => "kk:t207#hook-carries"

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
(`kk:t35#silent-hook` puts back the idem sentence, which `hookSpec`'s SET.concat nilpotence refutes
wherever a concatenation `_Set_(e(E), A)` has a value.) -/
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
    .hookedSort ⟨⟨⟨"SortSet"⟩⟩, [], [ap "hook" [.string "SET.Set"]]⟩,
    .hookedSort ⟨⟨⟨"SortInt"⟩⟩, [], [ap "hook" [.string "INT.Int"]]⟩,
    .sort ⟨⟨⟨"SortT"⟩⟩, [], []⟩,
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
    [(1, "kk:t35"), (2, "kk:t217")] := by decide

example : (keptAxioms (tdef "SET.concat")).map (·.index) = [3, 4] := by decide

/-- The same sentence at a symbol hooked elsewhere is user text and stays. -/
example : (keptAxioms (tdef "SET.union")).map (·.index) = [1, 3, 4] := by decide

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

/-- A cell map's and a cell set's concatenation are in t405's reach by (5), with no spec sentence:
the cell set's nilpotence (its form exists) goes to `kk:t207#hook-carries`, not to `hookSpec`. -/
example : hookReach? hdef (declOf "Lbl'Unds'AcctCellMap'Unds'") = some .cellColl ∧
    hookReach? hdef (declOf "Lbl'Unds'XCellSet'Unds'") = some .cellColl ∧
    (nilpotentAxiom? hdef (declOf "Lbl'Unds'XCellSet'Unds'")).isSome := by
  decide

/-- Int's token syntax, signs and leading zeros included. -/
example : intTok? "-007" = some (-7) ∧ intTok? "+5" = some 5 ∧ intTok? "5a" = none ∧
    intTok? "-" = none ∧ intTok? "" = none := by
  decide

example : intSorts hdef = [srt "SortInt"] := by decide

end Tests

end KCore.Spec
