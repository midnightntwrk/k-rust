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

  `kk:t35#nilpotent-hook` (placeholder) is not written: "an element in common" of two sets has no
  exact KORE form in the ruling, and a Set is no `\dv` literal (see the docstring of `ReadingId`).

  **`hookPremises k H`** (`HookReadingId`, placeholder ids `kk:hook#…`). No catalogue entry yet
  rules what `hook{}("H")` states; KRS's RULINGS-HOOK is open for it. This part rests on that open
  entry and will become a convention in `spec` or a reading; until then it is a reading. At
  each hooked symbol the text declares with `hook{}("H")`, `H` a registry hook (`regHookOf`), whose
  argument and result sorts the text hooks to a literal carrier (`litCarriers`), and at each tuple
  of literals of those carriers:
  - `kk:hook#hook-model`: `f(\dv(v̄)) = \dv(r)` where the hook's model (`hook`) gives `r`;
  - `kk:hook#undefined-is-bottom`: `f(\dv(v̄)) = ⊥` where it gives no value and the point is not
    silent (`silent`);
  - at a silent point nothing is stated.
  Hooks with a collection, K or KItem argument or result (`SET.concat`, `MAP.*`, `==K`, …) have no
  literal-level equation here; `hooked-sort-values` (a hooked sort's values denote one element
  each, distinct values distinct elements, no junk in collections) is not written.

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

def spec (k : Kore.Definition) : Premises KoreAML.Sym := itemsPremises (specSentences k)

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

`kk:t35#nilpotent-hook` is not among them: t35's ruling states nilpotence ("where S and T have an
element in common, S T has no value") of Set values, which are no `\dv` literals, and gives no
exact KORE form of "an element in common". The candidate `\not(\ceil(f(f(e(E),A), f(e(E),B))))`,
`e` the declaration's `element{}` symbol, states it at every element and not at values only, which
is more than the hook model; the owner rules the form. -/
inductive ReadingId where
  | t396NoConfusion
  | t397FunctionalAxiom
  /-- placeholder until RULINGS-INJ names it -/
  | t35SilentHook
  deriving Repr, DecidableEq

def ReadingId.key : ReadingId → String
  | .t396NoConfusion => "kk:t396#no-confusion"
  | .t397FunctionalAxiom => "kk:t397#functional-axiom"
  | .t35SilentHook => "kk:t35#silent-hook"

def ReadingId.placeholder : ReadingId → Bool
  | .t35SilentHook => true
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
  | .t396NoConfusion =>
    let cs := (symDecls k).filter (hasAttr ·.attrs "constructor")
    cs.map noConfusionSelf ++
      ((pairs cs).filter fun (c, d) => c.name ≠ d.name && c.result = d.result).map
        fun (c, d) => noConfusionPair c d
  | .t397FunctionalAxiom => ((symDecls k).filter (hasAttr ·.attrs "functional")).map functionalAxiom
  | .t35SilentHook => ((droppedAxioms k).filter (·.2 = "kk:t35")).map (·.1.ax)

/-- The items of a finite reading. `kk:t35#silent-hook` gives back the axioms the erratum form
leaves out, translated exactly as `spec` would have. -/
def readings (k : Kore.Definition) : ReadingId → List Item
  | .t35SilentHook => ((droppedAxioms k).filter (·.2 = "kk:t35")).map (axiomItem k ·.1)
  | R => (readingAxioms k R).map (readingItem k R.key)

/-! ## The hook models at literals -/

/-- The hook readings (placeholders until RULINGS-HOOK rules what `hook{}("H")` states). -/
inductive HookReadingId where
  | hookModel
  | undefinedIsBottom
  deriving Repr, DecidableEq

def HookReadingId.key : HookReadingId → String
  | .hookModel => "kk:hook#hook-model"
  | .undefinedIsBottom => "kk:hook#undefined-is-bottom"

/-- The sort hooks whose sorts have literals, with the registry sort of the hook model's values.
Data, read against the sort's `hooked-sort` sentence (Parse.lean's `carrierOf?` is the same table,
which this module may not import). -/
def litCarriers : List (String × Srt) :=
  [("INT.Int", Srt.int), ("BOOL.Bool", Srt.bool), ("STRING.String", Srt.string),
   ("BYTES.Bytes", Srt.bytes), ("FLOAT.Float", Srt.float)]

/-- A literal of the carrier `s` (`dvOK` at the carrier, with no library). -/
def litOf (s : Srt) : Lit → Bool
  | .int _ => s == Srt.int
  | .bool _ => s == Srt.bool
  | .tok t => s == Srt.string || (s == Srt.bytes && t.toList.all (·.toNat < 256))
  | .float p e b => s == Srt.float && KFloat.ok p e b

/-- The carrier of a sort the text hooks to a literal sort. -/
def carrierOf (k : Kore.Definition) : Kore.KSort → Option Srt
  | .ctor C [] => (sortHook? k C.ident.name).bind fun h => List.lookup h litCarriers
  | _ => none

/-- The right side a hook reading states for the registry hook `h` at the values `vs`, the result
carrier `r` and the text's result sort `S`: the hook's literal value (`hook-model`), or `⊥` where
it has none at a point that is not silent (`undefined-is-bottom`); nothing otherwise. -/
def hookRhs? (H : HookReadingId) (h : Sym) (r : Srt) (S : Kore.KSort) (vs : List GroundTerm) :
    Option Kore.Pattern :=
  match H, hook h vs with
  | .hookModel, some (some (.dv _ v)) => if litOf r v then some (.dv S v.text) else none
  | .undefinedIsBottom, some none => if silent h vs then none else some (.bottom S)
  | _, _ => none

/-- The sentence a hook reading states at a hooked symbol `d` and literals `ls`, if any. -/
def hookAxiom? (k : Kore.Definition) (H : HookReadingId) (d : SymDecl) (ls : List Lit) :
    Option Kore.Axiom := do
  guard (d.hooked && d.params.isEmpty && ls.length == d.args.length)
  let h ← regHookOf (← hookAttr? d.attrs)
  let as ← d.args.mapM (carrierOf k)
  let r ← carrierOf k d.result
  guard (hookSigs.contains ⟨h, as, r⟩ && (as.zip ls).all fun (s, l) => litOf s l)
  let lhs : Kore.Pattern := .app ⟨⟨d.name⟩⟩ [] ((d.args.zip ls).map fun (s, l) => .dv s l.text)
  let R : Kore.SortVar := ⟨⟨⟨"R"⟩⟩⟩
  let rhs ← hookRhs? H h r d.result ((as.zip ls).map fun (s, l) => GroundTerm.dv s l)
  pure ⟨[R], .equals d.result (.var R) lhs rhs, []⟩

/-- A hook reading's sentences: an infinite schema over literal tuples, so premises, not a list. -/
def hookPremises (k : Kore.Definition) (H : HookReadingId) : Premises KoreAML.Sym := fun φ =>
  (∃ d ∈ symDecls k, ∃ ls ax, hookAxiom? k H d ls = some ax ∧ φ = (readingItem k H.key ax).pat) ∨
    ∃ x : EVar, φ = @definedness KoreAML.Sym _ x

/-! ## The readings, together -/

/-- The sentences of the chosen readings, for the M1 statements' `spec k ∪ readings k`. There is
no union of all of them: some are alternatives (`kk:t35#silent-hook` puts back the sentence the
hook readings refute), so a statement names the readings it assumes. -/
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
example : (readings (tdef "SET.concat") .t35SilentHook).length = 1 := by decide

/-- The constructors' no-confusion items: each with itself, and `a` with `b`. -/
example : readingAxioms (tdef "SET.concat") .t396NoConfusion =
    [⟨[], .implies (srt "SortT") (.and (srt "SortT") [.app ⟨⟨"a"⟩⟩ [] [], .app ⟨⟨"a"⟩⟩ [] []])
        (.app ⟨⟨"a"⟩⟩ [] []), []⟩,
     ⟨[], .implies (srt "SortT")
        (.and (srt "SortT") [.app ⟨⟨"b"⟩⟩ [] [kv "X0" (srt "SortInt")], .app ⟨⟨"b"⟩⟩ [] [kv "Y0" (srt "SortInt")]])
        (.app ⟨⟨"b"⟩⟩ [] [.and (srt "SortInt") [kv "X0" (srt "SortInt"), kv "Y0" (srt "SortInt")]]), []⟩,
     ⟨[], .not (srt "SortT") (.and (srt "SortT") [.app ⟨⟨"a"⟩⟩ [] [], .app ⟨⟨"b"⟩⟩ [] [kv "Y0" (srt "SortInt")]]), []⟩] := by
  decide

/-- Only `a` carries `functional`. -/
example : readingAxioms (tdef "SET.concat") .t397FunctionalAxiom =
    [⟨[sv "R"], .exist (.var (sv "R")) (evarK "Val" (srt "SortT"))
      (.equals (srt "SortT") (.var (sv "R")) (kv "Val" (srt "SortT")) (.app ⟨⟨"a"⟩⟩ [] [])), []⟩] := by
  decide

private def plusD : SymDecl :=
  ⟨"plus", [], [srt "SortInt", srt "SortInt"], srt "SortInt", true, [ap "hook" [.string "INT.add"]]⟩
private def divD : SymDecl :=
  ⟨"div", [], [srt "SortInt", srt "SortInt"], srt "SortInt", true, [ap "hook" [.string "INT.tdiv"]]⟩

/-- The hook model at literals: `plus(1, 2) = 3`. -/
example : hookAxiom? (tdef "SET.concat") .hookModel plusD [.int 1, .int 2] =
    some ⟨[sv "R"], .equals (srt "SortInt") (.var (sv "R"))
      (.app ⟨⟨"plus"⟩⟩ [] [.dv (srt "SortInt") "1", .dv (srt "SortInt") "2"]) (.dv (srt "SortInt") "3"), []⟩ := by
  decide

/-- Division by zero: no value, and the point is not silent, so `⊥`. -/
example : hookAxiom? (tdef "SET.concat") .undefinedIsBottom divD [.int 1, .int 0] =
    some ⟨[sv "R"], .equals (srt "SortInt") (.var (sv "R"))
      (.app ⟨⟨"div"⟩⟩ [] [.dv (srt "SortInt") "1", .dv (srt "SortInt") "0"]) (.bottom (srt "SortInt")), []⟩ := by
  decide

end Tests

end KCore.Spec
