import KcoreSpec.RegistryRest
import KcoreSpec.TieCheck
import KcoreSpec.ParamsTotal

/-! The registry-rest schemas and their transfer to evaluation. The splits classify occurrences
before rendering their AML equations, including when two sources render as the same formula. -/

set_option autoImplicit false

namespace KCore.RegistryRest

variable {k : Kore.Definition} {c : Semantics}

/-- The existing total-parameter law supplies the definedness field for a text whose
total-parameter list contains its selected Float2Int declarations. -/
def Reading.ofParamsTotal (atEnd : Bool) {tp : List Sym} (total : ParamsTotal c tp c.hooks)
    (listed : ∀ (p : ParamSig) vs, c.lookupParam p.sig.name = some p → floatToIntPoint k c p vs = true →
      p.sig.name ∈ tp) : Reading k c where
  occursAtLength := atEnd
  floatToIntTotal p vs lookup sorted point := by
    have impl : p.impl = none := by
      cases hi : p.impl with
      | none => rfl
      | some g => simp [floatToIntPoint, hi] at point
    obtain ⟨v, hv, hs⟩ := total p (Faithful.lookupParam_mem lookup) impl (listed p vs lookup point) vs sorted
    exact Option.isSome_iff_exists.mpr ⟨v, paramVal_of_total lookup impl hv hs⟩

end KCore.RegistryRest

namespace KCore.TieCheck

open Faithful ML KoreAML

def restGraphEquation (c : Semantics) (f : KCore.Sym) (vs : List GroundTerm) (r : Option GroundTerm) : P :=
  KoreAML.den (symApp c f (GroundTerm.koreList c vs)) ≡
    match r with | some v => KCore.den c v | none => ⊥

/-- A sorted occurrence of a silent hook graph, with its answer read through the result-sort filter. -/
def silentGraphsAt (c : Semantics) (includeAt : KCore.Sym → List GroundTerm → Prop) : Premises KoreAML.Sym :=
  fun φ => ∃ sig ∈ hookSigs, ∃ vs, includeAt sig.name vs ∧ c.sortsOf vs = some sig.args ∧
    hook sig.name vs = some none ∧ silent sig.name vs = true ∧ φ = restGraphEquation c sig.name vs (c.fallback sig.name vs)

/-- Function equations keep their clause-failure guard. -/
def guardedFallback (c : Semantics) : Premises KoreAML.Sym := fun φ =>
  ∃ fn ∈ c.allFns, ∃ vs, c.sortsOf vs = some fn.args ∧ (∀ cl ∈ fn.clauses, Fails c vs cl) ∧
    ∃ it ∈ fallbackItems c fn vs, it.pat = φ

theorem fallbackSchema_split (c : Semantics) (rest : KCore.Sym → List GroundTerm → Prop) (φ : P) :
    ΓFallback c φ ↔ (guardedFallback c φ ∨ silentGraphsAt c (fun f vs => ¬ rest f vs) φ) ∨
      silentGraphsAt c rest φ := by
  constructor
  · rintro (⟨sig, vs, hm, h⟩ | ⟨fn, vs, hm, h⟩)
    · by_cases selected : rest sig.name vs
      · exact .inr ⟨sig, hm, vs, selected, h⟩
      · exact .inl (.inr ⟨sig, hm, vs, selected, h⟩)
    · exact .inl (.inl ⟨fn, hm, vs, h⟩)
  · rintro ((⟨fn, hm, vs, h⟩ | ⟨sig, hm, vs, _, h⟩) | ⟨sig, hm, vs, _, h⟩)
    · exact .inr ⟨fn, vs, hm, h⟩
    · exact .inl ⟨sig, vs, hm, h⟩
    · exact .inl ⟨sig, vs, hm, h⟩

def parameterGraphsAt (c : Semantics) (includeAt : ParamSig → List GroundTerm → Prop) : Premises KoreAML.Sym :=
  fun φ => ∃ p ∈ c.params, ∃ vs, includeAt p vs ∧ c.sortsOf vs = some p.sig.args ∧
    φ = restGraphEquation c p.sig.name vs (c.paramVal p.sig.name vs)

/-- A fixed hook's domain graph, including a fixed bottom only at a non-silent point. -/
def fixedGraphsAt (c : Semantics) (includeAt : KCore.Sym → List GroundTerm → Prop) : Premises KoreAML.Sym :=
  fun φ => ∃ (sig : CtorSig) (vs : List GroundTerm) (r : Option GroundTerm), sig ∈ hookSigs ∧ includeAt sig.name vs ∧
    c.sortsOf vs = some sig.args ∧ hook sig.name vs = some r ∧ (r = none → silent sig.name vs = false) ∧
    φ = restGraphEquation c sig.name vs r

private def valueDomains (c : Semantics) : Premises KoreAML.Sym := fun φ =>
  (∃ v s, c.sortOf v = some s ∧ φ = sExists ⟨1⟩ (sortP (c.sortName s)) (KCore.den c v ≡ .evar ⟨1⟩)) ∨
  (∃ v w s, (distinctSorts c).contains s = true ∧ c.sortOf v = some s ∧ c.sortOf w = some s ∧
    GroundTerm.cmp v w ≠ .eq ∧ φ = ∼(KCore.den c v ⋀ KCore.den c w))

def remainingDomains (c : Semantics) (fixed : KCore.Sym → List GroundTerm → Prop)
    (param : ParamSig → List GroundTerm → Prop) : Premises KoreAML.Sym := fun φ =>
  (valueDomains c φ ∨ fixedGraphsAt c (fun f vs => ¬ fixed f vs) φ ∨
    parameterGraphsAt c (fun p vs => ¬ param p vs) φ) ∧ ¬ ∃ k ∈ c.allColls, φ = collNoJunk c k

theorem domainsSchema_rest_split (c : Semantics) (fixed : KCore.Sym → List GroundTerm → Prop)
    (param : ParamSig → List GroundTerm → Prop) (φ : P) :
    domainsSchema c φ ↔ remainingDomains c fixed param φ ∨ fixedGraphsAt c fixed φ ∨ parameterGraphsAt c param φ := by
  constructor
  · rintro ⟨⟨sig, vs, r, hm, h⟩ | ⟨p, vs, hp, h⟩ | hv | hd | hj, noJunk⟩
    · by_cases selected : fixed sig.name vs
      · exact .inr (.inl ⟨sig, vs, r, hm, selected, h⟩)
      · exact .inl ⟨.inr (.inl ⟨sig, vs, r, hm, selected, h⟩), noJunk⟩
    · by_cases selected : param p vs
      · exact .inr (.inr ⟨p, hp, vs, selected, h⟩)
      · exact .inl ⟨.inr (.inr ⟨p, hp, vs, selected, h⟩), noJunk⟩
    · exact .inl ⟨.inl (.inl hv), noJunk⟩
    · exact .inl ⟨.inl (.inr hd), noJunk⟩
    · exact (noJunk hj).elim
  · rintro (⟨(hv | hd) | ⟨sig, vs, r, hm, _, h⟩ | ⟨p, hp, vs, _, h⟩, noJunk⟩ |
        ⟨sig, vs, r, hm, _, ha, hh, hs, rfl⟩ | ⟨p, hp, vs, _, ha, rfl⟩)
    · exact ⟨.inr (.inr (.inl hv)), noJunk⟩
    · exact ⟨.inr (.inr (.inr (.inl hd))), noJunk⟩
    · exact ⟨.inl ⟨sig, vs, r, hm, h⟩, noJunk⟩
    · exact ⟨.inr (.inl ⟨p, vs, hp, h⟩), noJunk⟩
    · refine ⟨.inl ⟨sig, vs, r, hm, ha, hh, hs, rfl⟩, ?_⟩
      rintro ⟨_, _, he⟩; cases he
    · refine ⟨.inr (.inl ⟨p, vs, hp, ha, rfl⟩), ?_⟩
      rintro ⟨_, _, he⟩; cases he

/-- Own sorted equations at exactly the registry points. Every equation has a value on
the right. In particular an executor returning none cannot make a total application bottom. -/
def quantifiedRestGraphs (k : Kore.Definition) (c : Semantics) (R : RegistryRest.Reading k c) : Premises KoreAML.Sym :=
  fun φ => ((∃ sig ∈ hookSigs, ∃ vs v, c.sortsOf vs = some sig.args ∧ R.fixedAnswer sig.name vs = some v ∧
      φ = restGraphEquation c sig.name vs (some v)) ∨
    (∃ p ∈ c.params, ∃ vs v, c.sortsOf vs = some p.sig.args ∧ R.parameterAnswer p vs = some v ∧
      φ = restGraphEquation c p.sig.name vs (some v))) ∧ ∀ σ ∈ psyms φ, ¬ detNames k c σ

/-- Every unselected occurrence, including all guarded function fallbacks. -/
def remainingGraphSchemas (k : Kore.Definition) (c : Semantics) (R : RegistryRest.Reading k c) :
    Premises KoreAML.Sym := fun φ =>
  let fixed := fun f vs => (R.fixedAnswer f vs).isSome = true
  let param := fun p vs => (R.parameterAnswer p vs).isSome = true
  remainingDomains c fixed param φ ∨ guardedFallback c φ ∨ silentGraphsAt c (fun f vs => ¬ fixed f vs) φ

/-- The own domain and fallback schemas under the registry reading. At a selected
occurrence the registry equation replaces the executor equation, even when the
executor chose a concrete value. An unselected occurrence still owes its own equation. -/
def registryGraphSchemas (k : Kore.Definition) (c : Semantics) (R : RegistryRest.Reading k c) :
    Premises KoreAML.Sym := fun φ =>
  quantifiedRestGraphs k c R φ ∨
    (remainingGraphSchemas k c R φ ∧ ∀ σ ∈ psyms φ, ¬ detNames k c σ)

/-- In every registry model, each selected STRING application has the result of the
model's shared endpoint reading. This statement is independent of evaluator agreement. -/
theorem registry_fixed_graph {k : Kore.Definition} {c : Semantics} (R : RegistryRest.Reading k c)
    {sig : CtorSig} (member : sig ∈ hookSigs) {vs : List GroundTerm} (sorted : c.sortsOf vs = some sig.args)
    {v : GroundTerm} (answer : R.fixedAnswer sig.name vs = some v)
    (own : ∀ σ ∈ psyms (restGraphEquation c sig.name vs (some v)), ¬ detNames k c σ) :
    registryGraphSchemas k c R ⊧ restGraphEquation c sig.name vs (some v) := by
  intro M _ I model
  exact model _ (.inl ⟨.inl ⟨sig, member, vs, v, sorted, answer, rfl⟩, own⟩)

/-- At a non-finite Float2Int call the interpretation supplies a defined result.
This is the same parameter graph as evaluation's, at any legal answer of the interpretation. -/
theorem floatToInt_rest_graph {k : Kore.Definition} {c : Semantics} (R : RegistryRest.Reading k c)
    {p : ParamSig} {vs : List GroundTerm} (lookup : c.lookupParam p.sig.name = some p)
    (sorted : c.sortsOf vs = some p.sig.args) (point : RegistryRest.floatToIntPoint k c p vs = true) :
    ∃ v, c.paramVal p.sig.name vs = some v ∧ c.sortOf v = some p.sig.result ∧
      let φ := restGraphEquation c p.sig.name vs (some v)
      (∀ σ ∈ psyms φ, ¬ detNames k c σ) → quantifiedRestGraphs k c R φ := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (R.floatToIntTotal p vs lookup sorted point)
  obtain ⟨q, hq, sortedV⟩ := c.paramVal_sorted hv
  rw [Option.some.inj (hq.symm.trans lookup)] at sortedV
  have impl : p.impl = none := by
    cases h : p.impl with
    | none => rfl
    | some g => simp [RegistryRest.floatToIntPoint, h] at point
  refine ⟨v, hv, sortedV, fun own => ⟨.inr ⟨p, lookupParam_mem lookup, vs, v, sorted, ?_, rfl⟩, own⟩⟩
  simp [RegistryRest.Reading.parameterAnswer, lookup, impl, point, hv, guard]

/-- Agreement of evaluation with a registry interpretation at the selected sorted calls.
The comparison includes fixed answers, silent fallbacks, and the actual lookup at aliases. -/
structure RestGraphsAgree (k : Kore.Definition) (c : Semantics) (R : RegistryRest.Reading k c) : Prop where
  fixed : ∀ sig ∈ hookSigs, ∀ vs v, c.sortsOf vs = some sig.args → R.fixedAnswer sig.name vs = some v →
    (∀ σ ∈ psyms (restGraphEquation c sig.name vs (c.hookRes sig.name vs).join), ¬ detNames k c σ) →
    c.hookRes sig.name vs = some (some v)
  param : ∀ p ∈ c.params, ∀ vs v, c.sortsOf vs = some p.sig.args → R.parameterAnswer p vs = some v →
    (∀ σ ∈ psyms (restGraphEquation c p.sig.name vs (c.paramVal p.sig.name vs)), ¬ detNames k c σ) →
    c.paramVal p.sig.name vs = some v

/-- Transfer the two schemas at a single AML model. The text supplies the remaining
occurrences, and the model supplies the registry graphs under the chosen interpretation.
Agreement with evaluation is explicit even for a fixed hook returning a concrete value. -/
theorem schemas_of_quantifiedRestGraphs (k : Kore.Definition) (c : Semantics) (H : HookParams)
    (R : RegistryRest.Reading k (c.withHooks H)) (agree : RestGraphsAgree k (c.withHooks H) R)
    {M : Type} (I : Interpretation KoreAML.Sym M) (model : I ⊧ᴵP registryGraphSchemas k (c.withHooks H) R) :
    let cH := c.withHooks H
    let owns := fun (φ : P) => ∀ σ ∈ psyms φ, ¬ detNames k cH σ
    (∀ φ, domainsSchema cH φ → owns φ → I ⊧ᴵ φ) ∧ (∀ φ, ΓFallback cH φ → owns φ → I ⊧ᴵ φ) := by
  let fixed := fun f vs => (R.fixedAnswer f vs).isSome = true
  let param := fun p vs => (R.parameterAnswer p vs).isSome = true
  have rest : I ⊧ᴵP quantifiedRestGraphs k (c.withHooks H) R := fun φ h => model φ (.inl h)
  constructor
  · intro φ h own
    rcases (domainsSchema_rest_split _ fixed param _).mp h with rem | ⟨sig, vs, r, hm, sel, ha, hh, hs, rfl⟩ |
        ⟨p, hp, vs, sel, ha, rfl⟩
    · exact model _ (.inr ⟨.inl rem, own⟩)
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp sel
      have actual := Semantics.hookRes_of_hook (c := c.withHooks H) hh hs
      have same := agree.fixed sig hm vs v ha hv (by simpa only [actual, Option.join_some] using own)
      rw [actual] at same
      cases same
      exact rest _ ⟨.inl ⟨sig, hm, vs, v, ha, hv, rfl⟩, own⟩
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp sel
      exact rest _ ⟨.inr ⟨p, hp, vs, v, ha, hv, by rw [agree.param p hp vs v ha hv own]⟩, own⟩
  · intro φ h own
    rcases (fallbackSchema_split _ fixed _).mp h with rem | ⟨sig, hm, vs, sel, ha, hh, hs, rfl⟩
    · exact model _ (.inr ⟨.inr rem, own⟩)
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp sel
      have actual := Semantics.hookRes_of_silent (c := c.withHooks H) hh hs
      have same := agree.fixed sig hm vs v ha hv (by simpa only [actual, Option.join_some] using own)
      rw [actual] at same
      exact rest _ ⟨.inl ⟨sig, hm, vs, v, ha, hv, by rw [Option.some.inj same]⟩, own⟩

end KCore.TieCheck
