import KcoreSpec.SchemaDomains
import KcoreSpec.ParamSchema

/-! An external parameter interpretation and a model of the text vary independently.
A retained graph at a free parameter cannot be entailed uniformly in the two. -/

set_option autoImplicit false

namespace KCore.TieCheck

open Faithful ML KoreAML

variable {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading} {Hs : List Spec.HookReadingId}
    {k : Kore.Definition} {c : Semantics}

private def scalarArgs (xs : List (Srt × Lit)) := xs.map fun (s,l) => GroundTerm.dv s l

/-- The AML application to literal arguments, independent of the external interpretation. -/
def parameterApplication (c : Semantics) (f : KCore.Sym) (xs : List (Srt × Lit)) : P :=
  KoreAML.den (symApp c f (xs.map fun (s,l) => Kore.Pattern.dv (srtOf c s) l.text))

private theorem argsRendered (H : HookParams) (xs : List (Srt × Lit)) :
    GroundTerm.koreList (c.withHooks H) (scalarArgs xs) =
      xs.map (fun (s,l) => Kore.Pattern.dv (srtOf c s) l.text) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨s,l⟩ := x
    change _ :: GroundTerm.koreList (c.withHooks H) (scalarArgs xs) = _ :: _
    rw [ih]; rfl

private theorem argsSorted (H : HookParams) (xs : List (Srt × Lit))
    (ht : xs.all (fun (s,l) => dvOK c.lib s l) = true) :
    (c.withHooks H).sortsOf (scalarArgs xs) = some (xs.map Prod.fst) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨s,l⟩ := x
    obtain ⟨hv, hvs⟩ := Bool.and_eq_true_iff.mp ht
    exact sortsOf_cons.mpr ⟨s, _, sortOf_dv.mpr ⟨hv, rfl⟩, ih hvs, rfl⟩

/-- In any inhabited text model, take a non-raw, unimplemented parameter at sorted literal
arguments and one possible result at a stated domain sort. The two choices of the external
answer (undefined and that result) cannot both give `SchemaDomains` for the same theory.
Both ground equations must be own. No restriction on the other parameters or the model's
interpretation of the parameter symbol is required. -/
theorem not_schemaDomains_all_parameters {p : ParamSig}
    (lookup : c.lookupParam p.sig.name = some p) (hi : p.impl = none) (hr : p.raw = false)
    {xs : List (Srt × Lit)} (args : xs.map Prod.fst = p.sig.args)
    (typed : xs.all (fun (s,l) => dvOK c.lib s l) = true)
    (l : Lit) (hv : dvOK c.lib p.sig.result l = true) (hs : statedValueSort k c p.sig.result = true)
    (ownNone : own k c (parameterApplication c p.sig.name xs ≡ ⊥) = true)
    (ownSome : own k c (parameterApplication c p.sig.name xs ≡ KCore.den c (.dv p.sig.result l)) = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    ¬ ∀ H, SchemaDomains Rs Cs Hs k (c.withHooks H) := by
  let v := GroundTerm.dv p.sig.result l
  let vs := scalarArgs xs
  let app := parameterApplication c p.sig.name xs
  have sorted (H : HookParams) : (c.withHooks H).sortOf v = some p.sig.result :=
    sortOf_dv.mpr ⟨hv, rfl⟩
  have graph (H : HookParams) (rhs : P)
      (ans : (match (c.withHooks H).paramVal p.sig.name vs with
        | some w => KCore.den (c.withHooks H) w | none => ⊥) = rhs) :
      domainsSchema (c.withHooks H) (app ≡ rhs) := by
    refine ⟨.inr (.inl ⟨p, vs, lookupParam_mem lookup, (argsSorted H xs typed).trans (congrArg some args), ?_⟩), ?_⟩
    · rw [show GroundTerm.koreList (c.withHooks H) vs = _ from argsRendered H xs]
      exact congrArg (ML.equal app) ans.symm
    · rintro ⟨_, _, he⟩; cases he
  have read (H : HookParams) :
      (c.withHooks H).paramVal p.sig.name vs =
        (H.app p.sig.name vs).filter (fun w => (c.withHooks H).sortOf w == some p.sig.result) := by
    have hk : (c.withHooks H).lookupParam p.sig.name = some p := lookup
    simp only [Semantics.paramVal, hk, hi, hr, Bool.false_eq_true, ite_false]
    rfl
  intro allH
  have sat (H : HookParams) (rhs : P) (hg : domainsSchema (c.withHooks H) (app ≡ rhs))
      (ho : own k c (app ≡ rhs) = true) : I ⊧ᴵ (app ≡ rhs) := by
    -- an equality is no token-domain premise: its head is a definedness application
    have notTok : ¬ tokenDomainPremise (c.withHooks H) (claimedTokenSorts k (c.withHooks H)) (app ≡ rhs) := by
      rintro ⟨_, _, _, h | ⟨_, _, h⟩⟩ <;> cases h
    apply allH H M inferInstance I hI _ ⟨hg, notTok⟩
    intro sym hmem hdet
    exact DetachedB.clean_spec ho ⟨sym, hmem, hdet⟩
  have hn := sat .none ⊥ (graph _ _ (by rw [read]; rfl)) ownNone
  let H := ParamSchema.pointH p.sig.name vs v
  have hit : H.app p.sig.name vs = some v := by simp [H, ParamSchema.pointH]
  have ret : (c.withHooks H).paramVal p.sig.name vs = some v := by
    rw [read, hit]; simp [sorted]
  have hp := sat H (KCore.den c v) (graph _ _ (by rw [ret]; rfl)) ownSome
  have hD := defOK_of (sat_definedness hI)
  obtain ⟨w, _, hw⟩ := interp_sExists.mp ((values_of_statedValueSort hs hI).1 v
    (sortOf_dv.mpr ⟨hv, rfl⟩) val0 default)
  let e : Valuation M := ⟨Function.update (val0 : Valuation M).evalEvar ⟨1⟩ w, val0.evalSvar⟩
  have hw' : (KCore.den c v).interpret I e w :=
    ((interp_equal hD).mp hw w).mpr (by simp [Function.update_same])
  exact ((interp_equal hD).mp (hn e w) w).mp (((interp_equal hD).mp (hp e w) w).mpr hw')

end KCore.TieCheck
