/-
  KCore. Bridges for the flip of `ΓFallback` to the guarded fallback equation (ticket
  CORE2.fallback-guard-b), proved against the staged `fallbackEquation` (FaithfulStep.lean) before
  `ΓFallback` is switched, so that each can be pasted into its library module unchanged:
  - **Transfer** (`rfrag_fallbackEquation_fn`, for ConsTransferFns.lean): the guarded fallback
    equation is a sentence at `R` whose pattern is of the class at `TermA`, by the exclusions'
    `rfrag_exclusion_pre_fn` (no `clausesPreTop`), so `transfer_trAxiom_R` with `WA` carries it as
    it carries `ΓFns`' equations.
  - **Heads** (`fallbackEquation_ghk`, for TieHeadsComplete.lean): under `coreOK` it applies Γ's
    heads only: `f`'s head, the clauses' exclusions (`exclusion_ghk`) and the values'.
  - **Reader** (`fallback_den_of_G`, CORE2.fallback-guard-b2): `fallback_den` (FaithfulStep.lean)
    reads the item `ΓFallbackG` states, as `rest_den` will read `ΓFallback`'s after the flip.
-/
import KcoreSpec.FallbackGuard
import KcoreSpec.ConsTransferFns
import KcoreSpec.TieHeadsKore
import KcoreSpec.TieHeadsValues

set_option autoImplicit false

namespace KCore

open ML Faithful

namespace Cons

/-- A ground KORE pattern is of the fragment. -/
theorem kfrag_of_kground : ∀ {p : Kore.Pattern}, KoreAML.KGround p → KFrag p
  | _, .app hs hp => .app hs fun p hp' => kfrag_of_kground (hp p hp')
  | _, .dv => .dv

section
variable {c : Semantics} {S : String → Prop}
  (hS : ∀ s, s < nRegSorts + c.sortNames.length → S ("Sort" ++ c.sortName s))
include hS

/-- **The guarded fallback equation is a sentence at `R` whose pattern is of the class at `TermA`**,
under the hypotheses of `rfrag_prioEquation_pre_fn`: its guard is the negated disjunction of the
clauses' exclusions (`rfrag_exclusion_pre_fn`) and the premise at the values, its right side the
rest's KORE (a ground pattern) or `\bottom`. -/
theorem rfrag_fallbackEquation_fn (hB : S ("Sort" ++ "Bool")) {f : Fn} {vs : List GroundTerm}
    (ha : ∀ s ∈ f.result :: f.args, S ("Sort" ++ c.sortName s))
    (hv : ∀ cl' ∈ f.clauses, ∀ s ∈ cl'.vars, S ("Sort" ++ c.sortName s))
    (hok : ∀ cl' ∈ f.clauses, c.condOK cl'.vars cl'.pre = true)
    (hb : ∀ cl' ∈ f.clauses, cl'.pre.BindersIn (· < nRegSorts + c.sortNames.length)) :
    ∃ P, fallbackEquation c f vs = .axiom { sortVars := [KoreAML.Rv], pattern := P, attributes := [] } ∧
      RFragA S (TermA c) P ∧ KoreAML.sortOf [] P = some KoreAML.R := by
  have hargs : ∀ s ∈ f.args.map c.sortName, S ("Sort" ++ s) := fun s hs => by
    obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
    exact ha s' (List.mem_cons_of_mem _ hs')
  have hprem : RFragA S (TermA c) (premise (f.args.map c.sortName) none (GroundTerm.koreList c vs)) :=
    rfrag_premise_fn hB hargs (fun _ h => nomatch h) fun p hp => kfrag_of_kground (koreList_ground c vs p hp)
  have hrest : KFrag (restRhs c f vs) := by
    unfold restRhs
    split
    · exact kfrag_of_kground (kore_ground c _)
    · exact .bottom
  refine ⟨_, rfl, .implies (.and (.not (rfrag_anyOf_fn _ fun e he => ?_)) hprem)
    (.equals (ha _ (List.mem_cons_self ..)) ?_ (.and fun p hp => ?_)), rfl⟩
  · obtain ⟨cl', hcl', rfl⟩ := List.mem_map.mp he
    exact rfrag_exclusion_pre_fn hS hB f cl' _ (fun s hs => ha s (List.mem_cons_of_mem _ hs)) (hv cl' hcl')
      (hok cl' hcl') (hb cl' hcl')
  · obtain ⟨h, xs, -, hw⟩ := symApp_head c f.label
    rw [hw]
    exact .app (fun s hs => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp hs; exact ⟨_, rfl⟩)
      (kfrag_numbered_fn "X" _ 0)
  · rcases mem_two hp with rfl | rfl
    · exact hrest
    · exact .top

end

end Cons

namespace GHComplete

open GHWalk GHAml GHKore

variable {c : Semantics}

theorem mem_appHeadsOfList {x : String × List Kore.KSort} {p : Kore.Pattern} :
    ∀ {ps : List Kore.Pattern}, p ∈ ps → x ∈ appHeadsOf p → x ∈ appHeadsOfList ps
  | _ :: ps, hp, hx => by
    rw [appHeadsOfList]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (mem_appHeadsOfList hp hx)

/-- **The guarded fallback equation applies Γ's heads only**, under `coreOK`, at values of the
function's argument sorts: `f`'s head, its clauses' exclusions, the values' and the rest's. -/
theorem fallbackEquation_ghk (h : c.coreOK = true) {fn : Fn} (hfn : fn ∈ c.allFns) {vs : List GroundTerm}
    (hvs : c.sortsOf vs = some fn.args) : SentHIn c (fallbackEquation c fn vs) := by
  have hg := fnG_coreOK h hfn
  refine eqnSentence_ghk hg.1 ?_ ?_ (reqPat_ghk (r := none) (vs := []) (fun _ h => nomatch h))
  · refine hin_and.mpr (hinL_cons.mpr ⟨hin_not.mpr ?_, hinL_cons.mpr ⟨?_, hinL_nil⟩⟩)
    · exact hin_anyOf _ fun p hp => by
        obtain ⟨cl', hcl', rfl⟩ := List.mem_map.mp hp
        exact exclusion_ghk (hg.2 cl' hcl') _
    · unfold premise
      refine hin_and.mpr (hinL_cons.mpr ⟨reqPat_ghk (r := none) (vs := []) (fun _ h => nomatch h),
        hinL_cons.mpr ⟨hin_argsConj 0 _ fun x hx => ?_, hinL_nil⟩⟩)
      exact fun g hg' => GHVal.koreList_val h vs fn.args hvs g
        (mem_appHeadsOfList (List.of_mem_zip hx).2 hg')
  · unfold restRhs
    split
    · rename_i v hv
      exact fun g hg' => GHVal.kore_val h v fn.result (Semantics.fnRest_sorted hv) g hg'
    · intro g hg'; simp [appHeadsOf] at hg'

end GHComplete

namespace Faithful

/-- **The reader against the guarded `ΓFallback`** (b2): in a model of `Γ` that also satisfies
`ΓFallbackG`, the guarded fallback equation that `ΓFallbackG` states at values where every clause
fails is read by `fallback_den`, with the clauses' exclusions scoped and the guard. Once `ΓFallback`
states the guarded item, `rest_den` is this with `hG` from `Γ`. -/
theorem fallback_den_of_G {c : Semantics} {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP Γ c) (hG : I ⊧ᴵP ΓFallbackG c) [OvlOK c] (hnn : NamesNumbered c) {fn : Fn}
    (hfnm : fn ∈ c.allFns) {vs : List GroundTerm} (hvs : c.sortsOf vs = some fn.args)
    (hnone : ∀ cl ∈ fn.clauses, Fails c vs cl) (hxs : ExclScoped c fn) (hguard : RestGuard c I fn vs)
    (e0 : Valuation M) (m : M) :
    (KoreAML.den (symApp c fn.label (GroundTerm.koreList c vs))).interpret I e0 m ↔ Res c I e0 (c.fnRest fn vs) m :=
  fallback_den hI hnn hfnm hvs (fun it hit => hG _ (Or.inr ⟨fn, vs, hfnm, hvs, hnone, it, hit, rfl⟩)) hxs hguard e0 m

end Faithful

end KCore
