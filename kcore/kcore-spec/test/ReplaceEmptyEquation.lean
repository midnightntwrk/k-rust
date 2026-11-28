import KcoreSpec.LibEvStr
import KcoreSpec.LibEvParamPT
import KcoreSpec.FnObligations
import KcoreSpec.TieCmd

set_option maxRecDepth 1000000

namespace KCore.ReplaceEmptyEquationTest

open ML Faithful LibEv

private def args := [foS "ab", foS "", foS "x", int 2]
private def sig : CtorSig := ⟨stringReplace, [Srt.string, Srt.string, Srt.string, Srt.int], Srt.string⟩

private theorem sig_mem : sig ∈ hookSigs := by decide +kernel
private theorem value : hook stringReplace args = some (some (foS "xaxb")) := by decide +kernel

/-- Row `replace-empty-needle` selects the description. Equation 1911 would give "xxab". -/
theorem replace_description_empty_needle (c : Semantics) (H : HookParams) :
    let d := c.withHooks H
    Γ d ⊧ (KoreAML.den (symApp d stringReplace
      (GroundTerm.koreList d [foS "ab", foS "", foS "x", int 2])) ≡ den d (foS "xaxb")) := by
  intro d M _ I hI
  exact sat_hookResDom (c := d) (k := sig) (vs := args) (r := some (foS "xaxb"))
    hI sig_mem (by rfl) value nofun

open KoreAML

kore_term kore from "f2-examples/silentflt.kompile.kore"
definition_of defn from "f2-examples/silentflt.kompile.kore"
user_axioms U from "f2-examples/silentflt.kompile.kore" module "SILENTFLT"

private noncomputable abbrev c := defn.sem
private noncomputable abbrev cH (H : HookParams) := c.withHooks H
private theorem coreOK : c.coreOK = true := by decide_cheap
private noncomputable def translated := trAxiom kore.symbolDecls kore.aliasNames U.ax372

private def witness : Subst :=
  [(0, foS "ab"), (1, foS ""), (2, foS "x"), (3, int 2),
   (4, foS "ab"), (5, foS ""), (6, foS "x"), (7, int 2)]

private theorem witness_parts (d : Semantics) :
    (∀ q, fnReplace.req = some q → valP d witness q = some (bool true)) ∧
    FnEqn.MatchesP d witness fnReplace.vars.length fnReplace.pats ∧
    valP d witness fnReplace.lhs = some (foS "xaxb") ∧ valP d witness fnReplace.rhs = some (foS "xxab") := by
  refine ⟨fun q h => ?_, ?_, ?_, ?_⟩
  · cases h; rfl
  · exact ⟨rfl, (fun _ h => by cases h), rfl, (fun _ h => by cases h), rfl, (fun _ h => by cases h),
      rfl, (fun _ h => by cases h), trivial⟩
  · rfl
  · rfl

kernel_rfl pattern372 : ∀ H : HookParams, U.ax372.ax.pattern = fnReplace.patternP (cH H)
kernel_rfl typed372 : ∀ H : HookParams, fnReplace.typedPT (cH H) = fnReplace.typedPT c
kernel_rfl vkey372 : ∀ (H : HookParams) (vars : Vars) (i : Nat), vkey (cH H) vars i = vkey c vars i
kernel_rfl keys372 : ∀ (H : HookParams) (vars : Vars), keysRPT (cH H) vars = keysRPT c vars

private theorem text372 : U.ax372.ax.sortVars = [Rv] ∧ fnReplace.typedPT c = true ∧
    translated.pat = (trAxiom [] [] U.ax372).pat ∧
    (∀ k ∈ freeOf [] U.ax372.ax.pattern, ∃ i, i < fnReplace.av.length ∧ k = vkey c fnReplace.av i) ∧
    ((keysRPT c fnReplace.av).map (tableOf U.ax372.ax.sortVars U.ax372.ax.pattern).idxOf).Nodup := by
  decide +kernel

/-- Sentence 372 (domains.md 1911) fails in every model of Γ at the substitution
`Source = "ab", ToReplace = "", Replacement = "x", Count = 2`. -/
theorem s372_refuted (H : HookParams) {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP Γ (cH H)) : ¬ (I ⊧ᴵ translated.pat) := by
  rw [text372.2.2.1]
  have hok : (cH H).coreOK = true := (Semantics.coreOK_withHooks c H).trans coreOK
  obtain ⟨hq, hm, hl, hr⟩ := witness_parts (cH H)
  have hσ : ∀ i p, fnReplace.av[i]? = some p → ∃ v, witness.lookup i = some v ∧ (cH H).sortOf v = some p.2 := by
    intro i p hp
    match i, hp with
    | 0, hp | 1, hp | 2, hp | 3, hp | 4, hp | 5, hp | 6, hp | 7, hp =>
      cases hp; exact ⟨_, rfl, rfl⟩
  obtain ⟨e, _, _, he⟩ := FnEqn.refutedPT_at hok fnReplace ((typed372 H).trans text372.2.1)
    witness hσ hq hm (by rw [hl, hr]; decide) U.ax372 (pattern372 H) text372.1
    (fun k hk => by simp only [vkey372]; exact text372.2.2.2.1 k hk)
    (by rw [keys372]; exact text372.2.2.2.2) hI
  exact fun h => he (h e default)

end KCore.ReplaceEmptyEquationTest
