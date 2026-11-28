import KcoreSpec.ClosureBody
import KcoreSpec.ClosureValue
import KcoreSpec.RuleTyping

/-! Check the singleton evidence used when equality with true is distributed over Boolean operands. -/
namespace KCore.ClosureEntail
open ML KoreAML
open RuleTyping (named)

private def singletonInput (k : Kore.Definition) (gs : RuleInclusion.Facts) (a : String) : P → Bool
  | .evar x => gs.contains (.evar x, inhOf (named a))
  | .application (.symbol (.dv l)) (.symbol (.sort s)) => s == a && RhsEntail.declared k a &&
      (Spec.intSorts k).any (fun t => decide (t = Spec.namedSort a)) && (Spec.intTok? l).isSome
  | _ => false

private theorem intInput_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {s l : String} {i : Int}
    (hs : RhsEntail.declared k s = true) (hInt : Spec.namedSort s ∈ Spec.intSorts k)
    (hi : Spec.intTok? l = some i) (e : Valuation M) :
    ∃ w, (inhOf (named s)).interpret I e w ∧
      ∀ u, (sym (.dv l) ⬝ named s).interpret I e u ↔ u = w := by
  have ax : I ⊧ᴵ (Spec.readingItem k "kk:t405-hook-attribute" (Spec.dvOneAx (Spec.namedSort s) l)).pat :=
    hI _ (.inr (.inl (.inr (.inl ⟨_,hInt,l,l,i,i,hi,hi,.inl rfl⟩))))
  obtain ⟨σ,hσ,hS,n,hn⟩ := RhsEntail.carrier hI hs
  obtain ⟨w,hw,one⟩ := RhsEntail.literalAt_of_law hI ax hσ hS hn e
  refine ⟨w,(interp_inhOf_of hS).mpr hw,fun u => ⟨fun hu => ?_,fun eq => ?_⟩⟩
  · exact (one u ((interp_inhOf_of hS).mp (RuleTyping.literal_bound hI s l hs e u hu))).mp hu
  · subst u
    exact (one w hw).mpr rfl

private theorem singletonInput_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {e : Valuation M} {gs : RuleInclusion.Facts}
    (hg : RuleInclusion.Holds I e gs) {s : String} {p : P} (h : singletonInput k gs s p = true) :
    ∃ w, (inhOf (named s)).interpret I e w ∧ ∀ u, p.interpret I e u ↔ u = w := by
  unfold singletonInput at h
  split at h <;> try contradiction
  · exact ⟨_,hg _ _ (List.contains_iff_mem.mp h) _ rfl, fun _ => interp_evar⟩
  · simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq,
      Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨he,hs⟩,_,hInt,rfl⟩,i,hi⟩ := h
    cases he
    exact intInput_sound hI hs hInt hi e

private def inputSort? (bs : List (EVar × P)) : P → Option String
  | .evar x => do
    let .symbol (.sort s) ← bs.lookup x | none
    return s
  | .application (.symbol (.dv _)) (.symbol (.sort s)) => some s
  | _ => none

private def functionalHead (ad : AxiomDecl) (f : String) : Bool :=
  match ad.ax.pattern with
  | .exist _ _ (.equals _ _ _ (.app head [] [_, _])) =>
    head.ident.name == f && (attrNames ad.ax.attributes).contains "functional"
  | _ => false

/-- The source axiom must literally assert functionality at both argument sorts.
Each argument must denote one sorted element at the current valuation. -/
def binarySingle (k : Kore.Definition) (bs : List (EVar × P)) (s : String) : P → Bool
  | .application (.application (.symbol (.symbol f)) l) r =>
    (inputSort? bs l).any fun a => (inputSort? bs r).any fun b =>
      let gs := RuleInclusion.facts (binderGuards bs)
      singletonInput k gs a l && singletonInput k gs b r &&
        k.axiomDecls.any fun ad => functionalHead ad f &&
          (Spec.dropOf? k ad).isNone && (Spec.axiomItem k ad).pat == binaryValueLaw f a b s
  | _ => false

theorem binarySingle_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {bs : List (EVar × P)} {s : String} {p : P}
    (ok : binarySingle k bs s p = true) {σ : M} (hs : IsSort I σ) (hS : ∀ a, I.evalSymb (.sort s) a ↔ a = σ)
    {e : Valuation M} {m : M} (hg : (binderGuards bs).interpret I e m) {u w : M}
    (hu : Inh I σ u) (hw : Inh I σ w) (h₁ : p.interpret I e u) (h₂ : p.interpret I e w) : u = w := by
  unfold binarySingle at ok
  split at ok <;> try contradiction
  simp only [Option.any_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨a, _, b, _, ⟨hl,hr⟩, ad,had,⟨_,keep⟩,eq⟩ := ok
  have hd := RhsEntail.definedLaw hI
  have gs := RuleInclusion.facts_sound hd hg
  obtain ⟨x,hx,hxl⟩ := singletonInput_sound hI gs hl
  obtain ⟨y,hy,hyr⟩ := singletonInput_sound hI gs hr
  have law := hI _ (.inl (.inl ⟨_, List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨ad,List.mem_filter.mpr ⟨had,keep⟩,rfl⟩)), rfl⟩))
  rw [eq] at law
  exact binaryValue_unique hd (RhsEntail.ceilLaw hI) hs hS law e hx hy hxl hyr hu hw h₁ h₂

end KCore.ClosureEntail
