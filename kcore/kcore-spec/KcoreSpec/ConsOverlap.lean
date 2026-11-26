import KcoreSpec.ConsComposite
import KcoreSpec.ClosedEntail
import KcoreSpec.Confined
import KcoreSpec.TieUnion

set_option autoImplicit false

namespace KCore.ConsEntail

open ML Faithful

/-- Every disjunct injects from D into A. A common lower sort supplies a witness through B.
For any other disjunct the certificate needs the actual apartness sentence at N. -/
def overlapBranchPremises (N A B D : String) (lbs : List String) (swap : Bool) : List KoreAML.P :=
  funPremises A (.inj D) ++ cohPremises D A N ++
    (if D ∈ lbs then funPremises B (.inj D) ++ cohPremises D B N
     else [if swap then distPrem N (.inj B) (.inj D) else distPrem N (.inj D) (.inj B)])

/-- Coverage of A by the indicated injections, injectivity on B, and the premises for
each written branch separately. The order of the coverage branches is the text's order. -/
def overlapPremises (N A B : String) (lbs branches : List String) (swap : Bool) : List KoreAML.P :=
  (KoreAML.Cons.noJunkItem A (branches.map .inj)).pat ::
    (injPremises N (.inj B) ++ branches.flatMap fun D => overlapBranchPremises N A B D lbs swap)

variable {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}

/-- Recover a common preimage from equality of the two images, by eliminating the written
coverage of A and transporting its witness across each applicable triangle. -/
private theorem overlapWitness (hD : KoreAML.DefOK I) {N A B : String} {lbs branches : List String}
    {swap : Bool} (h : ∀ φ ∈ overlapPremises N A B lbs branches swap, I ⊧ᴵ φ)
    {x y : M} (hx : InS I A x) (hy : InS I B y)
    (heq : ∀ m, GS I N (.inj A) [x] m ↔ GS I N (.inj B) [y] m) :
    ∃ D ∈ lbs, ∃ z, InS I D z ∧ (∀ m, GS I A (.inj D) [z] m ↔ m = x) ∧
      (∀ m, GS I B (.inj D) [z] m ↔ m = y) := by
  obtain ⟨g, hg, args, hs, ha⟩ := noJunk_elim hD (h _ (.head _)) hx
  obtain ⟨D, hDmem, rfl⟩ := List.mem_map.mp hg
  cases hs with
  | cons hz rest =>
    cases rest
    rename_i z
    have hb := fun φ (hp : φ ∈ injPremises N (.inj B)) =>
      h φ (.tail _ (List.mem_append_left _ hp))
    have branch := fun φ (hp : φ ∈ overlapBranchPremises N A B D lbs swap) =>
      h φ (.tail _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨D, hDmem, hp⟩)))
    obtain ⟨x', _, hzx⟩ := injectionValue hD (B := A)
      (fun φ hp => branch φ (List.mem_append_left _ (List.mem_append_left _ hp))) hz
    obtain rfl := (hzx _).mp ha
    have triangleA := triangleAt hD (B := A) (C := N)
      (fun φ hp => branch φ (List.mem_append_left _ (List.mem_append_right _ hp))) hz
    have direct (m : M) : GS I N (.inj D) [z] m ↔ GS I N (.inj B) [y] m := by
      rw [triangleA]
      simpa only [hzx, exists_eq_left] using heq m
    have tailPrem := fun φ hp => branch φ (List.mem_append_right _ hp)
    by_cases hd : D ∈ lbs
    · simp only [hd, ↓reduceIte] at tailPrem
      obtain ⟨b, hbs, hzb⟩ := injectionValue hD (B := B)
        (fun φ hp => tailPrem φ (List.mem_append_left _ hp)) hz
      have triangleB := triangleAt hD (B := B) (C := N)
        (fun φ hp => tailPrem φ (List.mem_append_right _ hp)) hz
      have same (m : M) : GS I N (.inj B) [b] m ↔ GS I N (.inj B) [y] m := by
        simpa only [hzb, exists_eq_left] using (triangleB m).symm.trans (direct m)
      have eqArgs := inj_at hD (injItem_entailed hD hb) rfl rfl (singletonSorted hbs) (singletonSorted hy) same
      have : b = y := List.cons.inj eqArgs |>.1
      exact ⟨D, hd, z, hz, hzx, this ▸ hzb⟩
    · simp only [hd, ↓reduceIte] at tailPrem
      obtain ⟨n, hn, hyn⟩ := injectionValue hD (B := N)
        (fun φ hp => hb φ (List.mem_append_left _ hp)) hy
      have hitB := (hyn n).mpr rfl
      have hitD := (direct n).mpr hitB
      have apart := tailPrem _ (.head _)
      cases swap with
      | false => exact False.elim (dist_of_prem hD apart rfl rfl (singletonSorted hz) (singletonSorted hy) hn ⟨hitD, hitB⟩)
      | true => exact False.elim (dist_of_prem hD apart rfl rfl (singletonSorted hy) (singletonSorted hz) hn ⟨hitB, hitD⟩)

/-- Introduce the overlap item from a common sorted witness for any equal images. -/
private theorem distLb_of_witness (hD : KoreAML.DefOK I) {N A B : String} {lbs : List String}
    (hw : ∀ {x y : M}, InS I A x → InS I B y →
      (∀ m, GS I N (.inj A) [x] m ↔ GS I N (.inj B) [y] m) →
      ∃ D ∈ lbs, ∃ z, InS I D z ∧ (∀ m, GS I A (.inj D) [z] m ↔ m = x) ∧
        (∀ m, GS I B (.inj D) [z] m ↔ m = y)) :
    I ⊧ᴵ (distLbItem N A B lbs).pat := by
  intro e m
  unfold distLbItem
  dsimp only
  apply guarded_intro
  intro guards
  rw [interpret_impl]
  intro eqn
  have hx := (inS_iff e).mp ((KoreAML.interp_member hD).mp (guards _ (.head _)))
  have hy := (inS_iff e).mp ((KoreAML.interp_member hD).mp (guards _ (.tail _ (.head _))))
  have eqs := (KoreAML.interp_equal hD).mp eqn
  change ∀ a, (injAp A N (.evar ⟨1⟩)).interpret I e a ↔ (injAp B N (.evar ⟨2⟩)).interpret I e a at eqs
  simp only [interp_injAp, KoreAML.interp_evar, exists_eq_left] at eqs
  obtain ⟨D, hd, z, hz, hzx, hzy⟩ := hw hx hy eqs
  apply KoreAML.TieUnion.interp_disjList.mpr
  refine ⟨_, List.mem_map_of_mem hd, KoreAML.interp_sExists.mpr ⟨z, ?_, ?_⟩⟩
  · rw [KoreAML.interp_member hD]
    simp only [Function.update_same]
    exact (inS_iff _).mpr hz
  · rw [interpret_conj]
    constructor
    · apply (KoreAML.interp_equal hD).mpr
      intro a
      change _ ↔ (injAp D A (.evar ⟨3⟩)).interpret I _ a
      simpa [interp_injAp, KoreAML.interp_evar, Function.update] using (hzx a).symm
    · apply (KoreAML.interp_equal hD).mpr
      intro a
      change _ ↔ (injAp D B (.evar ⟨3⟩)).interpret I _ a
      simpa [interp_injAp, KoreAML.interp_evar, Function.update] using (hzy a).symm

/-- The common-lower-bound item follows from the written coverage, triangles, injectivity
and branch apartness in every model of definedness. -/
theorem overlap_entailed (hD : KoreAML.DefOK I) {N A B : String} {lbs branches : List String}
    {swap : Bool} (h : ∀ φ ∈ overlapPremises N A B lbs branches swap, I ⊧ᴵ φ) :
    I ⊧ᴵ (distLbItem N A B lbs).pat := by
  exact distLb_of_witness hD (overlapWitness hD h)

/-- Coverage of B by the written outer branches. An intermediate branch outside the
lower bounds must itself be covered by the lower bounds and have a triangle to B for each. -/
def refinedCoverPremises (B : String) (lbs outer : List String) : List KoreAML.P :=
  (KoreAML.Cons.noJunkItem B (outer.map .inj)).pat :: outer.flatMap fun S =>
    if S ∈ lbs then [] else
      (KoreAML.Cons.noJunkItem S (lbs.map .inj)).pat :: lbs.flatMap (cohPremises · S B)

private theorem coverAt (hD : KoreAML.DefOK I) {B : String} {ds : List String}
    (h : I ⊧ᴵ (KoreAML.Cons.noJunkItem B (ds.map .inj)).pat) {y : M} (hy : InS I B y) :
    ∃ D ∈ ds, ∃ z, InS I D z ∧ GS I B (.inj D) [z] y := by
  obtain ⟨_, hg, _, args, hv⟩ := noJunk_elim hD h hy
  obtain ⟨D, hd, rfl⟩ := List.mem_map.mp hg
  cases args with
  | cons hz rest => cases rest; exact ⟨D, hd, _, hz, hv⟩

private theorem refinedCover (hD : KoreAML.DefOK I) {B : String} {lbs outer : List String}
    (h : ∀ p ∈ refinedCoverPremises B lbs outer, I ⊧ᴵ p) :
    I ⊧ᴵ (KoreAML.Cons.noJunkItem B (lbs.map .inj)).pat := by
  apply ClosedEntail.noJunkItem_of hD
  intro y hy
  obtain ⟨S, hs, x, hx, hxy⟩ := coverAt hD (h _ (.head _)) hy
  by_cases hl : S ∈ lbs
  · exact ⟨.inj S, List.mem_map_of_mem hl, [x], .cons hx .nil, hxy⟩
  · have branch := fun p hp => h p (.tail _ (List.mem_flatMap.mpr ⟨S, hs, hp⟩))
    simp only [hl, ↓reduceIte] at branch
    obtain ⟨D, hd, z, hz, hzx⟩ := coverAt hD (branch _ (.head _)) hx
    have tri := triangleAt (B := S) (C := B) hD
      (fun p hp => branch p (.tail _ (List.mem_flatMap.mpr ⟨D, hd, hp⟩))) hz y
    exact ⟨.inj D, List.mem_map_of_mem hd, [z], .cons hz .nil, tri.mpr ⟨x, hzx, hxy⟩⟩

/-- Read the right side's coverage and use the overlap argument in the opposite direction. -/
def rightOverlapPremises (N A B : String) (lbs outer : List String) : List KoreAML.P :=
  refinedCoverPremises B lbs outer ++ (overlapPremises N B A lbs lbs false).tail

theorem rightOverlap_entailed (hD : KoreAML.DefOK I) {N A B : String} {lbs outer : List String}
    (h : ∀ p ∈ rightOverlapPremises N A B lbs outer, I ⊧ᴵ p) :
    I ⊧ᴵ (distLbItem N A B lbs).pat := by
  apply distLb_of_witness hD
  intro x y hx hy eqs
  have rev : ∀ p ∈ overlapPremises N B A lbs lbs false, I ⊧ᴵ p := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact refinedCover hD fun q hq => h q (List.mem_append_left _ hq)
    · exact h p (List.mem_append_right _ hp)
  obtain ⟨D, hd, z, hz, hzy, hzx⟩ := overlapWitness hD rev hy hx fun m => (eqs m).symm
  exact ⟨D, hd, z, hz, hzx, hzy⟩

end KCore.ConsEntail
