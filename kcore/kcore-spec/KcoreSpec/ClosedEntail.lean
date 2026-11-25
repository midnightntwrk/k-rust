/-
  Two closure items of Γ entailed by one sentence of the text's theory each, generically over texts
  (lane L12d):
  - **K's no-junk** (`KoreAML.Cons.noJunkItem "K" [kseq, dotk]`), from the image of
    t396's constructors-for-sort sentence at SortK (`Spec.seqNoJunkAx`).
  - **Bool's closure** (`Faithful.boolClosed`, `⟦Bool⟧ ⊆ (dv"true" ∨ dv"false")`), from the image of
    t405 D's sentence `axiom{} \or{S}(\dv{S}("true"), \dv{S}("false"))` (`Spec.boolAxioms`):
    `⊤ → (dv"true" ∨[S] dv"false") = ⟦S⟧` (`boolOrPrem`). The two differ in form only: the image
    states an equality with a sorted disjunction, Γ the one inclusion with a plain one.

  Each premise is written in AML at the indices `trAxiom` gives (the tests below check it is the
  image of the ruled sentence); each entailment holds in every model of definedness.
-/
import KcoreSpec.TieLemmas
import KcoreSpec.SpecConv

set_option autoImplicit false

namespace KCore
namespace ClosedEntail

open ML Faithful
open KoreAML (DefOK)
open KoreAML.Cons (sortP)

/-! ## The premise patterns and the items -/

/-- K's generators as the text declares them (t104's names and signatures, `Spec.seqCtorAxioms`). -/
def kseqGen : KoreAML.Gen := .ctor ⟨"kseq", ["KItem", "K"], "K"⟩
def dotkGen : KoreAML.Gen := .ctor ⟨"dotk", [], "K"⟩

/-- The T-axiom image of the one-step coverage sentence in the constructors-for-sort reading. -/
def seqNoJunkPrem : KoreAML.P := (KoreAML.trAxiom [] [] ⟨0, "", Spec.seqNoJunkAx⟩).pat

/-- Γ's no-junk item of K. -/
def seqNoJunkItem : KoreAML.Item := KoreAML.Cons.noJunkItem "K" [kseqGen, dotkGen]

/-- `\dv{N}("l")`'s image. -/
def dvPat (l N : String) : KoreAML.P := KoreAML.sym (.dv l) ⬝ sortP N

/-- The image of `\or{N}(\dv{N}("true"), \dv{N}("false"))`: `⊤ → (dv"true" ∨[N] dv"false") = ⟦N⟧`. -/
def boolOrPrem (N : String) : KoreAML.P :=
  KoreAML.conjList [] ⇒ (KoreAML.sOr (sortP N) (dvPat "true" N) (dvPat "false" N) ≡ KoreAML.inhOf (sortP N))

/-- Γ's closure of Bool at the sort named `N`: `⟦N⟧ ⊆ (dv"true" ∨ dv"false")`. -/
def boolClosedPat (N : String) : KoreAML.P :=
  KoreAML.inhOf (sortP N) ⊆⊆ (dvPat "true" N ⋁ dvPat "false" N)

/-- `boolClosed` is `boolClosedPat` at Bool's name. -/
theorem boolClosed_eq (c : Semantics) : boolClosed c = boolClosedPat (c.sortName Srt.bool) := rfl

/-! ## Shape tests: each premise is the image of the ruled sentence -/

section Tests

private def ks (n : String) : Kore.KSort := .ctor ⟨⟨"Sort" ++ n⟩⟩ []
private def img (ax : Kore.Axiom) : KoreAML.P := (KoreAML.trAxiom [] [] ⟨0, "t", ax⟩).pat

example : (Spec.boolAxioms (ks "Bool")).drop 3 = [⟨[], .or (ks "Bool") [.dv (ks "Bool") "true", .dv (ks "Bool") "false"], []⟩] := by
  decide
example : img ⟨[], .or (ks "Bool") [.dv (ks "Bool") "true", .dv (ks "Bool") "false"], []⟩ = boolOrPrem "Bool" := by
  decide

end Tests

/-! ## The entailments -/

section Entail
variable {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}

omit [Inhabited M] in
theorem interp_top {e : Valuation M} {m : M} : (KoreAML.conjList []).interpret I e m := by
  simp [KoreAML.conjList]

/-- **Cons-NoJunk from its semantic content** (the converse of `noJunk_elim`): where every element
of N is a generator of `gs` applied to elements of its argument sorts. -/
theorem noJunkItem_of (hD : DefOK I) {N : String} {gs : List KoreAML.Gen}
    (h : ∀ x, InS I N x → ∃ g ∈ gs, ∃ xs, All2 (fun s y => InS I s y) g.argSorts xs ∧ GS I N g xs x) :
    I ⊧ᴵ (KoreAML.Cons.noJunkItem N gs).pat := by
  let X := Kore.Pattern.or (KoreAML.srt N) (KoreAML.noJunkDisjuncts N [] gs)
  let t := KoreAML.tableOf [] X
  intro e m
  show (KoreAML.conjList ((([] : List KoreAML.VarKey) ++ KoreAML.freeOf [] X).eraseDups.map (KoreAML.guardOf t)) ⇒
    (KoreAML.tr ⟨t, []⟩ X ≡ KoreAML.inhOf (KoreAML.trSort t (KoreAML.srt N)))).interpret I e m
  rw [interpret_impl]
  intro _
  rw [KoreAML.interp_equal hD]
  intro a
  show (KoreAML.tr ⟨t, []⟩ (.or (KoreAML.srt N) (KoreAML.noJunkDisjuncts N [] gs))).interpret I e a ↔ _
  rw [KoreAML.tr]
  constructor
  · exact tieOr_inh (ctx := ⟨t, []⟩) (tieNoJunk_last N [] gs)
  · intro ha
    have hx : InS I N a := by rw [trSort_srt] at ha; exact (inS_iff _).mp ha
    obtain ⟨g, hg, xs, hxs, a0, ha0, happ⟩ := h a hx
    obtain ⟨bs, body, hmem, hsorts, hnd, htr⟩ := Model.noJunkDisjuncts_gen N [] gs g hg
    have hkt : ∀ b ∈ bs, KoreAML.evarKey b ∈ t := fun b hb => List.mem_eraseDups.mpr (List.mem_append_right _ (by
      show KoreAML.evarKey b ∈ KoreAML.varsOf (.or _ _)
      rw [KoreAML.varsOf]
      exact List.mem_append_right _ (mem_varsOfList hmem (Model.varsOf_existsAll' hb))))
    have hidx : (bs.map fun b => t.ev (KoreAML.evarKey b)).Nodup := by
      rw [show (bs.map fun b => t.ev (KoreAML.evarKey b)) = (bs.map KoreAML.evarKey).map t.ev by rw [List.map_map]; rfl]
      refine Model.nodup_map_of_injOn t.ev (fun k hk k' hk' he => ?_) hnd
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hk
      obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hk'
      exact ev_inj (hkt b hb) (hkt b' hb') he
    refine tieOr_intro hmem ha (tieExistsAll_intro hD bs g.argSorts xs e hidx hsorts hxs fun e' _ _ hall => ?_)
    rw [htr t, genPat_eq, interp_appList]
    exact ⟨a0, (genHead_val0 N g e' a0).mpr ha0, xs, tieAll2_evars hall, happ⟩

/-- Every K in the constructors-for-sort sentence is either dotk or a kseq of two sorted arguments.
These are precisely the generators required by Γ's Cons-NoJunk at SortK. -/
theorem seqNoJunk_of_ctorsForSort (hD : DefOK I) (h : I ⊧ᴵ seqNoJunkPrem) : I ⊧ᴵ seqNoJunkItem.pat := by
  refine noJunkItem_of hD fun x hx => ?_
  let K := sortP "K"
  let cons := KoreAML.sExists ⟨1⟩ (sortP "KItem") (KoreAML.sExists ⟨2⟩ K
    (KoreAML.appList (KoreAML.sym (.symbol "kseq")) [.evar ⟨1⟩, .evar ⟨2⟩]))
  have hp := h KoreAML.val0 x
  change (KoreAML.conjList [] ⇒ (KoreAML.sOr K (KoreAML.sym (.symbol "dotk")) cons ≡
    KoreAML.inhOf K)).interpret I KoreAML.val0 x at hp
  rw [interpret_impl] at hp
  have hor := ((KoreAML.interp_equal hD).mp (hp interp_top) x).mpr ((inS_iff _).mpr hx)
  rw [KoreAML.interp_sOr] at hor
  obtain ⟨_, hd | hs⟩ := hor
  · exact ⟨dotkGen, by simp, [], .nil, x, hd, rfl⟩
  · unfold cons at hs
    rw [KoreAML.interp_sExists] at hs
    obtain ⟨a, ha, hs⟩ := hs
    rw [KoreAML.interp_sExists] at hs
    obtain ⟨b, hb, hs⟩ := hs
    rw [KoreAML.interp_member hD] at ha hb
    simp only [Function.update_same] at ha hb
    rw [interp_appList] at hs
    obtain ⟨f, hf, bs, hbs, happ⟩ := hs
    match bs, hbs with
    | [a', b'], .cons h₀ (.cons h₁ .nil) =>
      rw [KoreAML.interp_evar] at h₀ h₁
      have ea : a' = a := by simpa [Function.update] using h₀
      have eb : b' = b := by simpa [Function.update] using h₁
      subst a'; subst b'
      exact ⟨kseqGen, by simp, [a, b], .cons ((inS_iff _).mp ha) (.cons ((inS_iff _).mp hb) .nil),
        f, hf, happ⟩

omit [Inhabited M] in
/-- **Bool's closure entailed** by the image of t405's sentence `\or{N}(\dv{N}("true"),
\dv{N}("false"))`, in every model of definedness. -/
theorem boolClosed_entailed (hD : DefOK I) {N : String} (h : I ⊧ᴵ boolOrPrem N) : I ⊧ᴵ boolClosedPat N := by
  intro e m
  unfold boolClosedPat
  rw [KoreAML.interp_included hD]
  intro a ha
  have h1 := h e a
  unfold boolOrPrem at h1
  rw [interpret_impl] at h1
  have h2 := ((KoreAML.interp_equal hD).mp (h1 interp_top) a).mpr ha
  rw [KoreAML.interp_sOr] at h2
  rw [interpret_disj]
  exact h2.2

end Entail

end ClosedEntail
end KCore
