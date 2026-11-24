/-
  Two closure items of Γ entailed by one sentence of the text's theory each, generically over texts
  (lane L12d):
  - **K's no-junk** (`KoreAML.Cons.noJunkItem "K" [kseq, dotk]`), from the image of the least fixed
    point kk:t104-kseq-attributes's reading free-sequences states (`Spec.seqMuAx`):
    `⊤ → (μS. dotk ∨[K] (∃X0:KItem. kseq X0 S)) = ⟦K⟧` (`seqMuPrem`). The μ is the intersection of
    its pre-fixpoints, so it lies inside the pre-fixpoint `⟦K⟧ ∩ (dotk ∪ kseq(⟦KItem⟧, ⟦K⟧))`; that
    reads neither monotonicity nor the arities of kseq and dotk.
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

/-- K's generators as the text declares them (t104's names and signatures, `Spec.seqSyms?`). -/
def kseqGen : KoreAML.Gen := .ctor ⟨"kseq", ["KItem", "K"], "K"⟩
def dotkGen : KoreAML.Gen := .ctor ⟨"dotk", [], "K"⟩

/-- The image of `seqMuAx`: `⊤ → (μS. dotk ∨[K] (∃X0:KItem. kseq X0 S)) = ⟦K⟧`, S at set variable 1,
X0 at element variable 2. -/
def seqMuPrem : KoreAML.P :=
  KoreAML.conjList [] ⇒
    (.mu ⟨1⟩ (KoreAML.sOr (sortP "K") (KoreAML.sym (.symbol "dotk"))
        (KoreAML.sExists ⟨2⟩ (sortP "KItem") (KoreAML.appList (KoreAML.sym (.symbol "kseq")) [.evar ⟨2⟩, .svar ⟨1⟩]))) ≡
      KoreAML.inhOf (sortP "K"))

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

example : img (Spec.seqMuAx ⟨"kseq", [], [ks "KItem", ks "K"], ks "K", false, []⟩
    ⟨"dotk", [], [], ks "K", false, []⟩) = seqMuPrem := by decide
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

/-- The elements of K that `dotk` or `kseq` builds from elements of KItem and K: a pre-fixpoint of
`seqMuPrem`'s body, so a superset of its μ. -/
def seqBuilt (I : Interpretation KoreAML.Sym M) (m : M) : Prop :=
  InS I "K" m ∧ (GS I "K" dotkGen [] m ∨ ∃ x0 x1, InS I "KItem" x0 ∧ InS I "K" x1 ∧ GS I "K" kseqGen [x0, x1] m)

/-- **K's no-junk entailed** by the μ sentence of the reading free-sequences, in every model of
definedness: no arity, sort or functionality sentence is read. -/
theorem seqNoJunk_entailed (hD : DefOK I) (h : I ⊧ᴵ seqMuPrem) : I ⊧ᴵ seqNoJunkItem.pat := by
  refine noJunkItem_of hD fun x hx => ?_
  have h1 := h KoreAML.val0 x
  unfold seqMuPrem at h1
  rw [interpret_impl] at h1
  have h2 := (KoreAML.interp_equal hD).mp (h1 interp_top) x
  have hmu := h2.mpr ((inS_iff _).mpr hx)
  have hB : seqBuilt I x := hmu (seqBuilt I) fun m hm => by
    rw [KoreAML.interp_sOr] at hm
    obtain ⟨hK, hm | hm⟩ := hm
    · exact ⟨(inS_iff _).mp hK, .inl ⟨m, hm, rfl⟩⟩
    · rw [KoreAML.interp_sExists] at hm
      obtain ⟨a, ha, hm⟩ := hm
      rw [KoreAML.interp_member hD] at ha
      simp only [Function.update_same] at ha
      rw [interp_appList] at hm
      obtain ⟨f, hf, bs, hbs, happ⟩ := hm
      match bs, hbs with
      | [b0, b1], .cons h0 (.cons h1 .nil) =>
        rw [KoreAML.interp_evar] at h0
        simp only [Function.update_same] at h0
        subst h0
        have hb1 : seqBuilt I b1 := by
          simp only [Pattern.interpret] at h1
          simpa [Function.update] using h1
        exact ⟨(inS_iff _).mp hK, .inr ⟨_, b1, (inS_iff _).mp ha, hb1.1, f, hf, happ⟩⟩
  obtain ⟨-, ⟨a, ha, hx⟩ | ⟨x0, x1, h0, h1, hg⟩⟩ := hB
  · exact ⟨dotkGen, by simp, [], .nil, a, ha, hx⟩
  · exact ⟨kseqGen, by simp, [x0, x1], .cons h0 (.cons h1 .nil), hg⟩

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
