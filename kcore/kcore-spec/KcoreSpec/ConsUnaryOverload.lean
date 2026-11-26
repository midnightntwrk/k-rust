import KcoreSpec.ConsComposite
import KcoreSpec.Confined

set_option autoImplicit false

namespace KCore.ConsEntail
open ML Faithful

def endoSig (s f : String) : KoreAML.CtorSig := ⟨f, [s], s⟩
private abbrev endo (s f : String) := KoreAML.Gen.ctor (endoSig s f)
private abbrev ap (f : String) (p : KoreAML.P) := KoreAML.sym (.symbol f) ⬝ p

/-- The written overload equation for two unary endomorphisms linked by an injection. -/
def unaryOverloadPrem (A B f g : String) : KoreAML.P :=
  KoreAML.conjList [KoreAML.sortGuard ⟨1⟩, (⟨2⟩ : EVar) ∈∈ KoreAML.inhOf (KoreAML.Cons.sortP A)] ⇒
    (KoreAML.sEquals (KoreAML.Cons.sortP B) (.evar ⟨1⟩)
      (ap f (injAp A B (.evar ⟨2⟩))) (injAp A B (ap g (.evar ⟨2⟩))) ≡ KoreAML.inhOf (.evar ⟨1⟩))

def unaryOverloadPremises (A B f g : String) : List KoreAML.P :=
  [unaryOverloadPrem A B f g, KoreAML.ceilDefItem.pat, sortConstPat A, sortConstPat B] ++
    funPremises B (.inj A) ++ funPremises B (endo B f) ++ funPremises A (endo A g)

variable {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}

private theorem apAt {e : Valuation M} {p : KoreAML.P} {x : M}
    (hx : ∀ m, p.interpret I e m ↔ m = x) (S f : String) (m : M) :
    (ap f p).interpret I e m ↔ GS I S (endo S f) [x] m :=
  interp_appList_sing (KoreAML.sym (.symbol f)) [p] [x] (.cons hx .nil) m

private theorem unaryValue (hD : KoreAML.DefOK I) {S f : String}
    (h : ∀ p ∈ funPremises S (endo S f), I ⊧ᴵ p) {x : M} (hx : InS I S x) :
    ∃ y, InS I S y ∧ ∀ m, GS I S (endo S f) [x] m ↔ m = y :=
  fun_at hD (funItem_entailed hD h) rfl (singletonSorted hx)

/-- Evaluate the sorted written equation at R=A and x. Functionality places both
sides in B, where sorted equality identifies their values. -/
private theorem unaryCommutes (hD : KoreAML.DefOK I) {A B f g : String}
    (h : ∀ p ∈ unaryOverloadPremises A B f g, I ⊧ᴵ p) {x : M} (hx : InS I A x) :
    ∃ u v, InS I B u ∧ InS I A v ∧
      (∀ m, GS I B (.inj A) [x] m ↔ m = u) ∧
      (∀ m, GS I A (endo A g) [x] m ↔ m = v) ∧
      ∀ m, GS I B (endo B f) [u] m ↔ GS I B (.inj A) [v] m := by
  have core := fun p hp => h p (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp)))
  have hi := fun p hp => h p (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp)))
  obtain ⟨u, hu, hxu⟩ := injectionValue (B := B) hD hi hx
  obtain ⟨v, hv, hxv⟩ := unaryValue (f := g) hD (fun p hp => h p (List.mem_append_right _ hp)) hx
  obtain ⟨l, hl, hfl⟩ := unaryValue (f := f) hD (fun p hp => h p (List.mem_append_left _ (List.mem_append_right _ hp))) hu
  obtain ⟨r, hr, hvr⟩ := injectionValue hD hi hv
  obtain ⟨α, hα, ha⟩ := sortOf hD (core _ (.tail _ (.tail _ (.head _))))
  obtain ⟨β, hβ, hb⟩ := sortOf hD (core _ (.tail _ (.tail _ (.tail _ (.head _)))))
  let e := listVal [α, x]
  have e1 : e.evalEvar ⟨1⟩ = α := listVal_one _ _
  have e2 : e.evalEvar ⟨2⟩ = x := listVal_two _ _ _
  have law := core _ (.head _) e x
  unfold unaryOverloadPrem at law
  rw [interpret_impl] at law
  have heq := law (KoreAML.interp_conjList fun w hw => by
    rcases mem_two hw with rfl | rfl
    · exact (KoreAML.interp_member hD).mpr (KoreAML.interp_sortsDomain.mpr (e1 ▸ ha))
    · exact (KoreAML.interp_member hD).mpr ((inS_iff e).mpr (e2 ▸ hx)))
  have ev1 : ∀ a, (Pattern.evar ⟨1⟩ : KoreAML.P).interpret I e a ↔ a = α := fun _ => by rw [KoreAML.interp_evar, e1]
  have ev2 : ∀ a, (Pattern.evar ⟨2⟩ : KoreAML.P).interpret I e a ↔ a = x := fun _ => by rw [KoreAML.interp_evar, e2]
  have rel := ((KoreAML.interp_equal hD).mp heq x).mpr ((KoreAML.interp_inhOf_of ev1).mpr ((inS_iff_inh hα _).mp hx))
  have equality := ((KoreAML.interp_sEquals hD (core _ (.tail _ (.head _))) (hβ e) ev1 hb ha x).mp rel).2
  have lifted (a : M) : (injAp A B (.evar ⟨2⟩)).interpret I e a ↔ a = u := by
    simpa only [interp_injAp, ev2, exists_eq_left] using hxu a
  have gl (a : M) : (ap g (.evar ⟨2⟩)).interpret I e a ↔ a = v := (apAt ev2 A g a).trans (hxv a)
  have el := equality l ((inS_iff_inh hβ _).mp hl)
  rw [apAt lifted B f, hfl, interp_injAp] at el
  have same : l = r := by simpa only [gl, exists_eq_left, hvr] using el.mp rfl
  exact ⟨u, v, hu, hv, hxu, hxv, fun m => by rw [hfl, hvr, same]⟩

/-- A carrier covered by one nullary, one-valued constructor has at most one element. -/
private theorem singleCarrier (hD : KoreAML.DefOK I) {A z : String}
    (hc : I ⊧ᴵ (KoreAML.Cons.noJunkItem A [.ctor ⟨z, [], A⟩]).pat)
    (hf : ∀ p ∈ funPremises A (.ctor ⟨z, [], A⟩), I ⊧ᴵ p) {x y : M}
    (hx : InS I A x) (hy : InS I A y) : x = y := by
  have builds {a : M} (ha : InS I A a) : GS I A (.ctor ⟨z, [], A⟩) [] a := by
    obtain ⟨k, hk, args, hs, hg⟩ := noJunk_elim hD hc ha
    obtain rfl := List.mem_singleton.mp hk
    cases hs
    exact hg
  obtain ⟨w, _, hw⟩ := fun_at hD (funItem_entailed hD hf) (xs := []) rfl (by simp)
  exact ((hw _).mp (builds hx)).trans ((hw _).mp (builds hy)).symm

def singletonDistPremises (A B f g z : String) : List KoreAML.P :=
  [(KoreAML.Cons.noJunkItem A [.ctor ⟨z, [], A⟩]).pat, injPrem B (endo B f)] ++
    funPremises A (.ctor ⟨z, [], A⟩) ++ unaryOverloadPremises A B f g

/-- On the singleton subcarrier, the restricted endomorphism fixes its input.
Injectivity of the upper endomorphism now excludes any uncovered preimage of that value. -/
theorem singletonDist_entailed (hD : KoreAML.DefOK I) {A B f g z : String}
    (h : ∀ p ∈ singletonDistPremises A B f g z, I ⊧ᴵ p) :
    I ⊧ᴵ (KoreAML.Cons.distUncItem B (endo B f) (.inj A) (some [[A]]) none).pat := by
  have base := fun p hp => h p (List.mem_append_left _ (List.mem_append_left _ hp))
  have funZ := fun p hp => h p (List.mem_append_left _ (List.mem_append_right _ hp))
  have over := fun p hp => h p (List.mem_append_right _ hp)
  have injF : I ⊧ᴵ (KoreAML.Cons.injItem B (endo B f)).pat := by
    apply injItem_entailed hD
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact over p (List.mem_append_left _ (List.mem_append_right _ hp))
    · obtain rfl := List.mem_singleton.mp hp
      exact base _ (.tail _ (.head _))
  intro e m
  unfold KoreAML.Cons.distUncItem
  dsimp only
  apply guarded_intro
  intro guards
  have hx : InS I B (e.evalEvar ⟨1⟩) := (inS_iff _).mp ((KoreAML.interp_member hD).mp (guards _ (.head _)))
  have hy : InS I A (e.evalEvar ⟨2⟩) := (inS_iff _).mp ((KoreAML.interp_member hD).mp (guards _ (.tail _ (.head _))))
  have unc := guards _ (.tail _ (.tail _ (.head _)))
  change (KoreAML.Cons.uncoveredP [B] [[A]] [⟨1⟩] ⟨3⟩).interpret I e m at unc
  rw [KoreAML.interp_notEqual hD]
  intro eqs
  change ∀ a, (ap f (.evar ⟨1⟩)).interpret I e a ↔ (injAp A B (.evar ⟨2⟩)).interpret I e a at eqs
  obtain ⟨u, v, hu, hv, hyu, _, comm⟩ := unaryCommutes hD over hy
  obtain rfl := singleCarrier hD (base _ (.head _)) funZ hv hy
  have same (a : M) : GS I B (endo B f) [e.evalEvar ⟨1⟩] a ↔ GS I B (endo B f) [u] a := by
    have eqv := eqs a
    rw [apAt (fun _ => KoreAML.interp_evar) B f, interp_injAp] at eqv
    simpa only [KoreAML.interp_evar, exists_eq_left, comm] using eqv
  have arg := (List.cons.inj (inj_at hD injF rfl rfl (singletonSorted hx) (singletonSorted hu) same)).1
  by_cases hab : A = B
  · simp [KoreAML.Cons.uncoveredP, hab, KoreAML.conjList, KoreAML.disjList] at unc
  · have outside : ¬ (KoreAML.Cons.liesP A B (.evar ⟨1⟩) ⟨3⟩).interpret I e m := by
      simpa [KoreAML.Cons.uncoveredP, hab, KoreAML.conjList, KoreAML.disjList, interpret_neg] using unc
    apply outside
    apply KoreAML.interp_sExists.mpr
    refine ⟨e.evalEvar ⟨2⟩, (KoreAML.interp_member hD).mpr ?_, (KoreAML.interp_equal hD).mpr ?_⟩
    · simp only [Function.update_same]
      exact (inS_iff _).mpr hy
    · intro a
      change _ ↔ (injAp A B (.evar ⟨3⟩)).interpret I _ a
      simpa [KoreAML.interp_evar, interp_injAp, Function.update, arg] using (hyu a).symm

/-- The written unary overload equation gives the ordinary equality at every sorted input. -/
theorem unaryOverload_entailed (hD : KoreAML.DefOK I) {A B f g : String} (hne : A ≠ B)
    (h : ∀ p ∈ unaryOverloadPremises A B f g, I ⊧ᴵ p) :
    I ⊧ᴵ (KoreAML.Cons.ovlEqItem (endoSig B f) (endoSig A g)).pat := by
  intro e m
  unfold KoreAML.Cons.ovlEqItem
  dsimp only
  apply guarded_intro
  intro guards
  have hx : InS I A (e.evalEvar ⟨1⟩) := (inS_iff _).mp ((KoreAML.interp_member hD).mp (guards _ (.head _)))
  obtain ⟨u, v, _, _, hxu, hxv, comm⟩ := unaryCommutes hD h hx
  have ev (a : M) : (Pattern.evar ⟨1⟩ : KoreAML.P).interpret I e a ↔ a = e.evalEvar ⟨1⟩ := Iff.rfl
  have lifted (a : M) : (injAp A B (.evar ⟨1⟩)).interpret I e a ↔ a = u := by
    simpa only [interp_injAp, ev, exists_eq_left] using hxu a
  have narrow (a : M) : (ap g (.evar ⟨1⟩)).interpret I e a ↔ a = v := (apAt ev A g a).trans (hxv a)
  apply (KoreAML.interp_equal hD).mpr
  intro a
  have lift (p : KoreAML.P) :
      (if A == B then p else injAp A B p) = injAp A B p := by simp [hne]
  change (ap f (if A == B then .evar ⟨1⟩ else injAp A B (.evar ⟨1⟩))).interpret I e a ↔
    (if A == B then ap g (.evar ⟨1⟩) else injAp A B (ap g (.evar ⟨1⟩))).interpret I e a
  rw [lift, lift, apAt lifted B f, interp_injAp]
  simpa only [narrow, exists_eq_left] using comm a

end KCore.ConsEntail
