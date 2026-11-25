import KcoreSpec.RegistryIte
import KcoreSpec.ConsConservative

set_option autoImplicit false

namespace KCore

open ML Faithful

namespace DetachedB

/-- A successful detachment retains the head and the carrier of each registered instance. -/
theorem registryIte_retained {c : Semantics} {ss : List Srt} {ks : List Sym}
    (hd : detachedB c ss ks = true) {p : ParamSig} {head : String} {s : Srt}
    (h : RegistryIte.Instance c p head s) :
    ¬ names c ss ks (.symbol head) ∧ ¬ names c ss ks (.sort ("Sort" ++ c.sortName s)) := by
  simp only [detachedB, Bool.and_eq_true] at hd
  have hg := hd.2
  simp only [graphsB, Bool.and_eq_true, List.all_eq_true] at hg
  have ha := (hg.1.2 p (lookupParam_mem h.lookup)).1
  simp only [appOK, h.written, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, Bool.not_eq_true'] at ha
  exact ⟨fun hn => Bool.noConfusion (ha.1.symm.trans (isName_iff.mpr hn)),
    fun hn => Bool.noConfusion (ha.2.symm.trans (isName_iff.mpr hn))⟩

end DetachedB

namespace Cons

/-- The extension of a model of the retained premises satisfies the arity and
the graph of every registered conditional instance. -/
theorem ext_registryIte {c : Semantics} {ss : List Srt} {ks : List Sym}
    (hc : c.coreOK = true) (hf : FnDet c) (hd : detachedB c ss ks = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP TieCheck.ΓownSound c (DetachedB.names c ss ks)) {head : String} {s : Srt}
    {φ : KoreAML.P} (hi : RegistryIte.Item c head s φ) :
    extModel c (DetachedB.names c ss ks) I ⊧ᴵ φ := by
  have hfacts := clauseFacts_cv hc (hypModel_of_fn hc hf)
  have hfull := ext_model_sound hc hf hd hfacts.1 hfacts.2 hI
  rcases hi.premise with hs | hg
  · exact sat_sig hfull hs
  · exact sat_dom hfull hg

end Cons
end KCore
