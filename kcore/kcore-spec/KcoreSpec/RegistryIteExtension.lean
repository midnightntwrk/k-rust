import KcoreSpec.RegistryIte
import KcoreSpec.ConsConservative

set_option autoImplicit false

namespace KCore

open ML Faithful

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

/-- The same extension satisfies the selected fixed registry premises and each
conditional premise at the sort where the text uses it. -/
theorem ext_registryPremise {c : Semantics} {ss : List Srt} {ks : List Sym}
    (hc : c.coreOK = true) (hf : FnDet c) (hd : detachedB c ss ks = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP TieCheck.ΓownSound c (DetachedB.names c ss ks))
    {φ : KoreAML.P} (h : RegistryPremise c (DetachedB.names c ss ks) φ) :
    extModel c (DetachedB.names c ss ks) I ⊧ᴵ φ := by
  rcases h with fixed | ⟨_, _, hi⟩
  · have hm := hypModel_of_fn hc hf
    obtain ⟨-, -, -, hg, -, -, -, -, hno⟩ := hypSound_of_core hc
    haveI : OvlOK c := hno
    exact sat_registry hd hI hm hg hm.trans fixed
  · exact ext_registryIte hc hf hd hI hi

end Cons
end KCore
