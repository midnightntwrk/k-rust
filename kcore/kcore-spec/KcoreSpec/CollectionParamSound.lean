import KcoreSpec.LibParamLaws
import KcoreSpec.ClosureMatch

set_option autoImplicit false

namespace KCore.TieCheck

open ML KoreAML Faithful

/-- Soundness at every accepted interpretation satisfying the collection laws and the empty-choice reading.
The three schemas are owed at those interpretations of this text.
In particular the domain schema still has to justify the graph of the chosen interpretation in every model of the theory. -/
theorem specSound_of_paramLaws (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (Hs : List Spec.HookReadingId) (k : Kore.Definition) (c : Semantics)
    (schemas : ∀ H, ParamLaws H → tieCheck Rs Cs k (c.withHooks H) = true →
      SchemaDvArity Rs Cs Hs k (c.withHooks H) ∧ SchemaDomains Rs Cs Hs k (c.withHooks H) ∧
        SchemaFallback Rs Cs Hs k (c.withHooks H))
    (H : HookParams) (laws : ParamLaws H) (ht : tieCheck Rs Cs k (c.withHooks H) = true)
    (hok : (c.withHooks H).coreOK = true) (hf : FnHyp (c.withHooks H))
    {x y : Config (c.withHooks H)} {r : Rule} {σ : Subst} (step : StepBy (c.withHooks H) r σ x y) :
    (theory Rs Cs Hs k ⊧ (den (c.withHooks H) x.val ⇒ KoreAML.sNext (famEx (c.withHooks H) r σ))) ∧
    (theory Rs Cs Hs k ⊧ (den (c.withHooks H) y.val ⇒ famEx (c.withHooks H) r σ)) := by
  obtain ⟨hdv, hdom, hfb⟩ := schemas H laws ht
  have hs : tieCheckComplete Rs Cs k (c.withHooks H) = true := ht
  have hd := detachedB_of_tieCheckSound (Bool.and_eq_true_iff.mp hs).1
  have clean := DetachedB.famExClean_of hd (DetachedB.ruleVarsClean_of hok hd)
  obtain ⟨hnext, htarget⟩ := Cons.sound_own _ _ _ hok hf hd clean step
  exact ⟨fun {M} _ {I} hI => hnext (own_of_tieCheck_fullDomains ht hdv hdom hfb M I hI),
         fun {M} _ {I} hI => htarget (own_of_tieCheck_fullDomains ht hdv hdom hfb M I hI)⟩

end KCore.TieCheck
