import KcoreSpec.TieAlphaOr
import KcoreSpec.FaithfulTr

namespace KCore.ClosureEntail
open ML KoreAML TieAlpha

/-- An empty operand makes an application or an intersection empty. Both alternatives
of a union must be empty, and an existential body must be empty at every valuation. -/
def strictlyEmpty (atom : P → Bool) : Nat → P → Bool
  | 0, _ => false
  | n+1, p =>
    atom p || match p with
    | .bottom => true
    | .application f a => strictlyEmpty atom n f || strictlyEmpty atom n a
    | .existential _ b => strictlyEmpty atom n b
    | _ => match orParts p with
      | some (_,a,b) => strictlyEmpty atom n a && strictlyEmpty atom n b
      | none => (conjParts p).any fun (a,b) => strictlyEmpty atom n a || strictlyEmpty atom n b

theorem strictlyEmpty_sound {M : Type} {I : Interpretation KoreAML.Sym M} {atom : P → Bool}
    (hatom : ∀ p, atom p = true → ∀ (e : Valuation M) (m : M), ¬ p.interpret I e m) :
    ∀ n {p}, strictlyEmpty atom n p = true → ∀ (e : Valuation M) (m : M), ¬ p.interpret I e m
  | 0, _, h => by cases h
  | n+1, p, h => by
    intro e m hp
    rcases Bool.or_eq_true_iff.mp h with ha | h
    · exact hatom p ha e m hp
    · split at h
      · exact hp
      · obtain ⟨u,v,hf,ha,_⟩ := interp_app.mp hp
        rcases Bool.or_eq_true_iff.mp h with hf' | ha'
        · exact strictlyEmpty_sound hatom n hf' e u hf
        · exact strictlyEmpty_sound hatom n ha' e v ha
      · obtain ⟨_, hb⟩ := hp
        exact strictlyEmpty_sound hatom n h _ m hb
      · split at h
        · rename_i hor
          obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
          exact ((orParts_interp hor m).mp hp).1.elim
            (strictlyEmpty_sound hatom n ha e m) (strictlyEmpty_sound hatom n hb e m)
        · simp only [Option.any_eq_true] at h
          obtain ⟨⟨a,b⟩, hc, hempty⟩ := h
          obtain ⟨ha,hb⟩ := interpret_conj.mp (conjParts_eq hc ▸ hp)
          rcases Bool.or_eq_true_iff.mp hempty with h | h
          · exact strictlyEmpty_sound hatom n h e m ha
          · exact strictlyEmpty_sound hatom n h e m hb

end KCore.ClosureEntail
