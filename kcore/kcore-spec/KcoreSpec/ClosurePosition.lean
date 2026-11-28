import KcoreSpec.ExistsHoist
import KcoreSpec.TieAlphaOr

/-! Element witnesses in positive argument positions, including the intersection with an
element variable in an as-pattern. -/
namespace KCore.ClosureEntail
open ML KoreAML

/-- A path through applications and intersections. The side operands keep their valuation. -/
inductive Position where
  | hole
  | fn (pos : Position) (arg : P)
  | arg (fn : P) (pos : Position)
  | left (pos : Position) (rhs : P)
  | right (lhs : P) (pos : Position)

def Position.fill : Position → P → P
  | .hole, p => p
  | .fn c a, p => c.fill p ⬝ a
  | .arg f c, p => f ⬝ c.fill p
  | .left c b, p => c.fill p ⋀ b
  | .right a c, p => a ⋀ c.fill p

def Position.fresh (x : EVar) : Position → Bool
  | .hole => true
  | .fn c a | .arg a c | .left c a | .right a c => !a.isFreeEvar x && c.fresh x

/-- Positions in a configuration term. Logical operands are traversed only through intersection. -/
def positions : Nat → P → List (Position × P)
  | 0, p => [(.hole, p)]
  | n+1, p =>
    (.hole, p) :: (match p with
      | .application f a =>
        (positions n f).map (fun (c,t) => (.fn c a,t)) ++ (positions n a).map (fun (c,t) => (.arg f c,t))
      | _ => match TieAlpha.conjParts p with
        | some (a,b) =>
          (positions n a).map (fun (c,t) => (.left c b,t)) ++ (positions n b).map (fun (c,t) => (.right a c,t))
        | none => [])

section
variable {M : Type} {I : Interpretation KoreAML.Sym M}

/-- Replacing the operand by an element of it preserves the original membership for at least one
such element. The new variable may be used only at the hole. -/
theorem Position.extract (x : EVar) (p : P) : ∀ c : Position, c.fresh x = true →
    ∀ (e : Valuation M) (m : M), (c.fill p).interpret I e m →
      ∃ w, p.interpret I e w ∧ (c.fill (.evar x)).interpret I (updE e x w) m
  | .hole, _, e, m, h => ⟨m, h, by simp [fill, interp_evar, updE]⟩
  | .fn c a, hf, e, m, h => by
    obtain ⟨v,w,hv,hw,app⟩ := interp_app.mp h
    obtain ⟨u,hu,hv'⟩ := extract x p c (Bool.and_eq_true_iff.mp hf).2 e v hv
    exact ⟨u, hu, interp_app.mpr ⟨v,w,hv',keep hf hw,app⟩⟩
  | .arg a c, hf, e, m, h => by
    obtain ⟨v,w,hv,hw,app⟩ := interp_app.mp h
    obtain ⟨u,hu,hw'⟩ := extract x p c (Bool.and_eq_true_iff.mp hf).2 e w hw
    exact ⟨u, hu, interp_app.mpr ⟨v,w,keep hf hv,hw',app⟩⟩
  | .left c b, hf, e, m, h => by
    obtain ⟨ha,hb⟩ := interpret_conj.mp h
    obtain ⟨u,hu,ha'⟩ := extract x p c (Bool.and_eq_true_iff.mp hf).2 e m ha
    exact ⟨u,hu,interpret_conj.mpr ⟨ha',keep hf hb⟩⟩
  | .right a c, hf, e, m, h => by
    obtain ⟨ha,hb⟩ := interpret_conj.mp h
    obtain ⟨u,hu,hb'⟩ := extract x p c (Bool.and_eq_true_iff.mp hf).2 e m hb
    exact ⟨u,hu,interpret_conj.mpr ⟨keep hf ha,hb'⟩⟩
where
  keep {q : P} {b : Bool} {e : Valuation M} {w m : M}
      (hf : (!q.isFreeEvar x && b) = true) : q.interpret I e m → q.interpret I (updE e x w) m := by
    apply Iff.mp
    apply only_free_var_relevant
    · intro y hy
      apply Eq.symm
      apply Function.update_noteq
      rintro rfl
      simp [hy] at hf
    · exact fun _ _ => rfl

/-- Inspect the element selected at an occurrence without changing the valuation. -/
theorem Position.uses {p : P} {e : Valuation M} : ∀ c : Position, ∀ {m : M},
    (c.fill p).interpret I e m → ∃ w, p.interpret I e w
  | .hole, m, h => ⟨m,h⟩
  | .fn c _, _, h => by
    obtain ⟨_,_,hp,_,_⟩ := interp_app.mp h
    exact c.uses hp
  | .arg _ c, _, h => by
    obtain ⟨_,_,_,hp,_⟩ := interp_app.mp h
    exact c.uses hp
  | .left c _, _, h => c.uses (interpret_conj.mp h).1
  | .right _ c, _, h => c.uses (interpret_conj.mp h).2

/-- Positive positions preserve pointwise inclusion at a fixed valuation. -/
theorem Position.mono {p q : P} {e : Valuation M} (h : ∀ u, p.interpret I e u → q.interpret I e u) :
    ∀ c : Position, ∀ {m : M}, (c.fill p).interpret I e m → (c.fill q).interpret I e m
  | .hole, _, hp => h _ hp
  | .fn c _, _, hp => by
    obtain ⟨v,w,hv,hw,ha⟩ := interp_app.mp hp
    exact interp_app.mpr ⟨v,w,c.mono h hv,hw,ha⟩
  | .arg _ c, _, hp => by
    obtain ⟨v,w,hv,hw,ha⟩ := interp_app.mp hp
    exact interp_app.mpr ⟨v,w,hv,c.mono h hw,ha⟩
  | .left c _, _, hp => by
    obtain ⟨ha,hb⟩ := interpret_conj.mp hp
    exact interpret_conj.mpr ⟨c.mono h ha,hb⟩
  | .right _ c, _, hp => by
    obtain ⟨ha,hb⟩ := interpret_conj.mp hp
    exact interpret_conj.mpr ⟨ha,c.mono h hb⟩
end
end KCore.ClosureEntail
