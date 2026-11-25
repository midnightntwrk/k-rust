/-
  KCore, outside the cone: the one-point step. A pattern that holds only where two element
  variables denote one element.

  kk:t12-eq-priority-owise `[ruling.kore]` ("The priority restriction of equations") writes that a
  sibling applies at an equation's arguments as `\exists x'. \and{R}(P', \in(T1, T1'), ...)`: the
  sibling's variables bound, its own arguments `Ti'` met with this equation's `Ti` by `\in`. Where
  both are element variables (kompile writes a function's equation at the variables `X0, X1, …`,
  the sibling's renamed apart), `\in{S,R}(X, X')` is `ceil S R (X ⋀ X')`, an application to
  `X ⋀ X'`. In every interpretation an application holds nothing where its argument holds nothing
  (`interpret_app`: it is the union over the argument's elements), and `X ⋀ X'` holds an element
  only where the two variables denote the same one. So wherever the `\exists`'s body holds, the
  bound `X'` is `X`: `∃x'. ψ(x') ∧ x ∈ x'` holds only what `ψ(x)` holds. No sentence of the theory
  is read: neither definedness, nor the definition of `ceil`, nor a sort's inhabitants.

  - `forcedBy x' n p`: the variables `p` equates with `x'`, read through the operands of
    conjunctions and under binders of other variables, to the depth `n`.
  - `forcedBy_interp`: where `p` holds anything, each of them denotes what `x'` denotes.

  `Rename.renLe` reads it at an existential on its smaller side.
-/
import KcoreSpec.TieAlphaOr

set_option autoImplicit false

namespace KCore

namespace OnePoint

open ML KoreAML TieAlpha

/-- The variables `p` equates with `x'`: `p` is an application to `x ⋀ x'` or to `x' ⋀ x` (the
shape of `x ∈[s,s'] x'`, `sIn`), or a conjunction with such an operand, or `∃z. q` with `q` such
and `z` neither variable. -/
def forcedBy (x' : EVar) : Nat → P → List EVar
  | 0, _ => []
  | n + 1, p => match conjParts p with
    | some (a, b) => forcedBy x' n a ++ forcedBy x' n b
    | none => match p with
      | .existential z q => if z = x' then [] else (forcedBy x' n q).filter fun x => decide (x ≠ z)
      | .application _ a => match conjParts a with
        | some (.evar u, .evar v) => if v = x' then [u] else if u = x' then [v] else []
        | _ => []
      | _ => []

/-- **Where `p` holds anything, a variable it equates with `x'` denotes what `x'` denotes**, in
every interpretation and at every valuation. -/
theorem forcedBy_interp {M : Type} {I : Interpretation Sym M} {x' x : EVar} :
    ∀ (n : Nat) (p : P) (e : Valuation M) (m : M), x ∈ forcedBy x' n p → p.interpret I e m →
      e.evalEvar x = e.evalEvar x'
  | 0, _, _, _, h, _ => by simp [forcedBy] at h
  | n + 1, p, e, m, h, hm => by
    unfold forcedBy at h
    split at h
    · rename_i a b hp
      rw [conjParts_eq hp, interpret_conj] at hm
      rcases List.mem_append.mp h with h | h
      · exact forcedBy_interp n a e m h hm.1
      · exact forcedBy_interp n b e m h hm.2
    · split at h
      · rename_i z q _
        split at h
        · cases h
        · rename_i hz
          obtain ⟨hq, hxz⟩ := List.mem_filter.mp h
          simp only [decide_eq_true_eq] at hxz
          simp only [Pattern.interpret] at hm
          obtain ⟨u, hu⟩ := hm
          have := forcedBy_interp n q _ m hq hu
          simpa only [Function.update_noteq hxz, Function.update_noteq (Ne.symm hz)] using this
      · rename_i g a _
        simp only [Pattern.interpret] at hm
        obtain ⟨_, w, _, hw, _⟩ := hm
        split at h
        · rename_i u v ha
          rw [conjParts_eq ha, interpret_conj] at hw
          simp only [Pattern.interpret] at hw
          split at h
          · rename_i hv
            obtain rfl := List.mem_singleton.mp h
            subst hv
            exact hw.1.symm.trans hw.2
          · split at h
            · rename_i hu
              obtain rfl := List.mem_singleton.mp h
              subst hu
              exact hw.2.symm.trans hw.1
            · cases h
        · cases h
      · cases h

end OnePoint

end KCore
