import KcoreSpec.ExistsHoist
import KcoreSpec.TieAlphaOr

/-! Moving a witness from an application argument to the prefix of a closure disjunct. -/
namespace KCore.ClosureEntail
open ML KoreAML
open TieAlpha (acFuel conjParts)

def bindAll (bs : List (EVar × P)) (body : P) : P :=
  bs.foldr (fun (x, s) p => sExists x s p) body

def splitBinders : Nat → P → List (EVar × P) × P
  | 0, p => ([], p)
  | n+1, p =>
    match Print.asSExists? p with
    | some (x, s, b) =>
      let (bs, body) := splitBinders n b
      ((x,s) :: bs, body)
    | none => ([], p)

def contextFresh (x : EVar) : CutCtx → Bool
  | .hole => true
  | .fn c p | .arg p c => !p.isFreeEvar x && contextFresh x c

section
variable {M : Type} {I : Interpretation KoreAML.Sym M}

private theorem noRead {p : P} {x : EVar} (h : p.isFreeEvar x = false) : NoReadCut I x p := by
  intro e w m
  apply only_free_var_relevant
  · intro y hy
    exact Function.update_noteq (fun eq => by subst y; simp [h] at hy) ..
  · exact fun _ _ => rfl

theorem contextFresh_sound (x : EVar) : ∀ c, contextFresh x c = true → c.Fresh I x
  | .hole, _ => trivial
  | .fn c p, h => by
    simp only [contextFresh, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨contextFresh_sound x c h.2, noRead h.1⟩
  | .arg p c, h => by
    simp only [contextFresh, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨noRead h.1, contextFresh_sound x c h.2⟩

theorem bindAll_mono {p q : P}
    (sub : ∀ (e : Valuation M) m, p.interpret I e m → q.interpret I e m) :
    ∀ bs (e : Valuation M) m, (bindAll bs p).interpret I e m → (bindAll bs q).interpret I e m
  | [], e, m, h => sub e m h
  | (x,s) :: bs, e, m, h => by
    change (sExists x s (bindAll bs p)).interpret I e m at h
    change (sExists x s (bindAll bs q)).interpret I e m
    obtain ⟨w, hw, hb⟩ := interp_sExists.mp h
    exact interp_sExists.mpr ⟨w, hw, bindAll_mono sub bs _ m hb⟩
end

/-- Both branches retain the other rule variables and the successor membership in `rest`. -/
structure ScopedArgument where
  binders : List (EVar × P)
  var : EVar
  sort : P
  ctx : CutCtx
  operand : P
  rest : P

def ScopedArgument.written (d : ScopedArgument) : P :=
  bindAll d.binders (d.ctx.fill (sExists d.var d.sort d.operand) ⋀ d.rest)

def ScopedArgument.expanded (d : ScopedArgument) : P :=
  bindAll d.binders (sExists d.var d.sort (d.ctx.fill d.operand ⋀ d.rest))

def ScopedArgument.valid (d : ScopedArgument) : Bool :=
  contextFresh d.var d.ctx && !d.rest.isFreeEvar d.var

/-- The same witness supplies the argument and the surrounding disjunct. This includes
a sorted top, whose body is its bound variable. -/
theorem ScopedArgument.expand {M : Type} {I : Interpretation KoreAML.Sym M} (hd : DefOK I)
    (d : ScopedArgument) (ok : d.valid = true) (e : Valuation M) (m : M) :
    d.written.interpret I e m → d.expanded.interpret I e m := by
  simp only [valid, Bool.and_eq_true, Bool.not_eq_true'] at ok
  apply bindAll_mono
  intro v u h
  obtain ⟨ht, hr⟩ := interpret_conj.mp h
  apply (and_exists hd d.var _ _ _ (noRead ok.2) v u).mp
  exact interpret_conj.mpr ⟨(app_exists hd _ _ _ _ (contextFresh_sound _ _ ok.1) v u).mp ht, hr⟩

/-- Every application context along the path to a variable, including a surrounding
subterm in which the variable occurs more than once. -/
private def atVariable (x : EVar) : P → List (CutCtx × P)
  | p@(.application f a) =>
    if !p.isFreeEvar x then [] else
      (.hole,p) :: (if a.isFreeEvar x then [] else (atVariable x f).map fun (c,b) => (.fn c a,b)) ++
        (if f.isFreeEvar x then [] else (atVariable x a).map fun (c,b) => (.arg f c,b))
  | p => if p.isFreeEvar x then [(.hole,p)] else []

/-- Propose the binder and its original position from the generated configuration term.
Callers compare both entire branches under their variable correspondence. -/
def scopedArguments (q : P) : List ScopedArgument := Id.run do
  let (bs, body) := splitBinders acFuel q
  let some (lhs, succ) := conjParts body | return []
  let some (term, side) := conjParts lhs | return []
  let rest := side ⋀ succ
  return bs.flatMap fun (x,s) =>
    if rest.isFreeEvar x then [] else
      (atVariable x term).map fun (ctx, op) =>
        ⟨bs.filter (fun b => b.1 != x), x, s, ctx, op, rest⟩

end KCore.ClosureEntail
