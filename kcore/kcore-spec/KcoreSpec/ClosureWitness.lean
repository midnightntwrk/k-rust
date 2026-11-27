import KcoreSpec.CutIdentity
import KcoreSpec.RhsEntail

/-! Closure disjuncts in which a sorted variable names one result of a unary application.
The application may have several results. Its argument and the successor use one valuation. -/

namespace KCore.ClosureEntail
open ML KoreAML
open TieAlpha (acFuel conjParts)

private abbrev named (s : String) : P := sym (.sort s)

/-- Reconstruct both bodies at the names of the generated disjunct.
The written body includes the two memberships needed to type the cut.
The prefix binds the remaining variables, in any order certified by the branch comparison. -/
private structure ApplicationCut where
  binders : List (EVar × P)
  ctx : CutCtx
  witness : EVar
  arg : EVar
  head : KoreAML.Sym
  domain : P
  range : String
  cell : String
  requiresPat : P
  definedRhs : P
  successor : P

private def ApplicationCut.operand (d : ApplicationCut) : P := sym d.head ⬝ .evar d.arg

private def ApplicationCut.written (d : ApplicationCut) : P :=
  let body := (((d.ctx.fill d.operand ⋀ d.requiresPat) ⋀ d.definedRhs) ⋀ d.successor)
  body ⋀ ((d.arg ∈∈ inhOf d.domain) ⋀ sTop (named d.cell))

private def ApplicationCut.expanded (d : ApplicationCut) : P :=
  let mem := sIn (named d.range) (named d.cell) (.evar d.witness) d.operand
  sExists d.witness (named d.range)
    ((d.ctx.fill (.evar d.witness) ⋀ (d.requiresPat ⋀ (mem ⋀ d.definedRhs))) ⋀ d.successor)

private def bindAll (bs : List (EVar × P)) (body : P) : P :=
  bs.foldr (fun (x, s) p => sExists x s p) body

private def splitBinders : Nat → P → List (EVar × P) × P
  | 0, p => ([], p)
  | n+1, p =>
    match Print.asSExists? p with
    | some (x, s, b) =>
      let (bs, body) := splitBinders n b
      ((x,s) :: bs, body)
    | none => ([], p)

private def contextAt (x : EVar) : P → Option CutCtx
  | .evar y => if x == y then some .hole else none
  | .application f a =>
    if f.isFreeEvar x then (contextAt x f).map (.fn · a)
    else (contextAt x a).map (.arg f ·)
  | _ => none

private def contextFresh (x : EVar) : CutCtx → Bool
  | .hole => true
  | .fn c p | .arg p c => !p.isFreeEvar x && contextFresh x c

/-- Read the candidate from the generated source and target. The two branch comparisons below
check the full disjuncts, including binders and the successor membership. -/
private def applicationCut? (p : P) : Option ApplicationCut := do
  let (bs, body) := splitBinders acFuel p
  let (lhs, successor) ← conjParts body
  let (term, rest) ← conjParts lhs
  let (req, rest) ← conjParts rest
  let (mem, side) ← conjParts rest
  let (.symbol (.sort range), .symbol (.sort cell), .evar v, .application (.symbol f) (.evar x)) ←
    Print.asSIn? mem | none
  let domain ← bs.lookup x
  let ctx ← contextAt v term
  return ⟨bs.filter (fun b => b.1 != v), ctx, v, x, f, domain, range, cell, req, side, successor⟩

private def ApplicationCut.arity (d : ApplicationCut) : P :=
  (sym d.head ⬝ inhOf d.domain) ⊆⊆ inhOf (named d.range)

private def ApplicationCut.valid (d : ApplicationCut) (k : Kore.Definition) : Bool :=
  contextFresh d.witness d.ctx && !d.operand.isFreeEvar d.witness &&
    !d.requiresPat.isFreeEvar d.witness && !d.definedRhs.isFreeEvar d.witness &&
    !d.successor.isFreeEvar d.witness && RhsEntail.declared k d.range &&
    RhsEntail.declared k d.cell && k.symbolDecls.any (fun sd => (arityItem sd).pat == d.arity)

/-- The written disjunct supplies the source, the argument's sort guard and the source carrier.
Γ may bind the new result before the original variables.
Both comparisons check every conjunct under their proposed assignment of the binders. -/
def cutDisjunctLe (k : Kore.Definition) (ee : List (EVar × EVar)) (p q : P) : Bool :=
  (applicationCut? q).any fun d =>
    d.valid k && OwiseEntail.branchLe ee p (bindAll d.binders d.written) &&
      OwiseEntail.branchLe [] (bindAll d.binders d.expanded) q

section
variable {M : Type} {I : Interpretation KoreAML.Sym M}

private theorem contextFresh_sound (x : EVar) : ∀ c, contextFresh x c = true → c.Fresh I x
  | .hole, _ => trivial
  | .fn c p, h => by
    simp only [contextFresh, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨contextFresh_sound x c h.2, EquationBinders.fresh h.1⟩
  | .arg p c, h => by
    simp only [contextFresh, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨EquationBinders.fresh h.1, contextFresh_sound x c h.2⟩

private theorem bindAll_mono {p q : P}
    (sub : ∀ (e : Valuation M) m, p.interpret I e m → q.interpret I e m) :
    ∀ bs (e : Valuation M) m, (bindAll bs p).interpret I e m → (bindAll bs q).interpret I e m
  | [], e, m, h => sub e m h
  | (x,s) :: bs, e, m, h => by
    change (sExists x s (bindAll bs p)).interpret I e m at h
    change (sExists x s (bindAll bs q)).interpret I e m
    obtain ⟨w, hw, hb⟩ := interp_sExists.mp h
    exact interp_sExists.mpr ⟨w, hw, bindAll_mono sub bs _ m hb⟩

/-- Choose the result that the application context actually used.
The declaration's arity puts this result in the carrier of the new binder.
Freshness transports the side conditions and the entire successor membership to that valuation. -/
private theorem ApplicationCut.expand [Inhabited M] {k : Kore.Definition} (d : ApplicationCut)
    (hI : I ⊧ᴵP Spec.specFull k) (ok : d.valid k = true) (e : Valuation M) (m : M)
    (hw : d.written.interpret I e m) : d.expanded.interpret I e m := by
  simp only [ApplicationCut.valid, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hf, hop⟩, hreq⟩, hside⟩, hsucc⟩, hrange⟩, hcell⟩, sd, hsd, har⟩ := ok
  have hD := RhsEntail.definedLaw hI
  have ar := RhsEntail.signatureLaw hI (arity_mem_sig hsd)
  rw [har] at ar
  obtain ⟨σ, hσ, hS, _⟩ := RhsEntail.carrier hI hrange
  obtain ⟨τ, hτ, hT, _⟩ := RhsEntail.carrier hI hcell
  simp only [ApplicationCut.written, interpret_conj] at hw
  obtain ⟨⟨⟨⟨hterm, req⟩, side⟩, succ⟩, hg, ht⟩ := hw
  obtain ⟨w, operand, term⟩ := (cut_sem d.witness d.operand d.ctx
    (contextFresh_sound _ _ hf) e m).mp hterm
  have inRange : (inhOf (named d.range)).interpret I e w := by
    apply (interp_included hD).mp (ar e m) w
    obtain ⟨a, b, ha, hb, hab⟩ := interp_app.mp operand
    refine interp_app.mpr ⟨a, b, ha, ?_, hab⟩
    rw [interp_evar.mp hb]
    exact (interp_member hD).mp hg
  have hwσ : Inh I σ w := (interp_inhOf_of (S := named d.range) hS).mp inRange
  have hmτ : Inh I τ m := (interp_inhOf_of (S := named d.cell) hT).mp
    ((interp_sTop (s := named d.cell) hD (by rfl) m).mp ht)
  let e' := EquationBinders.bindVal e d.witness w
  have val : ∀ a, (Pattern.evar d.witness : P).interpret I e' a ↔ a = w := by
    intro a
    simp only [interp_evar, e', EquationBinders.bindVal, Function.update_same]
  have mem : (sIn (named d.range) (named d.cell) (.evar d.witness) d.operand).interpret I e' m := by
    apply (interp_sIn (e := e') (S := named d.range) (S' := named d.cell)
      (φ := .evar d.witness) (ψ := d.operand) hD (RhsEntail.ceilLaw hI) hS hT hσ hτ
      (fun a ha => (val a).mp ha ▸ hwσ) m).mpr
    exact ⟨⟨w, (val w).mpr rfl, (EquationBinders.fresh hop e w w).mpr operand⟩, hmτ⟩
  unfold ApplicationCut.expanded
  apply (EquationBinders.existsAt (s := d.range) hD).mpr
  refine ⟨w, inRange, ?_⟩
  simp only [interpret_conj]
  exact ⟨⟨term, (EquationBinders.fresh hreq e w m).mpr req, mem,
    (EquationBinders.fresh hside e w m).mpr side⟩, (EquationBinders.fresh hsucc e w m).mpr succ⟩

/-- Pointwise inclusion of disjuncts under the given correspondence of successor variables. -/
theorem cutDisjunctLe_sound [Inhabited M] {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k)
    {ee : List (EVar × EVar)} {p q : P} (h : cutDisjunctLe k ee p q = true)
    {e f : Valuation M} (he : Rename.Agree ee e.evalEvar f.evalEvar) (hs : e.evalSvar = f.evalSvar)
    {m : M} (hp : p.interpret I e m) : q.interpret I f m := by
  simp only [cutDisjunctLe, Option.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨d, _, ⟨ok, src⟩, dst⟩ := h
  exact OwiseEntail.branchLe_interp dst (Rename.agree_nil _) rfl
    (bindAll_mono (d.expand hI ok) d.binders f m (OwiseEntail.branchLe_interp src he hs hp))
end

end KCore.ClosureEntail
