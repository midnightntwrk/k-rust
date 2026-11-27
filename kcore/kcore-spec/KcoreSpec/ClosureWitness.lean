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

end KCore.ClosureEntail
