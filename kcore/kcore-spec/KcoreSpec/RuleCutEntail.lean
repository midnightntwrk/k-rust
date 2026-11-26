import KcoreSpec.TieRuleCut

namespace KCore.ConsEntail

open ML KoreAML Faithful

/-- A rewrite whose application argument is named by a membership conjunct.
The requirement, side condition and successor are shared by both sentences. -/
structure RuleCut where
  sort : Kore.KSort
  ctx : KoreCutCtx
  var : Kore.EVar
  arg : Kore.Pattern
  req : Kore.Pattern
  side : Kore.Pattern
  rhs : Kore.Pattern

namespace RuleCut

def cutLeft (d : RuleCut) : Kore.Pattern :=
  let v := Kore.Pattern.var (.evar d.var)
  .and d.sort [d.ctx.fill v, d.req, .in d.var.sort d.sort v d.arg, d.side]

def writtenLeft (d : RuleCut) : Kore.Pattern :=
  .and d.sort [.and d.sort [d.ctx.fill d.arg, d.req], d.side]

def target (d : RuleCut) : Kore.Pattern := .rewrites d.sort d.cutLeft d.rhs

def item (d : RuleCut) : Item := trAxiom [] [] ⟨0, "kernel", ⟨[], d.target, []⟩⟩

/-- Use the written sentence's order of free variables at the kernel rule's table.
Every premise guard must be available from the conclusion. -/
def guards (d : RuleCut) : List VarKey :=
  (freeOf [] (.rewrites d.sort d.writtenLeft d.rhs)).eraseDups.filter
    ((freeOf [] d.target).eraseDups.contains ·)

def premise (d : RuleCut) : P :=
  TieRuleLhs.itemAt (tableOf [] d.target) d.guards d.sort d.writtenLeft d.rhs

/-- Find an application context whose hole contains the variable of the membership. -/
private partial def contextOf? (v : Kore.EVar) : Kore.Pattern → Option KoreCutCtx
  | .var (.evar w) => if v == w then some .hole else none
  | .app h ss ps => ps.zipIdx.findSome? fun (p, i) =>
    (contextOf? v p).map fun ctx => .app h ss (ps.take i) ctx (ps.drop (i+1))
  | _ => none

def ofRule? : Kore.Pattern → Option RuleCut
  | .rewrites s (.and _ [lhs, req, .in _ _ (.var (.evar v)) arg, side]) rhs => do
    return ⟨s, ← contextOf? v lhs, v, arg, req, side, rhs⟩
  | _ => none

private theorem noAliases (t : VarTable) : ∀ ctx : KoreCutCtx, ctx.noAlias ⟨t, []⟩ = true
  | .hole => rfl
  | .app _ _ _ ctx _ => by simp [KoreCutCtx.noAlias, noAliases t ctx]

/-- The active rewrite entails the kernel rule with its cut argument. Membership puts the
variable's value in the argument, so application monotonicity recovers the written left side. -/
theorem ruleCut_entailed {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I)
    (d : RuleCut) (h : I ⊧ᴵ d.premise) : I ⊧ᴵ d.item.pat := by
  intro e m
  apply TieRuleLhs.lhs_entails hD (L := d.writtenLeft) (fT := d.guards)
    (fG := (freeOf [] d.target).eraseDups) (r := d.rhs)
    (fun k hk => List.contains_iff_mem.mp (List.mem_filter.mp hk).2) h e m
  intro _ a ha
  change (tr _ d.cutLeft).interpret I e a at ha
  have hpair := TieRuleCut.cutLeft_sub (V := d.var) (φ := d.arg) (rest := [d.req])
    (extra := [d.side]) (noAliases (tableOf [] d.target) d.ctx) e a ha
  have hall := (interp_and (List.cons_ne_nil _ _)).mp ha
  apply (interp_and (List.cons_ne_nil _ _)).mpr
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact hpair
  · exact hall _ (by simp)

end RuleCut
end KCore.ConsEntail
