import KcoreSpec.ScopedGroundValues

/-! A single closed rewrite. The restricted rule supplies existence, its sorted closure
bounds every successor, and a disjointness sentence excludes a further step at the result. -/

set_option autoImplicit false

namespace KCore.Parse.DeclarationRead.Native
open ML KoreAML
variable {k : Kore.Definition}

private def guardL (s l r : P) := sAnd l (sCeil s s r)
private def lower (s l r : P) := conjList [] ⇒ (sRewrites s (guardL s l r) r ≡ inhOf s)
private def upper (s l r : P) :=
  let y : EVar := ⟨1⟩
  (y ∈∈ inhOf s) ⇒ (sImp s (sNext (.evar y)) (sAnd (guardL s l r) (sIn s s (.evar y) r)) ≡ inhOf s)

private def closureLaw? (k : Kore.Definition) (s : String) (l r : P) : Option (PLift (Law k (upper (named s) l r))) := do
  let S := Spec.namedSort s
  let rules := Spec.rules k
  let ⟨ax, eq⟩ ← (Spec.closureAxiom? rules .appliedBlocks S).attach
  if h : Spec.groundSort k.sortDecls S = true ∧ Spec.closureFree rules S = true ∧
      (Spec.axiomItem k ⟨0, "kk:t02-step-successors", ax⟩).pat = upper (named s) l r then
    return ⟨fun hI => h.2.2 ▸ hI _ (Spec.closureSchema_specFull k S h.1 h.2.1 eq)⟩
  else none

abbrev Apart (k : Kore.Definition) (p q : P) := ∀ {M : Type} [Inhabited M]
  {I : Interpretation KoreAML.Sym M}, I ⊧ᴵP Spec.specFull k →
    ∀ (e : Valuation M) m, p.interpret I e m → ¬ q.interpret I e m

private def unaryApart (s arg f : String) (p : P) :=
  ((⟨1⟩ : EVar) ∈∈ inhOf (named arg)) ⇒
    (sNot (named s) (sAnd p (sym (.symbol f) ⬝ .evar ⟨1⟩)) ≡ inhOf (named s))

private def apart? (d : DeclarationRead k) (s : String) (p : P) : (q : Kore.Pattern) →
    Option (PLift (Apart k p (KoreAML.den q)))
  | .app f [] [arg] => do
    let a ← resultSort? k arg
    let pt ← point? d a arg
    let ax ← writtenLaw? d (unaryApart s a f.ident.name p)
    if h : ground p = true ∧ bounded k p s = true then
      return ⟨by
        intro M _ I hI e m hp hq
        obtain ⟨x, hx, ha⟩ := pt.down hI
        let v : Valuation M := ⟨fun _ => x, e.evalSvar⟩
        have hd := RhsEntail.definedLaw hI
        have hg : ((⟨1⟩ : EVar) ∈∈ inhOf (named a)).interpret I v m := (interp_member hd).mpr hx
        have dis := ((interp_equal hd).mp (ax.down hI v m hg) m).mpr (bounded_at h.2 hI e m hp)
        apply (interp_sNot.mp dis).1
        exact interp_sAnd.mpr ⟨((ground_closed h.1).interp e v m).mp hp,
          (interp_app_congr (e := e) (e' := v) (φ := sym (.symbol f.ident.name)) (ψ' := .evar ⟨1⟩) (fun _ => Iff.rfl) (ha e) m).mp hq⟩⟩
    else none
  | _ => none

/-- Both configurations denote one sorted state. The start has precisely the returned
successor and that successor has no outgoing step. -/
def Edge {M : Type} [Inhabited M] (I : Interpretation KoreAML.Sym M) (s : String) (l q : P) : Prop :=
  ∃ x y, (inhOf (named s)).interpret I val0 x ∧ (inhOf (named s)).interpret I val0 y ∧
    (∀ (e : Valuation M) m, l.interpret I e m ↔ m = x) ∧
    (∀ (e : Valuation M) m, q.interpret I e m ↔ m = y) ∧
    (∀ b, SortedStep.Steps I x b ↔ b = y) ∧ ∀ b, ¬ SortedStep.Steps I y b

private theorem edge_of_laws {s : String} {l r q : P} (decl : RhsEntail.declared k s = true)
    (lhs : Point k l s) (rhs : Point k q s) (norm : Same k r q) (apart : Apart k l q)
    (rule : Law k (lower (named s) l r)) (closure : Law k (upper (named s) l r))
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP Spec.specFull k) :
    Edge I s l q := by
  obtain ⟨x, hx, hl⟩ := lhs hI
  obtain ⟨y, hy, hq⟩ := rhs hI
  have hr := fun e m => (norm hI e m).trans (hq e m)
  obtain ⟨σ, hs, hS, _⟩ := RhsEntail.carrier hI decl
  have inh := fun (e : Valuation M) m => interp_inhOf_of (S := named s) (I := I) (e := e) (m := m) hS
  have hd := RhsEntail.definedLaw hI
  have hc := RhsEntail.ceilLaw hI
  have hR : ∀ e m, r.interpret I e m → Inh I σ m := fun e m h => (hr e m).mp h ▸ (inh val0 y).mp hy
  have guard : (guardL (named s) l r).interpret I val0 x := interp_sAnd.mpr ⟨(hl _ _).mpr rfl,
    (interp_sCeil (S := named s) (S' := named s) (e := val0) hd hc hS hS hs hs (hR val0) x).mpr ⟨⟨y, (hr _ _).mpr rfl⟩, (inh val0 x).mp hx⟩⟩
  have low := ((interp_equal hd).mp (rule hI val0 x (fun h => h)) x).mpr hx
  obtain ⟨b, hb, hxb⟩ := SortedStep.interp_sNext.mp ((interp_sImp.mp low).2 guard)
  have step : SortedStep.Steps I x y := (hr val0 b).mp hb ▸ hxb
  have bound (a b : M) (ha : (inhOf (named s)).interpret I val0 a) (stepped : SortedStep.Steps I a b) :
      a = x ∧ b = y := by
    let e : Valuation M := ⟨fun _ => b, fun _ _ => False⟩
    have hb := (SortedStep.sorted_of_specFull hI).2.1 σ hs a b stepped ((inh val0 a).mp ha)
    have hg : ((⟨1⟩ : EVar) ∈∈ inhOf (named s)).interpret I e a := (interp_member hd).mpr ((inh e b).mpr hb)
    have up := ((interp_equal hd).mp (closure hI e a hg) a).mpr ha
    have dis := (interp_sAnd.mp ((interp_sImp.mp up).2 (SortedStep.interp_sNext.mpr ⟨b, rfl, stepped⟩)))
    have mem := ((interp_sIn (S := named s) (S' := named s) (e := e) (φ := .evar ⟨1⟩) hd hc hS hS hs hs (fun u (hu : u = b) => hu ▸ hb) a).mp dis.2).1
    obtain ⟨_, rfl, hrb⟩ := mem
    exact ⟨(hl e a).mp (interp_sAnd.mp dis.1).1, (hr e _).mp hrb⟩
  refine ⟨x, y, hx, hy, hl, hq, fun b => ⟨fun h => (bound x b hx h).2, fun eq => eq ▸ step⟩, ?_⟩
  intro b h
  exact apart hI val0 y ((hl _ _).mpr (bound y b hy h).1) ((hq _ _).mpr rfl)

inductive RuleProblem where
  | groundLhs | lhsPoint | normalization | rhsPoint | apart | rule | closure
  deriving Repr, DecidableEq

structure GroundStep (k : Kore.Definition) (s : String) (p : Kore.Pattern) where
  result : Kore.Pattern
  sound : ∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M},
    I ⊧ᴵP Spec.specFull k → Edge I s (KoreAML.den p) (KoreAML.den result)

def groundStep (d : DeclarationRead k) (s : String) (p : Kore.Pattern) :
    Except RuleProblem (GroundStep k s p) := do
  let some r := (Spec.rules k).find? (fun r => decide (r.lhs = p ∧ r.sort = Spec.namedSort s))
    | throw .groundLhs
  if decl : RhsEntail.declared k s then
    let some lhs := point? d s p | throw .lhsPoint
    let some v := normalize? d r.rhs | throw .normalization
    let some rhs := point? d s v.pattern | throw .rhsPoint
    let some apart := apart? d s (KoreAML.den p) v.pattern | throw .apart
    let some rule := writtenLaw? d (lower (named s) (KoreAML.den p) (KoreAML.den r.rhs)) | throw .rule
    let some closure := closureLaw? k s (KoreAML.den p) (KoreAML.den r.rhs) | throw .closure
    return ⟨v.pattern, edge_of_laws decl lhs.down rhs.down v.same apart.down rule.down closure.down⟩
  else throw .groundLhs

end KCore.Parse.DeclarationRead.Native
