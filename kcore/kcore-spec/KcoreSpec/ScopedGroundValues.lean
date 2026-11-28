import KcoreSpec.ScopedExecution
import KcoreSpec.RuleTyping

/-! Ground pattern certificates use the carriers, one-value sentences and literal equations
of the selected text. Equality at a sort gives equality of denotations after both arities
have been proved. -/

set_option autoImplicit false

namespace KCore.Parse.DeclarationRead.Native
open ML KoreAML
variable {k : Kore.Definition}

abbrev named (s : String) : P := sym (.sort s)
abbrev R : P := .evar ⟨1⟩
abbrev Law (k : Kore.Definition) (p : P) := ∀ {M : Type} [Inhabited M]
  {I : Interpretation KoreAML.Sym M}, I ⊧ᴵP Spec.specFull k → I ⊧ᴵ p

def writtenLaw? (d : DeclarationRead k) (p : P) : Option (PLift (Law k p)) :=
  if h : d.items.any (fun it => decide (it.pat = p)) then
    some ⟨by
      obtain ⟨it, mem, eq⟩ := List.any_eq_true.mp h
      exact fun hI => hI _ (d.stated (.inl ⟨it, mem, of_decide_eq_true eq⟩))⟩
  else none

def bounded (k : Kore.Definition) (p : P) (s : String) :=
  RuleTyping.below TieAlpha.acFuel k [] p (inhOf (named s))

theorem bounded_at {p : P} {s : String} (h : bounded k p s = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP Spec.specFull k)
    (e : Valuation M) (a : M) : p.interpret I e a → (inhOf (named s)).interpret I e a :=
  RuleTyping.below_sound hI (gs := []) (e := e)
      (fun _ _ h => nomatch h) _ h a

abbrev Point (k : Kore.Definition) (p : P) (s : String) := ∀ {M : Type} [Inhabited M]
  {I : Interpretation KoreAML.Sym M}, I ⊧ᴵP Spec.specFull k →
    ∃ w, (inhOf (named s)).interpret I val0 w ∧ ∀ (e : Valuation M) m, p.interpret I e m ↔ m = w

abbrev Same (k : Kore.Definition) (p q : P) := ∀ {M : Type} [Inhabited M]
  {I : Interpretation KoreAML.Sym M}, I ⊧ᴵP Spec.specFull k →
    ∀ (e : Valuation M) m, p.interpret I e m ↔ q.interpret I e m

private def equation (s : String) (p q : P) :=
  sortGuard ⟨1⟩ ⇒ (sEquals (named s) R p q ≡ inhOf R)

private theorem same_of_law {s : String} {p q : P} (hp : Closed p) (hq : Closed q)
    (sc : RhsEntail.declared k s = true) (bp : bounded k p s = true) (bq : bounded k q s = true)
    (h : Law k (equation s p q)) : Same k p q := by
  intro M _ I hI e m
  have hd := RhsEntail.definedLaw hI
  obtain ⟨σ, hs, hS, n, hn⟩ := RhsEntail.carrier hI sc
  let f : Valuation M := ⟨fun _ => σ, e.evalSvar⟩
  have hR : ∀ a, R.interpret I f a ↔ a = σ := fun _ => Iff.rfl
  have guard : (sortGuard ⟨1⟩).interpret I f n := (interp_member hd).mpr (interp_sortsDomain.mpr hs)
  have eq := (interp_equal hd).mp (h hI f n guard)
  have onSort := ((interp_sEquals (S := named s) (S' := R) (e := f) hd (RhsEntail.ceilLaw hI) hS hR hs hs n).mp
    ((eq n).mpr ((interp_inhOf_of hR).mpr hn))).2
  rw [hp.interp e f m, hq.interp e f m]
  exact ⟨fun a => (onSort m ((interp_inhOf_of hS).mp (bounded_at bp hI f m a))).mp a,
    fun b => (onSort m ((interp_inhOf_of hS).mp (bounded_at bq hI f m b))).mpr b⟩

private def equation? (s : String) (p q : P) (hp : Closed p) (hq : Closed q)
    (it : Item) (law : Law k it.pat) : Option (PLift (Same k p q)) := do
  if h : RhsEntail.declared k s = true ∧ bounded k p s = true ∧ bounded k q s = true ∧
      it.pat = equation s p q then
    return ⟨same_of_law hp hq h.1 h.2.1 h.2.2.1 (h.2.2.2 ▸ law)⟩
  else none

private def oneBody (s : String) (p : P) :=
  sExists ⟨2⟩ (named s) (sEquals (named s) R (.evar ⟨2⟩) p)

private theorem point_at {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {s : String} {term p : P} (hI : I ⊧ᴵP Spec.specFull k) (bound : bounded k p s = true)
    {σ n : M} (hs : IsSort I σ) (hS : ∀ a, I.evalSymb (.sort s) a ↔ a = σ)
    (hn : Inh I σ n) (f : Valuation M) (hR : f.evalEvar ⟨1⟩ = σ)
    (ax : (oneBody s term ≡ inhOf R).interpret I f n)
    (atArg : ∀ w (e : Valuation M) m,
      term.interpret I (EquationBinders.bindVal f ⟨2⟩ w) m ↔ p.interpret I e m) :
    ∃ w, (inhOf (named s)).interpret I val0 w ∧ ∀ (e : Valuation M) m, p.interpret I e m ↔ m = w := by
  have hd := RhsEntail.definedLaw hI
  have h := ((interp_equal hd).mp ax n).mpr ((interp_inhOf_of (S := R)
    (fun a => (interp_evar (x := ⟨1⟩)).trans (by rw [hR]))).mpr hn)
  obtain ⟨w, hw, eq⟩ := (EquationBinders.existsAt hd).mp h
  let u := EquationBinders.bindVal f ⟨2⟩ w
  have hr : ∀ a, R.interpret I u a ↔ a = σ := by
    intro a
    change a = Function.update f.evalEvar ⟨2⟩ w ⟨1⟩ ↔ _
    rw [Function.update_noteq (by decide : (⟨1⟩ : EVar) ≠ ⟨2⟩), hR]
  have eq' := ((interp_sEquals (S := named s) (S' := R) (e := u) hd (RhsEntail.ceilLaw hI) hS hr hs hs n).mp eq).2
  refine ⟨w, hw, fun e m => ?_⟩
  have hpoint : Inh I σ m → (m = w ↔ p.interpret I e m) := fun hm => by
    exact (show m = w ↔ term.interpret I u m from by
      simpa only [u, EquationBinders.bindVal, interp_evar, Function.update_same] using (eq' m hm)).trans (atArg w e m)
  exact ⟨fun a => (hpoint ((interp_inhOf_of hS).mp (bounded_at bound hI e m a))).mpr a,
    fun eq => (hpoint (eq ▸ (interp_inhOf_of hS).mp hw)).mp eq⟩

private def directOne (s : String) (p : P) := sortGuard ⟨1⟩ ⇒ (oneBody s p ≡ inhOf R)

private theorem directPoint {s : String} {p : P} (hp : Closed p) (sc : RhsEntail.declared k s = true)
    (bound : bounded k p s = true) (law : Law k (directOne s p)) : Point k p s := by
  intro M _ I hI
  obtain ⟨σ, hs, hS, n, hn⟩ := RhsEntail.carrier hI sc
  let f : Valuation M := ⟨fun _ => σ, fun _ _ => False⟩
  have hg : (sortGuard ⟨1⟩).interpret I f n :=
    (interp_member (RhsEntail.definedLaw hI)).mpr (interp_sortsDomain.mpr hs)
  exact point_at hI bound hs hS hn f rfl (law hI f n hg) fun _ e m => hp.interp _ e m

private def unaryOne (s arg f : String) :=
  conjList [sortGuard ⟨1⟩, (⟨3⟩ : EVar) ∈∈ inhOf (named arg)] ⇒
    (oneBody s (sym (.symbol f) ⬝ .evar ⟨3⟩) ≡ inhOf R)

theorem unaryPoint {s arg f : String} {a : P} (sc : RhsEntail.declared k s = true)
    (bound : bounded k (sym (.symbol f) ⬝ a) s = true) (argPt : Point k a arg)
    (law : Law k (unaryOne s arg f)) : Point k (sym (.symbol f) ⬝ a) s := by
  intro M _ I hI
  have hd := RhsEntail.definedLaw hI
  obtain ⟨x, hx, ha⟩ := argPt hI
  obtain ⟨σ, hs, hS, n, hn⟩ := RhsEntail.carrier hI sc
  let v := Faithful.listVal [σ, n, x]
  have hg : (conjList [sortGuard ⟨1⟩, (⟨3⟩ : EVar) ∈∈ inhOf (named arg)]).interpret I v n :=
    interp_sAnd.mpr ⟨(interp_member hd).mpr (interp_sortsDomain.mpr hs), (interp_member hd).mpr hx⟩
  apply point_at hI bound hs hS hn v rfl (law hI v n hg)
  intro w e m
  exact interp_app_congr (φ := sym (.symbol f)) (φ' := sym (.symbol f)) (ψ := .evar ⟨3⟩)
    (e := EquationBinders.bindVal v ⟨2⟩ w) (e' := e) (ψ' := a) (I := I) (fun _ => Iff.rfl) (fun m => (ha e m).symm) m

private def literal (s l : String) := sym (.dv l) ⬝ named s

private theorem litClosed (s l : String) : Closed (literal s l) := (Closed.sym _).app (Closed.sym _)

def literalPoint? (d : DeclarationRead k) (s raw : String) : Option (PLift (Point k (literal s raw) s)) := do
  let p := literal s raw
  if hb : RhsEntail.declared k s = true ∧ bounded k p s = true then
    if let some law := writtenLaw? d (directOne s p) then
      return ⟨directPoint (litClosed ..) hb.1 hb.2 law.down⟩
    let lit ← d.intLiteral? (Spec.namedSort s) raw
    if h : (Spec.readingItem k "kk:t405-hook-attribute" (Spec.dvOneAx (Spec.namedSort s) raw)).pat =
        directOne s p then
      return ⟨directPoint (litClosed ..) hb.1 hb.2 (fun hI => h ▸ hI _ (.inr (.inl (.inr (.inl lit.one)))))⟩
    else none
  else none

/-- Retain the equality to the canonical spelling when reading a local integer operand. -/
private def canonical? (d : DeclarationRead k) (s raw : String) (lit : IntLiteral d (Spec.namedSort s) raw) :
    Option (PLift (Same k (literal s raw) (literal s (Lit.int lit.value).text))) := do
  let canon := (Lit.int lit.value).text
  if eq : raw = canon then
    return ⟨by intro M _ I hI e m; change (literal s raw).interpret I e m ↔ (literal s canon).interpret I e m; rw [eq]⟩
  else if h : Spec.intTok? canon = some lit.value then
    let it := Spec.readingItem k "kk:t405-hook-attribute" (Spec.dvSameAx (Spec.namedSort s) raw canon)
    equation? s _ _ (litClosed ..) (litClosed ..) it
      (fun hI => hI _ (.inr (.inl (.inr (.inl (lit.same h eq))))))
  else none

structure Normalized (k : Kore.Definition) (p : P) where
  pattern : Kore.Pattern
  same : Same k p (KoreAML.den pattern)

/-- Dispatch at the declared head and instantiate its graph at both canonical operands. -/
def normalizeAdd? (d : DeclarationRead k) (f a b s x y : String) :
    Option (Normalized k (sym (.symbol f) ⬝ literal a x ⬝ literal b y)) := do
  let lx ← d.intLiteral? (Spec.namedSort a) x
  let ly ← d.intLiteral? (Spec.namedSort b) y
  let cx ← canonical? d a x lx
  let cy ← canonical? d b y ly
  let fn ← d.names.symbol? f
  let ans ← d.addResult? fn [.dv lx.sort (.int lx.value), .dv ly.sort (.int ly.value)]
  let z := (Lit.int ans.z).text
  let it := Spec.readingItem k "kk:t405-hook-attribute" (addEquation ans.decl ans.x ans.y ans.z)
  let lhs := sym (.symbol f) ⬝ literal a (Lit.int lx.value).text ⬝ literal b (Lit.int ly.value).text
  let graph ← equation? s lhs (literal s z)
    (((Closed.sym _).app (litClosed ..)).app (litClosed ..)) (litClosed ..) it
    (fun hI => hI _ (d.localDomain_stated ans.graph))
  return ⟨.dv (Spec.namedSort s) z, fun hI e m =>
    (interp_app_congr (interp_app_congr (fun _ => Iff.rfl) (cx.down hI e)) (cy.down hI e) m).trans
      (graph.down hI e m)⟩

def ground : P → Bool
  | .symbol _ => true
  | p ⬝ q => ground p && ground q
  | _ => false

theorem ground_closed {p : P} (h : ground p = true) : Closed p := by
  induction p <;> try contradiction
  case symbol => exact Closed.sym _
  case application ih iq => exact (ih (Bool.and_eq_true_iff.mp h).1).app (iq (Bool.and_eq_true_iff.mp h).2)

def resultSort? (k : Kore.Definition) (p : Kore.Pattern) : Option String := do
  let .ctor s [] ← Kore.sortOf (k.scopeDecls 0) p | none
  return s.ident.name

private def writtenPoint? (d : DeclarationRead k) (s : String) (p : P) : Option (PLift (Point k p s)) := do
  if h : ground p = true ∧ RhsEntail.declared k s = true ∧ bounded k p s = true then
    let law ← writtenLaw? d (directOne s p)
    return ⟨directPoint (ground_closed h.1) h.2.1 h.2.2 law.down⟩
  else none

def point? (d : DeclarationRead k) (s : String) : (p : Kore.Pattern) → Option (PLift (Point k (KoreAML.den p) s))
  | .dv (.ctor a []) raw => do
    if eq : a.ident.name = s then
      let pt ← literalPoint? d a.ident.name raw
      return ⟨eq ▸ pt.down⟩
    else none
  | .app f [] [arg] => do
    let p := sym (.symbol f.ident.name) ⬝ KoreAML.den arg
    if let some pt := writtenPoint? d s p then return pt
    if hb : RhsEntail.declared k s = true ∧ bounded k p s = true then
      let a ← resultSort? k arg
      let pt ← point? d a arg
      let law ← writtenLaw? d (unaryOne s a f.ident.name)
      return ⟨unaryPoint hb.1 hb.2 pt.down law.down⟩
    else none
  | p => writtenPoint? d s (KoreAML.den p)
  termination_by structural p => p

/-- Normalize a local addition inside unary symbol applications by congruence. -/
def normalize? (d : DeclarationRead k) : (p : Kore.Pattern) → Option (Normalized k (KoreAML.den p))
  | .app f [] [a] => do
    let v ← normalize? d a
    return ⟨.app f [] [v.pattern], fun hI e =>
      interp_app_congr (φ := sym (.symbol f.ident.name)) (fun _ => Iff.rfl) (v.same hI e)⟩
  | p@(.app f [] [.dv (.ctor a []) x, .dv (.ctor b []) y]) => do
    let s ← resultSort? k p
    normalizeAdd? d f.ident.name a.ident.name b.ident.name s x y
  | p => some ⟨p, fun _ _ _ => Iff.rfl⟩
  termination_by structural p => p

end KCore.Parse.DeclarationRead.Native
