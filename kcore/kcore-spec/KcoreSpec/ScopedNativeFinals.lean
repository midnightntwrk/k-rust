import KcoreSpec.ScopedGroundStep
import KcoreSpec.Runs

/-! Native final patterns denote exactly the reachable states with no successor. The
stationary case uses the empty-step theorem, without requiring a singleton start. -/

set_option autoImplicit false

namespace KCore.Parse.DeclarationRead.Native
open ML KoreAML
variable {k : Kore.Definition} {d : DeclarationRead (selectedText k 0)} {rs : List Spec.ReadingId}

inductive Trace where
  | stationary (singleton : Bool)
  | step (target : Kore.Pattern)
  deriving DecidableEq, Repr

def Trace.result (p : Kore.Pattern) : Trace → Kore.Pattern
  | .stationary _ => p
  | .step q => q

def Trace.inputValue : Trace → Bool
  | .stationary v => v
  | .step _ => true

def Trace.Models {M : Type} [Inhabited M] (I : Interpretation KoreAML.Sym M) (s : String) (p : Kore.Pattern) :
    Trace → Prop
  | .stationary v =>
      (∀ (e : Valuation M) x, (KoreAML.den p).interpret I e x →
        (inhOf (named s)).interpret I e x ∧ ∀ y, ¬ SortedStep.Steps I x y) ∧
      (v = true → OneAt I p s)
  | .step q => Edge I s (KoreAML.den p) (KoreAML.den q)

structure Final (d : DeclarationRead (selectedText k 0)) (rs : List Spec.ReadingId) (p : Kore.Pattern) where
  sort : String
  trace : Trace
  declared : Kore.sortOf ((selectedText k 0).scopeDecls 0) p = some (Spec.namedSort sort)
  support : (psyms (KoreAML.den p) ++ psyms (KoreAML.den (trace.result p)) ++ psyms (named sort)).all d.names.active = true
  models : ∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M},
    I ⊧ᴵP TieCheck.theory rs [] [] (selectedText k 0) → trace.Models I sort p

private theorem eq_of_stuck_path {M : Type} {r : M → M → Prop} {x z : M}
    (stuck : ∀ y, ¬ r x y) (path : Star r x z) : z = x := by
  cases path with
  | refl => rfl
  | cons h _ => exact (stuck _ h).elim

/-- Each emitted final pattern is exact in every model, even if it denotes no state or
many states. Reachability includes the zero-step path. -/
theorem Final.sound {p : Kore.Pattern} (f : Final d rs p)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP TieCheck.theory rs [] [] (selectedText k 0)) (e : Valuation M) (z : M) :
    (KoreAML.den (f.trace.result p)).interpret I e z ↔
      (∃ x, (KoreAML.den p).interpret I e x ∧ Star (SortedStep.Steps I) x z) ∧ ∀ y, ¬ SortedStep.Steps I z y := by
  have facts := f.models hI
  cases tr : f.trace with
  | stationary v =>
    rw [tr] at facts
    constructor
    · intro hz
      exact ⟨⟨z, hz, .refl⟩, (facts.1 e z hz).2⟩
    · rintro ⟨⟨x, hx, path⟩, _⟩
      exact eq_of_stuck_path (facts.1 e x hx).2 path ▸ hx
  | step q =>
    rw [tr] at facts
    obtain ⟨x, y, _, _, hl, hr, edge, stuck⟩ := facts
    change (KoreAML.den q).interpret I e z ↔ _
    rw [hr]
    constructor
    · rintro rfl
      exact ⟨⟨x, (hl _ _).mpr rfl, .cons ((edge _).mpr rfl) .refl⟩, stuck⟩
    · rintro ⟨⟨a, ha, path⟩, hz⟩
      obtain rfl := (hl e a).mp ha
      cases path with
      | refl => exact (hz _ ((edge y).mpr rfl)).elim
      | cons h tail =>
        obtain rfl := (edge _).mp h
        exact eq_of_stuck_path stuck tail

theorem Final.inactive_slot {p : Kore.Pattern} (f : Final d rs p) (slot : RegisteredSlot)
    (off : (DeclarationNames.ofText (selectedText k 0)).active slot.head = false)
    {M : Type} {I J : Interpretation KoreAML.Sym M} (app : I.evalApp = J.evalApp)
    (other : ∀ σ, σ ≠ slot.head → I.evalSymb σ = J.evalSymb σ) (e : Valuation M) :
    (KoreAML.den (f.trace.result p)).interpret I e = (KoreAML.den (f.trace.result p)).interpret J e := by
  have h := f.support
  rw [List.all_append, List.all_append, d.names_eq] at h
  exact inactive_slot_interpret slot off app other
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2) e

inductive Problem where
  | invalidPattern (fault : Kore.Condition)
  | unsupportedRule (why : RuleProblem)
  | groundSort | groundPattern | sortBound | support
  deriving Repr, DecidableEq

/-- Check the two paths independently. Only a proof of the empty step permits echoing a
symbolic start. In a text with rules, certify the actual successor and its finality. -/
def execute (d : DeclarationRead (selectedText k 0)) (rs : List Spec.ReadingId) (p : Kore.Pattern) :
    Except Problem (Final d rs p) := do
  let text := selectedText k 0
  let D := text.scopeDecls 0
  if let some fault := (Kore.patternConds D p).head? then throw (.invalidPattern fault)
  let some ⟨.ctor S [], hd⟩ := (Kore.sortOf D p).attach | throw .groundSort
  let s := S.ident.name
  let finish := fun (tr : Trace) (proof : ∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M},
      I ⊧ᴵP TieCheck.theory rs [] [] text → tr.Models I s p) => do
    if hs : (psyms (KoreAML.den p) ++ psyms (KoreAML.den (tr.result p)) ++ psyms (named s)).all d.names.active then
      return (⟨s, tr, hd, hs, proof⟩ : Final d rs p)
    else throw .support
  if ht : d.tieCheck then
    let stationary := fun (v : Bool)
        (sorted : ∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M},
          I ⊧ᴵP TieCheck.theory rs [] [] text → ∀ (e : Valuation M) x,
            (KoreAML.den p).interpret I e x → (inhOf (named s)).interpret I e x)
        (one : ∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M},
          I ⊧ᴵP TieCheck.theory rs [] [] text → v = true → OneAt I p s) =>
      finish (.stationary v) fun hI => ⟨fun e x hx => ⟨sorted hI e x hx,
        no_steps_of_tie (d := d) ht (fun _ h => hI _ (.inl h)) x⟩, one hI⟩
    let value := fun (one : ∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M},
        I ⊧ᴵP TieCheck.theory rs [] [] text → OneAt I p s) =>
      stationary true (fun hI e x hx => by
        obtain ⟨w, hw, he⟩ := one hI
        exact (he e x).mp hx ▸ hw) (fun hI _ => one hI)
    if let .ok prior := d.declaredStart rs p then
      if eq : prior.sort = s then
        return ← value fun hI => eq ▸ prior.value.oneAt (sound_of_checks prior.tie prior.schema hI).1
    if let some one := point? d s p then
      return ← value fun hI => one.down fun _ h => hI _ (.inl h)
    unless ground (KoreAML.den p) do throw .groundPattern
    if bound : bounded text (KoreAML.den p) s then
      stationary false (fun hI => bounded_at bound (fun _ h => hI _ (.inl h))) (fun _ h => nomatch h)
    else throw .sortBound
  else
    let step ← (groundStep d s p).mapError Problem.unsupportedRule
    finish (.step step.result) fun hI => step.sound fun _ h => hI _ (.inl h)

end KCore.Parse.DeclarationRead.Native
