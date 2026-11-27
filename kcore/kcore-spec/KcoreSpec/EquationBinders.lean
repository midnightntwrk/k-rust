import KcoreSpec.FaithfulTr
import KcoreSpec.Kore.Print

/-! Right sides obtained by eliminating an unused sorted existential, renaming a bound
element, or replacing a determined existential below an application by its element. -/
namespace KCore.EquationBinders
open KoreAML ML

private abbrev named (s : String) : P := sym (.sort s)
abbrev bindVal {M : Type} (e : Valuation M) (x : EVar) (a : M) : Valuation M :=
  ⟨Function.update e.evalEvar x a, e.evalSvar⟩

theorem fresh {M : Type} {I : Interpretation KoreAML.Sym M} {p : P} {x : EVar}
    (h : p.isFreeEvar x = false) (e : Valuation M) (a m : M) :
    p.interpret I (bindVal e x a) m ↔ p.interpret I e m :=
  only_free_var_relevant (φ := p) (Function.update e.evalEvar x a) e.evalEvar e.evalSvar e.evalSvar (fun y hy => Function.update_noteq (show y ≠ x from fun he => by
    subst y; simp [h] at hy) ..) (fun _ _ => rfl) m

theorem existsAt {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I)
    {s : String} {x : EVar} {p : P} {e : Valuation M} {m : M} :
    (sExists x (named s) p).interpret I e m ↔
      ∃ a, (inhOf (named s)).interpret I e a ∧ p.interpret I (bindVal e x a) m := by
  rw [interp_sExists]
  apply exists_congr
  intro a
  rw [interp_member hD]
  simp only [Function.update_same]
  rfl


/-- A declared sort denotes one sort code and has an inhabitant. -/
def Carrier {M : Type} (I : Interpretation KoreAML.Sym M) (s : String) : Prop :=
  ∃ σ, IsSort I σ ∧ (∀ a, I.evalSymb (.sort s) a ↔ a = σ) ∧ ∃ n, Inh I σ n

private def determined (s : P) (z x : EVar) : P :=
  sExists z s (sAnd (.evar z) (sEquals s s (.evar z) (.evar x)))

/-- The inner existential denotes exactly the outer element, also at points outside its sort. -/
private theorem determinedAt {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hD : DefOK I) (hc : I ⊧ᴵ ceilDefItem.pat) {s : String} {σ : M} (hs : IsSort I σ)
    (hS : ∀ a, I.evalSymb (.sort s) a ↔ a = σ) {z x : EVar} (hne : x ≠ z)
    (e : Valuation M) (hx : Inh I σ (e.evalEvar x)) (a : M) :
    (determined (named s) z x).interpret I e a ↔ a = e.evalEvar x := by
  rw [determined, existsAt hD]
  have eqAt (w : M) (hw : Inh I σ w) :
      (sEquals (named s) (named s) (.evar z) (.evar x)).interpret I (bindVal e z w) w ↔ w = e.evalEvar x := by
    rw [interp_sEquals (S := named s) (S' := named s) hD hc hS hS hs hs, and_iff_right hw]
    simp only [interp_evar, Function.update_same, Function.update_noteq hne]
    exact ⟨fun h => (h w hw).mp rfl, fun h => h ▸ fun _ _ => Iff.rfl⟩
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨aw, eq⟩ := interp_sAnd.mp h
    have aw' : a = w := by simpa [interp_evar] using aw
    rw [aw'] at eq ⊢
    exact (eqAt w ((interp_inhOf_of hS).mp hw)).mp eq
  · rintro rfl
    exact ⟨_, (interp_inhOf_of hS).mpr hx, interp_sAnd.mpr ⟨by simp, (eqAt _ hx).mpr rfl⟩⟩

/-- A checked pair of right sides. Binder names are independent on the two sides. -/
inductive Form where
  | unused (sort : String) (x : EVar) (body : P)
  | element (x y : EVar)
  | application (head : KoreAML.Sym) (x z y : EVar)

def Form.written (s : P) : Form → P
  | .unused t x p => sExists x (named t) p
  | .element x _ => sExists x s (.evar x)
  | .application f x z _ => sExists x s (sym f ⬝ determined s z x)

def Form.generated (s : P) : Form → P
  | .unused _ _ p => p
  | .element _ y => sExists y s (sAnd (.evar y) (sTop s))
  | .application f _ _ y => sExists y s (sAnd (sym f ⬝ .evar y) (sTop s))

def Form.binderSort (s : String) : Form → String
  | .unused t .. => t
  | _ => s

def Form.valid : Form → Bool
  | .unused _ x p => !p.isFreeEvar x
  | .element .. => true
  | .application _ x z _ => x != z

/-- Read a candidate from two AML patterns. The caller checks both complete reconstructions. -/
def readForm (p t : P) : Option Form := do
  let (x, .symbol (.sort s), b) ← Print.asSExists? p | none
  if !b.isFreeEvar x && b == t then return .unused s x b
  let (y, _, _) ← Print.asSExists? t
  match b with
  | .evar _ => return .element x y
  | .application (.symbol f) (.existential z _) => return .application f x z y
  | _ => none

/-- On the result carrier the two right sides agree. Dropping an unused binder uses
nonemptiness of its own sort, including when that sort differs from the result sort. -/
theorem Form.interp {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hD : DefOK I) (hc : I ⊧ᴵ ceilDefItem.pat) (s : String) (f : Form)
    (valid : f.valid = true) (hC : Carrier I (f.binderSort s)) (e : Valuation M) (a : M)
    (ha : (inhOf (named s)).interpret I e a) :
    (f.written (named s)).interpret I e a ↔ (f.generated (named s)).interpret I e a := by
  cases f with
  | unused t x p =>
    obtain ⟨σ, _, hS, w, hw⟩ := hC
    have hf : p.isFreeEvar x = false := by simpa [Form.valid] using valid
    rw [written, generated, existsAt hD]
    exact ⟨fun ⟨v, _, h⟩ => (fresh hf e v a).mp h,
      fun h => ⟨w, (interp_inhOf_of hS).mpr hw, (fresh hf e w a).mpr h⟩⟩
  | element x y =>
    rw [written, generated, existsAt hD, existsAt hD]
    apply exists_congr
    intro w
    apply and_congr_right
    intro _
    rw [interp_sAnd, interp_sTop hD (by rfl)]
    simp only [interp_evar, Function.update_same]
    exact (and_iff_left ha).symm
  | application f x z y =>
    obtain ⟨σ, hs, hS, _⟩ := hC
    have ne : x ≠ z := by simpa [Form.valid] using valid
    rw [written, generated, existsAt hD, existsAt hD]
    apply exists_congr
    intro w
    apply and_congr_right
    intro hw
    rw [interp_sAnd, interp_sTop hD (by rfl), and_iff_left (show
      (inhOf (named s)).interpret I (bindVal e y w) a from ha)]
    apply interp_app_congr (e := bindVal e x w) (e' := bindVal e y w) (φ := sym f) (φ' := sym f) (fun _ => Iff.rfl)
    intro u
    have hw' := (interp_inhOf_of (S := named s) hS).mp hw
    simpa only [Function.update_same, interp_evar] using
      determinedAt (s := s) hD hc hs hS ne (bindVal e x w) (by simpa only [Function.update_same] using hw') u

end KCore.EquationBinders
