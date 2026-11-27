import KcoreSpec.ConsFragment
import KcoreSpec.ReverseEquations

set_option autoImplicit false

namespace KCore.Reverse

open ML Faithful TieCheck

/-- Patterns proved by the written constructor check, using the text's own translation. -/
def constructorImages (k : Kore.Definition) (c : Semantics) : List KoreAML.P :=
  if overloadsChecked c then
    ((Spec.keptAxioms k).filter (consImageB c k)).map fun ad => (Spec.axiomItem k ad).pat
  else []

theorem constructorImages_sound {k : Kore.Definition} {c : Semantics} {φ : KoreAML.P}
    (h : φ ∈ constructorImages k c) : Γ c ⊧ φ := by
  unfold constructorImages at h
  split at h
  next hov =>
    haveI := overloadsChecked_sound hov
    obtain ⟨ad, had, rfl⟩ := List.mem_map.mp h
    have hc := (List.mem_filter.mp had).2
    simp only [consImageB, Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [hc.2]
    intro M _ I hI
    exact tieCons_entailed hc.1 ad.index ad.module hI
  next => contradiction

/-- Recover the parameter of a signature schema from its position in the AML pattern.
The equality check below compares the entire candidate with the corresponding Γ item. -/
private def signatureParameter? : KoreAML.P → Option (EVar ⊕ String)
  | .implication (.existential x _) .bottom => some (.inl x)
  | .implication _ (.implication (.application _ (.implication
      (.implication (.application (.symbol (.dv s)) _) _) .bottom)) .bottom) => some (.inr s)
  | _ => none

private def signatureInstance : EVar ⊕ String → KoreAML.P
  | .inl x => @definedness KoreAML.Sym _ x
  | .inr s => (KoreAML.dvArityItem s).pat

/-- Definedness at any variable and arity at any literal spelling. -/
def signatureSchemaB (φ : KoreAML.P) : Bool :=
  (signatureParameter? φ).any fun p => decide (φ = signatureInstance p)

theorem definedness_checked (x : EVar) : signatureSchemaB (@definedness KoreAML.Sym _ x) = true := by
  change decide (_ = _) = true
  exact decide_eq_true rfl

theorem dvArity_checked (s : String) : signatureSchemaB (KoreAML.dvArityItem s).pat = true := by
  change decide (_ = _) = true
  exact decide_eq_true rfl

private theorem signatureSchema_sound {c : Semantics} {φ : KoreAML.P} (h : signatureSchemaB φ = true) :
    Γ c ⊧ φ := by
  unfold signatureSchemaB at h
  cases hp : signatureParameter? φ with
  | none => simp [hp] at h
  | some p =>
    have he : φ = signatureInstance p := by simpa [hp] using h
    subst φ
    intro M _ I hI
    cases p with
    | inl x => exact sat_sig hI (.inl (.inr ⟨x, rfl⟩))
    | inr s => exact sat_sig hI (.inr ⟨s, rfl⟩)

/-- The report shares the core signature index and the checked constructor images across queries. -/
def checkPattern (sig : TieIndex) (constructors : List KoreAML.P) (φ : KoreAML.P) : Bool :=
  signatureSchemaB φ || constructors.contains φ || certifyGIdx sig (kp φ)

/-- Share the signature index and the certified finite images across all queried patterns. -/
def prepareOccurrences (k : Kore.Definition) (c : Semantics) (rows : List Occurrence) : TieIndex × List KoreAML.P :=
  (index (kgroups [("signature", sigItems c)]), constructorImages k c ++ pairedImages c rows)

/-- A reverse certificate for a selected theory sentence, using the actual finite images
of the text and its chosen readings. -/
def certifies (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (_Hs : List Spec.HookReadingId) (k : Kore.Definition) (c : Semantics) : KoreAML.P → Bool :=
  let (idx, images) := prepareOccurrences k c (finiteIndex Rs Cs k)
  checkPattern idx images

/-- Every certified sentence of the selected theory of a parsed, accepted text follows from Γ. -/
theorem certifies_sound {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading}
    {Hs : List Spec.HookReadingId} {k : Kore.Definition} {d : Definition} {φ : KoreAML.P}
    (_hp : Parse.parse k = .ok d) (_ht : tieCheck Rs Cs k d.sem = true)
    (_hφ : theory Rs Cs Hs k φ) (hc : certifies Rs Cs Hs k d.sem φ = true) : Γ d.sem ⊧ φ := by
  simp only [certifies, prepareOccurrences, checkPattern, Bool.or_eq_true, List.contains_iff_mem, certifyGIdx_eq,
    certifyG_kgroups, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc
  rcases hc with (h | h) | h
  · exact signatureSchema_sound h
  · rcases List.mem_append.mp h with h | h
    · exact constructorImages_sound h
    · exact pairedImages_sound h
  · intro M _ I hI
    exact certify1_sound h fun _ hit => sat_sigItem hI hit

end KCore.Reverse
