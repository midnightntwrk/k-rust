import KcoreSpec.ConsFragment
import KcoreSpec.TieCheck

set_option autoImplicit false

namespace KCore.Reverse

open ML Faithful TieCheck

/-- The finite tests for the four fields of the overload premise of constructor entailment. -/
def overloadsChecked (c : Semantics) : Bool :=
  c.overloadsOK && c.subsorts.all (fun p => p.1 != p.2) &&
  c.ovls.all (fun o => (c.ovlOver o).all fun kg =>
    (kg.result :: kg.args).all fun A => (o.sig.result :: o.sig.args).all fun B =>
      c.sortName A != c.sortName B || A == B) &&
  c.ovls.all (fun o => !c.fnOvlSyms.contains o.sig.name || (c.ovlOver o).any c.ovlByFn)

theorem overloadsChecked_sound {c : Semantics} (h : overloadsChecked c = true) : OvlOK c := by
  simp only [overloadsChecked, Bool.and_eq_true, List.all_eq_true, bne_iff_ne,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.any_eq_true] at h
  refine ⟨h.1.1.1, fun a ha => h.1.1.2 (a, a) ha rfl, ?_, ?_⟩
  · intro o ho kg hg A ha B hb he
    exact (h.1.2 o ho kg hg A ha B hb).resolve_left (not_not_intro he)
  · intro o ho hf
    exact (h.2 o ho).resolve_left (by simpa using hf)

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

/-- A reverse certificate for a selected theory sentence. Its proof sources are independent of
the reading selection, so the same certificate applies to every occurrence of the pattern. -/
def certifies (_Rs : List Spec.ReadingId) (_Cs : List Spec.ConvReading)
    (_Hs : List Spec.HookReadingId) (k : Kore.Definition) (c : Semantics) : KoreAML.P → Bool :=
  checkPattern (index (kgroups [("signature", sigItems c)])) (constructorImages k c)

/-- Every certified sentence of the selected theory of a parsed, accepted text follows from Γ. -/
theorem certifies_sound {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading}
    {Hs : List Spec.HookReadingId} {k : Kore.Definition} {d : Definition} {φ : KoreAML.P}
    (_hp : Parse.parse k = .ok d) (_ht : tieCheck Rs Cs k d.sem = true)
    (_hφ : theory Rs Cs Hs k φ) (hc : certifies Rs Cs Hs k d.sem φ = true) : Γ d.sem ⊧ φ := by
  simp only [certifies, checkPattern, Bool.or_eq_true, List.contains_iff_mem, certifyGIdx_eq,
    certifyG_kgroups, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc
  rcases hc with (h | h) | h
  · exact signatureSchema_sound h
  · exact constructorImages_sound h
  · intro M _ I hI
    exact certify1_sound h fun _ hit => sat_sigItem hI hit

end KCore.Reverse
