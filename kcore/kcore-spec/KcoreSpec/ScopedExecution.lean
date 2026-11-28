import KcoreSpec.ScopedInert
import KcoreSpec.ScopedValues
import KcoreSpec.ClosureEntail
import KcoreSpec.SchemaDomains

/-! The forward tie for the declaration reader. The value schema states functionality at
the active constructor heads. It does not enumerate all inhabitants or distinguish values.
The closure check is separate: a declaration text has no rewrite rules at any sort. -/

set_option autoImplicit false

namespace KCore.Parse.DeclarationRead
open ML KoreAML
variable {text : Kore.Definition}

/-- Cons-Fun's templates prefix their sort parameters with `Sort`. Instantiate them with
the exact spelling in the local declaration, including names that already begin with Sort. -/
private def writtenHead : KoreAML.Sym → KoreAML.Sym
  | .sort n => match n.toList with
    | 'S' :: 'o' :: 'r' :: 't' :: cs => .sort (String.ofList cs)
    | _ => .sort n
  | h => h

private def written : P → P
  | .symbol h => .symbol (writtenHead h)
  | p ⬝ q => written p ⬝ written q
  | p ⇒ q => written p ⇒ written q
  | ∃∃ x p => ∃∃ x (written p)
  | μ x p => μ x (written p)
  | .evar x => .evar x
  | .svar x => .svar x
  | .bottom => .bottom

private def templateModel {M : Type} (I : Interpretation KoreAML.Sym M) : Interpretation KoreAML.Sym M :=
  { I with evalSymb := I.evalSymb ∘ writtenHead }

private theorem interpret_written {M : Type} (I : Interpretation KoreAML.Sym M) (p : P) (e : Valuation M) :
    (written p).interpret I e = p.interpret (templateModel I) e := by
  induction p generalizing e with
  | application _ _ ih iq | implication _ _ ih iq => simp only [written, Pattern.interpret, ih, iq] <;> rfl
  | existential _ _ ih | mu _ _ ih => simp only [written, Pattern.interpret, ih] <;> rfl
  | _ => rfl

/-- Reversing an own sort number requires an actual slot in the selected table. -/
private def sortName? (d : DeclarationRead text) (s : Srt) : Option String := do
  guard (nRegSorts ≤ s)
  d.names.sorts[s - nRegSorts]?

def generators (d : DeclarationRead text) (rs : List Spec.ReadingId) : List KoreAML.CtorSig :=
  d.names.symbols.filterMap fun f => do
    let sig ← d.valueCtor? rs (← d.names.symbol? f)
    return ⟨f, ← sig.args.mapM d.sortName?, ← d.sortName? sig.result⟩

private def funPat (g : KoreAML.CtorSig) := written (Cons.funItem g.result (.ctor g)).pat

/-- The only executable domain claims are the single sorted results of active constructors
at sorted arguments. There is no coverage, literal, hook graph or apartness requirement. -/
def valueSchema (d : DeclarationRead text) (rs : List Spec.ReadingId) : Premises KoreAML.Sym :=
  fun p => ∃ g ∈ d.generators rs, p = funPat g

private def witnesses (d : DeclarationRead text) (rs : List Spec.ReadingId) :=
  d.items ++ (if .functionalAttr ∈ rs then Spec.readings text .functionalAttr else [])

def schemaCheck (d : DeclarationRead text) (rs : List Spec.ReadingId) : Bool :=
  (d.generators rs).all fun g =>
    (psyms (funPat g)).all d.names.active &&
    (ConsEntail.funPremises g.result (.ctor g)).all (fun p => TieCheck.certify1 (d.witnesses rs) (written p))

theorem schema_of_check {d : DeclarationRead text} {rs : List Spec.ReadingId} (ok : d.schemaCheck rs = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP d.valuePremises rs) :
    I ⊧ᴵP d.valueSchema rs := by
  rintro _ ⟨g, hg, rfl⟩
  have hw : ∀ it ∈ d.witnesses rs, I ⊧ᴵ it.pat := by
    intro it hit
    apply hI
    rcases List.mem_append.mp hit with hit | hit
    · exact .inl (.inl ⟨it, hit, rfl⟩)
    · split at hit
      · next hr => exact .inr ⟨it, rfl, .inr (.inl ⟨hr, hit⟩)⟩
      · contradiction
  have hD : DefOK (templateModel I) := defOK_of fun x =>
    hI _ (.inl (.inr ⟨x, rfl⟩))
  have premises := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok g hg)).2
  have hf := ConsEntail.funItem_entailed hD (N := g.result) (g := .ctor g) (fun p hp e m => by
    rw [← interpret_written]
    exact TieCheck.certify1_sound (List.all_eq_true.mp premises p hp) hw e m)
  intro e m
  exact interpret_written I _ e ▸ hf e m

/-- Reuse the text-side closure checker. At a successful singleton read the scan has
already excluded axioms. Keeping the guard here certifies closure even for a caller that
constructs a declaration signature directly. -/
def tieCheck (_d : DeclarationRead text) : Bool :=
  text.axiomDecls.isEmpty && TieCheck.closureEntailed text

theorem no_steps_of_tie {d : DeclarationRead text} (ok : d.tieCheck = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP Spec.specFull text)
    (a b : M) : ¬ SortedStep.Steps I a b := by
  have ⟨hd, hr⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
  have hcl := ClosureEntail.sat_closure_core (y := ⟨0⟩) (D := (.bottom : P))
    (e := val0) (m := a) hI (ClosureEntail.paramsDistinct_of hd) (fun S _ _ _ _ hasRule =>
      absurd (by rw [List.isEmpty_iff.mp hr]; rfl) hasRule)
  intro step
  unfold Pattern.universal at hcl
  rw [interpret_neg, interpret_exists] at hcl
  apply hcl
  refine ⟨b, interpret_neg.mpr fun h => ?_⟩
  rw [interp_included (defOK_of fun x => hI _ (Or.inl (Or.inr ⟨x, rfl⟩)))] at h
  exact h a (SortedStep.interp_sNext.mpr ⟨b, by simp, step⟩)

end KCore.Parse.DeclarationRead

namespace KCore
open ML Parse

/-- Faithful Γ at the public read boundary. -/
def Faithful.readΓ {k : Kore.Definition} (rs : List Spec.ReadingId) : ReadResult k → Premises KoreAML.Sym
  | .configured d => Faithful.Γ d.sem
  | .declarations d => d.valuePremises rs ∪ d.valueSchema rs

def TieCheck.readTieCheck {k : Kore.Definition} (rs : List Spec.ReadingId) (cs : List Spec.ConvReading) :
    ReadResult k → Bool
  | .configured d => tieCheck rs cs k d.sem
  | .declarations d => d.tieCheck

def TieCheck.readSchemaCheck {k : Kore.Definition} (rs : List Spec.ReadingId) (cs : List Spec.ConvReading) :
    ReadResult k → Bool
  | .configured d => schemaDomainsCheck rs cs k d.sem
  | .declarations d => d.schemaCheck rs

namespace Parse.DeclarationRead
open KoreAML

variable {k : Kore.Definition} {d : DeclarationRead (selectedText k 0)} {rs : List Spec.ReadingId}

/-- Transfer both the executable signature and its empty step from the requested module.
The selected signature and laws in 1B already carry their witnesses in the source theory. -/
theorem sound_of_checks (tie : TieCheck.readTieCheck rs [] (.declarations (k := k) d) = true)
    (schema : TieCheck.readSchemaCheck rs [] (.declarations (k := k) d) = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP TieCheck.theory rs [] [] (selectedText k 0)) :
    (I ⊧ᴵP Faithful.readΓ rs (.declarations (k := k) d)) ∧ ∀ a b, ¬ SortedStep.Steps I a b := by
  have hv : I ⊧ᴵP d.valuePremises rs := fun _ h => hI _ (d.valuePremises_stated h)
  exact ⟨fun _ h => h.elim (hv _) (schema_of_check schema hv _),
    no_steps_of_tie (d := d) tie (fun _ h => hI _ (.inl h))⟩

/-- All assumptions and conclusions consumed by the scoped tie and schema are invariant
when the interpretation at an inactive registered slot changes. -/
theorem inactive_slot_checks (schema : d.schemaCheck rs = true) (slot : RegisteredSlot)
    (off : (DeclarationNames.ofText (selectedText k 0)).active slot.head = false)
    {M : Type} {I J : Interpretation KoreAML.Sym M} (app : I.evalApp = J.evalApp)
    (other : ∀ σ, σ ≠ slot.head → I.evalSymb σ = J.evalSymb σ) :
    (I ⊧ᴵP d.valueSchema rs ↔ J ⊧ᴵP d.valueSchema rs) ∧
    (I ⊧ᴵP Faithful.readΓ rs (.declarations (k := k) d) ↔ J ⊧ᴵP Faithful.readΓ rs (.declarations (k := k) d)) ∧
    (∀ a b, SortedStep.Steps I a b ↔ SortedStep.Steps J a b) := by
  have hs : I ⊧ᴵP d.valueSchema rs ↔ J ⊧ᴵP d.valueSchema rs := by
    apply inert_of_active _ slot off app other
    rintro _ ⟨g, hg, rfl⟩
    rw [← d.names_eq]
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp schema g hg)).1
  have hv := d.inactive_slot_valuePremises rs slot off app other
  refine ⟨hs, ?_, ?_⟩
  · constructor <;> intro h φ mem
    · exact mem.elim (hv.mp (fun p hp => h p (.inl hp)) φ) (hs.mp (fun p hp => h p (.inr hp)) φ)
    · exact mem.elim (hv.mpr (fun p hp => h p (.inl hp)) φ) (hs.mpr (fun p hp => h p (.inr hp)) φ)
  · have hn : Sym.next ≠ slot.head := by cases slot <;> simp [RegisteredSlot.head]
    simp only [SortedStep.Steps, other .next hn, app, implies_true]

mutual
  /-- A sorted application tree over exactly the generators admitted by the value schema. -/
  inductive Builds (gs : List KoreAML.CtorSig) : Kore.Pattern → String → Prop
    | ctor {h : Kore.SymbolIdent} {ps} {g : KoreAML.CtorSig} (mem : g ∈ gs)
        (name : g.name = h.ident.name) (args : BuildsArgs gs ps g.args) :
        Builds gs (.app h [] ps) g.result
  inductive BuildsArgs (gs : List KoreAML.CtorSig) : List Kore.Pattern → List String → Prop
    | nil : BuildsArgs gs [] []
    | cons {p s ps ss} : Builds gs p s → BuildsArgs gs ps ss → BuildsArgs gs (p :: ps) (s :: ss)
end

inductive StartProblem where
  | invalidPattern (fault : Kore.Condition)
  | valueHead (name : String)
  | sortDomain (s : Kore.KSort)
  | patternForm
  | argumentSorts
  | closure
  | schema
  deriving Repr, DecidableEq

mutual
  private def buildStart (gs : List KoreAML.CtorSig) (p : Kore.Pattern) :
      Except StartProblem {s // Builds gs p s} :=
    match p with
    | .app h [] ps =>
      match hg : gs.find? (fun g => g.name == h.ident.name) with
      | none => .error (.valueHead h.ident.name)
      | some g => do
        let ⟨ss, hss⟩ ← buildArgs gs ps
        if ha : ss = g.args then
          return ⟨g.result, .ctor (List.mem_of_find?_eq_some hg) (eq_of_beq (List.find?_some (p := fun g : KoreAML.CtorSig => g.name == h.ident.name) hg)) (ha ▸ hss)⟩
        else throw .argumentSorts
    | .top s => throw (.sortDomain s)
    | _ => throw .patternForm
    termination_by structural p
  private def buildArgs (gs : List KoreAML.CtorSig) (ps : List Kore.Pattern) :
      Except StartProblem {ss // BuildsArgs gs ps ss} :=
    match ps with
    | [] => .ok ⟨[], .nil⟩
    | p :: ps => do
      let ⟨s, h⟩ ← buildStart gs p
      let ⟨ss, hs⟩ ← buildArgs gs ps
      return ⟨s :: ss, .cons h hs⟩
    termination_by structural ps
end

open Faithful (All2 AppE InS)

/-- A successful start denotes one element of its declared sort in each model. -/
def OneAt {M : Type} [Inhabited M] (I : Interpretation KoreAML.Sym M) (p : Kore.Pattern) (s : String) : Prop :=
  ∃ x, (inhOf (sym (.sort s))).interpret I val0 x ∧ ∀ (e : Valuation M) m, (KoreAML.den p).interpret I e m ↔ m = x

private theorem inS_written {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} {s : String} {x : M} :
    InS (templateModel I) s x ↔ (inhOf (sym (.sort s))).interpret I val0 x := by
  have h : writtenHead (.sort ("Sort" ++ s)) = .sort s := by
    simp [writtenHead, String.toList_append, show "Sort".toList = ['S','o','r','t'] from rfl]
  change (∃ a b, I.evalSymb .inh a ∧ I.evalSymb (writtenHead (.sort ("Sort" ++ s))) b ∧ I.evalApp a b x) ↔ _
  rw [h]
  rfl

private theorem appE_written {M : Type} (I : Interpretation KoreAML.Sym M) (a : M) (xs : List M) (m : M) :
    AppE I a xs m ↔ AppE (templateModel I) a xs m := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih => simp only [AppE, ih]; rfl

private def ArgValues {M : Type} [Inhabited M] (I : Interpretation KoreAML.Sym M)
    (ps : List Kore.Pattern) (ss : List String) : Prop :=
  ∃ xs : List M, All2 (InS (templateModel I)) ss xs ∧
    All2 (fun p x => ∀ (e : Valuation M) m, p.interpret I e m ↔ m = x) (ps.map KoreAML.den) xs

private theorem args_at {M : Type} {I : Interpretation KoreAML.Sym M} {ps : List P} {xs : List M}
    (h : All2 (fun p x => ∀ (e : Valuation M) m, p.interpret I e m ↔ m = x) ps xs) (e : Valuation M) :
    All2 (fun p x => ∀ m, p.interpret I e m ↔ m = x) ps xs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h e) ih

section
variable {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}

mutual
  theorem Builds.oneAt {p s} (hI : I ⊧ᴵP Faithful.readΓ rs (.declarations (k := k) d))
      (h : Builds (d.generators rs) p s) : OneAt I p s := by
    cases h with
    | @ctor head ps g mem name args =>
      obtain ⟨xs, hs, hp⟩ := BuildsArgs.values hI args
      have hf := hI _ (.inr ⟨g, mem, rfl⟩)
      have hD : DefOK (templateModel I) := defOK_of fun x => hI _ (.inl (.inl (.inr ⟨x, rfl⟩)))
      have hfun : templateModel I ⊧ᴵ (Cons.funItem g.result (.ctor g)).pat := fun e m => by
        rw [← interpret_written]; exact hf e m
      obtain ⟨y, hy, eq⟩ := Faithful.fun_at hD hfun (xs := xs) hs.length.symm
        (fun _ _ _ hx hs' => hs.get hs' hx)
      refine ⟨y, inS_written.mp hy, fun e m => ?_⟩
      change (trArgs ⟨[], []⟩ (sym (.symbol head.ident.name)) ps).interpret I e m ↔ m = y
      rw [Faithful.trArgs_appList]
      change (appList _ (ps.map KoreAML.den)).interpret I e m ↔ m = y
      rw [Faithful.interp_appList_sing _ _ xs (args_at hp e)]
      rw [← name]
      exact (exists_congr fun a => and_congr_right fun _ => appE_written I a xs m).trans (eq m)
  theorem BuildsArgs.values {ps ss} (hI : I ⊧ᴵP Faithful.readΓ rs (.declarations (k := k) d))
      (h : BuildsArgs (d.generators rs) ps ss) : ArgValues I ps ss := by
    cases h with
    | nil => exact ⟨[], .nil, .nil⟩
    | cons h hs =>
      obtain ⟨x, hx, hp⟩ := Builds.oneAt hI h
      obtain ⟨xs, hxs, hps⟩ := BuildsArgs.values hI hs
      exact ⟨x :: xs, .cons (inS_written.mpr hx) hxs, .cons hp hps⟩
end
end

/-- Readiness of the definition is independent of which start the caller supplies. -/
structure Ready (d : DeclarationRead (selectedText k 0)) (rs : List Spec.ReadingId) : Type where
  tie : TieCheck.readTieCheck rs [] (.declarations (k := k) d) = true
  schema : TieCheck.readSchemaCheck rs [] (.declarations (k := k) d) = true

def ready? (d : DeclarationRead (selectedText k 0)) (rs : List Spec.ReadingId) :
    Except StartProblem (Ready d rs) :=
  if ht : TieCheck.readTieCheck rs [] (.declarations (k := k) d) then
    if hs : TieCheck.readSchemaCheck rs [] (.declarations (k := k) d) then .ok ⟨ht, hs⟩
    else .error .schema
  else .error .closure

/-- The oracle can only return a final from a successful check of this very pattern. -/
structure Final (d : DeclarationRead (selectedText k 0)) (rs : List Spec.ReadingId) (p : Kore.Pattern)
    extends Ready d rs where
  sort : String
  declared : Kore.sortOf ((selectedText k 0).scopeDecls 0) p = some (Spec.namedSort sort)
  value : Builds (d.generators rs) p sort
  support : (psyms (KoreAML.den p) ++ psyms (inhOf (sym (.sort sort)))).all d.names.active = true

def declaredStart (d : DeclarationRead (selectedText k 0)) (rs : List Spec.ReadingId) (p : Kore.Pattern) :
    Except StartProblem (Final d rs p) := do
  let decls := (selectedText k 0).scopeDecls 0
  if let some fault := (Kore.patternConds decls p).head? then throw (.invalidPattern fault)
  let ready ← d.ready? rs
  let ⟨s, hv⟩ ← buildStart (d.generators rs) p
  if hd : Kore.sortOf decls p = some (Spec.namedSort s) then
    if hp : (psyms (KoreAML.den p) ++ psyms (inhOf (sym (.sort s)))).all d.names.active then
      return ⟨ready, s, hd, hv, hp⟩
    else throw .schema
  else throw .argumentSorts

theorem Final.sound {p : Kore.Pattern} (f : Final d rs p)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP TieCheck.theory rs [] [] (selectedText k 0)) :
    ∃ x, (inhOf (sym (.sort f.sort))).interpret I val0 x ∧
      (∀ (e : Valuation M) m, (KoreAML.den p).interpret I e m ↔ m = x) ∧ ∀ y, ¬ SortedStep.Steps I x y := by
  obtain ⟨hg, hn⟩ := sound_of_checks f.tie f.schema hI
  obtain ⟨x, hx, hp⟩ := f.value.oneAt hg
  exact ⟨x, hx, hp, hn x⟩

theorem Final.inactive_slot {p : Kore.Pattern} (f : Final d rs p) (slot : RegisteredSlot)
    (off : (DeclarationNames.ofText (selectedText k 0)).active slot.head = false)
    {M : Type} {I J : Interpretation KoreAML.Sym M} (app : I.evalApp = J.evalApp)
    (other : ∀ σ, σ ≠ slot.head → I.evalSymb σ = J.evalSymb σ) (e : Valuation M) :
    (KoreAML.den p).interpret I e = (KoreAML.den p).interpret J e ∧
    (inhOf (sym (.sort f.sort))).interpret I e = (inhOf (sym (.sort f.sort))).interpret J e := by
  have ⟨term, sort⟩ := Bool.and_eq_true_iff.mp (List.all_append .. ▸ f.support)
  rw [d.names_eq] at term sort
  exact ⟨inactive_slot_interpret slot off app other (List.all_eq_true.mp term) e,
    inactive_slot_interpret slot off app other (List.all_eq_true.mp sort) e⟩

end Parse.DeclarationRead
end KCore
