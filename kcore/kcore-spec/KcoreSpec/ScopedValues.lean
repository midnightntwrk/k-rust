import KcoreSpec.ReadSingleton
import KcoreSpec.NameCodes
import KcoreSpec.SubjectReduction

/-! Executable constructor values of the monomorphic declaration fragment.
The two attribute readings are parameters. Function declarations supply only a result bound.
Every lookup starts at the numbered declaration in the selected text. -/

set_option autoImplicit false

namespace KCore.Parse
open KoreAML

namespace DeclarationRead
variable {text : Kore.Definition}

/-- The signature and the role must come from the same declaration. -/
private def lookupWhere? (d : DeclarationRead text) (f : KCore.Sym) (p : Spec.SymDecl → Bool) :
    Option CtorSig := do
  let decl ← d.declaration? f
  if p decl then d.arity? f decl else none

private def marker (decl : Spec.SymDecl) (name : String) : Bool :=
  decl.attrs.any fun a => decide (a = attr name)

private theorem marker_iff {decl : Spec.SymDecl} {name : String} :
    marker decl name = true ↔ attr name ∈ decl.attrs := by
  simp [marker, List.any_eq_true]

def lookupCtor? (d : DeclarationRead text) (f : KCore.Sym) : Option CtorSig :=
  d.lookupWhere? f fun decl => marker decl "constructor"

def lookupFn? (d : DeclarationRead text) (f : KCore.Sym) : Option CtorSig :=
  d.lookupWhere? f Spec.hasFunctionBound

/-- To use a constructor as a single value, its declaration must also supply the functional
sentence under the chosen reading. No distinctness or coverage premise is needed here. -/
def valueCtor? (d : DeclarationRead text) (rs : List Spec.ReadingId) (f : KCore.Sym) : Option CtorSig :=
  d.lookupWhere? f fun decl => rs.contains .functionalAttr &&
    marker decl "constructor" && marker decl "functional"

private theorem lookupWhere?_some {d : DeclarationRead text} {f : KCore.Sym} {k : CtorSig}
    {p : Spec.SymDecl → Bool} :
    d.lookupWhere? f p = some k ↔
      ∃ decl, d.declaration? f = some decl ∧ p decl = true ∧ d.arity? f decl = some k := by
  cases hd : d.declaration? f with
  | none => simp [lookupWhere?, hd]
  | some decl => cases hp : p decl <;> simp [lookupWhere?, hd, hp]

private theorem declaration?_mem {d : DeclarationRead text} {f : KCore.Sym} {decl : Spec.SymDecl}
    (h : d.declaration? f = some decl) : decl ∈ Spec.symDecls text := by
  simp only [declaration?] at h
  split at h
  · cases h
  · exact List.mem_of_getElem? h

/-- No selected declaration binds a hook implementation, even at an active own number. -/
theorem hookOf?_none (d : DeclarationRead text) {decl : Spec.SymDecl} (h : decl ∈ Spec.symDecls text) :
    Spec.hookOf? decl = none := by
  have hh := Option.isNone_iff_eq_none.mp (List.all_eq_true.mp d.hookless decl h)
  cases hp : decl.params.isEmpty <;> simp [Spec.hookOf?, hp, hh, guard] <;> rfl

/-- t405's literal-tuple and SET.concat nilpotence sentences require a selected hook binding,
including when a reading uses the foreign or cell-collection reach. -/
theorem noHookSentences (d : DeclarationRead text) (reach : Spec.HookReach) (key : String)
    (φ : KoreAML.P) : ¬ Spec.hookSentences text reach key φ := by
  rintro ⟨decl, hd, hr, _⟩
  unfold Spec.hookReach? at hr
  rw [d.hookOf?_none hd] at hr
  cases hr

theorem lookupCtor?_iff {d : DeclarationRead text} {f : KCore.Sym} {k : CtorSig} :
    d.lookupCtor? f = some k ↔ ∃ decl, d.declaration? f = some decl ∧
      attr "constructor" ∈ decl.attrs ∧ d.arity? f decl = some k := by
  simp only [lookupCtor?, lookupWhere?_some, marker_iff]

theorem lookupFn?_iff {d : DeclarationRead text} {f : KCore.Sym} {k : CtorSig} :
    d.lookupFn? f = some k ↔ ∃ decl, d.declaration? f = some decl ∧
      Spec.hasFunctionBound decl = true ∧ d.arity? f decl = some k := lookupWhere?_some

theorem valueCtor?_iff {d : DeclarationRead text} {rs : List Spec.ReadingId}
    {f : KCore.Sym} {k : CtorSig} :
    d.valueCtor? rs f = some k ↔ ∃ decl, d.declaration? f = some decl ∧
      .functionalAttr ∈ rs ∧ attr "constructor" ∈ decl.attrs ∧ attr "functional" ∈ decl.attrs ∧
      d.arity? f decl = some k := by
  simp only [valueCtor?, lookupWhere?_some, Bool.and_eq_true, List.contains_iff_mem, marker_iff, and_assoc]

/-- A function lookup warrants the selected declaration's settled bound even with no readings. -/
theorem lookupFn?_bound {d : DeclarationRead text} {f : KCore.Sym} {k : CtorSig}
    (h : d.lookupFn? f = some k) (rs : List Spec.ReadingId) :
    ∃ decl, d.declaration? f = some decl ∧ d.arity? f decl = some k ∧
      d.valuePremises rs (Spec.readingItem text "kk:t244-eq-many-valued-no-functional"
        (Spec.functionBoundAxiom decl)).pat := by
  obtain ⟨decl, hd, hf, hk⟩ := lookupFn?_iff.mp h
  exact ⟨decl, hd, hk, .inr ⟨_, rfl, .inl (List.mem_map.mpr
    ⟨decl, List.mem_filter.mpr ⟨declaration?_mem hd, hf⟩, rfl⟩)⟩⟩

/-- A value constructor has the declared constructor signature and a translated one-value
sentence. The latter comes from t397 and is conditional on its selection. -/
theorem valueCtor?_functional {d : DeclarationRead text} {f : KCore.Sym} {k : CtorSig}
    {rs : List Spec.ReadingId} (h : d.valueCtor? rs f = some k) :
    d.lookupCtor? f = some k ∧ ∃ decl, d.declaration? f = some decl ∧ d.arity? f decl = some k ∧
      d.valuePremises rs (Spec.readingItem text Spec.ReadingId.functionalAttr.key
        (Spec.functionalAxiom decl)).pat := by
  obtain ⟨decl, hd, hr, hc, hf, hk⟩ := valueCtor?_iff.mp h
  have hasF : Spec.hasAttr decl.attrs "functional" := List.any_eq_true.mpr ⟨attr "functional", hf, rfl⟩
  exact ⟨lookupCtor?_iff.mpr ⟨decl, hd, hc, hk⟩, decl, hd, hk, .inr ⟨_, rfl, .inr (.inl
    ⟨hr, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨decl,
      List.mem_filter.mpr ⟨declaration?_mem hd, hasF⟩, rfl⟩, rfl⟩⟩)⟩⟩

theorem inactive_lookups {d : DeclarationRead text} {f : KCore.Sym}
    (h : f < nRegSyms + d.names.sorts.length) (rs : List Spec.ReadingId) :
    d.lookupCtor? f = none ∧ d.lookupFn? f = none ∧ d.valueCtor? rs f = none := by
  simp [lookupCtor?, lookupFn?, valueCtor?, lookupWhere?, declaration?, h]

mutual
  /-- Membership in the executable constructor fragment. Sort declarations provide no ground
  terms, and this fragment has no literal carriers, injections or collection laws. -/
  def valueSort? (d : DeclarationRead text) (rs : List Spec.ReadingId) : GroundTerm → Option Srt
    | .ctor f ts => do
      let k ← d.valueCtor? rs f
      if (← d.valueSorts? rs ts) == k.args then some k.result else none
    | _ => none
    termination_by structural t => t
  def valueSorts? (d : DeclarationRead text) (rs : List Spec.ReadingId) : List GroundTerm → Option (List Srt)
    | [] => some []
    | t :: ts => return (← d.valueSort? rs t) :: (← d.valueSorts? rs ts)
    termination_by structural ts => ts
end

theorem valueSort?_ctor_iff {d : DeclarationRead text} {rs : List Spec.ReadingId}
    {f : KCore.Sym} {ts : List GroundTerm} {s : Srt} :
    d.valueSort? rs (.ctor f ts) = some s ↔
      ∃ k, d.valueCtor? rs f = some k ∧ d.valueSorts? rs ts = some k.args ∧ k.result = s := by
  cases hk : d.valueCtor? rs f with
  | none => simp [valueSort?, hk]
  | some k =>
    cases hs : d.valueSorts? rs ts with
    | none => simp [valueSort?, hk, hs]
    | some ss => by_cases he : ss = k.args <;> simp [valueSort?, hk, hs, he]

/-- At every registered symbol slot, membership fails for every argument list in the
own-declaration fragment, independently of the readings. -/
theorem registered_ctor_not_value (d : DeclarationRead text) (slot : Fin regSymNames.length)
    (rs : List Spec.ReadingId) (ts : List GroundTerm) : d.valueSort? rs (.ctor slot.val ts) = none := by
  have lt : slot.val < nRegSyms + d.names.sorts.length :=
    Nat.lt_of_lt_of_le (by simpa only [Faithful.regSymNames_length] using slot.isLt) (Nat.le_add_right nRegSyms _)
  simp [valueSort?, (inactive_lookups (d := d) lt rs).2.2]

mutual
  private def groundApp? (names : DeclarationNames) : Kore.Pattern → Option GroundTerm
    | .app h [] ps => return .ctor (← names.symbol? h.ident.name) (← groundArgs? names ps)
    | _ => none
    termination_by structural p => p
  private def groundArgs? (names : DeclarationNames) : List Kore.Pattern → Option (List GroundTerm)
    | [] => some []
    | p :: ps => return (← groundApp? names p) :: (← groundArgs? names ps)
    termination_by structural ps => ps
end

/-- Resolve a closed application tree in the selected text and check executable membership.
The caller chooses the desired sort after reading the value. -/
def readValue? (d : DeclarationRead text) (rs : List Spec.ReadingId) (p : Kore.Pattern) :
    Option (GroundTerm × Srt) := do
  let v ← groundApp? d.names p
  return (v, ← d.valueSort? rs v)

theorem readValue?_sorted {d : DeclarationRead text} {rs : List Spec.ReadingId}
    {p : Kore.Pattern} {v : GroundTerm} {s : Srt} (h : d.readValue? rs p = some (v, s)) :
    d.valueSort? rs v = some s := by
  cases hv : groundApp? d.names p with
  | none => simp [readValue?, hv] at h
  | some w =>
    cases hs : d.valueSort? rs w <;> simp_all [readValue?]

end DeclarationRead

namespace ReadResult
variable {k : Kore.Definition}

/-- Constructor and function lookup at the public read boundary. A signature describes the
role only. Looking up a function does not supply an equation. -/
def lookupCtor? : ReadResult k → KCore.Sym → Option CtorSig
  | .declarations d => d.lookupCtor?
  | .configured d => lookupSig d.sem.ctorSigs

def lookupFn? : ReadResult k → KCore.Sym → Option CtorSig
  | .declarations d => d.lookupFn?
  | .configured d => fun f => (d.sem.lookupFn f).map Fn.sig

def valueCtor? (r : ReadResult k) (rs : List Spec.ReadingId) : KCore.Sym → Option CtorSig :=
  match r with
  | .declarations d => d.valueCtor? rs
  | .configured d => lookupSig d.sem.ctorSigs

def valueSort? (r : ReadResult k) (rs : List Spec.ReadingId) : GroundTerm → Option Srt :=
  match r with
  | .declarations d => d.valueSort? rs
  | .configured d => d.sem.sortOf

/-- Dispatch at a read head. A declaration read certifies the empty hook table
(`DeclarationRead.hookOf?_none`), so even a registered hook number gives outer `none`.
The configured dispatcher keeps its interpretation at silent points. -/
def hookRes? (r : ReadResult k) (f : KCore.Sym) (args : List GroundTerm) : Option (Option GroundTerm) :=
  match r with
  | .declarations _ => none
  | .configured d => d.sem.hookRes f args

/-- KSEQ membership consumes the two declarations independently. A sort or a reserved symbol
number alone cannot introduce the empty sequence or extend an existing sequence. -/
theorem valueSort?_dotk (r : ReadResult k) (rs : List Spec.ReadingId)
    (hd : r.valueCtor? rs dotk = some ⟨dotk, [], Srt.k⟩) :
    r.valueSort? rs (.ctor dotk []) = some Srt.k := by
  cases r with
  | declarations d => exact DeclarationRead.valueSort?_ctor_iff.mpr ⟨_, hd, rfl, rfl⟩
  | configured d => exact sortOf_ctor_intro ⟨_, hd, sortsOf_nil, rfl⟩

theorem valueSort?_kseq (r : ReadResult k) (rs : List Spec.ReadingId)
    (hk : r.valueCtor? rs kseq = some ⟨kseq, [Srt.kitem, Srt.k], Srt.k⟩)
    {x xs : GroundTerm} (hx : r.valueSort? rs x = some Srt.kitem)
    (hxs : r.valueSort? rs xs = some Srt.k) :
    r.valueSort? rs (.ctor kseq [x, xs]) = some Srt.k := by
  cases r with
  | declarations d =>
    change d.valueSort? rs x = _ at hx
    change d.valueSort? rs xs = _ at hxs
    exact DeclarationRead.valueSort?_ctor_iff.mpr ⟨_, hk, by simp [DeclarationRead.valueSorts?, hx, hxs], rfl⟩
  | configured d =>
    exact sortOf_ctor_intro ⟨_, hk, sortsOf_cons.mpr ⟨_, _, hx,
      sortsOf_cons.mpr ⟨_, _, hxs, sortsOf_nil, rfl⟩, rfl⟩, rfl⟩

end ReadResult
end KCore.Parse
