import KcoreSpec.ReadSingleton
import KcoreSpec.NameCodes
import KcoreSpec.SubjectReduction

/-! Executable constructor values and local integer literals.
The two attribute readings are parameters. A function marker supplies a result bound.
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

/-- An active own symbol in a hookless text has no registry implementation. -/
theorem hookOf?_none (hookless : declarationsHookless text = true) {decl : Spec.SymDecl} (h : decl ∈ Spec.symDecls text) :
    Spec.hookOf? decl = none := by
  have hh := Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hookless decl h)
  cases hp : decl.params.isEmpty <;> simp [Spec.hookOf?, hp, hh, guard] <;> rfl

/-- t405's literal-tuple and SET.concat nilpotence sentences require a selected hook binding,
including when a reading uses the foreign or cell-collection reach. -/
theorem noHookSentences (hookless : declarationsHookless text = true) (reach : Spec.HookReach) (key : String)
    (φ : KoreAML.P) : ¬ Spec.hookSentences text reach key φ := by
  rintro ⟨decl, hd, hr, _⟩
  unfold Spec.hookReach? at hr
  rw [hookOf?_none hookless hd] at hr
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
  exact ⟨decl, hd, hk, .inr (.inl ⟨_, rfl, .inl (List.mem_map.mpr
    ⟨decl, List.mem_filter.mpr ⟨declaration?_mem hd, hf⟩, rfl⟩)⟩)⟩

/-- A value constructor has the declared constructor signature and a translated one-value
sentence. The latter comes from t397 and is conditional on its selection. -/
theorem valueCtor?_functional {d : DeclarationRead text} {f : KCore.Sym} {k : CtorSig}
    {rs : List Spec.ReadingId} (h : d.valueCtor? rs f = some k) :
    d.lookupCtor? f = some k ∧ ∃ decl, d.declaration? f = some decl ∧ d.arity? f decl = some k ∧
      d.valuePremises rs (Spec.readingItem text Spec.ReadingId.functionalAttr.key
        (Spec.functionalAxiom decl)).pat := by
  obtain ⟨decl, hd, hr, hc, hf, hk⟩ := valueCtor?_iff.mp h
  have hasF : Spec.hasAttr decl.attrs "functional" := List.any_eq_true.mpr ⟨attr "functional", hf, rfl⟩
  exact ⟨lookupCtor?_iff.mpr ⟨decl, hd, hc, hk⟩, decl, hd, hk, .inr (.inl ⟨_, rfl, .inr (.inl
    ⟨hr, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨decl,
      List.mem_filter.mpr ⟨declaration?_mem hd, hasF⟩, rfl⟩, rfl⟩⟩)⟩)⟩

theorem inactive_lookups {d : DeclarationRead text} {f : KCore.Sym}
    (h : f < nRegSyms + d.names.sorts.length) (rs : List Spec.ReadingId) :
    d.lookupCtor? f = none ∧ d.lookupFn? f = none ∧ d.valueCtor? rs f = none := by
  simp [lookupCtor?, lookupFn?, valueCtor?, lookupWhere?, declaration?, h]

mutual
  /-- Membership at a constructor or at a locally declared integer carrier. -/
  def valueSort? (d : DeclarationRead text) (rs : List Spec.ReadingId) : GroundTerm → Option Srt
    | .ctor f ts => do
      let k ← d.valueCtor? rs f
      if (← d.valueSorts? rs ts) == k.args then some k.result else none
    | .dv s (.int _) => if (d.names.intCarriers text).contains s then some s else none
    | _ => none
    termination_by structural t => t
  def valueSorts? (d : DeclarationRead text) (rs : List Spec.ReadingId) : List GroundTerm → Option (List Srt)
    | [] => some []
    | t :: ts => return (← d.valueSort? rs t) :: (← d.valueSorts? rs ts)
    termination_by structural ts => ts
end

/-- Even when a declared sort has the registry spelling, literal membership can use
only its own number. Changing the value at the reserved Int slot supplies no local literal. -/
theorem valueSort?_int_below (d : DeclarationRead text) (rs : List Spec.ReadingId)
    {s : Srt} (below : s < nRegSorts) (i : Int) : d.valueSort? rs (.dv s (.int i)) = none := by
  have off : s ∉ d.names.intCarriers text := by
    intro member
    obtain ⟨S, _, hs⟩ := List.mem_filterMap.mp member
    cases S with
    | var => cases hs
    | ctor h ss =>
      cases ss with
      | cons => cases hs
      | nil => exact (Nat.not_le_of_gt below) (d.names.own_numbers.1 h.ident.name s hs)
  simp [valueSort?, off]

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

/-- The evidence for decoding one spelling, including the original sort declaration. -/
structure IntLiteral (d : DeclarationRead text) (S : Kore.KSort) (raw : String) where
  sort : Srt
  value : Int
  number : d.names.groundSort? S = some sort
  carrier : S ∈ Spec.intSorts text
  spelled : Spec.intTok? raw = some value

def intLiteral? (d : DeclarationRead text) (S : Kore.KSort) (raw : String) : Option (IntLiteral d S raw) := do
  let ⟨s, hs⟩ ← (d.names.groundSort? S).attach
  let ⟨i, hi⟩ ← (Spec.intTok? raw).attach
  if h : (Spec.intSorts text).any (fun T => decide (T = S)) then
    return ⟨s, i, hs, by
      obtain ⟨T, mem, eq⟩ := List.any_eq_true.mp h
      exact of_decide_eq_true eq ▸ mem, hi⟩
  else none

theorem IntLiteral.one {d : DeclarationRead text} {S raw} (lit : IntLiteral d S raw) :
    Spec.dvIntSentences text (Spec.readingItem text "kk:t405-hook-attribute" (Spec.dvOneAx S raw)).pat :=
  ⟨S, lit.carrier, raw, raw, lit.value, lit.value, lit.spelled, lit.spelled, .inl rfl⟩

theorem IntLiteral.same {d : DeclarationRead text} {S raw other} (lit : IntLiteral d S raw)
    (spelling : Spec.intTok? other = some lit.value) (different : raw ≠ other) :
    Spec.dvIntSentences text (Spec.readingItem text "kk:t405-hook-attribute" (Spec.dvSameAx S raw other)).pat :=
  ⟨S, lit.carrier, raw, other, lit.value, lit.value, lit.spelled, spelling, .inr (.inr ⟨rfl, different, rfl⟩)⟩

mutual
  private def groundApp? (d : DeclarationRead text) : Kore.Pattern → Option GroundTerm
    | .app h [] ps => return .ctor (← d.names.symbol? h.ident.name) (← groundArgs? d ps)
    | .dv S raw => do
      let lit ← d.intLiteral? S raw
      return .dv lit.sort (.int lit.value)
    | _ => none
    termination_by structural p => p
  private def groundArgs? (d : DeclarationRead text) : List Kore.Pattern → Option (List GroundTerm)
    | [] => some []
    | p :: ps => return (← groundApp? d p) :: (← groundArgs? d ps)
    termination_by structural ps => ps
end

/-- Resolve a closed application tree in the selected text and check executable membership.
The caller chooses the desired sort after reading the value. -/
def readValue? (d : DeclarationRead text) (rs : List Spec.ReadingId) (p : Kore.Pattern) :
    Option (GroundTerm × Srt) := do
  let v ← groundApp? d p
  return (v, ← d.valueSort? rs v)

theorem readValue?_sorted {d : DeclarationRead text} {rs : List Spec.ReadingId}
    {p : Kore.Pattern} {v : GroundTerm} {s : Srt} (h : d.readValue? rs p = some (v, s)) :
    d.valueSort? rs v = some s := by
  cases hv : groundApp? d p with
  | none => simp [readValue?, hv] at h
  | some w =>
    cases hs : d.valueSort? rs w <;> simp_all [readValue?]

/-- The graph equation returned with a local INT.add answer. Both operands and the
result are literals at the sorts in the local declaration. -/
def addEquation (decl : Spec.SymDecl) (x y z : Int) : Kore.Axiom :=
  let lhs := Spec.app0 decl.name ((decl.args.zip [Lit.int x, .int y]).map fun (s, l) => .dv s l.text)
  ⟨[Spec.sortR], .equals decl.result (.var Spec.sortR) lhs (.dv decl.result (Lit.int z).text), []⟩

/-- Each successful dispatch retains the exact graph sentence, with the declaration and
local argument/result numbers that its application uses. -/
structure AddResult (d : DeclarationRead text) (f : KCore.Sym) (args : List GroundTerm) where
  decl : Spec.SymDecl
  sig : CtorSig
  x : Int
  y : Int
  z : Int
  atHead : d.declaration? f = some decl
  binding : d.names.intAddSig? text decl = some sig
  operands : args = (sig.args.zip [Lit.int x, .int y]).map fun (s, l) => .dv s l
  graph : d.localDomain (Spec.readingItem text "kk:t405-hook-attribute" (addEquation decl x y z)).pat

def addResult? (d : DeclarationRead text) (f : KCore.Sym) (args : List GroundTerm) :
    Option (AddResult d f args) := do
  let ⟨decl, hd⟩ ← (d.declaration? f).attach
  let ⟨sig, hs⟩ ← (d.names.intAddSig? text decl).attach
  match ha : args with
  | [.dv a (.int x), .dv b (.int y)] =>
    let z := x + y
    let ax := addEquation decl x y z
    let item := Spec.readingItem text "kk:t405-hook-attribute" ax
    if ok : sig.args = [a, b] ∧ Spec.hookReach? text decl = some .spec ∧
        Spec.hookLitAxiom? decl [.int x, .int y] = some ax ∧ (psyms item.pat).all d.names.active then
      return ⟨decl, sig, x, y, z, hd, hs, by simp [ok.1, ha],
        ok.2.2.2, .inl ⟨f, decl, hd, by simp [hs], ok.2.1, [.int x, .int y], ax, ok.2.2.1, rfl⟩⟩
    else none
  | _ => none

theorem addResult?_below {d : DeclarationRead text} {f : KCore.Sym}
    (h : f < nRegSyms + d.names.sorts.length) (args : List GroundTerm) :
    d.addResult? f args = none := by
  cases d.addResult? f args with
  | none => rfl
  | some answer =>
    have atHead := answer.atHead
    simp [declaration?, h] at atHead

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

/-- A local dispatch returns a literal at its own result sort, certified by the selected graph. -/
def hookRes? (r : ReadResult k) (f : KCore.Sym) (args : List GroundTerm) : Option (Option GroundTerm) :=
  match r with
  | .declarations d => (d.addResult? f args).map fun r => some (.dv r.sig.result (.int r.z))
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
