import KcoreSpec.Kore.SelectedScope
import KcoreSpec.Parse
import KcoreSpec.RegistryOwn

/-! The configuration-free signature of a selected KORE module.
A plain symbol declaration contributes its arity. Its denotation in a model can be a set. -/

set_option autoImplicit false

namespace KCore.Parse

open KoreAML ML

/-- Name lookup cannot return either kind of reserved number in the own-declaration fragment. -/
theorem DeclarationNames.own_numbers (n : DeclarationNames) :
    (∀ s i, n.sort? s = some i → nRegSorts ≤ i) ∧
    (∀ f i, n.symbol? f = some i → nRegSyms + n.sorts.length ≤ i) := by
  constructor <;> intro name i h
  · obtain ⟨j, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Nat.le_add_right _ _
  · obtain ⟨j, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Nat.le_add_right _ _

/-- Sort and symbol heads resolve against declarations. Logical pattern forms can occur in
a written sentence. Integer membership and the graph at a literal tuple require local domain evidence. -/
def DeclarationNames.active (n : DeclarationNames) : KoreAML.Sym → Bool
  | .sort s => (n.sort? s).isSome
  | .symbol f => (n.symbol? f).isSome
  | .defined | .inh | .sortSort | .ceil | .next | .dv _ => true
  | _ => false

/-- A position in one of the two registered tables. Looking up its spelling supplies no arity,
value or equation. -/
inductive RegisteredSlot where
  | sort (i : Fin regSortNames.length)
  | symbol (i : Fin regSymNames.length)

def RegisteredSlot.head : RegisteredSlot → KoreAML.Sym
  | .sort i => .sort ("Sort" ++ regSortNames[i])
  | .symbol i => .symbol regSymNames[i]

/-- Check the vocabulary of the actual AML premises. The reader checks every item, including
logical signature items with a reference to each declared sort. -/
def declarationsInScope (names : DeclarationNames) (items : List Item) : Bool :=
  items.all fun it => (psyms it.pat).all names.active

/-- Check the support of the settled function bounds and both available attribute readings.
Checking support does not select a reading. -/
def declarationLawItems (text : Kore.Definition) : List Item :=
  Spec.functionBoundItems text ++ Spec.readings text .functionalAttr ++ Spec.readings text .ctorNoConfusion

/-- The hookless specialization of the scoped reader. -/
def declarationsHookless (text : Kore.Definition) : Bool :=
  (Spec.symDecls text).all fun decl => (Spec.hookAttr? decl.attrs).isNone

/-- Settled rule sentences (positive axiom indices). The empty-step checker separately
certifies the closure. Keeping the source index excludes the synthetic closure rows. -/
def declarationRuleItems (text : Kore.Definition) : List Item :=
  ((Spec.stepSpec text).filter (·.1 != 0)).map fun (i, ax) =>
    Spec.axiomItem text ⟨i, "kk:t02-step-successors", ax⟩

def declarationItems (text : Kore.Definition) : List Item :=
  Spec.specSentences text ++ declarationRuleItems text

/-- The signature theory on precisely this text. A successful reader certifies the *whole*
signature. A premise with an out-of-scope reference would refuse the read. -/
structure DeclarationRead (text : Kore.Definition) where
  names : DeclarationNames
  items : List Item
  names_eq : names = .ofText text
  items_eq : items = declarationItems text
  inScope : declarationsInScope names items = true
  lawsInScope : declarationsInScope names (declarationLawItems text) = true

namespace DeclarationRead

variable {text : Kore.Definition}

/-- The declaration at an own number, with the attributes as written. -/
def declaration? (d : DeclarationRead text) (f : KCore.Sym) : Option Spec.SymDecl :=
  let base := nRegSyms + d.names.sorts.length
  if f < base then none else (Spec.symDecls text)[f - base]?

/-- Both the argument and result sorts must resolve in the selected declarations. -/
def arity? (d : DeclarationRead text) (f : KCore.Sym) (decl : Spec.SymDecl) : Option CtorSig :=
  d.names.arity? f decl

/-- An injection instance has its written unary arity at both supplied local sorts.
A pair in the subsort relation is no premise of this signature. -/
def injectionSig? (d : DeclarationRead text) (f : KCore.Sym) (src dst : Kore.KSort) : Option CtorSig := do
  let decl ← d.declaration? f
  guard (localInjection decl && Spec.injName? text == some decl.name)
  return ⟨f, [← d.names.groundSort? src], ← d.names.groundSort? dst⟩

theorem declaration?_mem {d : DeclarationRead text} {f : KCore.Sym} {decl : Spec.SymDecl}
    (h : d.declaration? f = some decl) : decl ∈ Spec.symDecls text := by
  simp only [declaration?] at h
  split at h
  · cases h
  · exact List.mem_of_getElem? h

theorem injectionSig?_declared {d : DeclarationRead text} {f : KCore.Sym} {src dst k}
    (h : d.injectionSig? f src dst = some k) :
    ∃ decl ∈ Spec.symDecls text, d.declaration? f = some decl ∧ localInjection decl = true ∧
      Spec.injName? text = some decl.name := by
  cases hd : d.declaration? f with
  | none => simp [injectionSig?, hd] at h
  | some decl =>
    by_cases key : localInjection decl = true ∧ Spec.injName? text = some decl.name
    · exact ⟨decl, declaration?_mem hd, rfl, key⟩
    · simp [injectionSig?, hd, key, guard] at h
      cases h

/-- The declared arity carries no constructor or functionality premise. -/
def signature? (d : DeclarationRead text) (f : KCore.Sym) : Option CtorSig :=
  (d.declaration? f).bind (d.arity? f)

/-- Neither a registered slot nor a reserved predicate slot yields a symbol signature. -/
theorem signature?_below {d : DeclarationRead text} {f : KCore.Sym}
    (h : f < nRegSyms + d.names.sorts.length) : d.signature? f = none := by
  simp [signature?, declaration?, h]

/-- The selected signature, written axioms and settled rules, including AML definedness at every variable. -/
def Γ (d : DeclarationRead text) : Premises KoreAML.Sym := itemsPremises d.items

/-- A hook graph instance records the selected declaration, the own-parameter signature
check and the t405 sentence at this tuple. Literal facts carry the sort hook in intSorts. -/
def localDomain (d : DeclarationRead text) (φ : P) : Prop :=
  (psyms φ).all d.names.active = true ∧
    ((∃ f decl, d.declaration? f = some decl ∧ (d.names.intAddSig? text decl).isSome = true ∧
        Spec.hookReach? text decl = some .spec ∧ ∃ ls ax, Spec.hookLitAxiom? decl ls = some ax ∧
        φ = (Spec.readingItem text "kk:t405-hook-attribute" ax).pat) ∨ Spec.dvIntSentences text φ)

theorem localDomain_stated (d : DeclarationRead text) {φ : P} (h : d.localDomain φ) :
    Spec.specFull text φ := by
  apply Or.inr ∘ Or.inl
  rcases h.2 with ⟨_, decl, hd, _, reach, ls, ax, atLit, rfl⟩ | lit
  · exact .inl ⟨decl, declaration?_mem hd, reach, .inl ⟨rfl, ls, ax, atLit, rfl⟩⟩
  · exact .inr (.inl lit)

/-- The written theory, local domain facts, settled function bounds and the selected attribute readings. -/
def valuePremises (d : DeclarationRead text) (rs : List Spec.ReadingId) : Premises KoreAML.Sym := fun φ =>
  d.Γ φ ∨ (∃ it : Item, it.pat = φ ∧
    (it ∈ Spec.functionBoundItems text ∨
     (.functionalAttr ∈ rs ∧ it ∈ Spec.readings text .functionalAttr) ∨
     (.ctorNoConfusion ∈ rs ∧ it ∈ Spec.readings text .ctorNoConfusion))) ∨ d.localDomain φ

/-- Every premise comes from the selected text's settled theory. -/
theorem stated (d : DeclarationRead text) {φ : KoreAML.P} (h : d.Γ φ) : Spec.specFull text φ := by
  rcases h with ⟨it, hit, eq⟩ | hdef
  · rw [d.items_eq] at hit
    apply Or.inl ∘ Or.inl
    refine ⟨it, ?_, eq⟩
    rcases List.mem_append.mp hit with written | rule
    · exact List.mem_append_left _ written
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp rule
      exact List.mem_append_right _ (by
        simp only [Spec.convSentences, List.mem_append]
        exact .inl (.inl (.inl (.inl (.inl (.inl (List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩)))))))
  · exact .inl (.inr hdef)

theorem valuePremises_stated (d : DeclarationRead text) {rs : List Spec.ReadingId} {φ : KoreAML.P}
    (h : d.valuePremises rs φ) : Spec.specFull text φ ∨ Spec.readingsFull text rs [] [] φ := by
  rcases h with h | ⟨it, rfl, h⟩ | dom
  · exact .inl (d.stated h)
  · rcases h with hb | ⟨hr, hit⟩ | ⟨hr, hit⟩
    · exact .inl (.inr (.inr (.inr (.inr ⟨it, hb, rfl⟩))))
    · exact .inr (.inl (.inl ⟨_, hr, .inl (.inl ⟨it, hit, rfl⟩)⟩))
    · exact .inr (.inl (.inl ⟨_, hr, .inl (.inl ⟨it, hit, rfl⟩)⟩))
  · exact .inl (d.localDomain_stated dom)

/-- Every occurrence in a premise is logical or resolves against a declaration in this scope. -/
theorem active_of_mem (d : DeclarationRead text) {φ : KoreAML.P} (h : d.Γ φ)
    {σ : KoreAML.Sym} (occurs : σ ∈ psyms φ) : (DeclarationNames.ofText text).active σ = true := by
  rcases h with ⟨it, hit, rfl⟩ | ⟨x, rfl⟩
  · rw [← d.names_eq]
    exact List.all_eq_true.mp (List.all_eq_true.mp d.inScope it hit) σ occurs
  · change σ ∈ [KoreAML.Sym.defined] at occurs
    obtain rfl := List.mem_singleton.mp occurs
    rfl

/-- An inactive registered slot occurs in no premise, including those for the sorts' domains.
The premise is the reader's Γ and the slot carries its actual registered number. -/
theorem inactive_slot_absent (d : DeclarationRead text) (slot : RegisteredSlot)
    (off : (DeclarationNames.ofText text).active slot.head = false) {φ : KoreAML.P}
    (h : d.Γ φ) : slot.head ∉ psyms φ := by
  intro occurs
  have := d.active_of_mem h occurs
  simp [off] at this

end DeclarationRead
end KCore.Parse
