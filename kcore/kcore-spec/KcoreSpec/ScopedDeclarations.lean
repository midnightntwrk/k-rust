import KcoreSpec.Kore.SelectedScope
import KcoreSpec.Parse
import KcoreSpec.RegistryOwn

/-! The configuration-free signature of a selected KORE module.
A plain symbol declaration contributes its arity. Its denotation in a model can be a set. -/

set_option autoImplicit false

namespace KCore.Parse

open KoreAML ML

/-- Names in declaration order, with their KORE spelling (including any leading `Sort`). -/
structure DeclarationNames where
  sorts : List String
  symbols : List String
  deriving Repr

def DeclarationNames.ofText (text : Kore.Definition) : DeclarationNames :=
  ⟨text.sortDecls.map (·.name), text.symbolDecls.map (·.name)⟩

/-- Each own sort reserves its usual predicate number even when no predicate is declared. -/
def DeclarationNames.sort? (n : DeclarationNames) (s : String) : Option Srt :=
  (n.sorts.idxOf? s).map (nRegSorts + ·)

def DeclarationNames.symbol? (n : DeclarationNames) (f : String) : Option KCore.Sym :=
  (n.symbols.idxOf? f).map (nRegSyms + n.sorts.length + ·)

/-- Name lookup cannot return either kind of reserved number in the own-declaration fragment. -/
theorem DeclarationNames.own_numbers (n : DeclarationNames) :
    (∀ s i, n.sort? s = some i → nRegSorts ≤ i) ∧
    (∀ f i, n.symbol? f = some i → nRegSyms + n.sorts.length ≤ i) := by
  constructor <;> intro name i h
  · obtain ⟨j, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Nat.le_add_right _ _
  · obtain ⟨j, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Nat.le_add_right _ _

/-- The logical symbols of the declaration translation and the names resolved by the scan. -/
def DeclarationNames.active (n : DeclarationNames) : KoreAML.Sym → Bool
  | .sort s => (n.sort? s).isSome
  | .symbol f => (n.symbol? f).isSome
  | .defined | .inh | .sortSort | .ceil => true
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

/-- The signature theory on precisely this text. A successful reader certifies the *whole*
signature. A premise with an out-of-scope reference would refuse the read. -/
structure DeclarationRead (text : Kore.Definition) where
  names : DeclarationNames
  items : List Item
  names_eq : names = .ofText text
  items_eq : items = (Theory.ofDefinition text).signature
  inScope : declarationsInScope names items = true

namespace DeclarationRead

variable {text : Kore.Definition}

/-- The arity of a numbered, monomorphic symbol. Both its argument sorts and its result sort
must resolve in the selected declarations. `CtorSig` records the arity only. -/
def signature? (d : DeclarationRead text) (f : KCore.Sym) : Option CtorSig :=
  let base := nRegSyms + d.names.sorts.length
  if f < base then none else do
    let decl ← text.symbolDecls[f - base]?
    let sortId := fun (s : Kore.KSort) => match s with
      | .ctor h [] => d.names.sort? h.ident.name
      | _ => none
    return ⟨f, ← decl.args.mapM sortId, ← sortId decl.result⟩

/-- Neither a registered slot nor a reserved predicate slot yields a symbol signature. -/
theorem signature?_below {d : DeclarationRead text} {f : KCore.Sym}
    (h : f < nRegSyms + d.names.sorts.length) : d.signature? f = none := by
  simp only [signature?, h, ite_true]

/-- The premises supplied by plain declarations, including AML definedness at every variable. -/
def Γ (d : DeclarationRead text) : Premises KoreAML.Sym := itemsPremises d.items

/-- Every premise comes from the selected text's settled theory. -/
theorem stated (d : DeclarationRead text) {φ : KoreAML.P} (h : d.Γ φ) : Spec.specFull text φ := by
  rcases h with ⟨it, hit, eq⟩ | hdef
  · rw [d.items_eq] at hit
    exact .inl (.inl ⟨it, List.mem_append_left _ (List.mem_append_left _ hit), eq⟩)
  · exact .inl (.inr hdef)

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
