import KcoreSpec.LazySound
import KcoreSpec.FaithfulCollPat

set_option autoImplicit false

namespace KCore.RegistryIte

open ML Faithful

/-- The argument and result sorts of a KEQUAL.ite instance at carrier `s`. -/
def signature (f : Sym) (s : Srt) : CtorSig := ⟨f, [Srt.bool, s, s], s⟩

/-- The interpretation of KEQUAL.ite in a carrier, including a carrier with no elements. -/
def select {α : Type _} (b : Bool) (x y : α) : α := if b then x else y

@[simp] theorem select_true {α : Type _} (x y : α) : select true x y = x := rfl
@[simp] theorem select_false {α : Type _} (x y : α) : select false x y = y := rfl

/-- Selecting a branch commutes with the embedding of its carrier in any extension. -/
theorem map_select {α β : Type _} (f : α → β) (b : Bool) (x y : α) :
    f (select b x y) = select b (f x) (f y) := by cases b <;> rfl

/-- An instance ties the kernel symbol to the registry implementation, to its arity, and to
the same sort argument in the application written to matching logic. -/
structure Instance (c : Semantics) (p : ParamSig) (head : String) (s : Srt) : Prop where
  lookup : c.lookupParam p.sig.name = some p
  impl : p.impl = some kIte
  arity : p.sig = signature p.sig.name s
  written : instDecode? (c.symName p.sig.name) = some (head, [c.sortName s])

variable {c : Semantics} {p : ParamSig} {head : String} {s : Srt}

/-- At each sort, the kernel's implementation computes the carrier operation. -/
theorem Instance.value (h : Instance c p head s) (b : Bool) (x y : Value c s) :
    c.paramVal p.sig.name [bool b, x.val, y.val] = some (select b x y).val := by
  have hr := congrArg CtorSig.result h.arity
  change p.sig.result = s at hr
  cases b <;> apply paramVal_ite h.lookup h.impl <;> rw [hr]
  · exact y.property
  · exact x.property

/-- The matching-logic graph of the instance at every pair of values, including user-sort values.
The head receives the carrier sort before it receives the condition and the two branches. -/
theorem Instance.graph (h : Instance c p head s) (b : Bool) (x y : Value c s) :
    ΓDomains c (KoreAML.den (.app ⟨⟨head⟩⟩ [KoreAML.srt (c.sortName s)]
        (GroundTerm.koreList c [bool b, x.val, y.val])) ≡ den c (select b x y).val) := by
  refine .inr (.inl ⟨p, [bool b, x.val, y.val], lookupParam_mem h.lookup, ?_, ?_⟩)
  · rw [h.arity]
    exact sortsOf_eq_cons.mpr ⟨sortOf_bool _, sortsOf_eq_cons.mpr ⟨x.property,
      sortsOf_eq_cons.mpr ⟨y.property, rfl⟩⟩⟩
  · rw [symApp_inst h.written, h.value]
    rfl

/-- The arity and value graph of the registry instance at one carrier. -/
inductive Item (c : Semantics) (head : String) (s : Srt) : KoreAML.P → Prop where
  | arity {p : ParamSig} (h : Instance c p head s) : Item c head s (symArityItem c p.sig).pat
  | graph {p : ParamSig} (h : Instance c p head s) (b : Bool) (x y : Value c s) :
    Item c head s (KoreAML.den (.app ⟨⟨head⟩⟩ [KoreAML.srt (c.sortName s)]
      (GroundTerm.koreList c [bool b, x.val, y.val])) ≡ den c (select b x y).val)

/-- Both kinds of instance item are premises of the kernel theory. -/
theorem Item.premise {φ : KoreAML.P} (h : Item c head s φ) : ΓSig c φ ∨ ΓDomains c φ := by
  cases h with
  | arity h =>
    left
    refine .inl (.inl ⟨_, ?_, rfl⟩)
    have hk := kernel_param (lookupParam_mem h.lookup)
    simp only [sigItems, List.mem_append, List.mem_map]
    exact .inl (.inr ⟨_, hk, rfl⟩)
  | graph h b x y => exact .inr (h.graph b x y)

end KCore.RegistryIte
