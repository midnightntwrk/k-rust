/-
  Part Decls of the tie (C14) on `f2-examples/e6-param-ffi.kompile.kore`, test/TieE6ParamFfi.lean: the sections
  `--split` puts here, in the tie's namespace. A test file imports no test file, so this one
  repeats the literals and the definitions and facts it reads. Written by
  `test/constructs/tiegen.py e6-param-ffi --decl-positions --split`; run from the package root:
  `lake env lean -j1 test/TieE6ParamFfiDecls.lean`.
-/
import KcoreSpec

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace KCore.TieE6ParamFfi

open KCore ML Faithful KoreAML

kore_term kore from "f2-examples/e6-param-ffi.kompile.kore"
definition_of defn from "f2-examples/e6-param-ffi.kompile.kore"
user_axioms U from "f2-examples/e6-param-ffi.kompile.kore" module "E6-PARAM-FFI"
user_axioms PreludeKseq from "f2-examples/e6-param-ffi.kompile.kore" module "KSEQ"

noncomputable abbrev c : Semantics := defn.sem
noncomputable abbrev cH (H : HookParams) : Semantics := c.withHooks H

/-- `p` holds from `a` on where it holds on the `n` members from `a` and from `a + n` on. -/
theorem tieAllE_range {α : Type} {l : List α} {p : α → Bool} {a n : Nat}
    (h : ((l.drop a).take n).all p = true) (ht : (l.drop (a + n)).all p = true) :
    (l.drop a).all p = true := by
  rw [← List.take_append_drop n (l.drop a), List.all_append, h, List.drop_drop, ht]; rfl

/-- `p` holds of the whole list where it holds from `0` on. -/
theorem tieAllE_whole {α : Type} {l : List α} {p : α → Bool} (h : (l.drop 0).all p = true) :
    l.all p = true := h

kernel_rfl sigItems_withHooks : ∀ (c : Semantics) (H : HookParams), sigItems (c.withHooks H) = sigItems c

/-- Γ has a symbol under the name `n`. -/
noncomputable def hasSym (n : String) : Bool := (kernelSyms c).any fun k => c.symName k.name == n

noncomputable def plainSorts : List SortDecl := kore.sortDecls.filter (·.params.isEmpty)
noncomputable def plainSyms : List SymbolDecl := kore.symbolDecls.filter fun sd => sd.params.isEmpty && hasSym sd.name
noncomputable def declItems : List Item := plainSorts.map sortConstantItem ++ plainSyms.map arityItem

/-- The item is one of `sigItems c`, pattern for pattern. -/
noncomputable def inSigItems (it : Item) : Bool := (sigItems c).any (·.pat == it.pat)

/-- The declarations of the text: sorts, sorts without parameters, symbols, symbols without
parameters that Γ has, symbols with parameters, symbols without parameters that Γ lacks. -/
theorem decl_counts :
    (kore.sortDecls.length, plainSorts.length, kore.symbolDecls.length, plainSyms.length,
      (kore.symbolDecls.filter fun sd => !sd.params.isEmpty).length,
      (kore.symbolDecls.filter fun sd => sd.params.isEmpty && !hasSym sd.name).length) = (21, 20, 234, 173, 12, 49) := by
  decide +kernel

/-- The position in `sigItems c` of each item of `declItems`, in its order. -/
def declPos : List Nat :=
  [1, 2, 32, 31, 21, 5, 4, 8, 22, 23, 3, 19, 6, 33, 18, 20, 24, 12, 7,
      11, 34, 35, 73, 94, 95, 96, 97, 72, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55,
      56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 98, 99, 100, 101,
      232, 160, 139, 150, 44, 40, 41, 42, 220, 219, 221, 233, 218, 163, 164, 167, 161, 144, 145,
      142, 155, 156, 151, 206, 204, 205, 117, 115, 231, 113, 196, 114, 116, 131, 123, 157, 214, 122,
      213, 112, 127, 138, 212, 111, 126, 137, 211, 125, 216, 130, 124, 215, 159, 141, 152, 222, 143,
      223, 133, 136, 105, 106, 118, 110, 165, 146, 119, 107, 108, 109, 140, 153, 128, 37, 134, 217,
      209, 170, 202, 200, 129, 71, 154, 80, 84, 85, 93, 82, 91, 92, 87, 88, 81, 74, 89,
      90, 76, 75, 79, 77, 78, 86, 83, 149, 230, 197, 36, 132, 168, 121, 226, 120, 45, 43,
      104, 198, 228, 227, 162, 148, 207, 210, 225, 208, 229, 203, 201, 135, 38, 158, 166, 147, 224,
      199, 39, 169]

theorem declPos_length : declPos.length = 193 := rfl

theorem decl_sizes : declItems.length = 193 := by decide +kernel

/-- The item is the one of `sigItems c` at the position: one comparison. -/
noncomputable def inSigItemsAt (it : Item) (p : Nat) : Bool := ((sigItems c)[p]?).any (·.pat == it.pat)

/-- An item with its position. -/
noncomputable def inSigItemsAtP (x : Item × Nat) : Bool := inSigItemsAt x.1 x.2

theorem inSigItemsAt_sound {it : Item} {p : Nat} (h : inSigItemsAt it p = true) : inSigItems it = true := by
  obtain ⟨x, hx, he⟩ := (Option.any_eq_true _ _).mp h
  unfold inSigItems
  exact List.any_eq_true.mpr ⟨x, List.mem_of_getElem? hx, he⟩

/-- `inSigItems` holds of each item where `inSigItemsAtP` holds of each item with its position. -/
theorem tieDeclPos_all {l : List Item} {ps : List Nat} (hl : l.length ≤ ps.length)
    (h : (l.zip ps).all inSigItemsAtP = true) : l.all inSigItems = true := by
  induction l generalizing ps with
  | nil => rfl
  | cons it l ih =>
    cases ps with
    | nil => exact absurd hl (by simp)
    | cons p ps =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h ⊢
      exact ⟨inSigItemsAt_sound h.1, ih (by simpa using hl) h.2⟩

theorem declsE_0 : (((declItems.zip declPos).drop 0).take 25).all inSigItemsAtP = true := by decide +kernel
theorem declsE_25 : (((declItems.zip declPos).drop 25).take 25).all inSigItemsAtP = true := by decide +kernel
theorem declsE_50 : (((declItems.zip declPos).drop 50).take 25).all inSigItemsAtP = true := by decide +kernel
theorem declsE_75 : (((declItems.zip declPos).drop 75).take 25).all inSigItemsAtP = true := by decide +kernel
theorem declsE_100 : (((declItems.zip declPos).drop 100).take 25).all inSigItemsAtP = true := by decide +kernel
theorem declsE_125 : (((declItems.zip declPos).drop 125).take 25).all inSigItemsAtP = true := by decide +kernel
theorem declsE_150 : (((declItems.zip declPos).drop 150).take 25).all inSigItemsAtP = true := by decide +kernel
theorem declsE_175 : ((declItems.zip declPos).drop 175).all inSigItemsAtP = true := by decide +kernel

theorem decls_in_sig : declItems.all inSigItems = true :=
  tieDeclPos_all (Nat.le_of_eq (decl_sizes.trans declPos_length.symm)) <|
    tieAllE_whole (p := inSigItemsAtP) <|
    tieAllE_range (a := 0) (n := 25) declsE_0 <|
    tieAllE_range (a := 25) (n := 25) declsE_25 <|
    tieAllE_range (a := 50) (n := 25) declsE_50 <|
    tieAllE_range (a := 75) (n := 25) declsE_75 <|
    tieAllE_range (a := 100) (n := 25) declsE_100 <|
    tieAllE_range (a := 125) (n := 25) declsE_125 <|
    tieAllE_range (a := 150) (n := 25) declsE_150 <|
    declsE_175

/-- **E for the declarations**: Γ entails the item of each declaration without sort parameters of
a symbol Γ has, for every H. -/
theorem decls_entailed (H : HookParams) : ∀ it ∈ declItems, Γ (cH H) ⊧ it.pat := by
  intro it hit M _ I hI
  have h1 : (sigItems c).any (·.pat == it.pat) = true := List.all_eq_true.mp decls_in_sig it hit
  obtain ⟨it', hit', he⟩ := List.any_eq_true.mp h1
  rw [← of_decide_eq_true he]
  exact sat_sigItem hI (by rw [sigItems_withHooks]; exact hit')

/-- The symbol declarations of the text with a K builtin file's `Source`, without a `hook`
attribute and without sort parameters, that Γ has, by name. -/
def builtinDeclNames : List String :=
  ["Lbl'Hash'ffiCall'LParUndsCommUndsCommUndsCommUndsCommUndsCommUndsRParUnds'FFI'Unds'Bytes'Unds'Bool'Unds'Int'Unds'List'Unds'List'Unds'Int'Unds'FFIType",
   "Lbl'Hash'ffi'Unds'complexdouble",
   "Lbl'Hash'ffi'Unds'complexfloat",
   "Lbl'Hash'ffi'Unds'complexlongdouble",
   "Lbl'Hash'ffi'Unds'double",
   "Lbl'Hash'ffi'Unds'float",
   "Lbl'Hash'ffi'Unds'longdouble",
   "Lbl'Hash'ffi'Unds'pointer",
   "Lbl'Hash'ffi'Unds'schar",
   "Lbl'Hash'ffi'Unds'sint",
   "Lbl'Hash'ffi'Unds'sint16",
   "Lbl'Hash'ffi'Unds'sint32",
   "Lbl'Hash'ffi'Unds'sint64",
   "Lbl'Hash'ffi'Unds'sint8",
   "Lbl'Hash'ffi'Unds'slong",
   "Lbl'Hash'ffi'Unds'sshort",
   "Lbl'Hash'ffi'Unds'struct",
   "Lbl'Hash'ffi'Unds'uchar",
   "Lbl'Hash'ffi'Unds'uint",
   "Lbl'Hash'ffi'Unds'uint16",
   "Lbl'Hash'ffi'Unds'uint32",
   "Lbl'Hash'ffi'Unds'uint64",
   "Lbl'Hash'ffi'Unds'uint8",
   "Lbl'Hash'ffi'Unds'ulong",
   "Lbl'Hash'ffi'Unds'ushort",
   "Lbl'Hash'ffi'Unds'void",
   "Lbl'-LT-'k'-GT-'",
   "LblBool2String'LParUndsRParUnds'STRING-COMMON'Unds'String'Unds'Bool",
   "LblString2Bool'LParUndsRParUnds'STRING-COMMON'Unds'Bool'Unds'String",
   "LblbigEndianBytes",
   "LblfreshInt'LParUndsRParUnds'INT'Unds'Int'Unds'Int",
   "LbllittleEndianBytes",
   "LblsignedBytes",
   "LblunsignedBytes"]

/-- Each names a symbol of Γ. -/
theorem builtinDeclNames_has : builtinDeclNames.all hasSym = true := by decide +kernel

/-- **E for the symbol declarations named in `builtinDeclNames`**: Γ entails the G-arity item
of each such declaration without sort parameters, for every H. -/
theorem builtin_decls_entailed (H : HookParams) :
    ∀ sd ∈ kore.symbolDecls, sd.params = [] → sd.name ∈ builtinDeclNames → Γ (cH H) ⊧ (arityItem sd).pat :=
  fun sd hsd hp hn => decls_entailed H _ (List.mem_append_right _ (List.mem_map_of_mem
    (List.mem_filter.mpr ⟨hsd, by
      simp only [hp, List.isEmpty_nil, Bool.true_and]; exact List.all_eq_true.mp builtinDeclNames_has _ hn⟩)))

end KCore.TieE6ParamFfi

#check @KCore.TieE6ParamFfi.decls_entailed
#check @KCore.TieE6ParamFfi.builtin_decls_entailed
#print axioms KCore.TieE6ParamFfi.decls_entailed
#print axioms KCore.TieE6ParamFfi.builtin_decls_entailed
