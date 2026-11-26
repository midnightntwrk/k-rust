import KcoreSpec.CellModel
import KcoreSpec.CoreDecide
import KcoreSpec.FaithfulStep

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace WitnessedOpenAssoc
open KCore KCore.Faithful KCore.Faithful.Model KCore.CellCollection ML

def C := nRegSorts
def Y := nRegSorts + 1
def S := nRegSorts + 2
def cell := nRegSyms + 3
def z := GroundTerm.ctor (cell + 1) []
def u := GroundTerm.ctor (cell + 2) []
def wrap := cell + 6
def op := cell + 7
def bad := GroundTerm.ctor wrap [.inj C Y (.ctor cell [])]
def bit (v : GroundTerm) := v != z
def rep (b : Bool) := if b then bad else z
def mul (x y : GroundTerm) := rep (xor (bit x) (bit y))
def opSig : ParamSig := { sig := ⟨op,[S,S],S⟩, raw := true, assoc := true }
def k : CollSig := ⟨Y,.set,C,none,cell+3,cell+4,cell+5⟩
def row : Row := ⟨C,Y,k.elem,none⟩
def es := [row]
def c : Semantics :=
  { lib := {sortsBelowKItem := [Srt.int, Srt.bool], ctors := [⟨kconfigValue,[Srt.k],Srt.kitem⟩]}
    sortNames := ["Cell","Collection","Scalar"]
    symNames := ["LblisCell","LblisCollection","LblisScalar","cell","zero","one",
      "unit","elem","concat","wrap","mul"]
    userSorts := [C,Y,S], userSubsorts := [(C,Y)], pgmSort := C, rules := [], fns := []
    ctors := [⟨cell,[],C⟩, ⟨cell+1,[],S⟩, ⟨cell+2,[],S⟩], colls := [k]
    params := [{ sig := ⟨k.unit,[],Y⟩, impl := some (builtinColl .set).unit },
      { sig := ⟨k.elem,[C],Y⟩, impl := some (builtinColl .set).elem },
      { sig := ⟨k.concat,[Y,Y],Y⟩, impl := some (builtinColl .set).concat },
      { sig := ⟨wrap,[Y],S⟩, raw := true }, opSig]
    hooks := ⟨fun f vs => if f = op then match vs with
      | [x,y] => some (mul x y)
      | _ => none
      else none⟩ }

theorem admitted : Admitted c es := by
  constructor
  · decide +kernel
  · decide +kernel
  · intro e he
    obtain rfl : e = row := List.mem_singleton.mp he
    decide +kernel
  · intro e he
    obtain rfl : e = row := List.mem_singleton.mp he
    decide +kernel

theorem modelHyp : Witnessed.HypModelCore c es := by
  have sorted : c.sortedOKClEx = true := by decide +kernel
  have sr : c.srReady = true := by decide +kernel
  have names : NamesNumbered c := namesNumbered_spec (by decide_namesNumbered)
  have ov : OvlOK c := OvlOK.of_nil rfl (by decide +kernel)
  refine ⟨⟨sorted,sr,names,fnDet_of_agree (fun _ h => nomatch h) (fun _ h => nomatch h)⟩,
    ⟨sorted,sr,names,admitted.generators,?_,?_,?_,?_,ov⟩,
    namesApartK_of_fast (by decide +kernel),?_,?_,?_,?_,?_,?_,?_,?_,ov.ok,?_⟩
  all_goals first | decide_itesApart | decide +kernel

theorem sorted_values :
    c.sortOf bad = some S ∧ sortOf c es bad = none ∧
    sortOf c es z = some S ∧ sortOf c es u = some S := by decide +kernel

theorem bit_rep (b : Bool) : bit (rep b) = b := by cases b <;> decide +kernel
theorem sorted_rep (b : Bool) : c.sortOf (rep b) = some S := by cases b <;> decide +kernel

theorem old_op (a b : GroundTerm) : c.paramVal op [a,b] = some (mul a b) := by
  change (some (mul a b)).filter (fun v => c.sortOf v == some S) = _
  simp [mul,sorted_rep]

theorem openLaws : OpenLaws c := by
  intro p hp hr
  change p ∈ [_,_,_,_,opSig] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  any_goals contradiction
  · constructor <;> intro h <;> cases h
  · refine ⟨fun _ a b d _ => ?_, fun h => nomatch h⟩
    change (c.paramVal op [a,b]).bind (fun ab => c.paramVal op [ab,d]) = (c.paramVal op [b,d]).bind (fun bd => c.paramVal op [a,bd])
    simp only [old_op, Option.bind_some, mul, bit_rep, Bool.xor_assoc]

def I := Witnessed.stdI_T c es (fun _ _ => False)
def appOp (x y : GroundTerm) (m : Elem) := I.evalApp (.app (.sym "mul") [.val x]) (.val y) m

theorem witnessed_op (x y : GroundTerm) (m : Elem) :
    appOp x y m ↔ ∃ v, some (mul x y) = some v ∧ sortOf c es v = some S ∧ m = .val v := by rfl

theorem fork :
    (¬ ∃ v, appOp z u (.val v) ∧ appOp v u (.val z)) ∧
    (∃ v, appOp u u (.val v) ∧ appOp z v (.val z)) := by
  constructor
  · rintro ⟨v,h,_⟩
    obtain ⟨w,hw,hs,_⟩ := (witnessed_op ..).mp h
    have bad' : mul z u = bad := by decide +kernel
    rw [← Option.some.inj hw,bad',sorted_values.2.1] at hs
    contradiction
  · refine ⟨z, (witnessed_op ..).mpr ⟨z,?_,sorted_values.2.2.1,rfl⟩,
      (witnessed_op ..).mpr ⟨z,?_,sorted_values.2.2.1,rfl⟩⟩ <;> decide +kernel


open KoreAML (P)
def ax := KoreAML.trAxiom [] [] ⟨0,"kernel",assocAxK c opSig⟩
theorem mem_ax : ax ∈ consItemsK c :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨opSig, by decide +kernel, by
    change ax ∈ [ax] ++ []
    exact List.mem_singleton_self _⟩)

def sp := KoreAML.Cons.sortP "Scalar"
def rp : P := .evar ⟨1⟩
def x₁ : P := .evar ⟨2⟩
def x₂ : P := .evar ⟨3⟩
def x₃ : P := .evar ⟨4⟩
def times (a b : P) := KoreAML.appList (KoreAML.sym (.symbol "mul")) [a,b]
def left := times (times x₁ x₂) x₃
def right := times x₁ (times x₂ x₃)
def guards : List P := [KoreAML.sortGuard ⟨1⟩, ⟨2⟩ ∈∈ KoreAML.inhOf sp,
  ⟨3⟩ ∈∈ KoreAML.inhOf sp, ⟨4⟩ ∈∈ KoreAML.inhOf sp]
theorem ax_pat : ax.pat = (KoreAML.conjList guards ⇒
    (KoreAML.sEquals sp rp left right ≡ KoreAML.inhOf rp)) := by decide +kernel

def ρ : Valuation Elem := ⟨fun x => match x.val with
  | 1 => .srt S
  | 2 => .val z
  | _ => .val u, fun _ _ => False⟩

theorem sym_op (x y : GroundTerm) (m : Elem) :
    SymE I "mul" [.val x,.val y] m ↔ appOp x y m := by
  constructor
  · rintro ⟨h,hh,a,ha,b,hb,eq⟩
    change h = .app (.sym "mul") [] at hh
    subst h
    change a = .app (.sym "mul") [.val x] at ha
    subst a
    exact eq ▸ hb
  · intro hm
    exact ⟨_,rfl,_,rfl,_,hm,rfl⟩

theorem mismatch : ¬ left.interpret I ρ (.val z) ∧ right.interpret I ρ (.val z) := by
  have hx (m) : x₁.interpret I ρ m ↔ m = .val z := Iff.rfl
  have hy (m) : x₂.interpret I ρ m ↔ m = .val u := Iff.rfl
  have hd (m) : x₃.interpret I ρ m ↔ m = .val u := Iff.rfl
  constructor
  · intro h
    obtain ⟨v, hv, _⟩ := (interp_symL "mul" hx hy hd _).mp h
    obtain ⟨w, eq, hs, _⟩ := (witnessed_op ..).mp ((sym_op ..).mp hv)
    have wrong : mul z u = bad := by decide +kernel
    rw [← Option.some.inj eq,wrong,sorted_values.2.1] at hs
    contradiction
  · obtain ⟨v,hv,hw⟩ := fork.2
    exact (interp_symR "mul" hx hy hd _).mpr ⟨.val v,(sym_op ..).mpr hv,(sym_op ..).mpr hw⟩

theorem defOK : KoreAML.DefOK I := fun _ _ => ⟨_,rfl,True.intro⟩
theorem sp_read : sp.interpret I ρ (.srt S) := ⟨S,by decide +kernel,rfl⟩
theorem sp_inh {v : GroundTerm} (hv : sortOf c es v = some S) :
    (KoreAML.inhOf sp).interpret I ρ (.val v) :=
  KoreAML.interp_inhOf.mpr ⟨_,sp_read,_,rfl,hv⟩

theorem guards_hold : (KoreAML.conjList guards).interpret I ρ (.val z) := by
  apply KoreAML.interp_conjList
  intro w hw
  simp only [guards,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · apply (KoreAML.interp_member defOK).mpr
    exact KoreAML.interp_inhOf.mpr ⟨_, rfl, _, rfl, S, by decide +kernel, rfl⟩
  · exact (KoreAML.interp_member defOK).mpr (sp_inh sorted_values.2.2.1)
  · exact (KoreAML.interp_member defOK).mpr (sp_inh sorted_values.2.2.2)
  · exact (KoreAML.interp_member defOK).mpr (sp_inh sorted_values.2.2.2)

theorem not_assoc_item : ¬ (I ⊧ᴵ ax.pat) := by
  intro sat
  have h := sat ρ (.val z)
  rw [ax_pat,interpret_impl] at h
  have eq := (KoreAML.interp_equal defOK).mp (h guards_hold) (.val z)
  have top : (KoreAML.inhOf rp).interpret I ρ (.val z) :=
    KoreAML.interp_inhOf.mpr ⟨.srt S,rfl,_,rfl,sorted_values.2.2.1⟩
  have floor := (KoreAML.interp_sNot.mp (eq.mpr top)).1
  apply floor
  apply KoreAML.interp_sCeil_raw.mpr
  refine ⟨.srt S,.srt S,.val z,sp_read,rfl,?_,?_⟩
  · apply KoreAML.interp_sNot.mpr
    exact ⟨fun h => mismatch.1 ((KoreAML.interp_sIff.mp h).2.mpr mismatch.2),sp_inh sorted_values.2.2.1⟩
  · exact ⟨_,⟨_,⟨_,rfl,rfl⟩,rfl⟩,sorted_values.2.2.1⟩

theorem not_gamma : ¬ (I ⊧ᴵP ΓCons c) := fun h => not_assoc_item (h _ (Or.inl ⟨ax,mem_ax,rfl⟩))

theorem counterexample :
    Admitted c es ∧ Witnessed.HypModelCore c es ∧ OpenLaws c ∧ ¬ (I ⊧ᴵP ΓCons c) :=
  ⟨admitted, modelHyp, openLaws, not_gamma⟩

theorem not_witnessed_openLaws : ¬ Witnessed.OpenLaws c es := by
  intro h
  have assoc := (h opSig (by decide +kernel) rfl).1 rfl z u u (by decide +kernel)
  have zu : Witnessed.paramVal c es op [z,u] = none := by decide +kernel
  have uu : Witnessed.paramVal c es op [u,u] = some z := by decide +kernel
  have zz : Witnessed.paramVal c es op [z,z] = some z := by decide +kernel
  change (Witnessed.paramVal c es op [z,u]).bind _ = (Witnessed.paramVal c es op [u,u]).bind _ at assoc
  simp only [zu, uu, Option.bind_none, Option.bind_some] at assoc
  cases assoc.trans zz

end WitnessedOpenAssoc
