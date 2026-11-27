import KcoreSpec.ModelCons
import KcoreSpec.CanonValue

set_option autoImplicit false

namespace KCore.Faithful.Model.Witnessed
open ML CellCollection

variable (c : Semantics) (es : List Row)

/-- Use the generator check for the witnessed edges in the standard model. -/
abbrev HypModelCore := Model.HypModelCore c (CellCollection.genWf c es)

theorem hypModelCore_nil : HypModelCore c [] ↔ Model.HypModelCore c := by
  simp only [HypModelCore, CellCollection.genWf, rowAt, List.find?_nil, Option.any_none,
    Bool.or_false, Faithful.genWf]

def inSort (s : Srt) : Set Elem
  | .val v => sortOf c es v = some s
  | _ => False

private def step (T : GroundTerm → GroundTerm → Prop) : Elem → Elem → Prop
  | .val x, .val y => sortOf c es x = some topCellSort ∧ sortOf c es y = some topCellSort ∧ T x y
  | _, _ => False

def paramAnswer (c : Semantics) (p : ParamSig) (f : Sym) (vs : List GroundTerm) :=
  match p.impl with
  | some g => (c.hookRes g (c.libArgs g vs)).join.map (GroundTerm.asSort c.lib p.sig.result)
  | none => if p.raw then some ((c.hooks.app f vs).getD (.ctor f vs)) else c.hooks.app f vs

/-- Read a parameter's answer in the witnessed carrier at its declared result sort. -/
def paramVal (f : Sym) (vs : List GroundTerm) : Option GroundTerm := do
  let p ← c.lookupParam f
  (paramAnswer c p f vs).filter (fun v => sortOf c es v == some p.sig.result)

theorem paramVal_nil (f : Sym) (vs : List GroundTerm) : paramVal c [] f vs = c.paramVal f vs := by
  cases h : c.lookupParam f <;> simp [paramVal, Semantics.paramVal, paramAnswer, h, sortOf_nil] <;> rfl

def OpenAssoc (f : Sym) (s : Srt) : Prop :=
  ∀ a b d, sortsOf c es [a,b,d] = some [s,s,s] →
    (paramVal c es f [a,b]).bind (fun ab => paramVal c es f [ab,d]) =
    (paramVal c es f [b,d]).bind (fun bd => paramVal c es f [a,bd])

def OpenIdem (f : Sym) (s : Srt) : Prop :=
  ∀ a, sortOf c es a = some s → paramVal c es f [a,a] = some a

def OpenLaws : Prop :=
  ∀ p ∈ c.params, p.raw = true →
    (p.assoc = true → OpenAssoc c es p.sig.name p.sig.result) ∧
    (p.idem = true → OpenIdem c es p.sig.name p.sig.result)

theorem openAssoc_nil (f : Sym) (s : Srt) : OpenAssoc c [] f s ↔ KCore.OpenAssoc c f s := by
  simp only [OpenAssoc, KCore.OpenAssoc, CellCollection.sortsOf_nil, paramVal_nil]

theorem openIdem_nil (f : Sym) (s : Srt) : OpenIdem c [] f s ↔ KCore.OpenIdem c f s := by
  simp only [OpenIdem, KCore.OpenIdem, sortOf_nil, paramVal_nil]

theorem openLaws_nil : OpenLaws c [] ↔ KCore.OpenLaws c := by
  simp only [OpenLaws, KCore.OpenLaws, openAssoc_nil, openIdem_nil]

/-- The arguments of an overload at their declared sorts, when all project. -/
def projectArgs : List Srt → List Srt → List GroundTerm → Option (List GroundTerm)
  | [], [], [] => some []
  | a :: as, b :: bs, v :: vs => do
    return (← project c es a b v) :: (← projectArgs as bs vs)
  | _, _, _ => none

def covered (o : OvlSig) (vs : List GroundTerm) :=
  (c.ovlOver o).filterMap fun g => (projectArgs c es g.args o.sig.args vs).map (g, ·)

/-- Interpret a generator along the finite overload order. A covering function
takes precedence and contributes its sorted results at the projected arguments. -/
def ovlResult : Nat → CtorSig → List GroundTerm → Set Elem
  | 0, k, vs => fun m => m = .val (.ctor k.name vs)
  | n+1, k, vs =>
    let raw := fun m => m = Elem.val (.ctor k.name vs)
    match c.lookupOvl k.name with
    | none => raw
    | some o =>
      let covered := covered c es o vs
      match covered.find? (fun (g,_) => c.ovlByFn g), covered.head? with
      | some (g,args), _ => fun m => ∃ v, EvalAt c es g.name args (some v) ∧ sortOf c es v = some g.result ∧
          m = .val (embed c es g.result o.sig.result v)
      | none, some (g,args) => fun m => ∃ v, ovlResult n g args (.val v) ∧
          m = .val (embed c es g.result o.sig.result v)
      | none, none => raw

def result (k : CtorSig) (vs : List GroundTerm) : Set Elem := fun m =>
  if c.isCtor k.name then m = .val (.ctor k.name vs)
  else if isHook k.name then ∃ v, c.hookRes k.name vs (valueSort c es) = some (some v) ∧
    sortOf c es v = some k.result ∧ m = .val v
  else if let some p := c.lookupParam k.name then
    ∃ v, paramAnswer c p k.name vs = some v ∧ sortOf c es v = some p.sig.result ∧ m = .val v
  else if c.isOvl k.name then ovlResult c es (c.ovls.length + 1) k vs m
  else ∃ v, EvalAt c es k.name vs (some v) ∧ sortOf c es v = some k.result ∧ m = .val v

/-- The standard carrier at an explicit row table. Name resolution and curried
application are shared with the production model. -/
def stdI_T (T : GroundTerm → GroundTerm → Prop) : Interpretation KoreAML.Sym Elem :=
  ⟨evalSymbWith c (result c es), evalAppWith c (inSort c es) (embed c es) (step c es T) (result c es)⟩

variable {c es} {T : GroundTerm → GroundTerm → Prop}

theorem sort_name (hn : NamesApartK c) {s : Srt} (hs : s ∈ kernelSorts c)
    (v : Valuation Elem) (m : Elem) :
    (KoreAML.Cons.sortP (c.sortName s)).interpret (stdI_T c es T) v m ↔ m = .srt s := by
  change (∃ n, sortOfName c _ = some n ∧ m = .srt n) ↔ _
  simp [sortOfName_eq hn (List.mem_range.mp hs)]

theorem inS_iff (hn : NamesApartK c) {s : Srt} (hs : s ∈ kernelSorts c) (m : Elem) :
    InS (stdI_T c es T) (c.sortName s) m ↔ ∃ v, m = .val v ∧ sortOf c es v = some s := by
  unfold InS KoreAML.inhOf
  rw [KoreAML.interp_app]
  simp only [sort_name hn hs, KoreAML.interp_sym]
  change (∃ a b : Elem, a = .app .inh [] ∧ b = .srt s ∧ (stdI_T c es T).evalApp a b m) ↔ _
  constructor
  · rintro ⟨_,_,rfl,rfl,hm⟩
    cases m with
    | val v => exact ⟨v,rfl,hm⟩
    | srt _ | app _ _ => exact False.elim hm
  · rintro ⟨_,rfl,h⟩
    exact ⟨_,_,rfl,rfl,h⟩

theorem gs_inj (hn : NamesApartK c) {a s : Srt} (ha : a ∈ kernelSorts c) (hs : s ∈ kernelSorts c)
    (v : GroundTerm) (m : Elem) :
    GS (stdI_T c es T) (c.sortName s) (.inj (c.sortName a)) [.val v] m ↔
      m = .val (embed c es a s v) := by
  have hh : ∀ y, (KoreAML.appList (KoreAML.sym (.symbol "inj"))
      [KoreAML.Cons.sortP (c.sortName a), KoreAML.Cons.sortP (c.sortName s)]).interpret (stdI_T c es T) KoreAML.val0 y ↔
      y = .app .inj [.srt a, .srt s] := fun y => by
    rw [interp_appList_sing _ _ [.srt a,.srt s] (.cons (sort_name hn ha _) (.cons (sort_name hn hs _) .nil))]
    change (∃ z : Elem, z = .app .inj [] ∧ AppE (stdI_T c es T) z [.srt a,.srt s] y) ↔ _
    constructor
    · rintro ⟨_,rfl,p,hp,q,hq,hy⟩
      change p = .app .inj [.srt a] at hp
      subst p
      change q = .app .inj [.srt a,.srt s] at hq
      exact hy.trans hq
    · rintro rfl
      exact ⟨_,rfl,_,rfl,_,rfl,rfl⟩
  constructor
  · rintro ⟨z,hz,p,hp,h⟩
    rw [(hh z).mp hz] at hp
    exact h.trans hp
  · rintro rfl
    exact ⟨_,(hh _).mpr rfl,_,rfl,rfl⟩

/-- At sorted values the model's injection has exactly the computed inverse. -/
theorem gs_project (H : Admitted c es) (tr : Trans c) (hn : NamesApartK c) {a s v w}
    (ha : a ∈ kernelSorts c) (hs : s ∈ kernelSorts c) (edge : c.le a s = true)
    (hv : sortOf c es v = some a) (hw : sortOf c es w = some s) :
    GS (stdI_T c es T) (c.sortName s) (.inj (c.sortName a)) [.val v] (.val w) ↔
      project c es a s w = some v := by
  rw [gs_inj hn ha hs, project_iff H tr edge hw]
  simp [hv, eq_comm]

theorem cell_inj (H : Admitted c es) (tr : Trans c) {e x} (he : e ∈ es)
    (hn : NamesApartK c) (hC : e.cell ∈ kernelSorts c) (hY : e.coll ∈ kernelSorts c)
    (hx : sortOf c es x = some e.cell) (m : Elem) :
    GS (stdI_T c es T) (c.sortName e.coll) (.inj (c.sortName e.cell)) [.val x] m ↔
      ∃ y, one e x = some y ∧ m = .val y := by
  rw [gs_inj hn hC hY, one_embed H tr he hx]
  simp

/-- A declared collection element in the witnessed model is interpreted by
its registered library hook at the declared result sort. -/
private theorem element_of_hook (hn : NamesApartK c) (hc : collsNotCtors c = true)
    (hs : collSortsOK c = true) (hd : collsOK c = true) {k : CollSig} (hk : k ∈ c.allColls)
    {vs : List GroundTerm} (hl : vs.length = (elemArgs k).length) {v : GroundTerm}
    (hv : hook (builtinColl k.kind).elem vs = some (some v)) (hb : v.withSort (builtinColl k.kind).sort = v)
    (hsv : sortOf c es (v.withSort k.sort) = some k.sort) (m : Elem) :
    SymE (stdI_T c es T) (c.symName k.elem) (vs.map Elem.val) m ↔ m = .val (v.withSort k.sort) := by
  have hnc : c.isCtor k.elem = false := by
    simpa using List.all_eq_true.mp (List.all_eq_true.mp hc k hk) k.elem (.tail _ (.head _))
  let sig : CtorSig := ⟨k.elem, elemArgs k, k.sort⟩
  have sym (h : sig ∈ kernelSyms c) : SymE (stdI_T c es T) (c.symName k.elem) (vs.map Elem.val) m ↔
      result c es sig vs m :=
    AtT.symE_vals_with (J := stdI_T c es T) (res := result c es) (fun _ _ _ _ => Iff.rfl) rfl hn h hl m
  rcases List.mem_append.mp hk with lib | own
  · have part : k = builtinColl k.kind ∧ sig ∈ hookSigs ∧ isHook k.elem = true := by
      simp only [builtinColls, List.mem_cons, List.not_mem_nil, or_false] at lib
      rcases lib with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨heq,hk',hh⟩ := part
    have he := congrArg CollSig.elem heq
    have hsort := congrArg CollSig.sort heq
    have hv' : v.withSort k.sort = v := hsort ▸ hb
    rw [sym (kernel_hook hk'), hv']
    have hvHook : hook k.elem vs = some (some v) := he ▸ hv
    have answer : c.hookRes k.elem vs (valueSort c es) = some (some v) := by
      unfold Semantics.hookRes
      split <;> simp [hvHook]
    rw [hv'] at hsv
    simp [result, sig, hnc, hh, answer, hsv]
  · have decl := collSymsOK_spec (collsOK_colls hd own)
    have lookup := decl.2.2.2.1
    have pm := lookup
    rw [Semantics.lookupParam_eq] at pm
    have sigmem := kernel_param (List.mem_of_find?_eq_some pm)
    have nh := (decl.2.1 k.elem (.tail _ (.head _))).1
    have raw : Semantics.rawArgHooks.contains (builtinColl k.kind).elem = true := by
      generalize k.kind = dom; cases dom <;> decide
    have car := carrier_of_collSortOK (collSortsOK_mem hs (List.mem_append_right _ own))
    rw [sym sigmem]
    simp [result, paramAnswer, sig, hnc, nh, lookup, Semantics.libArgs_coll c raw, Semantics.hookRes_of_value hv,
      GroundTerm.asSort_of_self car, hsv]

theorem set_cell_graph (H : Admitted c es) (tr : Trans c) {e} (he : e ∈ es) (hm : e.mapKey = none)
    (hn : NamesApartK c) (hc : collsNotCtors c = true) (hs : collSortsOK c = true) (hd : collsOK c = true)
    (hC : e.cell ∈ kernelSorts c) (hY : e.coll ∈ kernelSorts c) {b : Elem}
    (h : InS (stdI_T c es T) (c.sortName e.cell) b) (m : Elem) :
    GS (stdI_T c es T) (c.sortName e.coll) (.inj (c.sortName e.cell)) [b] m ↔
      SymE (stdI_T c es T) (c.symName e.elem) [b] m := by
  obtain ⟨x,rfl,hx⟩ := (inS_iff hn hC _).mp h
  obtain ⟨edge,_,k,hk,lookup,elem,typed⟩ := H.typed e he
  rw [hm] at typed
  obtain ⟨kind,_⟩ := typed
  have eq := (collOf_spec lookup).2
  have val : embed c es e.cell e.coll x = .set e.coll [x] :=
    (Option.some.inj (by simpa only [one, hm] using one_embed H tr he hx)).symm
  obtain ⟨v,hv,sorted⟩ := embed_total H tr hx (OvlLaws.le_of_mem edge)
  have actual : embed c es e.cell e.coll x = v := by simp [embed,hv]
  rw [actual.symm.trans val] at sorted
  rw [gs_inj hn hC hY, val, ← elem]
  simpa only [List.map_cons,List.map_nil,GroundTerm.withSort,eq] using
    (element_of_hook (T := T) hn hc hs hd hk (vs := [x]) (by simp [elemArgs,kind])
      (v := .set Srt.set [x]) (by rw [kind]; rfl) (by rw [kind]; rfl)
      (by simpa [eq,GroundTerm.withSort] using sorted) m).symm

private theorem fields_of_ctor {f key tail C K} (sources : MapSources c C K)
    (hx : sortOf c es (.ctor f (key :: tail)) = some C) :
    ∃ sig ∈ c.ctorSigs, sig.name = f ∧ sig.result = C ∧ sortsOf c es (key :: tail) = some sig.args := by
  simp only [sortOf] at hx
  split at hx
  · rename_i sig lookup
    split at hx <;> try contradiction
    rename_i args
    obtain ⟨mem,name⟩ := lookupSig_spec lookup
    exact ⟨sig,mem,name,Option.some.inj hx,beq_iff_eq.mp args⟩
  · split at hx
    · rename_i o lookup
      split at hx <;> try contradiction
      exact (sources.2.1 _ (List.mem_of_find?_eq_some lookup) (Option.some.inj hx)).elim
    · split at hx <;> try contradiction
      rename_i p lookup
      split at hx <;> try contradiction
      obtain ⟨pm,raw,_,_⟩ := c.lookupOpen_spec lookup
      exact (sources.2.2.1 _ pm raw (Option.some.inj hx)).elim

theorem fields_inS (hn : NamesApartK c) {vs : List GroundTerm} {ss : List Srt}
    (numbered : ∀ s ∈ ss, s ∈ kernelSorts c) (h : sortsOf c es vs = some ss) :
    All2 (fun s z => InS (stdI_T c es T) (c.sortName s) z) ss (vs.map Elem.val) := by
  induction vs generalizing ss with
  | nil => cases h; exact .nil
  | cons v vs ih =>
    simp only [sortsOf] at h
    split at h <;> try contradiction
    rename_i s tail hv hvs
    cases h
    exact .cons ((inS_iff hn (numbered s (.head _)) _).mpr ⟨v,rfl,hv⟩)
      (ih (fun _ hm => numbered _ (.tail _ hm)) hvs)

theorem map_cell_graph (H : Admitted c es) (tr : Trans c) {e key} (he : e ∈ es) (hm : e.mapKey = some key)
    (hn : NamesApartK c) (hc : collsNotCtors c = true) (hs : collSortsOK c = true) (hd : collsOK c = true)
    (nums : sortsNumbered c = true) (hC : e.cell ∈ kernelSorts c) (hY : e.coll ∈ kernelSorts c) {b : Elem}
    (h : InS (stdI_T c es T) (c.sortName e.cell) b) :
    ∃ f ∈ c.ctorSigs, f.result = e.cell ∧ f.args.head? = some key ∧ ∃ t tail,
      All2 (fun s z => InS (stdI_T c es T) (c.sortName s) z) f.args (t :: tail) ∧
      GS (stdI_T c es T) (c.sortName e.cell) (Gen.toK c (.ctor f)) (t :: tail) b ∧
      ∀ m, GS (stdI_T c es T) (c.sortName e.coll) (.inj (c.sortName e.cell)) [b] m ↔
        SymE (stdI_T c es T) (c.symName e.elem) [t,b] m := by
  obtain ⟨x,rfl,hx⟩ := (inS_iff hn hC _).mp h
  obtain ⟨edge,_,k,hk,lookup,elem,typed⟩ := H.typed e he
  rw [hm] at typed
  obtain ⟨kind,_,_,sources⟩ := typed
  obtain ⟨f,t,tail,rfl,_⟩ := map_coverage H he hm hx
  let x := GroundTerm.ctor f (t :: tail)
  obtain ⟨sig,mem,name,cell,args⟩ := fields_of_ctor sources hx
  have nf := sources.1 sig mem cell
  have numbered (s : Srt) (hmem : s ∈ sig.args) : s ∈ kernelSorts c := by
    simp only [sortsNumbered, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at nums
    exact List.mem_range.mpr (nums.1.1.1 _ (ctor_kernel mem) _ (List.mem_cons_of_mem _ hmem))
  have fields := fields_inS (es := es) (T := T) hn numbered args
  have len : (t :: tail).length = sig.args.length := by simpa only [List.length_map] using fields.length.symm
  refine ⟨sig,mem,cell,nf,.val t,tail.map Elem.val,fields,?_,?_⟩
  · change SymE _ (c.symName sig.name) ((t :: tail).map Elem.val) (.val x)
    apply (AtT.symE_vals_with (J := stdI_T c es T) (res := result c es) (fun _ _ _ _ => Iff.rfl)
      rfl hn (ctor_kernel mem) len (.val x)).mpr
    unfold result
    rw [isCtor_of_mem mem]
    simp only [ite_true, name, x]
  · intro m
    have eq := (collOf_spec lookup).2
    have val : embed c es e.cell e.coll x = .map e.coll [(t,x)] :=
      (Option.some.inj (by simpa only [one, hm, x] using one_embed H tr he hx)).symm
    obtain ⟨v,hv,sorted⟩ := embed_total H tr hx (OvlLaws.le_of_mem edge)
    have actual : embed c es e.cell e.coll x = v := by simp [embed,hv,x]
    rw [actual.symm.trans val] at sorted
    change GS _ _ _ [.val x] m ↔ SymE _ _ [.val t,.val x] m
    rw [gs_inj hn hC hY, val, ← elem]
    simpa only [List.map_cons,List.map_nil,GroundTerm.withSort,eq] using
      (element_of_hook (T := T) hn hc hs hd hk (vs := [t,x]) (by simp [elemArgs,kind])
        (v := .map Srt.map [(t,x)]) (by rw [kind]; rfl) (by rw [kind]; rfl)
        (by simpa [eq,GroundTerm.withSort] using sorted) m).symm

end KCore.Faithful.Model.Witnessed
