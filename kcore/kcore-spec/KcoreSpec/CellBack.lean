import KcoreSpec.CanonValue
import KcoreSpec.ConsOwnValues

set_option autoImplicit false

namespace KCore.CellCollection
open ML Faithful Cons

/-- The selected one-cell sentence at a numbered row, on arbitrary carrier elements. -/
def CellGraph {M : Type} (c : Semantics) (e : Row) (I : Interpretation KoreAML.Sym M) [Inhabited M] : Prop :=
  ∀ b, InS I (c.sortName e.cell) b →
    let inj := GS I (c.sortName e.coll) (.inj (c.sortName e.cell)) [b]
    match e.mapKey with
    | none => ∀ m, inj m ↔ SymE I (c.symName e.elem) [b] m
    | some key => ∃ f ∈ c.ctorSigs, f.result = e.cell ∧ f.args.head? = some key ∧ ∃ t tail,
        All2 (fun s z => InS I (c.sortName s) z) f.args (t :: tail) ∧
        GS I (c.sortName e.cell) (Gen.toK c (.ctor f)) (t :: tail) b ∧
        ∀ m, inj m ↔ SymE I (c.symName e.elem) [t,b] m

structure AtCell {M : Type} [Inhabited M] (c : Semantics) (es : List Row)
    (I : Interpretation KoreAML.Sym M) (e : Row) : Prop where
  graph : CellGraph c e I
  funInj : ∀ a, (a,e.coll) ∈ c.subsorts → ∀ x, InS I (c.sortName a) x →
    ∃ y, InS I (c.sortName e.coll) y ∧ ∀ m, GS I (c.sortName e.coll) (.inj (c.sortName a)) [x] m ↔ m = y
  oneToOne : ∀ a, (a,e.coll) ∈ c.subsorts → ∀ x y m, InS I (c.sortName a) x → InS I (c.sortName a) y →
    GS I (c.sortName e.coll) (.inj (c.sortName a)) [x] m →
    GS I (c.sortName e.coll) (.inj (c.sortName a)) [y] m → x = y
  setElem : ∀ k, c.collOf e.coll = some k → k.kind = .set →
    ∀ xs b, sortOf c es (.set e.coll xs) = some e.coll → InS I (c.sortName e.cell) b →
    SymE I (c.symName e.elem) [b] (elemOf c I (.set e.coll xs)) → ∃ x, xs = [x] ∧ b = elemOf c I x
  mapElem : ∀ k, c.collOf e.coll = some k → k.kind = .map →
    ∀ xs a b, sortOf c es (.map e.coll xs) = some e.coll → InS I (c.sortName k.key) a →
    InS I (c.sortName e.cell) b → SymE I (c.symName e.elem) [a,b] (elemOf c I (.map e.coll xs)) →
    ∃ t x, xs = [(t,x)] ∧ a = elemOf c I t ∧ b = elemOf c I x
  oneDen : ∀ x y, sortOf c es x = some e.cell → one e x = some y →
    GS I (c.sortName e.coll) (.inj (c.sortName e.cell)) [elemOf c I x] (elemOf c I y)

structure Own {M : Type} [Inhabited M] (c : Semantics) (es : List Row) (I : Interpretation KoreAML.Sym M)
    (O : Srt → Prop) : Prop extends OwnVals c I O (sortOf c es) where
  cell : ∀ e ∈ es, O e.coll → AtCell c es I e

theorem own_nil {M : Type} [Inhabited M] (c : Semantics) (I : Interpretation KoreAML.Sym M) (O : Srt → Prop) :
    Own c [] I O ↔ OwnVals c I O := by
  have eq : sortOf c [] = c.sortOf := funext (sortOf_nil c)
  exact ⟨fun h => eq ▸ h.toOwnVals, fun h => ⟨eq.symm ▸ h, fun _ he => nomatch he⟩⟩

def SoundIn (c : Semantics) (es : List Row) (T : Premises KoreAML.Sym) : Prop :=
  ∀ (M : Type) [Inhabited M] (I : Interpretation KoreAML.Sym M), I ⊧ᴵP T → Own c es I (fun _ => True)

theorem soundIn_nil (c : Semantics) (T : Premises KoreAML.Sym) :
    SoundIn c [] T ↔ ∀ (M : Type) [Inhabited M] (I : Interpretation KoreAML.Sym M),
      I ⊧ᴵP T → OwnVals c I (fun _ => True) := by
  exact ⟨fun h M _ I ht => (own_nil c I _).mp (h M I ht),
    fun h M _ I ht => (own_nil c I _).mpr (h M I ht)⟩

variable {M : Type} [Inhabited M] {c : Semantics} {es : List Row} {I : Interpretation KoreAML.Sym M}
  {O : Srt → Prop}

/-- Invert an injection over the actual ground value and identify the denotation of its preimage. -/
def Back (c : Semantics) (es : List Row) (I : Interpretation KoreAML.Sym M) : Prop :=
  ∀ (w : GroundTerm) {a s : Srt}, (a,s) ∈ c.subsorts → sortOf c es w = some s →
    ∀ {b}, InS I (c.sortName a) b → GS I (c.sortName s) (.inj (c.sortName a)) [b] (elemOf c I w) →
      ∃ u, project c es a s w = some u ∧ sortOf c es u = some a ∧ embed c es a s u = w ∧ b = elemOf c I u

private theorem target_cases (H : Admitted c es) {a b} (edge : (a,b) ∈ c.subsorts) :
    b ∈ consSorts c ∨ ∃ e ∈ es, e.coll = b := by
  have hg := H.generators
  simp only [genWf, Bool.and_eq_true, List.all_eq_true] at hg
  have h := (hg.1.1.1.2 _ edge).1
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact .inl (List.contains_iff_mem.mp h)
  · cases he : rowAt es b with
    | none => simp [he] at h
    | some e => exact .inr ⟨e,row_facts he⟩

private abbrev Inj (I : Interpretation KoreAML.Sym M) (c : Semantics) (a b : Srt) (x m : M) :=
  GS I (c.sortName b) (.inj (c.sortName a)) [x] m

private theorem inj_fun (H : Admitted c es) (hI : Own c es I O) [OvlOK c]
    {a b x} (edge : (a,b) ∈ c.subsorts) (hx : InS I (c.sortName a) x) :
    ∃ y, InS I (c.sortName b) y ∧ ∀ m, Inj I c a b x m ↔ m = y := by
  rcases target_cases H edge with hN | ⟨e,he,rfl⟩
  · exact gen_fun_own hI.toOwnVals hN (gensF_inj edge) rfl rfl (single_sorts hx)
  · exact (hI.cell e he (hI.sub edge).2).funInj a edge x hx

private theorem inj_unique (H : Admitted c es) (hI : Own c es I O) [OvlOK c]
    {a b x y m} (edge : (a,b) ∈ c.subsorts) (hx : InS I (c.sortName a) x) (hy : InS I (c.sortName a) y)
    (hxm : Inj I c a b x m) (hym : Inj I c a b y m) : x = y := by
  rcases target_cases H edge with hN | ⟨e,he,rfl⟩
  · obtain ⟨_,_,gx⟩ := inj_fun H hI edge hx
    obtain ⟨_,_,gy⟩ := inj_fun H hI edge hy
    have eq := ((gx _).mp hxm).symm.trans ((gy _).mp hym)
    have := gen_inj_own hI.toOwnVals hN (gensF_inj edge) (by simp [Gen.argSorts]) rfl
      (xs := [x]) (ys := [y]) rfl rfl (single_sorts hx) (single_sorts hy) (fun n => by
        change Inj I c a b x n ↔ Inj I c a b y n
        rw [gx, gy, eq])
    simpa using this
  · exact (hI.cell e he (hI.sub edge).2).oneToOne a edge x y m hx hy hxm hym

private theorem elem_sorted (hI : Own c es I O) {s v} (hv : sortOf c es v = some s) (hs : O s) :
    InS I (c.sortName s) (elemOf c I v) :=
  (inS_iff _).mp (elemOf_spec_own hI.toOwnVals hv hs KoreAML.val0).2

private theorem at_tag (hI : Own c es I O) [OvlOK c] {a b v} (edge : (a,b) ∈ c.subsorts)
    (hv : sortOf c es v = some a) (hw : sortOf c es (.inj a b v) = some b) (m : M) :
    Inj I c a b (elemOf c I v) m ↔ m = elemOf c I (.inj a b v) :=
  (den_inj_gs_own hI.toOwnVals hv (hI.sub edge).1 KoreAML.val0 m).symm.trans
    ((elemOf_spec_own hI.toOwnVals hw (hI.sub edge).2 KoreAML.val0).1 m)

private theorem at_one (H : Admitted c es) (hI : Own c es I O) [OvlOK c] (tr : Trans c)
    {e x} (he : e ∈ es) (hx : sortOf c es x = some e.cell) (m : M) :
    Inj I c e.cell e.coll (elemOf c I x) m ↔ m = elemOf c I (embed c es e.cell e.coll x) := by
  have edge := (H.typed e he).1
  obtain ⟨_,_,fn⟩ := inj_fun H hI edge (elem_sorted hI hx (hI.sub edge).1)
  have hit := (hI.cell _ he (hI.sub edge).2).oneDen _ _ hx (one_embed H tr he hx)
  rw [fn, (fn _).mp hit]

private theorem at_base (H : Admitted c es) (hI : Own c es I O) [OvlOK c] (tr : Trans c)
    {a b x} (edge : (a,b) ∈ c.subsorts) (hx : sortOf c es x = some a) (ht : x.isInj = false)
    (hi : image es a x = none) (m : M) :
    Inj I c a b (elemOf c I x) m ↔ m = elemOf c I (embed c es a b x) := by
  have ordinary {b} (ab : (a,b) ∈ c.subsorts) (no : rowAt es b = none) (y : M) :
      Inj I c a b (elemOf c I x) y ↔ y = elemOf c I (embed c es a b x) := by
    have eq := embed_at_ordinary H tr hx ab no ht hi
    rw [eq]
    exact at_tag hI ab hx (eq ▸ sortOf_embed H tr hx (OvlLaws.le_of_mem ab)) y
  cases hr : rowAt es b with
  | none => exact ordinary edge hr m
  | some e =>
    obtain ⟨he,rfl⟩ := row_facts hr
    have hb := (H.typed e he).1
    rcases OvlLaws.le_iff.mp (factor H hr edge) with eq | ac
    · subst a
      exact at_one H hI tr he hx m
    have g := ordinary ac (no_row H (H.typed e he).2.1)
    unfold Inj
    rw [← coh_gs_own hI.toOwnVals ac hb (elem_sorted hI hx (hI.sub ac).1) g m,
      ← (value_laws H tr).2 (OvlLaws.le_of_mem ac) (OvlLaws.le_of_mem hb) hx]
    exact at_one H hI tr he (sortOf_embed H tr hx (OvlLaws.le_of_mem ac)) m


/-- A collection can only be reached as a generator target through its admitted row. -/
private theorem coll_target (H : Admitted c es) {a s k} (edge : (a,s) ∈ c.subsorts)
    (lookup : c.collOf s = some k) : ∃ e ∈ es, e.coll = s := by
  rcases target_cases H edge with hN | h
  · have hg := H.generators
    simp only [genWf, Bool.and_eq_true, List.all_eq_true] at hg
    have hn := (hg.1.1.2 _ hN).1.1.1.2
    simp [lookup] at hn
  · exact h

private theorem coll_distinct (hI : Own c es I O) {k s v w} (hk : k ∈ c.allColls)
    (hs : k.sort = s) (owned : O s) (hv : sortOf c es v = some s) (hw : sortOf c es w = some s)
    (eq : elemOf c I v = elemOf c I w) : v = w := by
  have mem : s ∈ distinctSorts c := by
    rw [← hs]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hk))
  refine Classical.byContradiction fun ne => ?_
  have dis := hI.apart (List.contains_iff_mem.mpr mem) owned hv hw (fun h => ne (GroundTerm.cmp_eq _ _ h))
    KoreAML.val0 (elemOf c I v)
  rw [interpret_neg, interpret_conj] at dis
  exact dis ⟨((elemOf_spec_own hI.toOwnVals hv owned _).1 _).mpr rfl,
    ((elemOf_spec_own hI.toOwnVals hw owned _).1 _).mpr eq⟩

private theorem cell_set_back (H : Admitted c es) (hI : Own c es I O) {e} (he : e ∈ es)
    {k xs b} (lookup : c.collOf e.coll = some k) (kind : k.kind = .set)
    (hw : sortOf c es (.set e.coll xs) = some e.coll) (hb : InS I (c.sortName e.cell) b)
    (hm : Inj I c e.cell e.coll b (elemOf c I (.set e.coll xs))) :
    ∃ x, sizeOf x < sizeOf (GroundTerm.set e.coll xs) ∧ sortOf c es x = some e.cell ∧
      one e x = some (.set e.coll xs) ∧ b = elemOf c I x := by
  obtain ⟨edge,_,k',_,hl,_,ty⟩ := H.typed e he
  obtain rfl := Option.some.inj (hl.symm.trans lookup)
  have ac := hI.cell _ he (hI.sub edge).2
  cases hk : e.mapKey with
  | some K => simp [hk,kind] at ty
  | none =>
    rw [hk] at ty
    have gr := ac.graph b hb
    simp only [hk] at gr
    obtain ⟨x,rfl,eq⟩ := ac.setElem _ lookup kind xs b hw hb ((gr _).mp hm)
    exact ⟨x, by simp +arith, ty.2 ▸ (singleton_set lookup kind).mp hw, by simp [one,hk], eq⟩

private theorem cell_map_back (H : Admitted c es) (hI : Own c es I O) [OvlOK c] (tr : Trans c)
    {e} (he : e ∈ es) {k xs b} (lookup : c.collOf e.coll = some k) (kind : k.kind = .map)
    (hw : sortOf c es (.map e.coll xs) = some e.coll) (hb : InS I (c.sortName e.cell) b)
    (hm : Inj I c e.cell e.coll b (elemOf c I (.map e.coll xs))) :
    ∃ x, sizeOf x < sizeOf (GroundTerm.map e.coll xs) ∧ sortOf c es x = some e.cell ∧
      one e x = some (.map e.coll xs) ∧ b = elemOf c I x := by
  obtain ⟨edge,_,k',hmem,hl,_,ty⟩ := H.typed e he
  obtain rfl := Option.some.inj (hl.symm.trans lookup)
  have owned := (hI.sub edge).2
  have ac := hI.cell _ he owned
  cases hk : e.mapKey with
  | none => simp [hk,kind] at ty
  | some K =>
    rw [hk] at ty
    have gr := ac.graph b hb
    simp only [hk] at gr
    obtain ⟨f,_,_,head,key,tail,fields,_,graph⟩ := gr
    have hkey : InS I (c.sortName k'.key) key := by
      cases args : f.args with
      | nil => simp [args] at head
      | cons h t =>
        rw [args] at fields head
        cases fields with
        | cons hsort _ => simpa [ty.2.1,Option.some.inj head] using hsort
    obtain ⟨t,x,rfl,_,rfl⟩ := ac.mapElem _ lookup kind xs key b hw hkey hb ((graph _).mp hm)
    have hx := ((singleton_map lookup kind ty.2.2.1).mp hw).2
    have hs := sortOf_embed H tr hx (OvlLaws.le_of_mem edge)
    have eq := (at_one H hI tr he hx _).mp hm
    have same := coll_distinct hI hmem (Model.collOf_spec lookup).2 owned hw hs eq
    exact ⟨x,by simp +arith,hx,by rw [one_embed H tr he hx,same],rfl⟩



private abbrev Pre (c : Semantics) (es : List Row) (I : Interpretation KoreAML.Sym M)
    (w : GroundTerm) (a s : Srt) (b : M) : Prop :=
  ∃ u, sortOf c es u = some a ∧ embed c es a s u = w ∧ b = elemOf c I u

private abbrev InverseAt (c : Semantics) (es : List Row) (I : Interpretation KoreAML.Sym M)
    (w : GroundTerm) : Prop :=
  ∀ {a s}, (a,s) ∈ c.subsorts → sortOf c es w = some s → ∀ {b}, InS I (c.sortName a) b →
    Inj I c a s b (elemOf c I w) → Pre c es I w a s b

private theorem back_collection (H : Admitted c es) (hI : Own c es I O) [OvlOK c] (tr : Trans c)
    {w a e b} (he : e ∈ es) (edge : (a,e.coll) ∈ c.subsorts) (hb : InS I (c.sortName a) b)
    (hm : Inj I c a e.coll b (elemOf c I w))
    (direct : ∀ y, InS I (c.sortName e.cell) y → Inj I c e.cell e.coll y (elemOf c I w) →
      ∃ x, sizeOf x < sizeOf w ∧ sortOf c es x = some e.cell ∧ one e x = some w ∧ y = elemOf c I x)
    (ih : ∀ x, sizeOf x < sizeOf w → InverseAt c es I x) : Pre c es I w a e.coll b := by
  have ec := (H.typed e he).1
  rcases OvlLaws.le_iff.mp (factor H (rowAt_of_mem H.unique he) edge) with rfl | ac
  · obtain ⟨x,_,hx,oneX,eq⟩ := direct b hb hm
    exact ⟨x,hx,Option.some.inj ((one_embed H tr he hx).symm.trans oneX),eq⟩
  · obtain ⟨y,hy,fn⟩ := inj_fun H hI ac hb
    obtain ⟨x,less,hx,oneX,rfl⟩ := direct y hy ((coh_gs_own hI.toOwnVals ac ec hb fn _).mpr hm)
    obtain ⟨v,hv,eq,hb'⟩ := ih x less ac hx hb ((fn _).mpr rfl)
    refine ⟨v,hv,?_,hb'⟩
    rw [← (value_laws H tr).2 (OvlLaws.le_of_mem ac) (OvlLaws.le_of_mem ec) hv, eq]
    exact Option.some.inj ((one_embed H tr he hx).symm.trans oneX)

private theorem back_tag (H : Admitted c es) (hI : Own c es I O) [ov : OvlOK c] (tr : Trans c)
    {a s d v b} (edge : (a,s) ∈ c.subsorts) (hw : sortOf c es (.inj d s v) = some s)
    (hb : InS I (c.sortName a) b) (hm : Inj I c a s b (elemOf c I (.inj d s v)))
    (ih : InverseAt c es I v) : Pre c es I (.inj d s v) a s b := by
  obtain ⟨ds,ht,hv,hr,hi,_⟩ := inj_iff.mp hw
  have ev := elem_sorted hI hv (hI.sub ds).1
  have gd := at_tag hI ds hv hw
  have ed := embed_at_ordinary H tr hv ds hr ht hi
  by_cases da : d = a
  · subst d
    exact ⟨v,hv,ed,inj_unique H hI edge hb ev hm ((gd _).mpr rfl)⟩
  by_cases da' : (d,a) ∈ c.subsorts
  · let u := embed c es d a v
    have gu := at_base H hI tr da' hv ht hi
    have hu := sortOf_embed H tr hv (OvlLaws.le_of_mem da')
    have lift := (value_laws H tr).2 (OvlLaws.le_of_mem da') (OvlLaws.le_of_mem edge) hv
    exact ⟨u,hu,lift.trans ed,inj_unique H hI edge hb (elem_sorted hI hu (hI.sub edge).1) hm
      ((coh_gs_own hI.toOwnVals da' edge ev gu _).mpr ((gd _).mpr rfl))⟩
  exfalso
  have bare {l z} (ld : (l,d) ∈ c.subsorts) (hz : InS I (c.sortName l) z)
      (g : Inj I c l d z (elemOf c I v)) : False := by
    obtain ⟨u,hu,eq,_⟩ := ih ld hv hz g
    have le := origin_le_of_embed H tr hu (OvlLaws.le_of_mem ld) eq
    rw [origin_of_base ht hi] at le
    rcases OvlLaws.le_iff.mp le with eq | dl
    · exact ov.irrefl d (by simpa only [← eq] using ld)
    · exact ov.irrefl d (tr _ _ _ dl ld)
  obtain ⟨_,_,ga⟩ := inj_fun H hI edge hb
  have eqg (m) : Inj I c d s (elemOf c I v) m ↔ Inj I c a s b m := by
    rw [gd,ga,(ga _).mp hm]
  by_cases ad : (a,d) ∈ c.subsorts
  · obtain ⟨y,hy,gy⟩ := inj_fun H hI ad hb
    have gy' := (coh_gs_own hI.toOwnVals ad ds hb gy _).mpr hm
    have eq := inj_unique H hI ds hy ev gy' ((gd _).mpr rfl)
    exact bare ad hb ((gy _).mpr eq.symm)
  have n : s ∈ consSorts c := by
    rcases target_cases H edge with h | ⟨e,he,rfl⟩
    · exact h
    · simp [rowAt_of_mem H.unique he] at hr
  have inc : (c.le d a || c.le a d) = false := by
    simp [Semantics.le,da,Ne.symm da,da',ad]
  have inc' : (c.le a d || c.le d a) = false := by rwa [Bool.or_comm]
  rcases mem_pairs_of (fun h => da (by cases h; rfl)) (gensF_inj ds) (gensF_inj edge) with hp | hp
  · rcases injPair_mem n hp inc with ⟨_,hit⟩ | ⟨_,hit⟩
    · exact dist_at hI.defOK (hI.cons _ hit) (xs := [elemOf c I v]) (ys := [b]) rfl rfl
        (single_sorts ev) (single_sorts hb) eqg
    · obtain ⟨_,hl,z,hz,gl,_⟩ := distLb_at hI.defOK (hI.cons _ hit) ev hb eqg
      obtain ⟨l,hlb,rfl⟩ := List.mem_map.mp hl
      exact bare (mem_lowerBounds hlb).1 hz ((gl _).mpr rfl)
  · rcases injPair_mem n hp inc' with ⟨_,hit⟩ | ⟨_,hit⟩
    · exact dist_at hI.defOK (hI.cons _ hit) (xs := [b]) (ys := [elemOf c I v]) rfl rfl
        (single_sorts hb) (single_sorts ev) (fun m => (eqg m).symm)
    · obtain ⟨_,hl,z,hz,_,gl⟩ := distLb_at hI.defOK (hI.cons _ hit) hb ev (fun m => (eqg m).symm)
      obtain ⟨l,hlb,rfl⟩ := List.mem_map.mp hl
      exact bare (mem_lowerBounds hlb).2 hz ((gl _).mpr rfl)



private theorem sorts_cons {v vs ss} (h : sortsOf c es (v :: vs) = some ss) :
    ∃ a as, sortOf c es v = some a ∧ sortsOf c es vs = some as ∧ a :: as = ss := by
  simp only [sortsOf] at h
  split at h <;> cases h
  exact ⟨_,_,by assumption,by assumption,rfl⟩

private theorem sorts_length : ∀ {vs ss}, sortsOf c es vs = some ss → vs.length = ss.length
  | [], _, h => by cases h; rfl
  | _ :: _, _, h => by
    obtain ⟨_,_,_,ht,rfl⟩ := sorts_cons h
    exact congrArg Nat.succ (sorts_length ht)

private theorem sorts_get : ∀ {vs ss} {i : Nat} {s}, sortsOf c es vs = some ss → ss[i]? = some s →
    ∃ v, vs[i]? = some v ∧ sortOf c es v = some s
  | [], _, i, _, h, hi => by cases h; simp at hi
  | _ :: _, _, 0, _, h, hi => by
    obtain ⟨_,_,hv,_,rfl⟩ := sorts_cons h
    cases hi
    exact ⟨_,rfl,hv⟩
  | _ :: _, _, i+1, _, h, hi => by
    obtain ⟨_,_,_,ht,rfl⟩ := sorts_cons h
    exact sorts_get (i := i) (vs := _) ht (by simpa only [List.getElem?_cons_succ] using hi)

private theorem args_den (hI : Own c es I O) (ρ : Valuation M) :
    ∀ {vs ss}, sortsOf c es vs = some ss → (∀ s ∈ ss, O s) →
    All2 (fun p x => ∀ m, p.interpret I ρ m ↔ m = x) (vs.map (den c)) (vs.map (elemOf c I))
  | [],_,_,_ => .nil
  | _ :: _,_,h,owned => by
    obtain ⟨_,_,hv,ht,rfl⟩ := sorts_cons h
    exact .cons ((elemOf_spec_own hI.toOwnVals hv (owned _ (.head _)) ρ).1)
      (args_den hI ρ ht (fun _ h => owned _ (.tail _ h)))

private theorem args_sorted (hI : Own c es I O) {vs ss} (h : sortsOf c es vs = some ss)
    (owned : ∀ s ∈ ss, O s) (i : Nat) (x : M) (s : String)
    (hx : (vs.map (elemOf c I))[i]? = some x) (hs : (ss.map c.sortName)[i]? = some s) : InS I s x := by
  rw [List.getElem?_map] at hx hs
  obtain ⟨s,hsort,rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨v,hv,good⟩ := sorts_get h hsort
  rw [hv] at hx
  cases hx
  exact elem_sorted hI good (owned _ (List.mem_of_getElem? hsort))

private theorem ctor_den [OvlOK c] (hI : Own c es I O) {k : CtorSig} {vs} (h : sortsOf c es vs = some k.args)
    (owned : ∀ s ∈ k.args, O s) (hv : sortOf c es (.ctor k.name vs) = some k.result) (ho : O k.result) (m : M) :
    GS I (c.sortName k.result) (Gen.toK c (.ctor k)) (vs.map (elemOf c I)) m ↔ m = elemOf c I (.ctor k.name vs) := by
  have single := (elemOf_spec_own hI.toOwnVals hv ho KoreAML.val0).1 m
  rw [den_ctor, trArgs_appList, koreList_tr', interp_appList_sing _ _ _ (args_den hI _ h owned)] at single
  exact single

private theorem unc_at (H : Admitted c es) (tr : Trans c) [ov : OvlOK c] (nonempty : es.isEmpty = false)
    {f o vs} (lookup : c.lookupOvl f = some o) (args : sortsOf c es vs = some o.sig.args)
    (unc : uncovered c es f vs = true) (inv : ∀ v ∈ vs, InverseAt c es I v) :
    ∀ covs, ovlArgsOf c (.ctor o.sig) = some covs →
      UncE I covs (Gen.toK c (.ctor o.sig)).argSorts (vs.map (elemOf c I)) := by
  have F := (ov.hyp tr).fnFacts
  obtain ⟨ho,name,io,_⟩ := OvlLaws.ovl_facts_ovlF F lookup
  intro covs hc
  simp only [ovlArgsOf,name,io,ite_true,lookup,Option.map_some,Option.some.injEq] at hc
  subst covs
  intro as ha
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
  obtain ⟨len,le,_,_⟩ := OvlLaws.over_ovlF F lookup hg
  have vl := sorts_length args
  simp only [uncovered, nonempty, Bool.false_eq_true, ite_false,lookup,List.all_eq_true,
    Bool.not_eq_true'] at unc
  have miss := unc g hg
  simp only [len,vl,beq_self_eq_true,Bool.true_and] at miss
  have bad : ¬ ((g.args.zip o.sig.args).zip vs).all (fun ((a,b),v) =>
      c.le a b && (present c es (origin es b v) a).isSome) = true := by simp [miss]
  rw [OvlLaws.zip3_all_iff (p := fun a b v => c.le a b && (present c es (origin es b v) a).isSome)] at bad
  obtain ⟨i,hi,hj,hk,fail⟩ : ∃ i, ∃ hi : i < g.args.length, ∃ hj : i < o.sig.args.length,
      ∃ hk : i < vs.length, (c.le g.args[i] o.sig.args[i] &&
      (present c es (origin es o.sig.args[i] vs[i]) g.args[i]).isSome) ≠ true :=
    Classical.byContradiction fun no => bad fun i hi hj hk =>
      Classical.byContradiction fun no' => no ⟨i,hi,hj,hk,no'⟩
  have ab := OvlLaws.zip2_all_iff.mp le i hi hj
  obtain ⟨w,hw,hws⟩ := sorts_get args (List.getElem?_eq_getElem hj)
  rw [List.getElem?_eq_getElem hk] at hw
  cases hw
  have miss' : project c es g.args[i] o.sig.args[i] vs[i] = none := by
    cases hp : present c es (origin es o.sig.args[i] vs[i]) g.args[i] with
    | none => simp [project,projectSorted,ab,hws,nonempty,hp]
    | some _ => exact (fail (by simp [ab,hp])).elim
  have ne : g.args[i] ≠ o.sig.args[i] := by
    intro eq
    rw [eq] at miss'
    have := (project_iff H tr (OvlLaws.le_refl _) hws).mpr ⟨hws,embed_self H tr hws⟩
    rw [miss'] at this
    contradiction
  refine ⟨i,c.sortName g.args[i],c.sortName o.sig.args[i],elemOf c I vs[i],by simp [hi],
    by change (o.sig.args.map c.sortName)[i]? = _; simp [hj],
    fun h => ne (ov.names _ ho _ hg _ (.tail _ (List.getElem_mem hi)) _ (.tail _ (List.getElem_mem hj)) h),
    by simp [hk], ?_⟩
  rintro ⟨x,hx,gs⟩
  obtain ⟨u,hu,he,_⟩ := inv _ (List.getElem_mem hk) (OvlLaws.mem_of_le ab ne) hws hx gs
  have := (project_iff H tr ab hws).mpr ⟨hu,he⟩
  rw [miss'] at this
  contradiction



private theorem raw_flat (H : Admitted c es) {p : ParamSig} (hp : p ∈ c.params) (hr : p.raw = true) :
    (∀ k ∈ c.ctorSigs, k.name ≠ p.sig.name) ∧ (∀ k ∈ c.ovlSigs, k.name ≠ p.sig.name) ∧
    ∀ q ∈ c.subsorts, q.2 ≠ p.sig.result := by
  have hg := H.generators
  simp only [genWf,Bool.and_eq_true,List.all_eq_true] at hg
  have flat := hg.2 _ hp
  simp only [hr,Bool.not_true,Bool.false_or,Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at flat
  exact ⟨fun k hk => (flat.1.1 k hk).1,fun k hk => (flat.1.2 k hk).1,flat.2⟩

theorem ctor_free (H : Admitted c es) {k : CtorSig} (mem : k ∈ c.ctorSigs ∨ k ∈ c.ovlSigs) :
    c.isOpenGen (.ctor k) = false := by
  cases hp : c.lookupOpen k.name with
  | none => simp [Semantics.isOpenGen,hp]
  | some p =>
    obtain ⟨hm,hr,hn,_⟩ := c.lookupOpen_spec hp
    obtain ⟨ct,ov,_⟩ := raw_flat H hm hr
    exact (mem.elim (fun h => ct k h hn.symm) (fun h => ov k h hn.symm)).elim

private theorem back_ctor (H : Admitted c es) (hI : Own c es I O) [ov : OvlOK c] (tr : Trans c)
    (nonempty : es.isEmpty = false) {f vs a s b} (edge : (a,s) ∈ c.subsorts)
    (hw : sortOf c es (.ctor f vs) = some s) (hb : InS I (c.sortName a) b)
    (hm : Inj I c a s b (elemOf c I (.ctor f vs))) (ih : ∀ v ∈ vs, InverseAt c es I v) : False := by
  obtain ⟨_,_,fn⟩ := inj_fun H hI edge hb
  have graph (m) : Inj I c a s b m ↔ m = elemOf c I (.ctor f vs) := by rw [fn,(fn _).mp hm]
  have sort := hw
  simp only [sortOf] at sort
  split at sort
  · rename_i k lookup
    split at sort <;> try contradiction
    rename_i args
    cases sort
    obtain ⟨mem,rfl⟩ := lookupSig_spec lookup
    have hg := H.generators
    simp only [genWf,Bool.and_eq_true,List.all_eq_true] at hg
    have cons := List.contains_iff_mem.mp (hg.1.1.1.1 k mem)
    have owned := hI.sig k (List.mem_append_left _ mem)
    have hv := beq_iff_eq.mp args
    have gmem : Gen.ctor k ∈ (c.gens k.result).filter (!c.isOpenGen ·) := List.mem_filter.mpr ⟨gens_ctor mem, by simp [ctor_free H (.inl mem)]⟩
    exact gen_dist_own' hI.toOwnVals cons (gensF_inj edge) gmem (fun h => by cases h)
      (fun _ _ _ h => by cases h) (xs := [b]) (ys := vs.map (elemOf c I)) rfl
      (by simpa [Gen.argSorts] using sorts_length hv) (single_sorts hb) (args_sorted hI hv owned)
      (fun covs h => by simp [ovlArgsOf] at h)
      (fun covs h => by simp [ovlArgsOf,isOvl_of_ctorSigs mem] at h)
      (fun m => (graph m).trans (ctor_den hI hv owned hw (hI.sub edge).2 m).symm)
  · split at sort
    · rename_i o lookup
      split at sort <;> try contradiction
      rename_i h
      cases sort
      obtain ⟨args,unc⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨mem,name,_,_,cons⟩ := OvlLaws.ovl_parts ov.ok lookup
      have om : o.sig ∈ c.ovlSigs := List.mem_map_of_mem mem
      have owned := hI.sig o.sig (List.mem_append_right _ om)
      have hv := beq_iff_eq.mp args
      have gmem : Gen.ctor o.sig ∈ (c.gens o.sig.result).filter (!c.isOpenGen ·) := List.mem_filter.mpr ⟨gens_of_ovl mem, by simp [ctor_free H (.inr om)]⟩
      subst f
      exact gen_dist_own' hI.toOwnVals cons (gensF_inj edge) gmem (fun h => by cases h)
        (fun _ _ _ h => by cases h) (xs := [b]) (ys := vs.map (elemOf c I)) rfl
        (by simpa [Gen.argSorts] using sorts_length hv) (single_sorts hb) (args_sorted hI hv owned)
        (fun covs h => by simp [ovlArgsOf] at h) (unc_at H tr nonempty lookup hv unc ih)
        (fun m => (graph m).trans (ctor_den hI hv owned hw (hI.sub edge).2 m).symm)
    · split at sort <;> try contradiction
      rename_i p hp
      split at sort <;> try contradiction
      cases sort
      obtain ⟨pm,hr,_⟩ := c.lookupOpen_spec hp
      exact (raw_flat H pm hr).2.2 _ edge rfl



theorem cons_no_literal (H : Admitted c es) {s} (cons : s ∈ consSorts c) (l : Lit) :
    dvOK c.lib s l = false := by
  have hg := H.generators
  simp only [genWf, Bool.and_eq_true, List.all_eq_true] at hg
  have facts := hg.1.1.2 s cons
  have car := carrier_of_consSorts cons
  simp only [Bool.not_eq_true', bne_iff_ne] at facts
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,hi⟩,hb⟩,hk⟩,ht⟩,hy⟩,_⟩,hf⟩,hs⟩,hbs⟩ := facts
  cases l <;> simp only [dvOK, car, beq_eq_false_iff_ne.mpr hi, beq_eq_false_iff_ne.mpr hb,
    beq_eq_false_iff_ne.mpr hk, beq_eq_false_iff_ne.mpr hf, beq_eq_false_iff_ne.mpr hs,
    beq_eq_false_iff_ne.mpr hbs, ht, hy, Bool.false_and, Bool.false_or]

private theorem literal_forbidden (H : Admitted c es) {a s} (edge : (a,s) ∈ c.subsorts) (l : Lit) :
    dvOK c.lib s l = false := by
  rcases target_cases H edge with cons | ⟨e,he,rfl⟩
  · exact cons_no_literal H cons l
  · exact no_literal (H.collSort e he) l

private theorem row_kind (H : Admitted c es) {e k} (he : e ∈ es)
    (hk : c.collOf e.coll = some k) : k.kind = .set ∨ k.kind = .map := by
  obtain ⟨_,_,k',_,lookup,_,ty⟩ := H.typed e he
  obtain rfl := Option.some.inj (lookup.symm.trans hk)
  cases hm : e.mapKey with
  | none => rw [hm] at ty; exact .inl ty.1
  | some _ => rw [hm] at ty; exact .inr ty.1

private theorem guarded_some {p : Bool} {a b : Srt} (h : (if p then some a else none) = some b) : p = true ∧ a = b := by
  cases p <;> simp_all

private theorem back_nonempty (H : Admitted c es) (hI : Own c es I O) [OvlOK c] (tr : Trans c)
    (ne : es.isEmpty = false) (w : GroundTerm) : InverseAt c es I w := by
  apply (measure (sizeOf : GroundTerm → Nat)).wf.induction w
  intro w ih
  intro a s edge hw b hb hm
  have shape := hw
  cases w with
  | ctor f vs =>
    exact (back_ctor H hI tr ne edge hw hb hm fun v hv =>
      ih v (by have := List.sizeOf_lt_of_mem hv; change sizeOf v < sizeOf (GroundTerm.ctor f vs); simp_wf; omega)).elim
  | inj d s' v =>
    obtain ⟨_,_,_,_,_,rfl⟩ := inj_iff.mp hw
    exact back_tag H hI tr edge hw hb hm (ih v (by change sizeOf v < sizeOf (GroundTerm.inj d s' v); simp +arith))
  | dv s' l =>
    simp only [sortOf] at shape
    split at shape <;> try contradiction
    cases shape
    rename_i ok
    simp [literal_forbidden H edge l] at ok
  | set s' xs =>
    simp only [sortOf] at shape
    split at shape <;> try contradiction
    rename_i k ss lookup sorts
    split at shape <;> try contradiction
    rename_i ok
    cases shape
    obtain ⟨e,he,rfl⟩ := coll_target H edge lookup
    have kind := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    exact back_collection H hI tr he edge hb hm (fun _ => cell_set_back H hI he lookup kind hw) ih
  | map s' xs =>
    simp only [sortOf] at shape
    split at shape <;> try contradiction
    rename_i k lookup
    split at shape <;> try contradiction
    obtain ⟨ok,rfl⟩ := guarded_some shape
    obtain ⟨e,he,rfl⟩ := coll_target H edge lookup
    rcases row_kind H he lookup with kind | kind
    · simp [kind] at ok
    · exact back_collection H hI tr he edge hb hm (fun _ => cell_map_back H hI tr he lookup kind hw) ih
  | list s' xs =>
    simp only [sortOf] at shape
    split at shape <;> try contradiction
    rename_i k ss lookup sorts
    split at shape <;> try contradiction
    rename_i ok
    cases shape
    obtain ⟨e,he,rfl⟩ := coll_target H edge lookup
    rcases row_kind H he lookup with kind | kind <;> simp [kind] at ok

theorem inj_back_own (hI : Own c es I O) [ov : OvlOK c] (H : Admitted c es) (tr : Trans c) :
    Back c es I := by
  intro w a s edge hw b hb hm
  have inv : Pre c es I w a s b := by
    cases es with
    | nil =>
      have gen : Faithful.genWf c = true := by
        simpa only [genWf, Faithful.genWf, rowAt, List.find?_nil, Option.any_none, Bool.or_false] using H.generators
      obtain ⟨u,hu,he,eq⟩ := Cons.inj_back_own ((own_nil c I O).mp hI) gen tr w edge
        (by simpa only [sortOf_nil] using hw) hb hm
      exact ⟨u,by simpa only [sortOf_nil] using hu,
        (embed_nil_injNormal (a := a) (b := s) (fun e => ov.irrefl s (e ▸ edge)) (OvlLaws.le_of_mem edge)).trans he.symm,eq⟩
    | cons _ _ => exact back_nonempty H hI tr rfl w edge hw hb hm
  obtain ⟨u,hu,he,eq⟩ := inv
  exact ⟨u,(project_iff H tr (OvlLaws.le_of_mem edge) hw).mpr ⟨hu,he⟩,hu,he,eq⟩

theorem inj_back {T : Premises KoreAML.Sym} (sound : SoundIn c es T) (hI : I ⊧ᴵP T)
    [OvlOK c] (H : Admitted c es) (tr : Trans c) : Back c es I :=
  inj_back_own (sound M I hI) H tr


end KCore.CellCollection
