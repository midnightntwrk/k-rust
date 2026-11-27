import KcoreSpec.CellCollectionRows
import KcoreSpec.OvlLaws
import KcoreSpec.Collections

set_option autoImplicit false
namespace KCore.CellCollection

/-- The instance itself supplies the Map key. Admission checks every possible
head at its sort. A Set singleton accepts any instance of its entry sort. -/
def one (e : Row) (x : GroundTerm) : Option GroundTerm :=
  match e.mapKey with
  | none => some (.set e.coll [x])
  | some _ => match x with
    | .ctor _ (k :: _) => some (.map e.coll [(k,x)])
    | _ => none

private def entry? : GroundTerm → Option GroundTerm
  | .set _ [x] | .map _ [(_,x)] => some x
  | _ => none

/-- Recognize exactly the image, comparing the stored key as well as the cell. -/
def member? (e : Row) (v : GroundTerm) : Option GroundTerm := do
  let x ← entry? v
  if one e x = some v then some x else none

private theorem entry_one {e x v} (h : one e x = some v) : entry? v = some x := by
  unfold one at h
  split at h
  · cases h; rfl
  · split at h <;> cases h
    rfl

private theorem member_iff {e v x} : member? e v = some x ↔ one e x = some v := by
  constructor
  · intro h
    simp only [member?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, _, hu⟩ := h
    split at hu <;> cases hu
    assumption
  · intro h
    simp [member?, entry_one h, h]

/-- A collection image exposes its entry and that entry's sort. -/
def image (es : List Row) (s : Srt) (v : GroundTerm) : Option (Srt × GroundTerm) := do
  let e ← rowAt es s
  let x ← member? e v
  return (e.cell,x)

private def untag (s : Srt) : GroundTerm → Srt × GroundTerm
  | .inj a _ w => (a,w)
  | w => (s,w)

/-- An instance sort has no collection row. Its value can itself be an ordinary
injection, so unwrap that tag when recovering a singleton's origin. -/
def origin (es : List Row) (s : Srt) (v : GroundTerm) : Srt × GroundTerm :=
  match image es s v with
  | some (a,x) => untag a x
  | none => untag s v

private def ordinary (p : Srt × GroundTerm) (s : Srt) :=
  if p.1 = s then p.2 else GroundTerm.inj p.1 s p.2

/-- Present a least origin at a target. Every strict edge into a witnessed
collection factors through its instance sort. -/
def present (c : Semantics) (es : List Row) (p : Srt × GroundTerm) (s : Srt) : Option GroundTerm :=
  if p.1 = s then some p.2 else if c.le p.1 s then
    match rowAt es s with
    | some e => if c.le p.1 e.cell then one e (ordinary p e.cell) else none
    | none => some (.inj p.1 s p.2)
  else none

def embed? (c : Semantics) (es : List Row) (a b : Srt) (x : GroundTerm) :=
  if c.le a b then
    if es.isEmpty then some (lift a b x) else present c es (origin es a x) b
  else none

def embed (c : Semantics) (es : List Row) (a b : Srt) (x : GroundTerm) :=
  (embed? c es a b x).getD (.inj a b x)

/-- On already sorted overload arguments, membership is presentation of the
origin at the overload's argument sort. -/
def uncovered (c : Semantics) (es : List Row) (f : Sym) (vs : List GroundTerm) :=
  if es.isEmpty then c.uncovered f vs else
  match c.lookupOvl f with
  | none => true
  | some o => (c.ovlOver o).all fun g => !(g.args.length == o.sig.args.length &&
      vs.length == g.args.length && ((g.args.zip o.sig.args).zip vs).all
        (fun ((a,b),v) => c.le a b && (present c es (origin es b v) a).isSome))

section
variable (c : Semantics) (es : List Row)
mutual
  /-- Recursively check the existing collection, literal and constructor forms.
  An ordinary tag can only carry an untagged value outside the singleton image,
  and cannot itself target an admitted collection. -/
  def sortOf : GroundTerm → Option Srt
    | .ctor f ts => match lookupSig c.ctorSigs f with
      | some k => if sortsOf ts == some k.args then some k.result else none
      | none => match c.lookupOvl f with
        | some o => if sortsOf ts == some o.sig.args && uncovered c es f ts then some o.sig.result
                    else none
        | none => match c.lookupOpen f with
          | some k => if sortsOf ts == some k.sig.args && c.keepsRaw f ts then some k.sig.result
                      else none
          | none => none
    | .inj a b t => if c.subsorts.contains (a, b) && !t.isInj && sortOf t == some a &&
        (rowAt es b).isNone && (image es a t).isNone then some b
                    else none
    | .dv s lit => if dvOK c.lib s lit then some s else none
    | .map s es => match c.collOf s with
      | some k => match k.val with
        | some vs => if (match k.kind with | .map => keysSorted es | .rangeMap => rangesOK es | _ => false)
                        && entriesOK k.key vs es then some s
                     else none
        | none => none
      | none => none
    | .set s es => match c.collOf s, sortsOf es with
      | some k, some ss => if k.kind == .set && elemsSorted es && ss.all (· == k.key) then some s
                           else none
      | _, _ => none
    | .list s es => match c.collOf s, sortsOf es with
      | some k, some ss => if k.kind == .list && ss.all (· == k.key) then some s else none
      | _, _ => none
    termination_by structural t => t
  def sortsOf : List GroundTerm → Option (List Srt)
    | [] => some []
    | t :: ts => match sortOf t, sortsOf ts with
      | some s, some ss => some (s :: ss)
      | _, _ => none
    termination_by structural ts => ts
  def entriesOK (ks vs : Srt) : List (GroundTerm × GroundTerm) → Bool
    | [] => true
    | e :: es => entryOK ks vs e && entriesOK ks vs es
    termination_by structural es => es
  def entryOK (ks vs : Srt) : GroundTerm × GroundTerm → Bool
    | (k, v) => sortOf k == some ks && sortOf v == some vs
    termination_by structural e => e
end
end

/-! With no rows, keep the existing overload test and every recursive sorting check. -/
mutual
  theorem sortOf_nil (c : Semantics) : ∀ v, sortOf c [] v = c.sortOf v
    | .ctor f ts => by simp only [sortOf, Semantics.sortOf, sortsOf_nil c ts, uncovered, List.isEmpty_nil, ite_true]; rfl
    | .dv .. => by rw [sortOf, Semantics.sortOf]
    | .inj a b x => by simp [sortOf, Semantics.sortOf, sortOf_nil c x, rowAt, image]
    | .set s ts | .list s ts => by simp only [sortOf, Semantics.sortOf, sortsOf_nil c ts]; rfl
    | .map s xs => by simp only [sortOf, Semantics.sortOf, entriesOK_nil c xs]; rfl
    termination_by structural v => v
  theorem sortsOf_nil (c : Semantics) : ∀ ts, sortsOf c [] ts = c.sortsOf ts
    | [] => by rw [sortsOf, Semantics.sortsOf]
    | x :: xs => by simp only [sortsOf, Semantics.sortsOf, sortOf_nil c x, sortsOf_nil c xs]; rfl
    termination_by structural ts => ts
  theorem entriesOK_nil (c : Semantics) : ∀ xs k v, entriesOK c [] k v xs = c.entriesOK k v xs
    | [], _, _ => by rw [entriesOK, Semantics.entriesOK]
    | p :: xs, k, v => by simp only [entriesOK, Semantics.entriesOK, entryOK_nil c p, entriesOK_nil c xs]
    termination_by structural xs => xs
  theorem entryOK_nil (c : Semantics) : ∀ p k v, entryOK c [] k v p = c.entryOK k v p
    | (x,y), k, v => by simp only [entryOK, Semantics.entryOK, sortOf_nil c x, sortOf_nil c y]
    termination_by structural p => p
end

/-- Project a subject already known to have sort `b`, using the pattern's source
sort and the subject's origin. This path performs no recursive sort or signature check. -/
def projectSorted (c : Semantics) (es : List Row) (a b : Srt) (v : GroundTerm) : Option GroundTerm :=
  if es.isEmpty then
    if c.lies a b v then some (strip a b v) else none
  else present c es (origin es b v) a

/-- The candidate must be sorted and must re-embed to the subject. -/
def project (c : Semantics) (es : List Row) (a b : Srt) (v : GroundTerm) : Option GroundTerm := do
  if !(c.le a b) || sortOf c es v != some b then none
  else if es.isEmpty then projectSorted c es a b v
  else
    let u ← projectSorted c es a b v
    if sortOf c es u = some a ∧ embed? c es a b u = some v then some u else none

def Trans (c : Semantics) := ∀ a b d, (a,b) ∈ c.subsorts → (b,d) ∈ c.subsorts → (a,d) ∈ c.subsorts

def GraphLaw (c : Semantics) (es : List Row) := ∀ {a b v u}, c.le a b = true → sortOf c es v = some b →
  (project c es a b v = some u ↔ sortOf c es u = some a ∧ embed c es a b u = v)

def Triangle (c : Semantics) (es : List Row) := ∀ {a b d x}, c.le a b = true → c.le b d = true →
  sortOf c es x = some a → embed c es b d (embed c es a b x) = embed c es a d x

variable {c : Semantics} {es : List Row}

theorem row_facts {b e} (h : rowAt es b = some e) : e ∈ es ∧ e.coll = b :=
  ⟨List.mem_of_find?_eq_some h, beq_iff_eq.mp (List.find?_some (p := fun e : Row => e.coll == b) h)⟩

theorem no_row (H : Admitted c es) {s} (h : c.collOf s = none) : rowAt es s = none := by
  cases he : rowAt es s with
  | none => rfl
  | some e =>
    obtain ⟨hm, rfl⟩ := row_facts he
    obtain ⟨_, _, k, _, hk, _⟩ := H.typed e hm
    simp [hk] at h

private theorem trans_le (T : Trans c) {a b d} (h : c.le a b = true) (j : c.le b d = true) :
    c.le a d = true := by
  rcases OvlLaws.le_iff.mp h with rfl | h
  · exact j
  rcases OvlLaws.le_iff.mp j with rfl | j
  · exact OvlLaws.le_of_mem h
  exact OvlLaws.le_of_mem (T _ _ _ h j)

private theorem strict (H : Admitted c es) {a b} (h : (a,b) ∈ c.subsorts) : a ≠ b := by
  have hg := H.generators
  simp only [genWf, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hg
  exact (hg.1.1.1.2 _ h).2

theorem factor (H : Admitted c es) {e d} (he : rowAt es e.coll = some e)
    (h : (d,e.coll) ∈ c.subsorts) : c.le d e.cell = true := by
  have hg := H.generators
  simp only [genWf, Bool.and_eq_true, List.all_eq_true] at hg
  have hh := (hg.1.1.1.2 _ h).1
  simp only [Bool.or_eq_true, List.contains_iff_mem, he, Option.any_some] at hh
  rcases hh with hm | hh
  · obtain ⟨_, _, k, _, hk, _⟩ := H.typed e (row_facts he).1
    have hc := (hg.1.1.2 _ hm).1.1.1.2
    simp [hk] at hc
  · exact hh

theorem no_literal {s} (h : Faithful.collSortOK c s = true) (l : Lit) :
    dvOK c.lib s l = false := by
  have hh := Faithful.carrier_of_collSortOK h
  simp only [Faithful.collSortOK, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hi, hb⟩, hk⟩, ht⟩, hby⟩, hf⟩, hs⟩, hbs⟩, _⟩
  cases l <;> simp only [dvOK, hh, beq_eq_false_iff_ne.mpr hi, beq_eq_false_iff_ne.mpr hb,
    beq_eq_false_iff_ne.mpr hk, beq_eq_false_iff_ne.mpr hf, beq_eq_false_iff_ne.mpr hs,
    beq_eq_false_iff_ne.mpr hbs, ht, hby, Bool.false_and, Bool.false_or]

/-- Every sorted instance of an admitted Map has a first field of the
witnessed key sort. Covers all six ground-term constructors. -/
theorem map_coverage (H : Admitted c es) {e key} (he : e ∈ es) (hm : e.mapKey = some key)
    {x} (hx : sortOf c es x = some e.cell) :
    ∃ f k rest, x = .ctor f (k :: rest) ∧ sortOf c es k = some key := by
  obtain ⟨_, hc, coll, _, _, _, h⟩ := H.typed e he
  rw [hm] at h
  obtain ⟨_, _, _, heads, ovl, raw, sub, nodv⟩ := h
  cases x with
  | ctor f args =>
    simp only [sortOf] at hx
    split at hx
    · rename_i sig hsig
      split at hx <;> try contradiction
      rename_i hargs
      have hs := Option.some.inj hx
      have hd := heads sig (List.mem_of_find?_eq_some ((lookupSig_eq ..) ▸ hsig)) hs
      have ha := beq_iff_eq.mp hargs
      cases args with
      | nil => simp only [sortsOf, Option.some.injEq] at ha; simp [← ha] at hd
      | cons k rest =>
        refine ⟨f,k,rest,rfl,?_⟩
        simp only [sortsOf] at ha
        split at ha <;> try contradiction
        rename_i sk ss hsk hss
        rw [← Option.some.inj ha] at hd
        exact hsk.trans hd
    · split at hx
      · rename_i o ho
        split at hx <;> try contradiction
        exact (ovl o (List.mem_of_find?_eq_some ho) (Option.some.inj hx)).elim
      · split at hx <;> try contradiction
        rename_i p hp
        split at hx <;> try contradiction
        obtain ⟨hmem, hr, _⟩ := c.lookupOpen_spec hp
        exact (raw p hmem hr (Option.some.inj hx)).elim
  | inj a b w =>
    simp only [sortOf] at hx
    split at hx <;> try contradiction
    rename_i h
    simp only [Bool.and_eq_true, List.contains_iff_mem] at h
    exact (sub _ h.1.1.1.1 (Option.some.inj hx)).elim
  | dv s lit =>
    simp only [sortOf] at hx
    split at hx <;> try contradiction
    rename_i hd
    rw [Option.some.inj hx, no_literal nodv] at hd
    cases hd
  | map s xs | set s xs | list s xs =>
    simp only [sortOf] at hx
    repeat' split at hx
    all_goals first | cases (show none = some e.cell from hx) |
      (rw [← Option.some.inj hx] at hc; simp_all only [reduceCtorEq])

theorem singleton_set {x s k} (hk : c.collOf s = some k) (h : k.kind = .set) :
    sortOf c es (.set s [x]) = some s ↔ sortOf c es x = some k.key := by
  cases hx : sortOf c es x <;> simp [sortOf, sortsOf, hk, h, hx, elemsSorted]

theorem singleton_map {x key s k C} (hk : c.collOf s = some k) (h : k.kind = .map)
    (hv : k.val = some C) : sortOf c es (.map s [(key,x)]) = some s ↔
      sortOf c es key = some k.key ∧ sortOf c es x = some C := by
  simp [sortOf, hk, h, hv, keysSorted, entriesOK, entryOK]

private theorem one_total (H : Admitted c es) {e x} (he : e ∈ es) (hx : sortOf c es x = some e.cell) :
    ∃ y, one e x = some y ∧ sortOf c es y = some e.coll := by
  obtain ⟨_, _, coll, _, hk, _, h⟩ := H.typed e he
  cases hm : e.mapKey with
  | none =>
    rw [hm] at h
    exact ⟨_, by simp [one, hm], (singleton_set hk h.1).mpr (h.2 ▸ hx)⟩
  | some K =>
    rw [hm] at h
    obtain ⟨f, key, rest, rfl, hkey⟩ := map_coverage H he hm hx
    exact ⟨_, by simp [one, hm], (singleton_map hk h.1 h.2.2.1).mpr ⟨h.2.1 ▸ hkey, hx⟩⟩

theorem one_sorted_source (H : Admitted c es) {e x y} (he : e ∈ es) (ho : one e x = some y)
    (hy : sortOf c es y = some e.coll) : sortOf c es x = some e.cell := by
  obtain ⟨_, _, coll, _, hk, _, h⟩ := H.typed e he
  cases hm : e.mapKey with
  | none =>
    rw [hm] at h
    simp only [one, hm, Option.some.injEq] at ho
    subst y
    exact h.2 ▸ (singleton_set hk h.1).mp hy
  | some K =>
    rw [hm] at h
    simp only [one, hm] at ho
    split at ho <;> try contradiction
    cases ho
    exact ((singleton_map hk h.1 h.2.2.1).mp hy).2

private theorem image_of_one {e x y} (hr : rowAt es e.coll = some e) (ho : one e x = some y) :
    image es e.coll y = some (e.cell,x) := by
  simp [image, hr, member_iff.mpr ho]

private theorem image_inj (a b s : Srt) (x : GroundTerm) :
    image es s (.inj a b x) = none := by
  cases hr : rowAt es s <;> simp [image, hr, member?, entry?]

theorem inj_iff {a b x s} : sortOf c es (.inj a b x) = some s ↔
    (a,b) ∈ c.subsorts ∧ x.isInj = false ∧ sortOf c es x = some a ∧
    rowAt es b = none ∧ image es a x = none ∧ b = s := by
  rw [sortOf]
  constructor
  · intro h
    split at h <;> try contradiction
    rename_i h'
    simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, Bool.not_eq_true',
      Option.isNone_iff_eq_none] at h'
    exact ⟨h'.1.1.1.1,h'.1.1.1.2,h'.1.1.2,h'.1.2,h'.2,Option.some.inj h⟩
  · rintro ⟨hab, hx, hs, hr, hi, rfl⟩
    simp only [List.contains_iff_mem.mpr hab, hx, hs, hr, hi, beq_self_eq_true,
      Option.isNone_none, Bool.not_false, Bool.and_self, ite_true]

private theorem untag_base {s : Srt} {x : GroundTerm} (h : x.isInj = false) : untag s x = (s,x) := by
  cases x <;> first | rfl | contradiction

/-- A least origin carries a sorted term with neither a tag nor an image to peel. -/
structure Base (c : Semantics) (es : List Row) (p : Srt × GroundTerm) : Prop where
  sorted : sortOf c es p.2 = some p.1
  untagged : p.2.isInj = false
  outside : image es p.1 p.2 = none

theorem origin_base {p} (h : Base c es p) : origin es p.1 p.2 = p := by
  simp [origin, h.outside, untag_base h.untagged]

/-- At an ordinary sort, exposing a tag gives exactly the ordinary presentation
again. The source of an admitted collection is such a sort. -/
private theorem ordinary_source (H : Admitted c es) {s x} (hx : sortOf c es x = some s)
    (outside : image es s x = none) :
    let p := untag s x
    Base c es p ∧ c.le p.1 s = true ∧ ordinary p s = x := by
  by_cases ht : x.isInj = false
  · rw [untag_base ht]
    exact ⟨⟨hx,ht,outside⟩, OvlLaws.le_refl _, by simp [ordinary]⟩
  · cases x <;> try (exact (ht rfl).elim)
    rename_i a b w
    obtain ⟨hab,hw,hs,_,hi,rfl⟩ := inj_iff.mp hx
    exact ⟨⟨hs,hw,hi⟩, OvlLaws.le_of_mem hab, by simp [untag, ordinary, strict H hab]⟩

private theorem before_coll (H : Admitted c es) (T : Trans c) {d e} (he : e ∈ es)
    (hle : c.le d e.cell = true) : d ≠ e.coll := by
  intro eq
  subst d
  have h := (H.typed e he).1
  rcases OvlLaws.le_iff.mp hle with eq | back
  · exact strict H h eq.symm
  · exact strict H (T _ _ _ h back) rfl

/-- Each sorted value is the presentation of its uniquely computed origin. -/
theorem decompose (H : Admitted c es) (T : Trans c) {s x} (hx : sortOf c es x = some s) :
    let p := origin es s x
    Base c es p ∧ c.le p.1 s = true ∧ present c es p s = some x := by
  cases hi : image es s x with
  | none =>
    obtain ⟨hb,hl,ho⟩ := ordinary_source H hx hi
    simp only [origin, hi]
    refine ⟨hb, hl, ?_⟩
    by_cases ht : x.isInj = false
    · simp only [untag_base ht, present, ite_true]
    · cases x <;> try (exact (ht rfl).elim)
      obtain ⟨hab,_,_,hr,_,rfl⟩ := inj_iff.mp hx
      simp only [untag, present, strict H hab, ite_false, OvlLaws.le_of_mem hab, ite_true, hr]
  | some p =>
    simp only [image, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hi
    obtain ⟨e,hr,u,hm,rfl⟩ := hi
    obtain ⟨he,rfl⟩ := row_facts hr
    have h := H.typed e he
    have hone := member_iff.mp hm
    have hu := one_sorted_source H he hone hx
    have hn : image es e.cell u = none := by simp [image, no_row H h.2.1]
    obtain ⟨hb,hl,ho⟩ := ordinary_source H hu hn
    have hy := trans_le T hl (OvlLaws.le_of_mem h.1)
    simp only [origin, image_of_one hr hone]
    exact ⟨hb, hy, by simp only [present, before_coll H T he hl, ite_false, hy, ite_true, hr,
      hl, ho, hone]⟩

private theorem ordinary_target {p s} (hp : Base c es p) (hl : c.le p.1 s = true)
    (hr : rowAt es s = none) : sortOf c es (ordinary p s) = some s ∧ untag s (ordinary p s) = p := by
  by_cases eq : p.1 = s
  · subst s
    simpa only [ordinary, ite_true, untag_base hp.untagged, and_true] using hp.sorted
  · simp only [ordinary, eq, ite_false, untag, and_true]
    exact inj_iff.mpr ⟨OvlLaws.mem_of_le hl eq, hp.untagged, hp.sorted, hr, hp.outside, rfl⟩

/-- Presentation on an upper sort is total and preserves the least origin. -/
theorem present_total (H : Admitted c es) {p b} (hp : Base c es p) (hl : c.le p.1 b = true) :
    ∃ v, present c es p b = some v ∧ sortOf c es v = some b ∧ origin es b v = p := by
  by_cases eq : p.1 = b
  · subst b
    exact ⟨p.2, by simp [present], hp.sorted, origin_base hp⟩
  have hab := OvlLaws.mem_of_le hl eq
  cases hr : rowAt es b with
  | none =>
    obtain ⟨hs, ho⟩ := ordinary_target hp hl hr
    exact ⟨ordinary p b, by simp [present, ordinary, eq, hl, hr], hs,
      by simpa [origin, image, hr] using ho⟩
  | some e =>
    obtain ⟨he,rfl⟩ := row_facts hr
    have h := H.typed e he
    have hcell := factor H hr hab
    obtain ⟨hs,ho⟩ := ordinary_target hp hcell (no_row H h.2.1)
    obtain ⟨v,hv,hsort⟩ := one_total H he hs
    exact ⟨v, by simp only [present, eq, ite_false, hl, ite_true, hr, hcell, hv],
      hsort, by simp only [origin, image_of_one hr hv, ho]⟩

theorem embed_nil {a b x} (hl : c.le a b = true) : embed c [] a b x = lift a b x := by
  simp [embed, embed?, hl]

theorem embed_nil_injNormal {a b x} (hne : a ≠ b) (hl : c.le a b = true) :
    embed c [] a b x = injNormal a b x := (embed_nil hl).trans (OvlLaws.lift_ne hne x)

theorem project_nil {a b v} (hv : c.sortOf v = some b) (hl : c.le a b = true) :
    project c [] a b v = (if c.lies a b v then some (strip a b v) else none) := by
  simp [project, projectSorted, hl, sortOf_nil, hv]

/-- The empty-table fast path implements the same presentation on admitted
semantics. This identifies the two implementations at their computed result. -/
theorem embed?_present (H : Admitted c es) (T : Trans c) {a b x}
    (hx : sortOf c es x = some a) (hl : c.le a b = true) :
    embed? c es a b x = present c es (origin es a x) b := by
  cases es with
  | cons e es => simp [embed?, hl]
  | nil =>
    simp only [embed?, hl, ite_true, List.isEmpty_nil]
    by_cases eq : a = b
    · subst b
      rw [OvlLaws.lift_self, (decompose H T hx).2.2]
    rw [OvlLaws.lift_ne eq]
    cases x with
    | inj d a' w =>
      rw [sortOf_nil] at hx
      obtain ⟨hda,_,_,rfl⟩ := OvlLaws.sortOf_inj_iff.mp hx
      have hdb := T _ _ _ hda (OvlLaws.mem_of_le hl eq)
      simp [present, origin, rowAt, image, untag, strict H hdb, OvlLaws.le_of_mem hdb, injNormal]
    | _ => simp [present, origin, rowAt, image, untag, eq, hl, injNormal]

theorem embed_origin (H : Admitted c es) (T : Trans c) {a b x} (hx : sortOf c es x = some a)
    (hl : c.le a b = true) :
    ∃ v, embed? c es a b x = some v ∧ sortOf c es v = some b ∧ origin es b v = origin es a x := by
  obtain ⟨hp, ha, _⟩ := decompose H T hx
  obtain ⟨v,hv,hs,ho⟩ := present_total H hp (trans_le T ha hl)
  exact ⟨v, (embed?_present H T hx hl).trans hv,hs,ho⟩

theorem embed_total (H : Admitted c es) (T : Trans c) {a b x} (hx : sortOf c es x = some a)
    (hl : c.le a b = true) : ∃ v, embed? c es a b x = some v ∧ sortOf c es v = some b := by
  obtain ⟨v, hv, hs, _⟩ := embed_origin H T hx hl
  exact ⟨v,hv,hs⟩

theorem sortOf_embed (H : Admitted c es) (T : Trans c) {a b v}
    (hv : sortOf c es v = some a) (hab : c.le a b = true) :
    sortOf c es (embed c es a b v) = some b := by
  obtain ⟨w, hw, hs⟩ := embed_total H T hv hab
  simpa [embed, hw] using hs

theorem embed_at_ordinary (H : Admitted c es) (tr : Trans c) {a b v}
    (hv : sortOf c es v = some a) (hab : (a,b) ∈ c.subsorts) (hr : rowAt es b = none)
    (ht : v.isInj = false) (hi : image es a v = none) :
    embed c es a b v = .inj a b v := by
  have hl := OvlLaws.le_of_mem hab
  simp [embed, embed?_present H tr hv hl, origin, hi, untag_base ht, present, strict H hab, hl, hr]

/-- Off the collection image, a strict embedding into an ordinary target agrees
with the flattened tag, including when the source already carries a tag. -/
theorem embed_eq_injNormal (H : Admitted c es) (tr : Trans c) {a b v}
    (hv : sortOf c es v = some a) (hab : (a,b) ∈ c.subsorts)
    (hr : rowAt es b = none) (hi : image es a v = none) :
    embed c es a b v = injNormal a b v := by
  cases v with
  | inj d a' w =>
    obtain ⟨hda,_,_,_,_,rfl⟩ := inj_iff.mp hv
    have hdb := tr _ _ _ hda hab
    simp [embed, embed?_present H tr hv (OvlLaws.le_of_mem hab), origin, hi, untag,
      present, strict H hdb, OvlLaws.le_of_mem hdb, hr, injNormal]
  | _ => exact embed_at_ordinary H tr hv hab hr rfl hi

theorem origin_le_of_embed (H : Admitted c es) (tr : Trans c) {a b v w}
    (hv : sortOf c es v = some a) (hab : c.le a b = true) (he : embed c es a b v = w) :
    c.le (origin es b w).1 a = true := by
  obtain ⟨u, hu, _, ho⟩ := embed_origin H tr hv hab
  simp only [embed, hu, Option.getD_some] at he
  rw [← he, ho]
  exact (decompose H tr hv).2.1

theorem origin_of_base {s v} (ht : v.isInj = false) (hi : image es s v = none) :
    origin es s v = (s,v) := by simp [origin, hi, untag_base ht]

theorem embed_self (H : Admitted c es) (tr : Trans c) {s v} (hv : sortOf c es v = some s) :
    embed c es s s v = v := by
  simp [embed, embed?_present H tr hv (OvlLaws.le_refl _), (decompose H tr hv).2.2]

theorem project_iff (H : Admitted c es) (T : Trans c) {a b v u} (hl : c.le a b = true)
    (hv : sortOf c es v = some b) : project c es a b v = some u ↔
      sortOf c es u = some a ∧ embed c es a b u = v := by
  by_cases empty : es = []
  · subst es
    rw [sortOf_nil] at hv ⊢
    rw [project_nil hv hl, embed_nil hl]
    constructor
    · intro hp
      split at hp <;> try contradiction
      rename_i hm
      cases hp
      exact ⟨OvlLaws.sortOf_strip hv hm, OvlLaws.lift_strip hv hm⟩
    · rintro ⟨hu, rfl⟩
      simp only [OvlLaws.lies_lift hu, ite_true]
      by_cases eq : a = b
      · subst b; simp [OvlLaws.strip_self, OvlLaws.lift_self]
      rw [OvlLaws.lift_ne eq]
      cases u with
      | inj d a' w =>
        obtain ⟨hda,_,_,rfl⟩ := OvlLaws.sortOf_inj_iff.mp hu
        simp [strip, injNormal, eq, strict H hda]
      | _ => simp [strip, injNormal, eq]
  have hn : es.isEmpty = false := List.isEmpty_eq_false_iff.mpr empty
  simp only [project, projectSorted, hn, hl, hv, bne_self_eq_false, Bool.not_true, Bool.or_self, Bool.false_eq_true,
    ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨x, _, hx⟩
    split at hx <;> try contradiction
    cases hx
    rename_i h
    exact ⟨h.1, by simp [embed, h.2]⟩
  · rintro ⟨hu, rfl⟩
    obtain ⟨w, hw, _, ho⟩ := embed_origin H T hu hl
    have hp := (decompose H T hu).2.2
    simp only [embed, hw, Option.getD_some, ho, hp, Option.some.injEq, exists_eq_left', hu, and_self,
      ite_true]

/-- The hot path gives exactly the checked inverse on a sorted subject. -/
theorem projectSorted_eq (H : Admitted c es) (tr : Trans c) {a b v}
    (ab : c.le a b = true) (hv : sortOf c es v = some b) :
    projectSorted c es a b v = project c es a b v := by
  by_cases empty : es = []
  · subst es
    exact (project_nil (by simpa only [sortOf_nil] using hv) ab).symm
  have hn := List.isEmpty_eq_false_iff.mpr empty
  rw [projectSorted, if_neg (by simp [hn])]
  obtain ⟨base, _, rebuild⟩ := decompose H tr hv
  by_cases ha : c.le (origin es b v).1 a = true
  · obtain ⟨u, hu, hs, ho⟩ := present_total H base ha
    rw [hu, eq_comm, project_iff H tr ab hv]
    exact ⟨hs, by simp only [embed, embed?_present H tr hs ab, ho, rebuild, Option.getD_some]⟩
  · have ne : (origin es b v).1 ≠ a := fun h => ha (h ▸ OvlLaws.le_refl _)
    have no : present c es (origin es b v) a = none := by simp [present, ne, ha]
    simp [project, projectSorted, hn, ab, hv, no]

theorem value_laws (H : Admitted c es) (T : Trans c) : GraphLaw c es ∧ Triangle c es := by
  refine ⟨fun hl hv => project_iff H T hl hv, ?_⟩
  intro a b d x hab hbd hx
  obtain ⟨y, hy, hsy, ho⟩ := embed_origin H T hx hab
  obtain ⟨z, hz, _, _⟩ := embed_origin H T hx (trans_le T hab hbd)
  have hs : embed? c es b d y = some z := by
    rw [embed?_present H T hsy hbd, ho, ← embed?_present H T hx (trans_le T hab hbd)]
    exact hz
  simp [embed, hy, hs, hz]

theorem rowAt_of_mem {e : Row} (unique : (es.map Row.coll).Nodup) (he : e ∈ es) :
    rowAt es e.coll = some e := by
  induction es with
  | nil => cases he
  | cons hd tl ih =>
    rcases List.mem_cons.mp he with rfl | he
    · simp [rowAt]
    · have ne : hd.coll ≠ e.coll := fun eq =>
        (List.nodup_cons.mp unique).1 (eq ▸ List.mem_map_of_mem (f := Row.coll) he)
      simpa [rowAt, ne] using ih (List.nodup_cons.mp unique).2 he

/-- On the admitted edge the embedding is the row's singleton, including
the constructor's actual first field for a Map. -/
theorem one_embed (H : Admitted c es) (T : Trans c) {e x} (he : e ∈ es)
    (hx : sortOf c es x = some e.cell) :
    one e x = some (embed c es e.cell e.coll x) := by
  have ht := H.typed e he
  have edge := OvlLaws.le_of_mem ht.1
  have none : image es e.cell x = none := by simp [image, no_row H ht.2.1]
  obtain ⟨_,hl,ho⟩ := ordinary_source H hx none
  obtain ⟨y,hy,_⟩ := one_total H he hx
  simp only [embed, embed?_present H T hx edge, origin, none, present, before_coll H T he hl,
    ite_false, trans_le T hl edge, ite_true, rowAt_of_mem H.unique he, hl, ho, hy, Option.getD_some]

theorem origin_embed (H : Admitted c es) (tr : Trans c) {a b v}
    (hv : sortOf c es v = some a) (ab : c.le a b = true) :
    origin es b (embed c es a b v) = origin es a v := by
  obtain ⟨w,hw,_,ho⟩ := embed_origin H tr hv ab
  simpa only [embed,hw,Option.getD_some] using ho

theorem from_origin (H : Admitted c es) (tr : Trans c) {s v} (hv : sortOf c es v = some s) :
    let p := origin es s v
    embed c es p.1 s p.2 = v := by
  obtain ⟨base,le,rebuild⟩ := decompose H tr hv
  simp only [embed, embed?_present H tr base.sorted le, origin_base base, rebuild, Option.getD_some]

theorem origin_ctor (s : Srt) (f : Sym) (vs : List GroundTerm) :
    origin es s (.ctor f vs) = (s,.ctor f vs) := by
  cases hr : rowAt es s <;> simp [origin,image,hr,member?,entry?,untag]

end KCore.CellCollection
