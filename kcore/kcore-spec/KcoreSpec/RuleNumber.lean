/-
  A rule's number as its attributes state it, and the competitor test on two numbers
  (kk:t02-step-successors `[ruling.kore]` (1), with kk:t409-priority-not-numeral,
  kk:t410-two-priority-attributes and kk:t424-rewrite-owise-beside-another-priority). A function of
  the KORE syntax only, below both `spec k` (`SpecConv.lean`, which states the rule sentences with
  it) and the reader (`Parse.lean`, which reads a rewrite axiom's number with it): the two read the
  marks by one definition (`numOf`) and order two rules by one test (`below`).
-/
import KcoreSpec.Kore.Build

set_option autoImplicit false

namespace KCore.Spec

/-- An attribute of that name is among `as` (at any arguments). -/
def hasAttr (as : List Kore.AppPattern) (n : String) : Bool := as.any (·.head.ident.name = n)

/-- The digits 0 to 9 and nothing else, one or more, read in decimal. -/
def digits? : List Char → Option Nat
  | [] => none
  | cs => cs.foldl (fun acc c => acc.bind fun n =>
      if c.isDigit then some (10 * n + (c.toNat - '0'.toNat)) else none) (some 0)

/-- The priority `N` of `priority{}("N")`: `N`, after its escapes (the parser decodes them), one or
more of the digits 0 to 9 and nothing else, read in decimal; a leading zero changes nothing ("060"
is 60). kk:t02-step-successors `[ruling.kore]` (1). -/
def numeral? (s : String) : Option Nat := digits? s.toList

/-- `-` and then a numeral above zero ("-1", "-05"; not "-0"): the one form that states a number
below 0 under `kk:t409-priority-not-numeral#as-integer`. -/
def negNumeral (s : String) : Bool :=
  match s.toList with
  | '-' :: cs => match digits? cs with
    | some n => decide (0 < n)
    | none => false
  | _ => false

/-- What each `priority` attribute states: its number, or `none` for another form (no argument or
more than one, an argument that is no string literal, sort parameters, a string that is not digits
only: kk:t02-step-successors `[ruling.kore]` (1)). -/
def prioMarks (as : List Kore.AppPattern) : List (Option Nat) :=
  (as.filter (·.head.ident.name = "priority")).map fun a =>
    match a.sorts, a.args with
    | [], [.string n] => numeral? n
    | _, _ => none

/-- Some `priority` attribute is a negative numeral. -/
def prioNeg (as : List Kore.AppPattern) : Bool :=
  (as.filter (·.head.ident.name = "priority")).any fun a =>
    match a.sorts, a.args with
    | [], [.string n] => negNumeral n
    | _, _ => false

/-- A rule's number (kk:t02-step-successors `[ruling.kore]` (1)), with where each stated number
comes from:
- `is n`: the marks state one number (none: 50; "40" and "040", or owise and "200": that number,
  kk:t422-two-priority-attributes-one-number, kk:t246-owise-prio200-agree);
- `clash ns owise`: they state two or more: `ns` the `priority` attributes' numbers without
  repetition, and 200 where `owise` (`owise{}()` is written). Each stated number is a candidate
  (kk:t410-two-priority-attributes (3), kk:t424-rewrite-owise-beside-another-priority (2), (6));
- `unread neg`: a `priority` attribute of another form: the candidates are every number, and one
  below 0 where `neg` (kk:t409-priority-not-numeral `[ruling.kore]`, "Where it bears"). -/
inductive Num where
  | is (n : Nat)
  | clash (ns : List Nat) (owise : Bool)
  | unread (neg : Bool)
  deriving Repr, DecidableEq

/-- The catalogue entry for an equation's conflicting numbers, including the case of several
explicit numbers beside `owise` (kk:t425-eq-owise-beside-another-priority (3)). -/
def eqClashEntry (owise : Bool) : String :=
  if owise then "kk:t425-eq-owise-beside-another-priority" else "kk:t410-two-priority-attributes"

def numOf (as : List Kore.AppPattern) : Num :=
  let ps := prioMarks as
  if ps.any (·.isNone) then .unread (prioNeg as)
  else
    let ns := (ps.filterMap id).eraseDups
    let ow := hasAttr as "owise"
    match (ns ++ (if ow then [200] else [])).eraseDups with
    | [] => .is 50
    | [n] => .is n
    | _ => .clash ns ow

/-- The candidates of a number as a list; `none` for an unread one. -/
def Num.cands : Num → Option (List Nat)
  | .is n => some [n]
  | .clash ns ow => some (ns ++ (if ow then [200] else []))
  | .unread _ => none

/-- `z` is a number some reading may give: a stated number, or for an unread attribute any number
from 0 up, and any below 0 where a negative numeral is written (a superset of as-integer's one). -/
def Num.Cand (n : Num) (z : Int) : Prop :=
  match n.cands with
  | some cs => ∃ a ∈ cs, z = (a : Int)
  | none => 0 ≤ z ∨ n = .unread true

/-- The number under one reading of each open point: `larger` is
`kk:t410-two-priority-attributes#priority-larger` (else `#priority-smaller`), `owiseHolds` is
`kk:t424-rewrite-owise-beside-another-priority#priority-owise` (else `#priority-attribute`). owise
beside one priority number is t424's point; every other clash is t410's, owise's 200 a candidate
among the numbers (t424 (6)). `none` for an unread number, which these readings do not name. -/
def Num.under (larger owiseHolds : Bool) : Num → Option Nat
  | .is n => some n
  | .clash ns ow =>
    if ow && ns.length == 1 then (if owiseHolds then some 200 else ns.head?)
    else
      let cs := ns ++ (if ow then [200] else [])
      cs.head?.map fun h => if larger then cs.foldl max h else cs.foldl min h
  | .unread _ => none

mutual
  /-- `s` is an instance of the sort pattern `p`, each sort variable matching any sort on its own
  (an over-approximation: a repeated variable is not required to match one sort). -/
  def sortInst : Kore.KSort → Kore.KSort → Bool
    | .var _, _ => true
    | .ctor c ps, .ctor d ss => decide (c = d) && sortInstList ps ss
    | .ctor _ _, .var _ => false
  def sortInstList : List Kore.KSort → List Kore.KSort → Bool
    | [], [] => true
    | p :: ps, s :: ss => sortInst p s && sortInstList ps ss
    | _, _ => false
end

/-- A competitor test's answer. -/
inductive Comp where
  | yes
  | no
  | unsure
  deriving Repr, DecidableEq

/-- `below` for two lists of candidates. -/
def belowL (cs rs : List Nat) : Comp :=
  if cs.all (fun a => rs.all (fun b => decide (a < b))) then .yes
  else if cs.all (fun a => rs.all (fun b => decide (b ≤ a))) then .no else .unsure

/-- The test by candidates, each rule's taken on its own (`below` uses it where a number has no
uniform reading): `yes` where every candidate of
`c` is below every candidate of `r`, `no` where none is below any, `unsure` otherwise
(`below_yes`, `below_no`). Each rule's candidates are taken on their own.
- Against one number q, a rule stating numbers from N1 to N2 is `unsure` exactly where
  N1 ≤ q < N2 (is q below it: its own guard) or N1 < q ≤ N2 (is it below q: the other's guard):
  `belowL_is_unsure`, `belowL_unsure_is`. Together N1 ≤ q ≤ N2, as
  kk:t410-two-priority-attributes and kk:t424-rewrite-owise-beside-another-priority `[ruling.kore]`
  "Where it bears" state.
- An unread number is below q under some candidate and not under another for every q above 0; at
  q = 0 only a negative candidate is below (kk:t409-priority-not-numeral `[ruling.kore]`). No
  number is below it under every candidate, nor above it.
- Sound for every number, and exact against one number q. For two rules that each state two
  numbers it may hold open a pair the readings order alike ({40, 60} beside {50, 70}): `below`. -/
def belowC (c r : Num) : Comp :=
  match r.cands with
  | none => .unsure
  | some rs =>
    match c.cands with
    | some cs => belowL cs rs
    | none => if c = .unread false ∧ rs.all (fun b => decide (b = 0)) then .no else .unsure

/-- A number with a uniform reading: one stated number, or the two of
kk:t410-two-priority-attributes (two `priority` numbers, no owise) or of
kk:t424-rewrite-owise-beside-another-priority (owise beside one `priority` number). Three or more
stated numbers are candidates each (t410 (3), t424 (6)), and the entries name no reading that gives
a middle one; an unread number's `unstated` reading is no one number. Those are tested by
candidates (`belowC`). -/
def Num.two : Num → Bool
  | .is _ => true
  | .clash [_, _] false => true
  | .clash [_] true => true
  | _ => false

/-- The reading assignments: t410's reading (`priority-larger` or `priority-smaller`) and t424's
(`priority-owise` or `priority-attribute`), each one reading for every rule of the text (t410 and
t424 `[ruling.kore]` "Where it bears": "A reading gives every axiom of the form ..."). -/
def uniformReadings : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

theorem mem_uniformReadings (ρ : Bool × Bool) : ρ ∈ uniformReadings := by
  rcases ρ with ⟨_ | _, _ | _⟩ <;> simp [uniformReadings]

/-- `c`'s number is below `r`'s under the reading assignment `ρ`. -/
def ltAt (c r : Num) (ρ : Bool × Bool) : Bool :=
  match c.under ρ.1 ρ.2, r.under ρ.1 ρ.2 with
  | some x, some y => decide (x < y)
  | _, _ => false

/-- Whether a rule of number `c` is tried before one of number `r`. Where both numbers have uniform
readings (`Num.two`): `yes` where `c` is below `r` under every reading assignment, `no` where under
none, `unsure` where two assignments part (`below_yes`, `below_no`, `below_unsure_parts`: exact).
Two rules that each state two numbers move together under one reading, so {40, 60} beside {50, 70}
is `yes`. Elsewhere the test by candidates (`belowC`). -/
def below (c r : Num) : Comp :=
  if c.two && r.two then
    if uniformReadings.all (ltAt c r) then .yes
    else if uniformReadings.all (fun ρ => !ltAt c r ρ) then .no else .unsure
  else belowC c r

/-! ### The statement the competitor test meets -/

theorem belowC_yes {c r : Num} {x y : Int} (h : belowC c r = .yes) (hx : c.Cand x) (hy : r.Cand y) :
    x < y := by
  unfold belowC at h
  unfold Num.Cand at hx hy
  cases hr : r.cands with
  | none => rw [hr] at h; cases h
  | some rs =>
    cases hc : c.cands with
    | none => rw [hr, hc] at h; simp only at h; split at h <;> cases h
    | some cs =>
      rw [hr, hc] at h; rw [hr] at hy; rw [hc] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      simp only [belowL] at h
      split at h
      · rename_i hall
        have := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall a ha) b hb)
        exact Int.ofNat_lt.mpr this
      · split at h <;> cases h

theorem belowC_no {c r : Num} {x y : Int} (h : belowC c r = .no) (hx : c.Cand x) (hy : r.Cand y) :
    ¬ x < y := by
  unfold belowC at h
  unfold Num.Cand at hx hy
  cases hr : r.cands with
  | none => rw [hr] at h; cases h
  | some rs =>
    rw [hr] at hy
    obtain ⟨b, hb, rfl⟩ := hy
    cases hc : c.cands with
    | none =>
      rw [hr, hc] at h; rw [hc] at hx; simp only at h
      split at h
      · rename_i hz
        have hb0 : b = 0 := of_decide_eq_true (List.all_eq_true.mp hz.2 b hb)
        rcases hx with hx | hx
        · subst hb0; omega
        · rw [hz.1] at hx; cases hx
      · cases h
    | some cs =>
      rw [hr, hc] at h; rw [hc] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      simp only [belowL] at h
      split at h
      · cases h
      · split at h
        · rename_i hall
          have := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall a ha) b hb)
          omega
        · cases h

/-- Against one number `q`, a number of candidates `rs` is open as to "q is below it" exactly where
some candidate is at most q and some is above it: N1 ≤ q < N2. -/
theorem belowL_is_unsure (q : Nat) (rs : List Nat) :
    belowL [q] rs = .unsure ↔ (∃ a ∈ rs, a ≤ q) ∧ (∃ b ∈ rs, q < b) := by
  unfold belowL
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  by_cases h1 : rs.all (fun b => decide (q < b)) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    have h1' := List.all_eq_true.mp h1
    constructor
    · intro h; cases h
    · rintro ⟨⟨a, ha, haq⟩, _⟩; have := of_decide_eq_true (h1' a ha); omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : rs.all (fun b => decide (b ≤ q)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      have h2' := List.all_eq_true.mp h2
      constructor
      · intro h; cases h
      · rintro ⟨_, ⟨b, hb, hqb⟩⟩; have := of_decide_eq_true (h2' b hb); omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      have e1 : ∃ a ∈ rs, a ≤ q := Classical.byContradiction fun hne =>
        h1 (List.all_eq_true.mpr fun b hb => decide_eq_true (Nat.lt_of_not_le fun hle => hne ⟨b, hb, hle⟩))
      have e2 : ∃ b ∈ rs, q < b := Classical.byContradiction fun hne =>
        h2 (List.all_eq_true.mpr fun b hb => decide_eq_true (Nat.le_of_not_lt fun hlt => hne ⟨b, hb, hlt⟩))
      exact ⟨fun _ => ⟨e1, e2⟩, fun _ => rfl⟩

/-- And as to "it is below q" exactly where some candidate is below q and some is not:
N1 < q ≤ N2. -/
theorem belowL_unsure_is (q : Nat) (cs : List Nat) :
    belowL cs [q] = .unsure ↔ (∃ a ∈ cs, a < q) ∧ (∃ b ∈ cs, q ≤ b) := by
  unfold belowL
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  by_cases h1 : cs.all (fun a => decide (a < q)) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    have h1' := List.all_eq_true.mp h1
    constructor
    · intro h; cases h
    · rintro ⟨_, ⟨b, hb, hqb⟩⟩; have := of_decide_eq_true (h1' b hb); omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : cs.all (fun a => decide (q ≤ a)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      have h2' := List.all_eq_true.mp h2
      constructor
      · intro h; cases h
      · rintro ⟨⟨a, ha, haq⟩, _⟩; have := of_decide_eq_true (h2' a ha); omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      have e1 : ∃ b ∈ cs, q ≤ b := Classical.byContradiction fun hne =>
        h1 (List.all_eq_true.mpr fun b hb => decide_eq_true (Nat.lt_of_not_le fun hle => hne ⟨b, hb, hle⟩))
      have e2 : ∃ a ∈ cs, a < q := Classical.byContradiction fun hne =>
        h2 (List.all_eq_true.mpr fun b hb => decide_eq_true (Nat.le_of_not_lt fun hlt => hne ⟨b, hb, hlt⟩))
      exact ⟨fun _ => ⟨e2, e1⟩, fun _ => rfl⟩

/-- `z` is the number of `n` under the reading assignment `ρ`: the reading's number where `n` has
uniform readings, a candidate otherwise. -/
def Num.At (ρ : Bool × Bool) (n : Num) (z : Int) : Prop :=
  (n.two = true → ∃ p : Nat, n.under ρ.1 ρ.2 = some p ∧ z = (p : Int)) ∧ n.Cand z

theorem below_yes {c r : Num} {ρ : Bool × Bool} {x y : Int} (h : below c r = .yes)
    (hx : c.At ρ x) (hy : r.At ρ y) : x < y := by
  unfold below at h
  split at h
  · rename_i ht
    simp only [Bool.and_eq_true] at ht
    obtain ⟨p, hp, rfl⟩ := hx.1 ht.1
    obtain ⟨q, hq, rfl⟩ := hy.1 ht.2
    split at h
    · rename_i hall
      have := List.all_eq_true.mp hall ρ (mem_uniformReadings ρ)
      simp only [ltAt, hp, hq] at this
      exact Int.ofNat_lt.mpr (of_decide_eq_true this)
    · split at h <;> cases h
  · exact belowC_yes h hx.2 hy.2

theorem below_no {c r : Num} {ρ : Bool × Bool} {x y : Int} (h : below c r = .no)
    (hx : c.At ρ x) (hy : r.At ρ y) : ¬ x < y := by
  unfold below at h
  split at h
  · rename_i ht
    simp only [Bool.and_eq_true] at ht
    obtain ⟨p, hp, rfl⟩ := hx.1 ht.1
    obtain ⟨q, hq, rfl⟩ := hy.1 ht.2
    split at h
    · cases h
    · split at h
      · rename_i hall
        have := List.all_eq_true.mp hall ρ (mem_uniformReadings ρ)
        simp only [ltAt, hp, hq, Bool.not_eq_true', decide_eq_false_iff_not] at this
        intro hlt; exact this (Int.ofNat_lt.mp hlt)
      · cases h
  · exact belowC_no h hx.2 hy.2

/-- **Exact.** Where both numbers have uniform readings and the test is `unsure`, two reading
assignments part: `c` is below `r` under one and not under the other. -/
theorem below_unsure_parts {c r : Num} (hc : c.two = true) (hr : r.two = true)
    (h : below c r = .unsure) : ∃ ρ ρ', ltAt c r ρ = true ∧ ltAt c r ρ' = false := by
  unfold below at h
  simp only [hc, hr, Bool.and_self, ite_true] at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      have e1 : ∃ ρ', ltAt c r ρ' = false := Classical.byContradiction fun hne =>
        h1 (List.all_eq_true.mpr fun ρ _ => by
          cases hl : ltAt c r ρ
          · exact absurd ⟨ρ, hl⟩ hne
          · rfl)
      have e2 : ∃ ρ, ltAt c r ρ = true := Classical.byContradiction fun hne =>
        h2 (List.all_eq_true.mpr fun ρ _ => by
          cases hl : ltAt c r ρ
          · rfl
          · exact absurd ⟨ρ, hl⟩ hne)
      obtain ⟨ρ, hρ⟩ := e2
      obtain ⟨ρ', hρ'⟩ := e1
      exact ⟨ρ, ρ', hρ, hρ'⟩

/-- Each named reading's number is a candidate, so `ruleState_competitors` holds of it. -/
theorem Num.under_cand {n : Num} {l o : Bool} {p : Nat} (h : n.under l o = some p) : n.Cand p := by
  have foldMem : ∀ (f : Nat → Nat → Nat), (∀ a b, f a b = a ∨ f a b = b) →
      ∀ (cs : List Nat) (h0 : Nat), cs.foldl f h0 = h0 ∨ cs.foldl f h0 ∈ cs := by
    intro f hf cs
    induction cs with
    | nil => intro h0; exact .inl rfl
    | cons a as ih =>
      intro h0
      show List.foldl f (f h0 a) as = h0 ∨ List.foldl f (f h0 a) as ∈ a :: as
      rcases ih (f h0 a) with e | m
      · rw [e]
        rcases hf h0 a with e' | e'
        · exact .inl e'
        · exact .inr (by rw [e']; simp)
      · exact .inr (List.mem_cons_of_mem _ m)
  unfold Num.Cand
  cases n with
  | is n => simp [Num.under] at h; exact ⟨n, by simp, by simp [h]⟩
  | unread neg => simp [Num.under] at h
  | clash ns ow =>
    simp only [Num.under] at h
    simp only [Num.cands]
    split at h
    · rename_i hc
      split at h
      · simp only [Bool.and_eq_true] at hc
        cases h; exact ⟨200, by simp [hc.1], rfl⟩
      · cases ns with
        | nil => cases h
        | cons a as => cases h; exact ⟨p, by simp, rfl⟩
    · cases hcs : ns ++ (if ow = true then [200] else []) with
      | nil => rw [hcs] at h; cases h
      | cons a as =>
        rw [hcs] at h
        simp only [List.head?, Option.map] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        split
        · rcases foldMem max (fun a b => by omega) (a :: as) a with e | m
          · rw [e]; simp
          · exact m
        · rcases foldMem min (fun a b => by omega) (a :: as) a with e | m
          · rw [e]; simp
          · exact m

/-- What `numOf` gives: an unread number, one number, or a clash with a stated number. -/
theorem numOf_cases (as : List Kore.AppPattern) :
    (∃ neg, numOf as = .unread neg) ∨ (∃ n, numOf as = .is n) ∨
    (∃ ns ow, numOf as = .clash ns ow ∧ ns ++ (if ow then [200] else []) ≠ []) := by
  unfold numOf
  dsimp only
  split
  · exact .inl ⟨_, rfl⟩
  · split
    · exact .inr (.inl ⟨_, rfl⟩)
    · exact .inr (.inl ⟨_, rfl⟩)
    · rename_i hnil _
      refine .inr (.inr ⟨_, _, rfl, fun he => hnil ?_⟩)
      rw [he]; rfl

theorem Num.two_under {n : Num} (h : n.two = true) (l o : Bool) : ∃ p, n.under l o = some p := by
  unfold Num.two at h
  split at h
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · cases o <;> exact ⟨_, rfl⟩
  · cases h

/-- A number of `n` under `ρ`: the reading's, or where the readings name none a stated one (50 for
an unread number, `unread-is-50`). -/
def Num.pick (ρ : Bool × Bool) (n : Num) : Nat :=
  match n.under ρ.1 ρ.2 with
  | some p => p
  | none => match n.cands with
    | some (a :: _) => a
    | _ => 50

theorem numOf_pick_at (as : List Kore.AppPattern) (ρ : Bool × Bool) :
    (numOf as).At ρ (((numOf as).pick ρ : Nat) : Int) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := Num.two_under h ρ.1 ρ.2
    exact ⟨p, hp, by simp [Num.pick, hp]⟩
  · cases hu : (numOf as).under ρ.1 ρ.2 with
    | some p =>
      have := Num.under_cand hu
      simpa [Num.pick, hu] using this
    | none =>
      rcases numOf_cases as with ⟨neg, e⟩ | ⟨n, e⟩ | ⟨ns, ow, e, hne⟩
      · rw [e]; unfold Num.Cand; simp [Num.cands, Num.pick, Num.under]
      · rw [e] at hu; simp [Num.under] at hu
      · rw [e] at hu ⊢
        unfold Num.Cand
        cases hcs : ns ++ (if ow = true then [200] else []) with
        | nil => exact absurd hcs hne
        | cons a t => simp [Num.cands, Num.pick, hu, hcs]

theorem ltAt_pick {c r : Num} (hc : c.two = true) (hr : r.two = true) (ρ : Bool × Bool) :
    ltAt c r ρ = decide (c.pick ρ < r.pick ρ) := by
  obtain ⟨p, hp⟩ := Num.two_under hc ρ.1 ρ.2
  obtain ⟨q, hq⟩ := Num.two_under hr ρ.1 ρ.2
  simp [ltAt, Num.pick, hp, hq]

/-! ## The number a rule is read at, and the whole-text test -/

/-- The least number a rule's marks state; 50 where they state none that is read. The reader reads
a rewrite axiom at it, and only where the text's rules are ordered alike under every uniform
reading (`firstOpen`): there the rules below it by `least` are its competitors under each reading
(`settled_lt_iff`). -/
def Num.least : Num → Nat
  | .is n => n
  | .clash ns ow => match ns ++ (if ow then [200] else []) with
    | [] => 50
    | a :: as => as.foldl min a
  | .unread _ => 50

/-- Under unstated, all natural ranks are possible even for a string beginning with a minus. -/
def Num.unstated : Num → Num
  | .unread _ => .unread false
  | n => n

/-- Two or more distinct explicit numerals select the least stated rank, including owise's 200. -/
def Num.prioritySmaller : Num → Num
  | n@(.clash (_ :: _ :: _) _) => .is n.least
  | n => n

/-- Apply one of the two readings of an equation with owise and one explicit number.
All other open points keep their candidates. -/
def Num.equationReading (owise : Bool) : Num → Num
  | .clash [n] true => .is (if owise then 200 else n)
  | n => n

/-- The registry's `equation-owise-beside-priority` policy for
kk:t425-eq-owise-beside-another-priority (2)–(3). A single distinct explicit
number beside owise selects the lesser stated number. Other open points keep their candidates. -/
def Num.equationPolicy : Num → Num
  | .clash [n] true => .is (min n 200)
  | n => n

/-- Below 200 the selected reading is the priority attribute. At or above 200
the owise reading gives the least number. The choice is one of the two stated readings. -/
theorem equationPolicy_reading (n : Nat) (larger : Bool) :
    (Num.clash [n] true).under larger (decide (200 ≤ n)) =
      some (Num.clash [n] true).equationPolicy.least := by
  by_cases h : 200 ≤ n
  · simp [Num.under, Num.equationPolicy, Num.least, h, Nat.min_eq_right h]
  · simp [Num.under, Num.equationPolicy, Num.least, h, Nat.min_eq_left (by omega : n ≤ 200)]

theorem equationPolicy_eq_reading (n : Nat) :
    (Num.clash [n] true).equationPolicy =
      (Num.clash [n] true).equationReading (decide (200 ≤ n)) := by
  by_cases h : 200 ≤ n <;> simp [Num.equationReading, Num.equationPolicy, h, Nat.min_def] <;> omega

theorem foldl_min_mem (as : List Nat) (a : Nat) : as.foldl min a = a ∨ as.foldl min a ∈ as := by
  induction as generalizing a with
  | nil => exact .inl rfl
  | cons b bs ih =>
    rw [List.foldl_cons]
    rcases ih (min a b) with e | m
    · rw [e]
      rcases Nat.le_total a b with h | h
      · exact .inl (Nat.min_eq_left h)
      · exact .inr (by rw [Nat.min_eq_right h]; exact List.mem_cons_self)
    · exact .inr (List.mem_cons_of_mem _ m)

/-- The least number is a candidate, where the marks state a number or none is read. -/
theorem Num.least_cand {n : Num} (hwf : n.cands ≠ some []) : n.Cand n.least := by
  cases n with
  | is n => exact ⟨n, by simp, rfl⟩
  | unread neg => exact .inl (by simp [Num.least])
  | clash ns ow =>
    simp only [Num.cands, ne_eq, Option.some.injEq] at hwf
    simp only [Num.Cand, Num.cands, Num.least]
    generalize ns ++ (if ow then [200] else []) = cs at hwf
    cases cs with
    | nil => exact absurd rfl hwf
    | cons a as =>
      rcases foldl_min_mem as a with e | m
      · exact ⟨a, List.mem_cons_self, by dsimp only; rw [e]⟩
      · exact ⟨_, List.mem_cons_of_mem _ m, rfl⟩

theorem Num.at_under {n : Num} {ρ : Bool × Bool} {p : Nat} (h : n.under ρ.1 ρ.2 = some p) : n.At ρ p :=
  ⟨fun _ => ⟨p, h, rfl⟩, Num.under_cand h⟩

/-- A number with uniform readings has its least number under one of them. -/
theorem Num.two_least_attained {n : Num} (h : n.two = true) : ∃ ρ : Bool × Bool, n.under ρ.1 ρ.2 = some n.least := by
  unfold Num.two at h
  split at h
  · exact ⟨(false, false), rfl⟩
  · exact ⟨(false, false), by simp [Num.under, Num.least]⟩
  · rename_i a
    rcases Nat.le_total a 200 with h' | h'
    · exact ⟨(false, false), by simp [Num.under, Num.least, Nat.min_eq_left h']⟩
    · exact ⟨(false, true), by simp [Num.under, Num.least, Nat.min_eq_right h']⟩
  · cases h

/-- Under every uniform reading its number is at least its least number. -/
theorem Num.two_least_le {n : Num} (h : n.two = true) (ρ : Bool × Bool) :
    ∃ p, n.under ρ.1 ρ.2 = some p ∧ n.least ≤ p := by
  unfold Num.two at h
  split at h
  · exact ⟨_, rfl, Nat.le_refl _⟩
  · rename_i a b
    rcases ρ with ⟨l, o⟩
    cases l
    · exact ⟨min a b, by simp [Num.under], show min a b ≤ min a b from Nat.le_refl _⟩
    · exact ⟨max a (max a b), by simp [Num.under],
        show min a b ≤ max a (max a b) from Nat.le_trans (Nat.min_le_left a b) (Nat.le_max_left a _)⟩
  · rename_i a
    rcases ρ with ⟨l, o⟩
    cases o
    · exact ⟨a, by simp [Num.under], show min a 200 ≤ a from Nat.min_le_left _ _⟩
    · exact ⟨200, by simp [Num.under], show min a 200 ≤ 200 from Nat.min_le_right _ _⟩
  · cases h

theorem Num.least_attained {n : Num} (hwf : n.cands ≠ some []) : ∃ ρ : Bool × Bool, n.At ρ n.least := by
  by_cases ht : n.two = true
  · obtain ⟨ρ, h⟩ := Num.two_least_attained ht
    exact ⟨ρ, Num.at_under h⟩
  · exact ⟨(false, false), fun h => absurd h ht, Num.least_cand hwf⟩

theorem Num.least_le_at {n : Num} (hwf : n.cands ≠ some []) (ρ : Bool × Bool) :
    ∃ p : Nat, n.At ρ p ∧ n.least ≤ p := by
  by_cases ht : n.two = true
  · obtain ⟨p, h, hle⟩ := Num.two_least_le ht ρ
    exact ⟨p, Num.at_under h, hle⟩
  · exact ⟨n.least, ⟨fun h => absurd h ht, Num.least_cand hwf⟩, Nat.le_refl _⟩

/-- Where the test answers `yes`, the least numbers are so ordered. -/
theorem below_yes_least {c r : Num} (h : below c r = .yes) (hc : c.cands ≠ some []) (hr : r.cands ≠ some []) :
    c.least < r.least := by
  obtain ⟨ρ, hy⟩ := Num.least_attained hr
  obtain ⟨p, hx, hle⟩ := Num.least_le_at hc ρ
  have := below_yes h hx hy
  omega

/-- Where the test answers `no`, the least numbers are not so ordered. -/
theorem below_no_least {c r : Num} (h : below c r = .no) (hc : c.cands ≠ some []) (hr : r.cands ≠ some []) :
    ¬ c.least < r.least := by
  obtain ⟨ρ, hx⟩ := Num.least_attained hc
  obtain ⟨p, hy, hle⟩ := Num.least_le_at hr ρ
  have := below_no h hx hy
  omega

/-- The marks of a text state a number, or none that is read. -/
theorem numOf_cands_ne_nil (as : List Kore.AppPattern) : (numOf as).cands ≠ some [] := by
  rcases numOf_cases as with ⟨neg, h⟩ | ⟨n, h⟩ | ⟨ns, ow, h, hne⟩
  · rw [h]; simp [Num.cands]
  · rw [h]; simp [Num.cands]
  · rw [h]; simpa [Num.cands] using hne

/-- A rule as the competitor test reads it: what names it (its axiom's place), whether it has sort
parameters, its sort and its number. -/
structure Stated where
  id : Nat
  params : Bool
  sort : Kore.KSort
  num : Num

/-- The rule stands at sort `S` (`SpecConv.reaches`). -/
def Stated.reaches (c : Stated) (S : Kore.KSort) : Bool :=
  decide (c.sort = S) || (c.params && sortInst c.sort S)

/-- The first other rule standing at `r`'s sort whose being below `r` the uniform readings do not
agree on (`below` answers `unsure`). -/
def openAgainst (rs : List Stated) (r : Stated) : Option Stated :=
  rs.find? fun c => decide (c.id ≠ r.id) && c.reaches r.sort && decide (below c.num r.num = .unsure)

def Num.plain : Num → Bool
  | .is _ => true
  | _ => false

/-- The whole-text test: the first rule with another whose order against it is open, none where
every pair of rules at one sort is ordered alike under every uniform reading. A text whose rules
each state one number has none (`below_is_is`), and is not searched. -/
def firstOpen (rs : List Stated) : Option (Stated × Stated) :=
  if rs.all (·.num.plain) then none else rs.findSome? fun r => (openAgainst rs r).map (r, ·)

theorem below_is_is (a b : Nat) : below (.is a) (.is b) ≠ .unsure := by
  by_cases h : a < b <;> simp [below, Num.two, uniformReadings, ltAt, Num.under, h]

/-- Where the whole-text test finds nothing, the test answers `yes` or `no` at every pair. -/
theorem firstOpen_none {rs : List Stated} (h : firstOpen rs = none) {r c : Stated} (hr : r ∈ rs) (hc : c ∈ rs)
    (hne : c.id ≠ r.id) (hre : c.reaches r.sort = true) : below c.num r.num ≠ .unsure := by
  unfold firstOpen at h
  split at h
  · rename_i hall
    have hp := List.all_eq_true.mp hall
    have h1 := hp r hr
    have h2 := hp c hc
    cases hcn : c.num <;> cases hrn : r.num <;> simp [hcn, hrn, Num.plain] at h1 h2
    exact below_is_is _ _
  · intro hu
    have := List.findSome?_eq_none_iff.mp h r hr
    simp only [Option.map_eq_none_iff, openAgainst, List.find?_eq_none] at this
    exact this c hc (by simp [hne, hre, hu])

/-- **Reading at the least number is every uniform reading's order.** Where the whole-text test
finds nothing, a rule `c` standing at `r`'s sort is below `r` under a uniform reading `ρ` exactly
when its least number is below `r`'s. -/
theorem settled_lt_iff {rs : List Stated} (h : firstOpen rs = none) {r c : Stated} (hr : r ∈ rs) (hc : c ∈ rs)
    (hne : c.id ≠ r.id) (hre : c.reaches r.sort = true) (hcw : c.num.cands ≠ some []) (hrw : r.num.cands ≠ some [])
    {ρ : Bool × Bool} {x y : Int} (hx : c.num.At ρ x) (hy : r.num.At ρ y) :
    x < y ↔ c.num.least < r.num.least := by
  have hs := firstOpen_none h hr hc hne hre
  cases hb : below c.num r.num with
  | yes => exact ⟨fun _ => below_yes_least hb hcw hrw, fun _ => below_yes hb hx hy⟩
  | no => exact ⟨fun hlt => absurd hlt (below_no hb hx hy), fun hlt => absurd hlt (below_no_least hb hcw hrw)⟩
  | unsure => exact absurd hb hs

end KCore.Spec
