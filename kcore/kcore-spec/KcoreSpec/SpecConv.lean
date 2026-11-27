/-
  The conventions of `spec k` (spike/Statements.lean; lane L2b): sentences a catalogue entry rules
  for a KORE text beyond what it writes, and the readings of the entries still open. Like
  `Spec.lean`, every definition here is a function of the KORE text (`Kore.Definition`) and of the
  catalogue's rulings only: no `Semantics` is built or read, and no item of Γ is reused. Each
  sentence is a KORE axiom, translated by the same `trAxiom` as the written ones.

  **The step (kk:t02-step-successors `[ruling.kore]`, entry.toml:61-102, with t03, t04, t05, t246).**
  - A rule is a rewrite axiom `\rewrites{S}(L, R)` of the text that is no claim (`rules`; t02:90).
  - Its number (`numOf`, t02:67-70): `N` for `priority{}("N")`, `N` after its escapes one or more
    decimal digits and nothing else ("060" is 60); 200 for `owise{}()`; 50 for neither. Marks that
    state one number give it. Two or more stated numbers are open only where they order the rule
    differently against another rule of its sort (`below`, `ruleState_competitors`): owise beside
    one priority number is `kk:t424-rewrite-owise-beside-another-priority#{priority-attribute,priority-owise}`,
    every other case `kk:t410-two-priority-attributes#{priority-smaller,priority-larger}`. A
    priority attribute of any other form leaves the number open, with no default, wherever another
    rule stands at the sort (`kk:t409-priority-not-numeral#{unread-is-50,unstated,as-integer}`).
  - (1) and (3): the axiom enters as `\rewrites{S}(\and{S}(L, \not{S}(A_p), \ceil{S,S}(R)), R)`
    (t02:74-75, 92), `A_p` the disjunction over the competitors (rules of sort S of a smaller number,
    t02:75) of `∃x'. App'`, and `\rewrites{S}(\and{S}(L, \ceil{S,S}(R)), R)` where there is none.
    `\ceil(R)` takes R whole, whatever its shape (t02:93): nothing here reads it.
  - App' is t03-applied-rule-blocks's open point (t03 entry.toml:95-100): `applied-blocks`: the
    competitor's left side; `undefined-rhs-does-not-block`: `\and{S}(L_c, \ceil{S,S}(R°_c))`, R° read
    off R's written form (`rhsCore?`). A sentence the two readings give alike is in spec; the others
    enter through the reading's items.
  - (2) the closure (kk:t02-step-successors `[ruling.kore]` (2)): "one at each sort S of the text",
    and "The scope is every sort, not only the configuration's". A sort of the text is a ground
    sort over its declared sort constructors (`groundSort`): a declared sort with sort parameters
    is a constructor, and each of its instances (`MInt{s}`, and `MInt{MInt{s}}`, without end) is a
    sort with its own closure. The sentence at S:
    `\implies{S}(\next{S}(Y:S), \or{S}(D_1, …, D_n))`, `D_i = ∃x_i. \and{S}(G_i, \in{S,S}(Y:S, R_i))`,
    `G_i` the restricted left side of rule i, `Y` fresh. "Where no rewrite axiom has sort S the
    disjunction has no disjunct and is \bottom{S}()": `\implies{S}(\next{S}(Y:S), \bottom{S}())`.
    The sorts are infinitely many where a constructor has a parameter, so the closures are a
    schema (`closureSchema`, in `specFull` and, where they read App', in `readingsFull`), every
    ground sort of the text in it (`closureSchema_noRule`: `\bottom` wherever no rule stands).
    `stepSpec`/`stepReading` list the same sentences at the finitely many sorts of `closureSorts`
    (the declared sorts without parameters and the rules' ground sorts), which the tie reads.
  - "A rewrite axiom with sort parameters stands for its instances, and enters (1), (2) and (3)
    instance by instance, at the sort of each" (t02 (2)). That is ruled, and no open point. KCore
    does not form the instances yet (ticket param-sort-closure): the rule's own sentence, the
    closure at each ground sort an instance may have (`reaches`), and the guards there are left
    unstated, and listed by `stepUnformed`, never by `stepOpen`. The theory is then weaker at
    those sorts, never wrong.
  - Open (`stepOpen`, in neither spec nor the readings), each with its reading names
    (`StepOpen.keys`):
    - a rule whose number is open, and the sentences whose form depends on it (t02:69-71);
    - a rule with a free set variable (t02:89): the closure at its sort and the guard of every rule
      it competes with (`kk:t411-rewrite-free-set-variable#{model-condition,outside-step}`);
    - a text that declares more than one `sortInjection{}()` symbol (kk:t399-inj-coherence-convention `[ruling.kore]` (4),
      entry.toml:76): no injection sentence, and the text is listed.

  **Injections (kk:t399-inj-coherence-convention, kk:t401-inj-ctor-distinct), in spec.** Both are
  settled, and each `[ruling.kore]` states its test and its sentences. The subsort relation is the
  pairs `(A, B)` of the attributes `subsort{A, B}()` of the text's axioms, closed under transitivity;
  the injection is the one symbol declared with `sortInjection{}()`, applied as `inj{A, B}`; a text
  that declares none, or more than one, gets no injection sentence (t399 (4)).
  - the triangle at every chain `A < B < C` (t399 (5)):
    `axiom{R} \equals{C, R}(inj{B, C}(inj{A, B}(X:A)), inj{A, C}(X:A))`;
  - injectivity at each pair `A < B` (t399 (5)):
    `axiom{} \implies{B}(\and{B}(inj{A, B}(X0:A), inj{A, B}(Y0:A)), inj{A, B}(\and{A}(X0:A, Y0:A)))`;
  - two injections apart (t401 (6), at the pairs `S1 < S`, `S2 < S`, `S1 ≠ S2`, no sort `D` below or
    equal to both): `axiom{} \not{S}(\and{S}(inj{S1,S}(X0:S1), inj{S2,S}(Y0:S2)))`;
  - a symbol apart from each injection into its sort (t401 (6)), at each symbol `c : S1 … Sn -> S`
    and pair `S' < S` the scope test of t401 (4) selects (`ctorApartScope`: `S` not `SortK`, `S` not below
    or equal to `S'`; a symbol sentence, not a hooked-symbol sentence; none of `function{}()`,
    `sortInjection{}()`, `anywhere{}()`, `macro{}()`, `macro-rec{}()`, `alias{}()`, `alias-rec{}()`,
    `idem{}()`, `unit{}()`; no axiom whose attributes hold `symbol-overload{}()` names `c`):
    `axiom{} \not{S}(\and{S}(c(X1:S1, ..., Xn:Sn), inj{S',S}(Y0:S')))`. The test does not read
    `constructor{}()`: assoc and comm symbols, and a list's cons and terminator, are in.
  The form `axiom{}` applies `c` at no sort arguments: a symbol with sort parameters that the test
  selects gets no sentence (`paramOpen`, not ruled).

  **No injectivity from t401.** The t401 sentences are distinctness only. Injectivity of a symbol is
  stated only by `Spec.lean`'s `kk:t396-ctor-attribute-alone#no-confusion`, keyed on `constructor{}()`: it is never stated
  at a symbol t401 admits because `function{}()` is absent (it is false under assoc and comm,
  kk:t406-ctor-algebraic-attribute reason (4)). No generator here emits a commutativity sentence: comm is carried by nothing
  written (kk:t406-ctor-algebraic-attribute [ruling] (3)), and no sentence below is keyed on it.

  **`kk:t400-ctor-functional#one-value` and `#at-least-one`** (t400 unsettled; readings). At each symbol t400
  `[ruling.kore]` (3)'s test selects (`oneValueScope`: a symbol sentence, not a hooked-symbol sentence;
  result sort not `SortK`; none of `function{}()`, `sortInjection{}()`, `anywhere{}()`, `macro{}()`,
  `macro-rec{}()`, `alias{}()`, `alias-rec{}()`; `constructor{}()` not read), (4)'s sentences:
  one-value `axiom{R} \exists{R}(Val:S, \equals{S, R}(Val:S, c(K0:S1, ..., Kn-1:Sn)))`, at-least-one
  `axiom{R} \ceil{S, R}(c(K0:S1, ..., Kn-1:Sn))`. A symbol with sort parameters: `paramOpen`.

  **`kk:t407-overload-uncovered`** (unsettled): the four reading ids, with no sentences. Its
  `[ruling.kore]` (2) fixes the family and the coverage of an argument position, but no KORE sentence
  states a distinctness "at the arguments no more specific overload covers"; until it does, nothing is
  written. Function-overload families are unruled: nothing.

  **`\next{S}`'s signature** (`nextArityItems`): its image at every declared sort, in spec.
-/
import KcoreSpec.Spec
import KcoreSpec.RuleNumber

set_option autoImplicit false

namespace KCore.Spec

open ML KoreAML

/-! ## Rules and their numbers -/

/-- `List.eraseDups` by `DecidableEq` (`KSort`'s derived `BEq` does not reduce in the kernel). -/
def dedup {α : Type} [DecidableEq α] (xs : List α) : List α :=
  xs.foldl (fun acc a => if acc.any (fun b => decide (a = b)) then acc else acc ++ [a]) []

/-- A rewrite axiom of the text, `\rewrites{sort}(lhs, rhs)`. -/
structure RuleAx where
  ad : AxiomDecl
  sort : Kore.KSort
  lhs : Kore.Pattern
  rhs : Kore.Pattern

def ruleOf? (ad : AxiomDecl) : Option RuleAx :=
  match ad.ax.pattern with
  | .rewrites S L R => some ⟨ad, S, L, R⟩
  | _ => none

/-- The text's rules: its rewrite axioms that are no claim (kk:t217-simp-ens). They are the axioms
`dropOf?` leaves out with `kk:t02-step-successors`. -/
def rules (k : Kore.Definition) : List RuleAx :=
  k.axiomDecls.filterMap fun ad =>
    if hasAttr ad.ax.attributes "simplification" then none else ruleOf? ad

/-- The rule has no free set variable (kk:t02-step-successors `[ruling.kore]`). -/
def noSetVar (r : RuleAx) : Bool :=
  (freeOf [] r.ad.ax.pattern).all fun
    | .evar .. => true
    | _ => false

/-- A rule whose left side can be carried into another axiom under `∃`: no sort parameters, no
free set variable. -/
def formOK (r : RuleAx) : Bool :=
  r.ad.ax.sortVars.isEmpty && noSetVar r

/-- Rule `c` stands at sort `S`: its sort is `S`, or it has sort parameters and `S` is an instance
of its sort (kk:t02-step-successors `[ruling.kore]`: such an axiom "enters (1), (2) and (3) instance
by instance, at the sort of each"). -/
def reaches (c : RuleAx) (S : Kore.KSort) : Bool :=
  decide (c.sort = S) || (!c.ad.ax.sortVars.isEmpty && sortInst c.sort S)

/-- Whether `c` is a competitor of `r`: a rule standing at `r`'s sort, other than `r`, of a smaller
number. Competitors are the rules of the rule's own sort (kk:t02-step-successors `[ruling.kore]`
(1): "A rewrite axiom of another sort is no competitor"). `unsure` where the readings of the two
numbers part (`below`), or where `c` competes and cannot be carried (sort parameters, a free set
variable). `ruleState_competitors` is the statement it meets. -/
def compAt (r c : RuleAx) : Comp :=
  if c.ad.index = r.ad.index then .no
  else if reaches c r.sort then
    match below (numOf c.ad.ax.attributes) (numOf r.ad.ax.attributes) with
    | .yes => if formOK c then .yes else .unsure
    | b => b
  else .no

/-- Why a rule's sentence is open. -/
inductive OpenWhy where
  /-- its marks state two numbers, and another rule of its sort is ordered differently by them -/
  | clash (ns : List Nat) (owise : Bool)
  /-- a `priority` attribute of another form, beside another rule of its sort -/
  | unread
  /-- sort parameters: ruled (the rule enters instance by instance), and the instances are not
  formed yet. No open point: `stepUnformed` lists it, `stepOpen` does not. -/
  | form
  /-- a free set variable -/
  | setVar
  /-- a rule (by its axiom index) whose being a competitor is open -/
  | dependsOn (idx : Nat)
  deriving Repr, DecidableEq

/-- The readings of a number stated twice. owise beside one priority number is
kk:t424-rewrite-owise-beside-another-priority's point; two or more priority numbers, with or
without owise, are kk:t410-two-priority-attributes's (t424 (6)). Neither entry has another reading
(t410 (4), t424 (3)). kk:t213-rule-owise-prio40 names nothing here: it rules the rule alone in its
text, where no sentence is open. -/
def clashKeys (ns : List Nat) (owise : Bool) : List String :=
  if owise && ns.length == 1 then
    ["kk:t424-rewrite-owise-beside-another-priority#priority-attribute",
     "kk:t424-rewrite-owise-beside-another-priority#priority-owise"]
  else
    ["kk:t410-two-priority-attributes#priority-smaller", "kk:t410-two-priority-attributes#priority-larger"]

/-- The readings of a priority attribute of another form (kk:t409-priority-not-numeral). -/
def unreadKeys : List String :=
  ["kk:t409-priority-not-numeral#unread-is-50", "kk:t409-priority-not-numeral#unstated",
   "kk:t409-priority-not-numeral#as-integer"]

/-- The readings of a free set variable in a rewrite axiom. -/
def setVarKeys : List String :=
  ["kk:t411-rewrite-free-set-variable#model-condition", "kk:t411-rewrite-free-set-variable#outside-step"]

def Num.keys : Num → List String
  | .is _ => []
  | .clash ns ow => clashKeys ns ow
  | .unread _ => unreadKeys

/-- A rule's open reason by its own form. Its number alone opens nothing: a rule whose marks state
two numbers, or none that is read, keeps every sentence's form where no other rule of its sort is
ordered differently by the candidates (kk:t02-step-successors (1): "A sentence whose form is the
same under every candidate keeps that form"; kk:c61-rule-owise-prio40-only). -/
def ownWhy? (r : RuleAx) : Option OpenWhy :=
  if !r.ad.ax.sortVars.isEmpty then some .form
  else if !noSetVar r then some .setVar
  else none

/-- A rule's competitors, or why its sentence is open: a rule whose being a competitor is open.
The reason names the rule's own number where that is what parts, the other rule otherwise. -/
def ruleState (rs : List RuleAx) (r : RuleAx) : Except OpenWhy (List RuleAx) :=
  match ownWhy? r with
  | some w => .error w
  | none =>
    match rs.find? (compAt r · = .unsure) with
    | some c => .error <|
      if below (numOf c.ad.ax.attributes) (numOf r.ad.ax.attributes) = .unsure then
        match numOf r.ad.ax.attributes with
        | .clash ns ow => .clash ns ow
        | .unread _ => .unread
        | .is _ => .dependsOn c.ad.index
      else .dependsOn c.ad.index
    | none => .ok (rs.filter (compAt r · = .yes))

/-- The reading names under which an open reason is named: those of the rule the reason traces to
(`dependsOn`); none for sort parameters, which are ruled and no open point (`stepUnformed`). -/
def OpenWhy.keys (rs : List RuleAx) : OpenWhy → List String
  | .clash ns ow => clashKeys ns ow
  | .unread => unreadKeys
  | .form => []
  | .setVar => setVarKeys
  | .dependsOn i => match rs.find? (·.ad.index = i) with
    | some c => if !c.ad.ax.sortVars.isEmpty then [] else if !noSetVar c then setVarKeys
      else (numOf c.ad.ax.attributes).keys
    | none => []

/-- A uniform reading's numbers: one reading assignment for the whole text, and under it each rule
(by its axiom index) has its number. -/
def Numbering (rs : List RuleAx) (ν : Nat → Int) : Prop :=
  ∃ ρ : Bool × Bool, ∀ c ∈ rs, (numOf c.ad.ax.attributes).At ρ (ν c.ad.index)

/-- `c` is a competitor of `r` under a numbering: another rule standing at `r`'s sort, of a smaller
number (kk:t02-step-successors `[ruling.kore]` (1)). -/
def Competes (ν : Nat → Int) (r c : RuleAx) : Prop :=
  c.ad.index ≠ r.ad.index ∧ reaches c r.sort = true ∧ ν c.ad.index < ν r.ad.index

/-- **The statement `compAt` meets.** Where a rule's sentence is not open, its competitors are the
same under every uniform reading: under each numbering, they are the rules of a smaller number at
its sort under that numbering. (`ruleState_open_exact` is the converse.) -/
theorem ruleState_competitors {rs : List RuleAx} {r : RuleAx} {cs : List RuleAx}
    (h : ruleState rs r = .ok cs) (hr : r ∈ rs) {ν : Nat → Int} (hν : Numbering rs ν) :
    ∀ c ∈ rs, (c ∈ cs ↔ Competes ν r c) := by
  obtain ⟨ρ, hν⟩ := hν
  unfold ruleState at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hfind
      cases h
      intro c hc
      have hns : compAt r c ≠ .unsure := by
        intro hu
        have := List.find?_eq_none.mp hfind c hc
        simp [hu] at this
      have hcx := hν c hc
      have hrx := hν r hr
      rw [List.mem_filter]
      unfold compAt at hns ⊢
      unfold Competes
      by_cases hi : c.ad.index = r.ad.index
      · simp [hi]
      · by_cases hre : reaches c r.sort = true
        · simp only [hi, hre, ite_false, ite_true] at hns ⊢
          cases hb : below (numOf c.ad.ax.attributes) (numOf r.ad.ax.attributes) with
          | yes =>
            rw [hb] at hns
            have := below_yes hb hcx hrx
            by_cases hf : formOK c = true
            · simp [hf, hc, this, hi]
            · simp [hf] at hns
          | no => have := below_no hb hcx hrx; simp [this]
          | unsure => rw [hb] at hns; simp at hns
        · simp [hi, hre]

/-- The numbering of a reading assignment: each rule's `pick`. -/
def numberingAt (rs : List RuleAx) (ρ : Bool × Bool) (i : Nat) : Int :=
  match rs.find? (fun x => decide (x.ad.index = i)) with
  | some c => (((numOf c.ad.ax.attributes).pick ρ : Nat) : Int)
  | none => 0

/-- No two rules of the list share an axiom index (so of `rules k`, whose indices are the axioms'
places in the text). -/
def IndexInj (rs : List RuleAx) : Prop := ∀ a ∈ rs, ∀ b ∈ rs, a.ad.index = b.ad.index → a = b

theorem numberingAt_eq {rs : List RuleAx} (hinj : IndexInj rs) {c : RuleAx} (hc : c ∈ rs)
    (ρ : Bool × Bool) :
    numberingAt rs ρ c.ad.index = (((numOf c.ad.ax.attributes).pick ρ : Nat) : Int) := by
  unfold numberingAt
  cases hf : rs.find? (fun x => decide (x.ad.index = c.ad.index)) with
  | none =>
    have := List.find?_eq_none.mp hf c hc
    simp at this
  | some c' =>
    have hm := List.mem_of_find?_eq_some hf
    have hp0 := List.find?_some hf
    have hp : c'.ad.index = c.ad.index := of_decide_eq_true hp0
    have := hinj c' hm c hc hp
    subst this; rfl

theorem numberingAt_numbering {rs : List RuleAx} (hinj : IndexInj rs) (ρ : Bool × Bool) :
    Numbering rs (numberingAt rs ρ) :=
  ⟨ρ, fun c hc => by rw [numberingAt_eq hinj hc]; exact numOf_pick_at _ ρ⟩

/-- **Open ⇒ the readings part.** A rule's sentence is open only by a form (its own sort parameters
or free set variable, or those of a rule that competes with it), by a number without uniform
readings at its sort (unread, kk:t409-priority-not-numeral; three or more stated numbers), or
because two uniform readings give it different competitors: some rule of its sort competes with it
under one numbering and not under another. With `ruleState_competitors`: among rules whose numbers
have uniform readings and whose forms can be carried, the sentence is open exactly when two uniform
reading assignments give it different competitors. -/
theorem ruleState_open_exact {rs : List RuleAx} {r : RuleAx} {w : OpenWhy} (hinj : IndexInj rs)
    (hr : r ∈ rs) (h : ruleState rs r = .error w) :
    ownWhy? r ≠ none ∨ ∃ c ∈ rs, c.ad.index ≠ r.ad.index ∧ reaches c r.sort = true ∧
      ((below (numOf c.ad.ax.attributes) (numOf r.ad.ax.attributes) = .yes ∧ formOK c = false) ∨
       ¬ ((numOf c.ad.ax.attributes).two = true ∧ (numOf r.ad.ax.attributes).two = true) ∨
       ∃ ν ν', Numbering rs ν ∧ Numbering rs ν' ∧ Competes ν r c ∧ ¬ Competes ν' r c) := by
  unfold ruleState at h
  split at h
  · rename_i w' hw; exact .inl (by rw [hw]; simp)
  · split at h
    · rename_i c hfind
      have hc := List.mem_of_find?_eq_some hfind
      have hu0 := List.find?_some hfind
      have hu : compAt r c = .unsure := of_decide_eq_true hu0
      refine .inr ⟨c, hc, ?_⟩
      unfold compAt at hu
      by_cases hi : c.ad.index = r.ad.index
      · simp [hi] at hu
      · by_cases hre : reaches c r.sort = true
        · refine ⟨hi, hre, ?_⟩
          simp only [hi, hre, ite_false, ite_true] at hu
          cases hb : below (numOf c.ad.ax.attributes) (numOf r.ad.ax.attributes) with
          | yes =>
            rw [hb] at hu
            by_cases hf : formOK c = true
            · simp [hf] at hu
            · exact .inl ⟨rfl, by simpa using hf⟩
          | no => rw [hb] at hu; simp at hu
          | unsure =>
            by_cases ht : (numOf c.ad.ax.attributes).two = true ∧ (numOf r.ad.ax.attributes).two = true
            · obtain ⟨ρ, ρ', h1, h2⟩ := below_unsure_parts ht.1 ht.2 hb
              rw [ltAt_pick ht.1 ht.2] at h1 h2
              refine .inr (.inr ⟨numberingAt rs ρ, numberingAt rs ρ', numberingAt_numbering hinj ρ,
                numberingAt_numbering hinj ρ', ⟨hi, hre, ?_⟩, fun hcp => ?_⟩)
              · rw [numberingAt_eq hinj hc, numberingAt_eq hinj hr]
                exact Int.ofNat_lt.mpr (of_decide_eq_true h1)
              · have := hcp.2.2
                rw [numberingAt_eq hinj hc, numberingAt_eq hinj hr] at this
                exact (of_decide_eq_false h2) (Int.ofNat_lt.mp this)
            · exact .inr (.inl ht)
        · simp [hi, hre] at hu
    · cases h

/-- A rule as the whole-text test reads it (`firstOpen`): named by its axiom's index. -/
def RuleAx.stated (r : RuleAx) : Stated :=
  ⟨r.ad.index, !r.ad.ax.sortVars.isEmpty, r.sort, numOf r.ad.ax.attributes⟩

/-- **The reader's number against the competitors.** Where the whole-text test finds nothing
(`firstOpen`, the test the reader runs before it reads a rewrite axiom at its least stated number),
a rule's competitors under every uniform reading's numbering are the other rules standing at its
sort of a smaller least number. -/
theorem competes_iff_least {rs : List RuleAx} (h : firstOpen (rs.map RuleAx.stated) = none) {r c : RuleAx}
    (hr : r ∈ rs) (hc : c ∈ rs) {ν : Nat → Int} (hν : Numbering rs ν) :
    Competes ν r c ↔ (c.ad.index ≠ r.ad.index ∧ reaches c r.sort = true ∧
      (numOf c.ad.ax.attributes).least < (numOf r.ad.ax.attributes).least) := by
  obtain ⟨ρ, hν⟩ := hν
  unfold Competes
  refine and_congr_right fun hne => and_congr_right fun hre => ?_
  have := settled_lt_iff (r := r.stated) (c := c.stated) h (List.mem_map_of_mem hr) (List.mem_map_of_mem hc)
    hne hre (numOf_cands_ne_nil _) (numOf_cands_ne_nil _) (hν c hc) (hν r hr)
  exact this

/-- So where `ruleState` gives a rule's competitors and the whole-text test finds nothing, they are
the rules the reader's numbers order below it: `spec k`'s restricted sentence of the rule negates
the rules of a smaller read number at its sort. -/
theorem ruleState_least {rs : List RuleAx} {r : RuleAx} {cs : List RuleAx} (hinj : IndexInj rs)
    (h : ruleState rs r = .ok cs) (hs : firstOpen (rs.map RuleAx.stated) = none) (hr : r ∈ rs) :
    ∀ c ∈ rs, (c ∈ cs ↔ (c.ad.index ≠ r.ad.index ∧ reaches c r.sort = true ∧
      (numOf c.ad.ax.attributes).least < (numOf r.ad.ax.attributes).least)) := fun c hc =>
  have hν := numberingAt_numbering hinj (false, false)
  (ruleState_competitors h hr hν c hc).trans (competes_iff_least hs hr hc hν)

/-- The competitors of `r` under one reading of t410 and of t424 (`Num.under`), by axiom index:
the other rules at its sort whose number under that reading is smaller. `none` where a number at
its sort is unread. -/
def competitorsUnder (larger owiseHolds : Bool) (rs : List RuleAx) (r : RuleAx) : Option (List Nat) := do
  let p ← (numOf r.ad.ax.attributes).under larger owiseHolds
  let qs ← (rs.filter fun c => c.ad.index != r.ad.index && reaches c r.sort).mapM fun c =>
    ((numOf c.ad.ax.attributes).under larger owiseHolds).map fun q => (c.ad.index, q)
  pure ((qs.filter (·.2 < p)).map (·.1))

/-! ## The restricted sentences -/

/-- kk:t03-applied-rule-blocks's two readings. -/
inductive AppReading where
  | appliedBlocks
  | undefinedRhs
  deriving Repr, DecidableEq

/-- The `\exists` binders at the top of a pattern, and the pattern under them. -/
def peelEx : Kore.Pattern → List (Kore.KSort × Kore.EVar) × Kore.Pattern
  | .exist s x p => let (ys, b) := peelEx p; ((s, x) :: ys, b)
  | p => ([], p)

/-- The ensures form at sort `S` (kk:t03-applied-rule-blocks entry.toml:97-98): `\top{S}()` or
`\equals{SortBool{}, S}(e, \dv{SortBool{}}("true"))`. -/
def ensForm (S : Kore.KSort) : Kore.Pattern → Bool
  | .top s => decide (s = S)
  | .equals b s _ (.dv b' "true") =>
    decide (b = .ctor ⟨⟨"SortBool"⟩⟩ []) && decide (b' = b) && decide (s = S)
  | _ => false

/-- R°, the right side without its ensures (kk:t03-applied-rule-blocks `[ruling.kore]`, entry.toml:97-100): with ȳ the
`\exists` binders at the top of R and B the pattern under them,
- B is `\and{S}(Q, E)`, two arguments, E of the ensures form: R° is `∃ȳ. Q`;
- B is no `\and`: R° is R;
- B is an `\and` of another arity, or whose second argument is not of the ensures form: open
  (`none`), never the first argument. -/
def rhsCore? (S : Kore.KSort) (R : Kore.Pattern) : Option Kore.Pattern :=
  let (ys, B) := peelEx R
  match B with
  | .and _ [q, e] => if ensForm S e then some (ys.foldr (fun (s, x) acc => .exist s x acc) q) else none
  | .and _ _ => none
  | _ => some R

/-- App' of a competitor under a t03 reading (t03 entry.toml:96-97). -/
def app? : AppReading → RuleAx → Option Kore.Pattern
  | .appliedBlocks, c => some c.lhs
  | .undefinedRhs, c => (rhsCore? c.sort c.rhs).map fun q => .and c.sort [c.lhs, .ceil c.sort c.sort q]

/-- The free element variables of a pattern, without repetition. -/
def freeEVars (φ : Kore.Pattern) : List Kore.EVar :=
  (freeOf [] φ).eraseDups.filterMap fun
    | .evar n s => some (evarK n s)
    | _ => none

/-- `∃x₁. … ∃xₙ. φ` at sort `S`. -/
def existsAll (S : Kore.KSort) (xs : List Kore.EVar) (φ : Kore.Pattern) : Kore.Pattern :=
  xs.foldr (fun x acc => .exist S x acc) φ

/-- `\bottom{S}()` for no disjunct, `φ` for one, `\or{S}(φ̄)` otherwise. -/
def disjK (S : Kore.KSort) : List Kore.Pattern → Kore.Pattern
  | [] => .bottom S
  | [φ] => φ
  | φs => .or S φs

/-- The restricted left side of a rule with competitors `cs` (kk:t02-step-successors (1), (3), entry.toml:74-75,
92: `\ceil` of R whole). -/
def guardedLhs? (t : AppReading) (r : RuleAx) (cs : List RuleAx) : Option Kore.Pattern :=
  let ceilR : Kore.Pattern := .ceil r.sort r.sort r.rhs
  match cs with
  | [] => some (.and r.sort [r.lhs, ceilR])
  | _ => (cs.mapM (app? t)).map fun apps =>
      .and r.sort [r.lhs, .not r.sort (disjK r.sort (apps.map fun a => existsAll r.sort (freeEVars a) a)),
        ceilR]

/-- The restricted rule sentence under a t03 reading; `none` where it is open or not formed. -/
def ruleAxiom? (rs : List RuleAx) (t : AppReading) (r : RuleAx) : Option Kore.Axiom :=
  match ruleState rs r with
  | .ok cs => (guardedLhs? t r cs).map fun g => ⟨[], .rewrites r.sort g r.rhs, r.ad.ax.attributes⟩
  | .error _ => none

def isOpen (rs : List RuleAx) (r : RuleAx) : Bool :=
  match ruleState rs r with
  | .ok _ => false
  | .error _ => true

/-- A name not among `names`: `base`, `base'`, … -/
def freshName (names : List String) (base : String) : String :=
  let rec go : Nat → String → String
    | 0, s => s
    | n + 1, s => if names.contains s then go n (s ++ "'") else s
  go (names.length + 1) base

/-- The sorts of the rules, without repetition. -/
def ruleSorts (rs : List RuleAx) : List Kore.KSort := dedup (rs.map (·.sort))

/-- The closure's variable `Y` at sort `S`: fresh against every variable of the rules at `S`, so no
`∃x̄_r` captures it. -/
def closureY (rs : List RuleAx) (S : Kore.KSort) : Kore.Pattern :=
  let names := (rs.filter (reaches · S)).flatMap fun r => (varsOf r.ad.ax.pattern).filterMap fun
    | .evar n _ => some n
    | _ => none
  .var (.evar (evarK (freshName names "Y") S))

/-- Rule `r`'s disjunct of the closure: `∃x̄_r. \and{S}(G_r, \in{S,S}(Y, R_r))`. -/
def closureDisjunct? (rs : List RuleAx) (t : AppReading) (S : Kore.KSort) (r : RuleAx) : Option Kore.Pattern := do
  let cs ← (ruleState rs r).toOption
  let g ← guardedLhs? t r cs
  pure (existsAll S (freeEVars r.ad.ax.pattern) (.and S [g, .in S S (closureY rs S) r.rhs]))

/-- The closure at sort `S` (kk:t02-step-successors (2), entry.toml:79, 86) under a t03 reading; `none` where a rule
at `S` is open or a sentence is not formed. With no rule at `S` it is `\implies{S}(\next{S}(Y:S),
\bottom{S}())`. -/
def closureAxiom? (rs : List RuleAx) (t : AppReading) (S : Kore.KSort) : Option Kore.Axiom :=
  ((rs.filter (reaches · S)).mapM (closureDisjunct? rs t S)).map fun ds =>
    ⟨[], .implies S (.next S (closureY rs S)) (disjK S ds), []⟩

/-- The declared sorts without sort parameters, as sorts. -/
def declSorts (k : Kore.Definition) : List Kore.KSort :=
  dedup ((k.sortDecls.filter (·.params.isEmpty)).map (namedSort ·.name))

/-- The finitely many sorts the closure is listed at, for the tie to read (`stepSpec`,
`stepReading`): the declared sorts without sort parameters, then the rules' sorts free of sort
variables that are not among them. They are not the closure's scope: kk:t02-step-successors
`[ruling.kore]` (2) puts "one at each sort S of the text", every instance of a declared sort with
parameters among them, which `closureSchema` states. -/
def closureSorts (k : Kore.Definition) (rs : List RuleAx) : List Kore.KSort :=
  let ds := declSorts k
  ds ++ (ruleSorts rs).filter fun s => (sortVarsOfList [s]).isEmpty && !ds.any (fun d => decide (d = s))

/-- A step sentence left open: a rule's by its axiom index, the closure at a sort (with the reason of
the first open rule at it), or a text with more than one injection symbol. A declared sort with
sort parameters opens nothing: its instances are sorts, each with its closure (`closureSchema`). -/
inductive StepOpen where
  | rule (idx : Nat) (why : OpenWhy)
  | closure (S : Kore.KSort) (why : OpenWhy)
  | injections (names : List String)
  deriving Repr, DecidableEq

/-- The symbols declared with `sortInjection{}()`. -/
def injSyms (k : Kore.Definition) : List String :=
  ((symDecls k).filter (hasAttr ·.attrs "sortInjection")).map (·.name)

/-- The reason traces to a rule with sort parameters: the sentence is ruled (instance by instance,
kk:t02-step-successors `[ruling.kore]` (2)) and its instances are not formed. -/
def OpenWhy.unformed (rs : List RuleAx) : OpenWhy → Bool
  | .form => true
  | .dependsOn i => (rs.find? (·.ad.index = i)).any (!·.ad.ax.sortVars.isEmpty)
  | _ => false

/-- The rule and closure sentences that are not formed, each with why, open or not. -/
def stepPending (k : Kore.Definition) : List StepOpen :=
  let rs := rules k
  rs.filterMap (fun r => match ruleState rs r with
    | .error w => some (.rule r.ad.index w)
    | .ok _ => none) ++
  (closureSorts k rs).filterMap (fun S =>
    (rs.find? (fun r => reaches r S && isOpen rs r)).bind fun r => match ruleState rs r with
      | .error w => some (.closure S w)
      | .ok _ => none)

def StepOpen.unformed (rs : List RuleAx) : StepOpen → Bool
  | .rule _ w | .closure _ w => w.unformed rs
  | .injections _ => false

/-- The step sentences in neither spec nor a reading, each with why: those an open point of the
catalogue leaves unstated. No entry comes from a sort with sort parameters, declared or a rule's. -/
def stepOpen (k : Kore.Definition) : List StepOpen :=
  (stepPending k).filter (!·.unformed (rules k)) ++
  (if (injSyms k).length > 1 then [.injections (injSyms k)] else [])

/-- The step sentences that are ruled and that KCore does not form: those of a rule with sort
parameters, at the finitely many sorts of `closureSorts` (ticket param-sort-closure). A limit of
KCore, reported as unsupported; no open point. -/
def stepUnformed (k : Kore.Definition) : List StepOpen :=
  (stepPending k).filter (·.unformed (rules k))

/-- The reading names an open step sentence is named under. -/
def StepOpen.keys (k : Kore.Definition) : StepOpen → List String
  | .rule _ w | .closure _ w => w.keys (rules k)
  | .injections _ => []

/-- Rules whose sentence (or closure, index 0) `undefined-rhs-does-not-block` does not form: a
competitor's right side has no R° (kk:t03-applied-rule-blocks entry.toml:100: open under that reading). -/
def rhsUnformed (k : Kore.Definition) : List Nat :=
  let rs := rules k
  rs.filterMap fun r =>
    if !isOpen rs r && (ruleAxiom? rs .undefinedRhs r).isNone then some r.ad.index else none

/-- A rule with no competitor: its sentence reads no App', so it is not t03's point
(`ruleAxiom_alike_of_none`). -/
def noCompetitor (rs : List RuleAx) (r : RuleAx) : Bool :=
  match ruleState rs r with
  | .ok [] => true
  | _ => false

/-- Every rule at `S` has no competitor: the closure at `S` is not t03's point
(`closureAxiom_alike_of_free`). -/
def closureFree (rs : List RuleAx) (S : Kore.KSort) : Bool :=
  (rs.filter (reaches · S)).all (noCompetitor rs)

/-- The step sentences t03 does not reach: in spec. They include the closure at every sort with no
rule (`stepSpec_noRules`). -/
def stepSpec (k : Kore.Definition) : List (Nat × Kore.Axiom) :=
  let rs := rules k
  (rs.filterMap fun r =>
    if noCompetitor rs r then (ruleAxiom? rs .appliedBlocks r).map (r.ad.index, ·) else none) ++
  (closureSorts k rs).filterMap fun S =>
    if closureFree rs S then (closureAxiom? rs .appliedBlocks S).map (0, ·) else none

/-- The step sentences of a t03 reading, those that read App'. -/
def stepReading (k : Kore.Definition) (t : AppReading) : List (Nat × Kore.Axiom) :=
  let rs := rules k
  (rs.filterMap fun r =>
    if noCompetitor rs r then none else (ruleAxiom? rs t r).map (r.ad.index, ·)) ++
  (closureSorts k rs).filterMap fun S =>
    if closureFree rs S then none else (closureAxiom? rs t S).map (0, ·)

/-! ## Injections -/

/-- The written subsort pairs: `(A, B)` for each attribute `subsort{A, B}()` of an axiom (kk:t399-inj-coherence-convention
`[ruling.kore]` (4)). -/
def subsortPairs (k : Kore.Definition) : List (Kore.KSort × Kore.KSort) :=
  dedup (k.axiomDecls.flatMap fun ad => ad.ax.attributes.filterMap fun a =>
    if a.head.ident.name = "subsort" then
      match a.sorts, a.args with
      | [A, B], [] => some (A, B)
      | _, _ => none
    else none)

def transStep (ps : List (Kore.KSort × Kore.KSort)) : List (Kore.KSort × Kore.KSort) :=
  dedup (ps ++ ps.flatMap fun (a, b) => ps.filterMap fun (b', c) => if b = b' then some (a, c) else none)

/-- The subsort relation: the written pairs closed under transitivity, without `(A, A)`. -/
def subsortRel (k : Kore.Definition) : List (Kore.KSort × Kore.KSort) :=
  let ps := subsortPairs k
  (Nat.repeat transStep ps.length ps).filter fun (a, b) => a ≠ b

/-- `a` below or equal to `b`. -/
def leS (rel : List (Kore.KSort × Kore.KSort)) (a b : Kore.KSort) : Bool :=
  decide (a = b) || rel.any fun p => decide (p = (a, b))

/-- The text's injection: the symbol declared with `sortInjection{}()` (kk:t399-inj-coherence-convention `[ruling.kore]` (4)).
A text that declares none, or more than one, is not ruled: `none`. It is applied as `inj{A, B}(x)`,
so a declaration of another shape gives `none` too. -/
def injName? (k : Kore.Definition) : Option String :=
  match (symDecls k).filter (hasAttr ·.attrs "sortInjection") with
  | [d] => if d.params.length == 2 && d.args.length == 1 then some d.name else none
  | _ => none

def injApp (n : String) (A B : Kore.KSort) (x : Kore.Pattern) : Kore.Pattern :=
  .app ⟨⟨n⟩⟩ [A, B] [x]

/-- The sort variables of sorts, as sort parameters. -/
def sortParams (ss : List Kore.KSort) : List Kore.SortVar :=
  (sortVarsOfList ss).eraseDups.filterMap fun
    | .sortVar n => some ⟨⟨⟨n⟩⟩⟩
    | _ => none

def ev (n : String) (s : Kore.KSort) : Kore.Pattern := .var (.evar (evarK n s))

/-- The triangle at the chain `a < b < c` (t399 `[ruling.kore]` (5)):
`axiom{R} \equals{C, R}(inj{B, C}(inj{A, B}(X:A)), inj{A, C}(X:A))`. -/
def triangleAx (n : String) (a b c : Kore.KSort) : Kore.Axiom :=
  let ps := sortParams [a, b, c]
  let R := freshR ps
  ⟨ps ++ [R], .equals c (.var R) (injApp n b c (injApp n a b (ev "X" a))) (injApp n a c (ev "X" a)), []⟩

/-- `inj{a,b}` one-to-one (t399 `[ruling.kore]` (5)): `axiom{} \implies{B}(\and{B}(inj{A, B}(X0:A),
inj{A, B}(Y0:A)), inj{A, B}(\and{A}(X0:A, Y0:A)))`. -/
def injectiveAx (n : String) (a b : Kore.KSort) : Kore.Axiom :=
  ⟨sortParams [a, b], .implies b (.and b [injApp n a b (ev "X0" a), injApp n a b (ev "Y0" a)])
    (injApp n a b (.and a [ev "X0" a, ev "Y0" a])), []⟩

/-- `inj{a,s}` and `inj{b,s}` apart (t401 `[ruling.kore]` (6)):
`axiom{} \not{S}(\and{S}(inj{S1,S}(X0:S1), inj{S2,S}(Y0:S2)))`. -/
def injApartAx (n : String) (a b s : Kore.KSort) : Kore.Axiom :=
  ⟨sortParams [a, b, s], .not s (.and s [injApp n a s (ev "X0" a), injApp n b s (ev "Y0" b)]), []⟩

/-- The chains `a < b < c` of the relation. -/
def chains (rel : List (Kore.KSort × Kore.KSort)) : List (Kore.KSort × Kore.KSort × Kore.KSort) :=
  rel.flatMap fun (a, b) => rel.filterMap fun (b', c) =>
    if b = b' ∧ a ≠ c then some (a, b, c) else none

/-- The pairs `(a, s), (b, s)` of the relation, `a ≠ b`, with no common lower sort. -/
def apartPairs (rel : List (Kore.KSort × Kore.KSort)) : List (Kore.KSort × Kore.KSort × Kore.KSort) :=
  let field := dedup (rel.flatMap fun (a, b) => [a, b])
  (pairs rel).filterMap fun ((a, s), (b, s')) =>
    if s = s' ∧ a ≠ b ∧ !(field.any fun d => leS rel d a && leS rel d b) then some (a, b, s) else none

/-- The injection sentences of t399 and of t401 (2), each in its `[ruling.kore]`'s form. -/
def injAxioms (k : Kore.Definition) : List Kore.Axiom :=
  match injName? k with
  | none => []
  | some n =>
    let rel := subsortRel k
    (chains rel).map (fun (a, b, c) => triangleAx n a b c) ++
    rel.map (fun (a, b) => injectiveAx n a b) ++
    (apartPairs rel).map fun (a, b, s) => injApartAx n a b s

/-- The forms chosen by KCore, each pending its entry's `[ruling.kore]`: (the declaration that states
the form, the entry). A certified item that rests on one of these rests on a chosen form. None is
left: the priority numeral is kk:t02-step-successors `[ruling.kore]` (1)'s (entry.toml:67). -/
def chosenForms : List (String × String) := []

/-! ### t401 (1): a symbol apart from the injections into its sort -/

/-- An axiom whose attributes hold `symbol-overload{}()` names `c` among that attribute's arguments
(t401 `[ruling.kore]` (4); the form of texts/t197-overload-ctor/kore.txt:90,
`symbol-overload{}(LblsumEE{}(),LblsumEI{}())`). -/
def overloadNamed (k : Kore.Definition) (c : String) : Bool :=
  k.axiomDecls.any fun ad =>
    ad.ax.attributes.any fun a => a.head.ident.name = "symbol-overload" && a.args.any fun
      | .app h _ _ => h.ident.name = c
      | _ => false

def sortK : Kore.KSort := .ctor ⟨⟨"SortK"⟩⟩ []

/-- The attributes t401 `[ruling.kore]` (4)'s test excludes, by name. -/
def ctorApartExcluded : List String :=
  ["function", "sortInjection", "anywhere", "macro", "macro-rec", "alias", "alias-rec", "idem", "unit"]

/-- t401 `[ruling.kore]` (4)'s test at a symbol, apart from its sort and the pair: declared by a symbol
sentence, not a hooked-symbol sentence; none of `ctorApartExcluded`; no `symbol-overload` axiom names it.
It does not read `constructor{}()`. -/
def ctorApartScope (k : Kore.Definition) (d : SymDecl) : Bool :=
  !d.hooked && !(ctorApartExcluded.any (hasAttr d.attrs ·)) && !overloadNamed k d.name

/-- The variables `p1:s₁, …, pn:sₙ` (t401 (6) numbers them from 1). -/
def argVars1 (p : String) (ss : List Kore.KSort) : List Kore.Pattern :=
  (List.range ss.length).zip ss |>.map fun (i, s) => .var (.evar (evarK (p ++ toString (i + 1)) s))

/-- `c(X1:S1, …, Xn:Sn)` and `inj{s',s}(Y0:s')` apart (t401 `[ruling.kore]` (6)):
`axiom{} \not{S}(\and{S}(c(X1:S1, ..., Xn:Sn), inj{S',S}(Y0:S')))`. `c` at no sort arguments. -/
def ctorApartAx (n : String) (c : SymDecl) (s' s : Kore.KSort) : Kore.Axiom :=
  ⟨sortParams [s', s],
    .not s (.and s [.app ⟨⟨c.name⟩⟩ [] (argVars1 "X" c.args), injApp n s' s (ev "Y0" s')]), []⟩

/-- The pairs `S' < S` of the relation with `S` the given sort, not `SortK`, and `S` not below or
equal to `S'`. -/
def ctorApartPairs (rel : List (Kore.KSort × Kore.KSort)) (s : Kore.KSort) : List Kore.KSort :=
  rel.filterMap fun (s', t) => if t = s ∧ s ≠ sortK ∧ !leS rel s s' then some s' else none

/-- The sentences of t401 (1), at each symbol with no sort parameters and pair the test selects. -/
def ctorApartAxioms (k : Kore.Definition) : List Kore.Axiom :=
  match injName? k with
  | none => []
  | some n =>
    let rel := subsortRel k
    ((symDecls k).filter fun d => ctorApartScope k d && d.params.isEmpty).flatMap fun c =>
      (ctorApartPairs rel c.result).map fun s' => ctorApartAx n c s' c.result

/-! ### `kk:t400-ctor-functional` -/

/-- The attributes t400 `[ruling.kore]` (3)'s test excludes, by name. -/
def oneValueExcluded : List String :=
  ["function", "sortInjection", "anywhere", "macro", "macro-rec", "alias", "alias-rec"]

/-- t400 `[ruling.kore]` (3)'s test: declared by a symbol sentence, not a hooked-symbol sentence,
result sort not `SortK`, none of `oneValueExcluded`. It does not read `constructor{}()`. -/
def oneValueScope (d : SymDecl) : Bool :=
  !d.hooked && d.result ≠ sortK && !(oneValueExcluded.any (hasAttr d.attrs ·))

/-- `c(K0:S1, …, Kn-1:Sn)`, `c` at no sort arguments. -/
def appK (c : SymDecl) : Kore.Pattern := .app ⟨⟨c.name⟩⟩ [] (argVars "K" c.args)

/-- one-value (t400 `[ruling.kore]` (4)):
`axiom{R} \exists{R}(Val:S, \equals{S, R}(Val:S, c(K0:S1, ..., Kn-1:Sn)))`. -/
def oneValueAx (c : SymDecl) : Kore.Axiom :=
  let R : Kore.SortVar := ⟨⟨⟨"R"⟩⟩⟩
  ⟨[R], .exist (.var R) (evarK "Val" c.result) (.equals c.result (.var R) (ev "Val" c.result) (appK c)), []⟩

/-- at-least-one (t400 `[ruling.kore]` (4)): `axiom{R} \ceil{S, R}(c(K0:S1, ..., Kn-1:Sn))`. -/
def atLeastOneAx (c : SymDecl) : Kore.Axiom :=
  let R : Kore.SortVar := ⟨⟨⟨"R"⟩⟩⟩
  ⟨[R], .ceil c.result (.var R) (appK c), []⟩

/-- The symbols t400's test selects, with no sort parameters. -/
def oneValueSyms (k : Kore.Definition) : List SymDecl :=
  (symDecls k).filter fun d => oneValueScope d && d.params.isEmpty

/-- The symbols a test selects (`(entry, symbol)`) whose sentence the rulings give no form for: they
have sort parameters, and the forms write `axiom{}` and `axiom{R}` with `c` at no sort arguments. -/
def paramOpen (k : Kore.Definition) : List (String × String) :=
  let rel := subsortRel k
  ((symDecls k).filter fun d => !d.params.isEmpty && (injName? k).isSome && ctorApartScope k d &&
      !(ctorApartPairs rel d.result).isEmpty).map (("kk:t401-inj-ctor-distinct", ·.name)) ++
  ((symDecls k).filter fun d => !d.params.isEmpty && oneValueScope d).map (("kk:t400-ctor-functional", ·.name))

/-! ## Equations: the priority restriction

kk:t12-eq-priority-owise `[ruling.kore]`, "The priority restriction of equations". Stated here as
functions of the text. `Spec.dropOf?` leaves every equation axiom out of `specSentences` as written
(by the same key, `eqnHead?`), and the sentences enter through `convSentences` (`eqSpec`), the
conventions' readings (`eqReading`) or neither (`eqOpen`).
- **The key is the written form** (`eqOf?`): an axiom is an equation axiom of `f` exactly when its
  pattern is `\implies{R}(P, \equals{S,R}(f(T̄), Q))`, `f` declared with `function{}()`, and it has
  no `simplification` attribute. A bare `\equals`, or one whose first operand applies no function,
  is none (`eqOf?_equals`, `eqOf?_mirrored`): it is neither ranked nor restricted. No other
  attribute is read by `eqOf?`, `eqState` and `eqAxiom?`: there an axiom with
  `non-executable{}()` is a sibling by its number, which is kk:t214-eq-nonexec-owise's reading
  `in-order`.
- **kk:t214-eq-nonexec-owise is unsettled**, and its `[ruling.kore]` reads the written sentences as
  `outside-order`: an axiom with `non-executable{}()` restricts no sibling and stands as written
  (`eqAxiomOut?`). So neither reading is silent. A sentence is in spec (`eqSpec`) only where the two
  readings give the same sentence (`eqSettled`: no competitor carries the attribute, and an axiom
  that carries it has no competitor). Elsewhere it is open under the entry (`EqOpen.nonExec`), and
  each reading states its own (`eqReading`; `ConvReading.eqNonExecInOrder`,
  `ConvReading.eqNonExecOutsideOrder`).
- **Its number** is `numOf`'s, as a rule's (kk:t426-eq-owise-beside-numbered-sibling `[ruling]`).
- **Its competitors** (`eqCompAt`, `eqState`) are the other equation axioms of `f` of a smaller
  number (`below`). Where the numbers' readings part, the sentence is open: owise beside one
  priority number is kk:t425-eq-owise-beside-another-priority's point (`eqClashKeys`).
  Each of its two named readings gives its own restriction through `eqNumberReading`.
- **The sentence** (`eqAxiom?`): `\implies{R}(\and{R}(P, \not{R}(A_p)), \equals{S,R}(f(T̄), Q))`,
  `A_p` the disjunction over the competitors of `\exists x'. \and{R}(P', \in{Sᵢ,R}(Tᵢ, Tᵢ')…)`
  (`eqApp`), the competitor's element variables renamed apart (`renE`: every one, binders
  included, by a suffix longer than any name of the two axioms). With no competitor the axiom is
  as written (`eqAxiom?_alone`).
- **Not formed** (`eqFormOK`, open as `OpenWhy.form`): a function applied at sort arguments, a
  competitor with other sort variables or another result sort `R`, an argument count other than
  the declaration's, or a competitor with a free set variable. -/

mutual
  /-- The names of a pattern's element variables, binders included. -/
  def evNames : Kore.Pattern → List String
    | .var (.evar x) => [x.var.ident.name]
    | .app _ _ ps => evNamesL ps
    | .not _ p => evNames p
    | .and _ ps => evNamesL ps
    | .or _ ps => evNamesL ps
    | .implies _ p q => evNames p ++ evNames q
    | .iff _ p q => evNames p ++ evNames q
    | .exist _ x p => x.var.ident.name :: evNames p
    | .forall _ x p => x.var.ident.name :: evNames p
    | .mu _ p => evNames p
    | .nu _ p => evNames p
    | .ceil _ _ p => evNames p
    | .floor _ _ p => evNames p
    | .equals _ _ p q => evNames p ++ evNames q
    | .in _ _ p q => evNames p ++ evNames q
    | .next _ p => evNames p
    | .rewrites _ p q => evNames p ++ evNames q
    | .leftAssoc _ _ ps => evNamesL ps
    | .rightAssoc _ _ ps => evNamesL ps
    | _ => []
  def evNamesL : List Kore.Pattern → List String
    | [] => []
    | p :: ps => evNames p ++ evNamesL ps
end

/-- `x` with `suf` appended to its name. -/
def sufE (suf : String) (x : Kore.EVar) : Kore.EVar := evarK (x.var.ident.name ++ suf) x.sort

mutual
  /-- `p` with `suf` appended to the name of every element variable, binders included. -/
  def renE (suf : String) : Kore.Pattern → Kore.Pattern
    | .var (.evar x) => .var (.evar (sufE suf x))
    | .app h ss ps => .app h ss (renEL suf ps)
    | .not s p => .not s (renE suf p)
    | .and s ps => .and s (renEL suf ps)
    | .or s ps => .or s (renEL suf ps)
    | .implies s p q => .implies s (renE suf p) (renE suf q)
    | .iff s p q => .iff s (renE suf p) (renE suf q)
    | .exist s x p => .exist s (sufE suf x) (renE suf p)
    | .forall s x p => .forall s (sufE suf x) (renE suf p)
    | .mu v p => .mu v (renE suf p)
    | .nu v p => .nu v (renE suf p)
    | .ceil a b p => .ceil a b (renE suf p)
    | .floor a b p => .floor a b (renE suf p)
    | .equals a b p q => .equals a b (renE suf p) (renE suf q)
    | .in a b p q => .in a b (renE suf p) (renE suf q)
    | .next s p => .next s (renE suf p)
    | .rewrites s p q => .rewrites s (renE suf p) (renE suf q)
    | .leftAssoc h ss ps => .leftAssoc h ss (renEL suf ps)
    | .rightAssoc h ss ps => .rightAssoc h ss (renEL suf ps)
    | p => p
  def renEL (suf : String) : List Kore.Pattern → List Kore.Pattern
    | [] => []
    | p :: ps => renE suf p :: renEL suf ps
end

/-- An equation axiom of the text, `\implies{R}(prem, \equals{S,R}(fn{fsorts}(args), rhs))`.
`argSorts` are the declaration's argument sorts, where `fn` is declared without sort parameters,
is applied at none and at as many arguments as declared. -/
structure EqAx where
  ad : AxiomDecl
  fn : Kore.SymbolIdent
  fsorts : List Kore.KSort
  R : Kore.KSort
  S : Kore.KSort
  prem : Kore.Pattern
  args : List Kore.Pattern
  rhs : Kore.Pattern
  argSorts : Option (List Kore.KSort)

/-- The key of kk:t12-eq-priority-owise `[ruling.kore]` (ruled 2026-11-25), read as written: the
axioms `Spec.eqnHead?` keys (`eqOf?_isSome`). -/
def eqOf? (k : Kore.Definition) (ad : AxiomDecl) : Option EqAx :=
  match eqnHead? k ad.ax, ad.ax.pattern with
  | some d, .implies R P (.equals S _ (.app f ss ts) Q) =>
    some ⟨ad, f, ss, R, S, P, ts, Q,
      if d.params = [] ∧ ss = [] ∧ d.args.length = ts.length then some d.args else none⟩
  | _, _ => none

/-- `eqOf?` reads exactly the axioms `dropOf?` leaves out as equation axioms. -/
theorem eqOf?_isSome (k : Kore.Definition) (ad : AxiomDecl) :
    (eqOf? k ad).isSome = (eqnHead? k ad.ax).isSome := by
  unfold eqOf?
  split
  · rename_i h _; simp [h]
  · rename_i hne
    cases hh : eqnHead? k ad.ax with
    | none => rfl
    | some d =>
      exfalso
      unfold eqnHead? at hh
      split at hh
      · cases hh
      · split at hh
        · rename_i hp; exact hne d _ _ _ _ _ _ _ _ (by rw [← hh]; unfold eqnHead?; simp [*]) hp
        · cases hh

/-- The text's equation axioms. -/
def eqns (k : Kore.Definition) : List EqAx := k.axiomDecls.filterMap (eqOf? k)

/-- The restriction of `r` by `c` can be written. -/
def eqFormOK (r c : EqAx) : Bool :=
  r.argSorts.isSome && decide (c.fsorts = []) && decide (c.args.length = r.args.length) &&
    decide (c.ad.ax.sortVars = r.ad.ax.sortVars) && decide (c.R = r.R) &&
    (freeOf [] (.and c.R (c.prem :: c.args))).all fun
      | .evar _ _ => true
      | _ => false

/-- Whether `c` is a competitor of `r`: another equation axiom of the same function, of a smaller
number. Every sibling counts by its number alone. -/
def eqCompAt (r c : EqAx) (number : Num → Num := id) : Comp :=
  if c.ad.index = r.ad.index then .no
  else if c.fn.ident.name = r.fn.ident.name then
    match below (number (numOf c.ad.ax.attributes)) (number (numOf r.ad.ax.attributes)) with
    | .yes => if eqFormOK r c then .yes else .unsure
    | b => b
  else .no

/-- The competitors of `r`, or why its sentence is open. -/
def eqState (es : List EqAx) (r : EqAx) (number : Num → Num := id) : Except OpenWhy (List EqAx) :=
  match es.find? (fun c => eqCompAt r c number = .unsure) with
  | some c =>
    .error (if below (number (numOf c.ad.ax.attributes)) (number (numOf r.ad.ax.attributes)) = .unsure then
      match number (numOf r.ad.ax.attributes) with
      | .clash ns ow => .clash ns ow
      | .unread _ => .unread
      | .is _ => .dependsOn c.ad.index
    else .form)
  | none => .ok (es.filter fun c => eqCompAt r c number = .yes)

/-- The readings of an equation axiom's number stated twice: owise beside one priority number is
kk:t425-eq-owise-beside-another-priority's two readings. For two or more priority numbers the
entry names the candidates by value and defines no `[[reading]]`: the entry alone is cited. -/
def eqClashKeys (ns : List Nat) (owise : Bool) : List String :=
  if owise && ns.length == 1 then
    ["kk:t425-eq-owise-beside-another-priority#priority-attribute",
     "kk:t425-eq-owise-beside-another-priority#priority-owise"]
  else ["kk:t425-eq-owise-beside-another-priority"]

/-- `\exists x'. \and{R}(P', \in{S₁,R}(T₁, T₁'), …)`: the competitor `c` applies at `r`'s arguments
under some matching. -/
def eqApp (r c : EqAx) : Kore.Pattern :=
  let names := evNames r.ad.ax.pattern ++ evNames c.ad.ax.pattern
  let suf := String.ofList (List.replicate (names.foldl (fun m n => max m n.length) 0 + 1) '\'')
  let ins := ((r.argSorts.getD []).zip (r.args.zip (renEL suf c.args))).map fun (s, t, t') =>
    Kore.Pattern.in s r.R t t'
  let body : Kore.Pattern := .and r.R (renE suf c.prem :: ins)
  existsAll r.R ((freeEVars (.and r.R (c.prem :: c.args))).map (sufE suf)) body

/-- The restricted equation sentence; `none` where it is open. -/
def eqAxiom? (es : List EqAx) (r : EqAx) (number : Num → Num := id) : Option Kore.Axiom :=
  match eqState es r number with
  | .ok [] => some r.ad.ax
  | .ok cs => some ⟨r.ad.ax.sortVars,
      .implies r.R (.and r.R [r.prem, .not r.R (disjK r.R (cs.map (eqApp r)))])
        (.equals r.S r.R (.app r.fn r.fsorts r.args) r.rhs), r.ad.ax.attributes⟩
  | .error _ => none

/-- A bare `\equals` is no equation axiom, whatever it applies and whatever its marks. -/
theorem eqOf?_equals (k : Kore.Definition) (ad : AxiomDecl) {a b : Kore.KSort} {p q : Kore.Pattern}
    (h : ad.ax.pattern = .equals a b p q) : eqOf? k ad = none := by
  unfold eqOf?; rw [h]
  split
  · rename_i heq; cases heq
  · rfl

/-- An `\equals` under `\implies` whose first operand is a variable, a domain value or a
connective is none: the mirrored form `\implies(P, \equals(Q, f(T̄)))` is one only where `Q` itself
applies a function, and then it is `Q`'s head's. -/
theorem eqOf?_mirrored (k : Kore.Definition) (ad : AxiomDecl) {R a b : Kore.KSort}
    {P l r : Kore.Pattern} (h : ad.ax.pattern = .implies R P (.equals a b l r))
    (hl : ∀ f ss ts, l ≠ .app f ss ts) : eqOf? k ad = none := by
  unfold eqOf?; rw [h]
  split
  · rename_i heq; injection heq with _ _ heq; injection heq with _ _ hl' _; exact absurd hl' (hl _ _ _)
  · rfl

/-- An equation axiom with no competitor enters as written. -/
theorem eqAxiom?_alone {es : List EqAx} {r : EqAx} (h : eqState es r = .ok []) :
    eqAxiom? es r = some r.ad.ax := by
  unfold eqAxiom?; rw [h]

/-- The competitors `eqState` gives are the other equation axioms of the function whose number is
below `r`'s (`below … = .yes`), whatever else their attributes hold. -/
theorem eqState_competitors {es : List EqAx} {r : EqAx} {cs : List EqAx} {number : Num → Num}
    (h : eqState es r number = .ok cs)
    (c : EqAx) : c ∈ cs ↔ c ∈ es ∧ c.ad.index ≠ r.ad.index ∧ c.fn.ident.name = r.fn.ident.name ∧
      below (number (numOf c.ad.ax.attributes)) (number (numOf r.ad.ax.attributes)) = .yes := by
  unfold eqState at h
  split at h
  · cases h
  · rename_i hnone
    injection h with h; subst h
    rw [List.mem_filter]
    constructor
    · rintro ⟨hc, hy⟩
      refine ⟨hc, ?_⟩
      have hy' : eqCompAt r c number = .yes := by simpa using hy
      unfold eqCompAt at hy'
      split at hy'
      · cases hy'
      · rename_i hne
        split at hy'
        · rename_i hf
          refine ⟨hne, hf, ?_⟩
          split at hy'
          · assumption
          · exact hy'
        · cases hy'
    · rintro ⟨hc, hne, hf, hb⟩
      refine ⟨hc, ?_⟩
      have hu : eqCompAt r c number ≠ .unsure := by
        intro hu
        have := List.find?_eq_none.mp hnone c hc
        simp [hu] at this
      unfold eqCompAt at hu ⊢
      simp only [hne, ↓reduceIte, hf, hb] at hu ⊢
      split at hu
      · simp [*]
      · exact absurd rfl hu

/-- The axiom carries `non-executable{}()`. -/
def EqAx.nonExec (r : EqAx) : Bool := hasAttr r.ad.ax.attributes "non-executable"

/-- kk:t214-eq-nonexec-owise's reading `outside-order`: an axiom with `non-executable{}()` stands
as written, and the others are restricted by the siblings without the attribute only. -/
def eqAxiomOut? (es : List EqAx) (r : EqAx) : Option Kore.Axiom :=
  if r.nonExec then some r.ad.ax else eqAxiom? (es.filter (!·.nonExec)) r

/-- `r`'s sentence is formed and is not kk:t214-eq-nonexec-owise's point: no competitor carries
`non-executable{}()`, and `r` carries it only where it has no competitor. -/
def eqSettled (es : List EqAx) (r : EqAx) (number : Num → Num := id) : Bool :=
  match eqState es r number with
  | .ok cs => cs.all (!·.nonExec) && (!r.nonExec || cs.isEmpty)
  | .error _ => false

/-- An equation axiom with no competitor is settled, whatever its attributes. -/
theorem eqSettled_alone {es : List EqAx} {r : EqAx} (h : eqState es r = .ok []) :
    eqSettled es r = true := by
  unfold eqSettled; rw [h]; simp

/-- Where an axiom carries `non-executable{}()` and is settled, the two readings of
kk:t214-eq-nonexec-owise state the written axiom. -/
theorem eqSettled_nonExec {es : List EqAx} {r : EqAx} (h : eqSettled es r = true)
    (hn : r.nonExec = true) : eqAxiom? es r = some r.ad.ax ∧ eqAxiomOut? es r = some r.ad.ax := by
  unfold eqSettled at h
  split at h
  · rename_i cs hs
    simp only [hn, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.isEmpty_iff] at h
    rw [h.2] at hs
    exact ⟨eqAxiom?_alone hs, by simp [eqAxiomOut?, hn]⟩
  · cases h

/-- The equation sentences in spec, each at its axiom's index: those neither open by their numbers
or form (`eqState`) nor kk:t214-eq-nonexec-owise's point (`eqSettled`). -/
def eqSpec (k : Kore.Definition) : List (Nat × Kore.Axiom) :=
  let es := eqns k
  es.filterMap fun r => if eqSettled es r then (eqAxiom? es r).map (r.ad.index, ·) else none

/-- The equation sentences a reading of kk:t214-eq-nonexec-owise states: those of the axioms that
are not settled, where the reading forms one. -/
def eqReading (k : Kore.Definition) (inOrder : Bool) : List (Nat × Kore.Axiom) :=
  let es := eqns k
  es.filterMap fun r =>
    if eqSettled es r then none
    else ((if inOrder then eqAxiom? es r else eqAxiomOut? es r)).map (r.ad.index, ·)

/-- Sentences resolved by choosing the number of a doubly marked equation (t425 (2)–(3)).
The restriction always conjoins the original premise, including every written exclusion.
Only sentences that this choice settles independently of the non-executable reading enter. -/
def eqNumberReading (k : Kore.Definition) (number : Num → Num) : List (Nat × Kore.Axiom) :=
  let es := eqns k
  es.filterMap fun r =>
    if (eqState es r).isOk || !eqSettled es r number then none
    else (eqAxiom? es r number).map (r.ad.index, ·)

/-- The readings of kk:t214-eq-nonexec-owise. -/
def nonExecKeys : List String :=
  ["kk:t214-eq-nonexec-owise#in-order", "kk:t214-eq-nonexec-owise#outside-order"]

/-- An equation sentence that is not in spec, by its axiom's index: open by its numbers or its form
(`eqState`'s reason), or formed and kk:t214-eq-nonexec-owise's point. -/
inductive EqOpen where
  | state (idx : Nat) (why : OpenWhy)
  | nonExec (idx : Nat)
  deriving Repr, DecidableEq

/-- The equation sentences not in spec, each with why. -/
def eqOpen (k : Kore.Definition) : List EqOpen :=
  let es := eqns k
  es.filterMap fun r => match eqState es r with
    | .error w => some (.state r.ad.index w)
    | .ok _ => if eqSettled es r then none else some (.nonExec r.ad.index)

/-- The reading names of an equation axiom's number: `eqClashKeys`, or kk:t409-priority-not-numeral's
(which covers equations, read through kk:t12-eq-priority-owise). -/
def eqNumKeys : Num → List String
  | .is _ => []
  | .clash ns ow => eqClashKeys ns ow
  | .unread _ => unreadKeys

/-- The reading names an open equation sentence is named under: those of the number the reason
traces to; none for a sentence that is not formed (`eqFormOK`), which no entry names. -/
def EqOpen.keys (k : Kore.Definition) : EqOpen → List String
  | .state _ (.clash ns ow) => eqClashKeys ns ow
  | .state _ .unread => unreadKeys
  | .state _ (.dependsOn i) => match (eqns k).find? (·.ad.index = i) with
    | some c => eqNumKeys (numOf c.ad.ax.attributes)
    | none => []
  | .state _ _ => []
  | .nonExec _ => nonExecKeys

/-! ## `specFull` and the conventions' readings -/

/-- The image of `\next{S}`'s signature at every declared sort `S` without sort parameters: unary
from S to S, `KoreAML.nextArityItem [] S`, the form `Theory.ofDefinition` gives it at the sorts of a
`\rewrites` or `\next` (G-next-arity). It is the signature's image, not a sentence the text writes:
KORE's grammar has `\next{S}(φ)` at every sort, its argument of the same sort (kore-syntax.md:206-208,
330), and `•` is no sentence (kk:t02-step-successors `[ruling.kore]` (2), entry.toml:87). -/
def nextArityItems (k : Kore.Definition) : List Item :=
  (declSorts k).map (KoreAML.nextArityItem [])

/-- **The sorted step** (kk:t02-step-successors `[ruling.kore]` (2), ruling
daf07bd4394283d01ae71d210c4beb4872b33cebbb7aa73ec76c5cdd61655016: "An encoding without sorts states
it again in both directions: the predecessors of an element of S are in S, and no element of S steps
by •{S} to an element outside S. Where its universe also holds elements in no carrier, it states as
well that no step has such an element at either end: every step lies in M_S × M_S for some sort S,
each ground instance of a sort with parameters among them"). Three sentences, the first two at
every element `s` of `⟦Sort⟧`, which the text's `G-sorts` sentence makes the sorts built from the
declared constructors, the instances of those with parameters among them:
- codomain: `s ∈ ⟦Sort⟧ → •⟦s⟧ ⊆ ⟦s⟧`, the predecessors of an element of `s` are in `s`;
- domain: `s ∈ ⟦Sort⟧ → •¬⟦s⟧ ⊆ ¬⟦s⟧`, no element of `s` steps to an element outside `s`;
- carried: `⌈•y⌉ → y ∈ ∃s:Sort. ⟦s⟧`, an element with a predecessor is in some carrier.
The carriers of two sorts are not stated disjoint, so "both ends in one carrier" alone would give
neither direction at a given sort; the two directions are stated, and with the third every step
lies in `⟦s⟧ × ⟦s⟧` for some sort `s` (`SortedStep.sorted_iff`). -/
def sortedStepItems : List Item :=
  let s : EVar := ⟨1⟩
  let y : EVar := ⟨1⟩
  let a : EVar := ⟨2⟩
  let codomain : Item :=
    { label := "step codomain", rule := "kk:t02-step-successors", names := ["s"]
      pat := guarded [sortGuard s] (sNext (inhOf (.evar s)) ⊆⊆ inhOf (.evar s)) }
  let domain : Item :=
    { label := "step domain", rule := "kk:t02-step-successors", names := ["s"]
      pat := guarded [sortGuard s] (sNext (∼ inhOf (.evar s)) ⊆⊆ ∼ inhOf (.evar s)) }
  let carried : Item :=
    { label := "step carried", rule := "kk:t02-step-successors", names := ["y", "s"]
      pat := ⌈sNext (.evar y)⌉ ⇒ (y ∈∈ sExists a (sym .sortSort) (inhOf (.evar a))) }
  codomain :: domain :: carried :: List.nil

mutual
  /-- A sort of the text: no sort variable, and each constructor declared, at its number of
  parameters. `MInt{s}` is one for each such `s`, `MInt{MInt{s}}` among them. -/
  def groundSort (ds : List KoreAML.SortDecl) : Kore.KSort → Bool
    | .var _ => false
    | .ctor c args =>
      ds.any (fun d => d.name == c.ident.name && d.params.length == args.length) && groundSorts ds args
  def groundSorts (ds : List KoreAML.SortDecl) : List Kore.KSort → Bool
    | [] => true
    | s :: ss => groundSort ds s && groundSorts ds ss
end

/-- **The closure at every sort of the text** (kk:t02-step-successors `[ruling.kore]` (2): "one at
each sort S of the text", "The scope is every sort, not only the configuration's"), with the image
of `\next{S}`'s signature there. A schema: the sorts are infinitely many where a declared sort has
a parameter. `free`: the closures no App' is read by (`closureFree`, in spec under either t03
reading, `closureAxiom_alike_of_free`), or the others (a t03 reading's). At a sort an instance of a
rule with sort parameters may have, no sentence is stated (`closureAxiom?` is `none`,
`stepUnformed`). -/
def closureSchema (k : Kore.Definition) (t : AppReading) (free : Bool) : Premises KoreAML.Sym := fun φ =>
  ∃ S, groundSort k.sortDecls S = true ∧
    ((free = true ∧ φ = (KoreAML.nextArityItem [] S).pat) ∨
     ∃ ax, closureFree (rules k) S = free ∧ closureAxiom? (rules k) t S = some ax ∧
      φ = (axiomItem k ⟨0, "kk:t02-step-successors", ax⟩).pat)

/-- The conventions in spec: the step sentences the t03 readings give alike, the equation
sentences under kk:t12-eq-priority-owise's restriction that kk:t214-eq-nonexec-owise's readings
give alike (`eqSpec`), the settled
injection sentences (t399, t401 (1) and (2)), the image of `\next`'s signature, the finite
sentences of t405 D, t34 and t36 (`domainSentences`: Bool's four, Int's `\mu`, the collections'),
and the sorted step (`sortedStepItems`). -/
def convSentences (k : Kore.Definition) : List Item :=
  (stepSpec k).map (fun (i, ax) => axiomItem k ⟨i, "kk:t02-step-successors", ax⟩) ++
  (eqSpec k).map (fun (i, ax) => axiomItem k ⟨i, "kk:t12-eq-priority-owise", ax⟩) ++
  (injAxioms k).map (readingItem k "kk:t399-inj-coherence-convention/kk:t401-inj-ctor-distinct") ++
  (ctorApartAxioms k).map (readingItem k "kk:t401-inj-ctor-distinct") ++
  nextArityItems k ++
  domainSentences k ++
  sortedStepItems

/-- The declaration carries the nullary attribute `function{}()` of kk:t244-eq-many-valued-no-functional [ruling.kore] (5). -/
def hasFunctionBound (d : SymDecl) : Bool :=
  d.attrs.any fun a => a.head.ident.name == "function" && a.sorts.isEmpty && a.args.isEmpty

/-- kk:t244-eq-many-valued-no-functional [ruling.kore] (5), quoting user_manual.md:540–544, bounds a function application
at each tuple of elements by one result. The declaration's sort variables range over all instances.
The predicate sort R is fresh even when the declaration itself binds a parameter named R. -/
def functionBoundAxiom (d : SymDecl) : Kore.Axiom :=
  let R := freshR d.params
  let app := appD d (argVars "X" d.args)
  let y₁ := evP "Y1" d.result
  let y₂ := evP "Y2" d.result
  ⟨R :: d.params, .implies (.var R)
    (.and (.var R) [.in d.result (.var R) y₁ app, .in d.result (.var R) y₂ app])
    (.equals d.result (.var R) y₁ y₂), []⟩

/-- One universally guarded bound for each qualifying symbol or hooked-symbol declaration. -/
def functionBoundItems (k : Kore.Definition) : List Item :=
  ((symDecls k).filter hasFunctionBound).map fun d =>
    readingItem k "kk:t244-eq-many-valued-no-functional" (functionBoundAxiom d)

/-- The text's theory: its kept written sentences, the conventions, the schemas of t405's hooks
and of t34 (2)(c)'s distinct collections (`hookSpec`, infinite), and the closure at every sort of the text that reads no App'
(`closureSchema`).
The encoding includes `dvArityAll` because KORE assigns `\dv{S}(L)` sort S: "`\dv{S}(#String) : S`"
(haskell-backend/docs/kore-implicits.md:59-63, the KORE text the catalogue reads), and a pattern of
sort S denotes a subset of S's carrier (introduction-to-matching-logic.tex:707-710). Every spelling
must therefore denote inside S, including spellings absent from the text: the finite listing of
written spellings admitted AML interpretations that encode no sorted model (L29's countermodel,
SchemaObligations.lean). Arity only; one element per literal is t405 (3)'s, where it rules. -/
def specFull (k : Kore.Definition) : Premises KoreAML.Sym := fun φ =>
  itemsPremises (specSentences k ++ convSentences k) φ ∨ hookSpec k φ ∨
    closureSchema k .appliedBlocks true φ ∨ KoreAML.dvArityAll φ ∨
    ∃ it ∈ functionBoundItems k, it.pat = φ

theorem specFull_functionBound {k : Kore.Definition} {d : SymDecl}
    (hd : d ∈ symDecls k) (hf : hasFunctionBound d = true) :
    specFull k (readingItem k "kk:t244-eq-many-valued-no-functional" (functionBoundAxiom d)).pat :=
  .inr (.inr (.inr (.inr ⟨_, List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, hf⟩, rfl⟩, rfl⟩)))

/-- The text's theory under the registry's equation-number policy. Each equation with
owise and one explicit number uses its least candidate, including in a text with numbers
on both sides of 200. The common theory retains the sentences shared by all readings. -/
def specWithEquationPolicy (k : Kore.Definition) : Premises KoreAML.Sym := fun φ =>
  specFull k φ ∨ itemsPremises ((eqNumberReading k Num.equationPolicy).map fun (i, ax) =>
    axiomItem k ⟨i, "kk:t12-eq-priority-owise", ax⟩) φ

/-- The singleton reading at a Set instance, and at a Map instance constructor
whose first field is the key (kk:t260-cell-collection-subsort). -/
def cellSetAx (n e : String) (C Y : Kore.KSort) : Kore.Axiom :=
  let x := ev "X" C
  eqAx Y (injApp n C Y x) (app0 e [x])

def cellMapAx (n e f : String) (C Y K : Kore.KSort) (rest : List Kore.KSort) : Kore.Axiom :=
  let x := app0 f (argVars "X" (K :: rest))
  eqAx Y (injApp n C Y x) (app0 e [ev "X0" K, x])

def cellMapHead (C K : Kore.KSort) (d : SymDecl) : Bool :=
  d.params.isEmpty && decide (d.result = C) && decide (d.args.head? = some K) &&
    d.attrs.any (fun a => a.head.ident.name == "cell" && a.sorts.isEmpty && a.args.isEmpty)

/-- Read the edge and the element signature from the text. The numbered
admission check uses these same declarations. -/
def cellPairAxioms (k : Kore.Definition) (apart : Bool) (n : String) (C Y : Kore.KSort) : List Kore.Axiom :=
  match Y with
  | .ctor sy [] => Id.run do
    let name := sy.ident.name
    let some e := elementSym? k name | return []
    let args := cellElementSorts k Y
    match sortHook? k name with
    | some "SET.Set" =>
      if args.any (fun ss => decide (ss = [C])) then
        return [if apart then injApartAx n C Y kItemSort else cellSetAx n e C Y]
      return []
    | some "MAP.Map" =>
      return args.flatMap fun
        | [K,V] => if V = C then
            if apart then [injApartAx n C Y kItemSort] else
              ((symDecls k).filter (cellMapHead C K)).map fun d => cellMapAx n e d.name C Y K d.args.tail
          else []
        | _ => []
    | _ => return []
  | _ => []

def cellSubsortAxioms (k : Kore.Definition) (apart : Bool) : List Kore.Axiom :=
  match injName? k with
  | none => []
  | some n => (subsortPairs k).flatMap fun (C,Y) => cellPairAxioms k apart n C Y

/-- The conventions' readings. Alternatives: the two cell-subsort readings; the two t03 readings; t400's two; t407's four;
kk:t214-eq-nonexec-owise's two. -/
inductive ConvReading where
  | appliedRuleBlocks
  | undefinedRhsDoesNotBlock
  | ctorOneValue
  | ctorDefined
  | overloadEqual
  | overloadEqualCoveredOnly
  | overloadDistinct
  | overloadAsWritten
  | eqNonExecInOrder
  | eqNonExecOutsideOrder
  | oneCellCollection
  | cellCollectionApart
  deriving Repr, DecidableEq

def ConvReading.key : ConvReading → String
  | .appliedRuleBlocks => "kk:t03-applied-rule-blocks#applied-blocks"
  | .undefinedRhsDoesNotBlock => "kk:t03-applied-rule-blocks#undefined-rhs-does-not-block"
  | .ctorOneValue => "kk:t400-ctor-functional#one-value"
  | .ctorDefined => "kk:t400-ctor-functional#at-least-one"
  | .overloadEqual => "kk:t407-overload-uncovered#overload-equal"
  | .overloadEqualCoveredOnly => "kk:t407-overload-uncovered#overload-equal-covered-only"
  | .overloadDistinct => "kk:t407-overload-uncovered#distinct"
  | .overloadAsWritten => "kk:t407-overload-uncovered#as-written"
  | .eqNonExecInOrder => "kk:t214-eq-nonexec-owise#in-order"
  | .eqNonExecOutsideOrder => "kk:t214-eq-nonexec-owise#outside-order"
  | .oneCellCollection => "kk:t260-cell-collection-subsort#one-cell-collection"
  | .cellCollectionApart => "kk:t260-cell-collection-subsort#apart"

/-- The sentences each conventions' reading states. t407's readings state none: its `[ruling.kore]`
gives no KORE sentence for distinctness at uncovered arguments (Γ's `distUncItem` rests on
`kk:t407-overload-uncovered#overload-equal`, whose form is not stated). -/
def convReadingAxioms (k : Kore.Definition) : ConvReading → List (Nat × Kore.Axiom)
  | .appliedRuleBlocks => stepReading k .appliedBlocks
  | .undefinedRhsDoesNotBlock => stepReading k .undefinedRhs
  | .ctorOneValue => (oneValueSyms k).map fun c => (0, oneValueAx c)
  | .ctorDefined => (oneValueSyms k).map fun c => (0, atLeastOneAx c)
  | .overloadEqual | .overloadEqualCoveredOnly | .overloadDistinct | .overloadAsWritten => []
  | .eqNonExecInOrder => eqReading k true
  | .eqNonExecOutsideOrder => eqReading k false
  | .oneCellCollection => (cellSubsortAxioms k false).map (0, ·)
  | .cellCollectionApart => (cellSubsortAxioms k true).map (0, ·)

def convReadingItems (k : Kore.Definition) (C : ConvReading) : List Item :=
  (convReadingAxioms k C).map fun (i, ax) => axiomItem k ⟨i, C.key, ax⟩

/-- `Spec.lean`'s readings that may be chosen: all of them (none is retired today). -/
def liveReadings (Rs : List ReadingId) : List ReadingId := Rs

/-- The closures of a conventions' reading at every sort of the text: those that read App', under
a t03 reading. -/
def convReadingSchema (k : Kore.Definition) : ConvReading → Premises KoreAML.Sym
  | .appliedRuleBlocks => closureSchema k .appliedBlocks false
  | .undefinedRhsDoesNotBlock => closureSchema k .undefinedRhs false
  | _ => fun _ => False

/-- The chosen readings, `Spec.lean`'s live ones (`liveReadings`) and the conventions', a t03
reading's closures at every sort of the text among them (`convReadingSchema`). -/
def readingsFull (k : Kore.Definition) (Rs : List ReadingId) (Cs : List ConvReading)
    (Hs : List HookReadingId) : Premises KoreAML.Sym := fun φ =>
  readingsP k (liveReadings Rs) Hs φ ∨ (∃ C ∈ Cs, itemsPremises (convReadingItems k C) φ) ∨
    ∃ C ∈ Cs, convReadingSchema k C φ

/-! ## Generic facts -/

/-- A rule with no competitor has one sentence under both t03 readings. -/
theorem ruleAxiom_alike_of_none (rs : List RuleAx) (r : RuleAx) (h : ruleState rs r = .ok []) :
    ruleAxiom? rs .appliedBlocks r = ruleAxiom? rs .undefinedRhs r := by
  simp [ruleAxiom?, h, guardedLhs?]

/-- The rule sentences of spec are those of the rules with no competitor, unchanged but for `⌈R⌉`. -/
theorem ruleAxiom_none (rs : List RuleAx) (t : AppReading) (r : RuleAx) (h : ruleState rs r = .ok []) :
    ruleAxiom? rs t r =
      some ⟨[], .rewrites r.sort (.and r.sort [r.lhs, .ceil r.sort r.sort r.rhs]) r.rhs, r.ad.ax.attributes⟩ := by
  simp [ruleAxiom?, h, guardedLhs?]

theorem noCompetitor_state {rs : List RuleAx} {r : RuleAx} (h : noCompetitor rs r = true) :
    ruleState rs r = .ok [] := by
  unfold noCompetitor at h
  split at h
  · assumption
  · cases h

/-- A rule sentence in spec is each t03 reading's. -/
theorem stepSpec_rule_alike (rs : List RuleAx) (r : RuleAx) (h : noCompetitor rs r = true) (t : AppReading) :
    ruleAxiom? rs t r = ruleAxiom? rs .appliedBlocks r := by
  cases t
  · rfl
  · exact (ruleAxiom_alike_of_none rs r (noCompetitor_state h)).symm

theorem mapM_congr_mem {α β : Type} (f g : α → Option β) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = g x) → xs.mapM f = xs.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mapM_cons]
    rw [h x (List.mem_cons_self ..), mapM_congr_mem f g xs fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- A closure in spec is each t03 reading's. -/
theorem closureAxiom_alike_of_free (rs : List RuleAx) (S : Kore.KSort) (h : closureFree rs S = true)
    (t : AppReading) : closureAxiom? rs t S = closureAxiom? rs .appliedBlocks S := by
  unfold closureAxiom?
  rw [mapM_congr_mem (closureDisjunct? rs t S) (closureDisjunct? rs .appliedBlocks S)]
  intro r hr
  have hs := noCompetitor_state (List.all_eq_true.mp h r hr)
  simp only [closureDisjunct?, hs]
  rfl

theorem mem_of_mem_specDedup_aux {α : Type} [DecidableEq α] {a : α} :
    ∀ (xs acc : List α),
      a ∈ xs.foldl (fun acc a => if acc.any (fun b => decide (a = b)) then acc else acc ++ [a]) acc →
      a ∈ acc ∨ a ∈ xs
  | [], _, h => .inl h
  | x :: xs, acc, h => by
    rw [List.foldl_cons] at h
    rcases mem_of_mem_specDedup_aux xs _ h with h | h
    · split at h
      · exact .inl h
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · exact .inr (List.mem_singleton.mp h ▸ List.mem_cons_self ..)
    · exact .inr (List.mem_cons_of_mem _ h)

theorem mem_of_mem_specDedup {α : Type} [DecidableEq α] {a : α} {xs : List α} (h : a ∈ dedup xs) :
    a ∈ xs :=
  (mem_of_mem_specDedup_aux xs [] h).resolve_left List.not_mem_nil

/-- The closure at a sort with no rules: no successors, under either t03 reading. -/
theorem closureAxiom_of_noRules (rs : List RuleAx) (t : AppReading) (S : Kore.KSort)
    (h : rs.filter (reaches · S) = []) :
    closureAxiom? rs t S = some ⟨[], .implies S (.next S (ev "Y" S)) (.bottom S), []⟩ := by
  simp [closureAxiom?, closureY, h, disjK, freshName, freshName.go, ev]

/-- At every closure sort with no rule, spec holds the closure with no disjunct: no successors
(kk:t02-step-successors entry.toml:86). -/
theorem stepSpec_noRules (k : Kore.Definition) (S : Kore.KSort) (hS : S ∈ closureSorts k (rules k))
    (h : (rules k).filter (reaches · S) = []) :
    (0, ⟨[], .implies S (.next S (ev "Y" S)) (.bottom S), []⟩) ∈ stepSpec k := by
  have hfree : closureFree (rules k) S = true := by simp [closureFree, h]
  unfold stepSpec
  refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨S, hS, ?_⟩)
  simp [hfree, closureAxiom_of_noRules _ _ _ h]

/-- **The closure at a sort no rule stands at is in the text's theory**, for every ground sort of
the text: `\implies{S}(\next{S}(Y:S), \bottom{S}())`, no element of `S` has a successor. `S` ranges
over the instances of the declared sorts with parameters too (`MInt{s}`, `MInt{MInt{s}}`, …): no
list of sorts is read, so no sort is left out. -/
theorem closureSchema_noRule (k : Kore.Definition) (S : Kore.KSort)
    (hS : groundSort k.sortDecls S = true) (h : (rules k).filter (reaches · S) = []) :
    specFull k (axiomItem k ⟨0, "kk:t02-step-successors",
      ⟨[], .implies S (.next S (ev "Y" S)) (.bottom S), []⟩⟩).pat := by
  have hfree : closureFree (rules k) S = true := by simp [closureFree, h]
  exact Or.inr (Or.inr (Or.inl ⟨S, hS, Or.inr ⟨_, hfree, closureAxiom_of_noRules _ .appliedBlocks _ h, rfl⟩⟩))

/-- The closure at a sort of the text, where it is formed and reads no App', is in the text's
theory: at the sorts with rules too. -/
theorem closureSchema_specFull (k : Kore.Definition) (S : Kore.KSort)
    (hS : groundSort k.sortDecls S = true) (hfree : closureFree (rules k) S = true)
    {ax : Kore.Axiom} (h : closureAxiom? (rules k) .appliedBlocks S = some ax) :
    specFull k (axiomItem k ⟨0, "kk:t02-step-successors", ax⟩).pat :=
  Or.inr (Or.inr (Or.inl ⟨S, hS, Or.inr ⟨ax, hfree, h, rfl⟩⟩))

/-- `stepOpen` and `stepUnformed` part the pending rule and closure sentences. -/
theorem stepOpen_no_unformed (k : Kore.Definition) :
    ∀ o ∈ stepOpen k, o.unformed (rules k) = false := by
  intro o ho
  simp only [stepOpen, List.mem_append, List.mem_filter, Bool.not_eq_true'] at ho
  rcases ho with ho | ho
  · exact ho.2
  · split at ho
    · simp only [List.mem_singleton] at ho; subst ho; rfl
    · cases ho

/-- t401 (1) states distinctness only, never injectivity: each of its sentences is
`\not{S}(\and{S}(c(X̄), inj{S',S}(Y0)))`, at a symbol the test selects. -/
theorem ctorApartAxioms_shape (k : Kore.Definition) (ax : Kore.Axiom) (h : ax ∈ ctorApartAxioms k) :
    ∃ n c s' s, ctorApartScope k c = true ∧ c ∈ symDecls k ∧
      ax.pattern = .not s (.and s [.app ⟨⟨c.name⟩⟩ [] (argVars1 "X" c.args), injApp n s' s (ev "Y0" s')]) := by
  unfold ctorApartAxioms at h
  split at h
  · cases h
  · rename_i n _
    obtain ⟨c, hc, hax⟩ := List.mem_flatMap.mp h
    obtain ⟨s', -, rfl⟩ := List.mem_map.mp hax
    have hc := List.mem_filter.mp hc
    exact ⟨n, c, s', c.result, (Bool.and_eq_true _ _ ▸ hc.2).1, hc.1, rfl⟩

/-- t401 (1)'s sentences are in spec. -/
theorem ctorApart_mem_convSentences {k : Kore.Definition} {ax : Kore.Axiom} (h : ax ∈ ctorApartAxioms k) :
    readingItem k "kk:t401-inj-ctor-distinct" ax ∈ convSentences k :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map_of_mem h))))

/-! ## Tests -/

section Tests

private def srt (n : String) : Kore.KSort := .ctor ⟨⟨n⟩⟩ []
private def ap (n : String) (args : List Kore.Pattern := []) : Kore.AppPattern := ⟨⟨⟨n⟩⟩, [], args⟩
private def S : Kore.KSort := srt "SortS"
private def X : Kore.Pattern := ev "X" S
private def f (n : String) (xs : List Kore.Pattern) : Kore.Pattern := .app ⟨⟨n⟩⟩ [] xs
private def sym1 (n : String) (as : List Kore.KSort) (r : Kore.KSort) (ats : List Kore.AppPattern) :
    Kore.Sentence := .symbol ⟨⟨⟨⟨⟨n⟩⟩, []⟩⟩, as, r, ats⟩

/-- `\rewrites{S}(\and{S}(a(X), \top), \and{S}(b(X), \top))` with attributes. -/
private def rw (b : String) (ats : List Kore.AppPattern) : Kore.Sentence :=
  .axiom ⟨[], .rewrites S (.and S [f "a" [X], .top S]) (.and S [f b [X], .top S]), ats⟩

private def stepText (extra : List Kore.Sentence) : Kore.Definition :=
  ⟨[], [⟨⟨⟨"M"⟩⟩, [.sort ⟨⟨⟨"SortS"⟩⟩, [], []⟩,
    sym1 "a" [S] S [ap "constructor"], sym1 "b" [S] S [ap "constructor"],
    sym1 "c" [S] S [ap "constructor"], sym1 "d" [S] S [ap "constructor"],
    -- 1: priority 40; 2: no mark (50); 3: owise (200)
    rw "b" [ap "priority" [.string "40"]], rw "c" [], rw "d" [ap "owise"]] ++ extra, []⟩]⟩

private def L (_ : String) : Kore.Pattern := .and S [f "a" [X], .top S]
private def R (b : String) : Kore.Pattern := .and S [f b [X], .top S]
private def ceilR (b : String) : Kore.Pattern := .ceil S S (R b)
private def appU (b : String) : Kore.Pattern := .and S [L b, .ceil S S (f b [X])]
private def exX (φ : Kore.Pattern) : Kore.Pattern := .exist S (evarK "X" S) φ

/-- The numbers: 40, 50, 200; owise beside 200 is 200; owise beside 40 states two; a non-numeral is
unread, and "-1" is a negative numeral ("-0" is not). -/
example : [numOf [ap "priority" [.string "40"]], numOf [], numOf [ap "owise"],
    numOf [ap "owise", ap "priority" [.string "200"]],
    numOf [ap "owise", ap "priority" [.string "40"]], numOf [ap "priority" [.string "x1"]],
    numOf [ap "priority" [.string "-1"]], numOf [ap "priority" [.string "-0"]]] =
    [.is 40, .is 50, .is 200, .is 200, .clash [40] true, .unread false, .unread true, .unread false] := by
  decide

/-- The written rewrite axioms are left out of the written part, citing kk:t02-step-successors. -/
example : (droppedAxioms (stepText [])).map (fun p => (p.1.index, p.2)) =
    [(1, "kk:t02-step-successors"), (2, "kk:t02-step-successors"), (3, "kk:t02-step-successors")] := by decide

/-- Spec: rule 1 (40) has no competitor, so its sentence reads no App': `⌈R⌉` only. -/
example : (stepSpec (stepText [])).map (·.1) = [1] := by decide

example : stepSpec (stepText []) =
    [(1, ⟨[], .rewrites S (.and S [L "b", ceilR "b"]) (R "b"), [ap "priority" [.string "40"]]⟩)] := by
  decide

/-- One rule with a priority competitor, under `applied-blocks`: rule 2 (50) is guarded by rule 1's
left side under `∃X`. -/
example : (stepReading (stepText []) .appliedBlocks).head? =
    some (2, ⟨[], .rewrites S (.and S [L "c", .not S (exX (L "b")), ceilR "c"]) (R "c"), []⟩) := by
  decide

/-- The same rule under `undefined-rhs-does-not-block`: the competitor's App' holds `⌈b(X)⌉`. -/
example : (stepReading (stepText []) .undefinedRhs).head? =
    some (2, ⟨[], .rewrites S (.and S [L "c", .not S (exX (appU "b")), ceilR "c"]) (R "c"), []⟩) := by
  decide

/-- The owise rule (200) is guarded by both rules of smaller number. -/
example : ((stepReading (stepText []) .appliedBlocks).find? (·.1 = 3)).map (·.2) =
    some ⟨[], .rewrites S (.and S [L "d", .not S (.or S [exX (L "b"), exX (L "c")]), ceilR "d"]) (R "d"),
      [ap "owise"]⟩ := by
  decide

/-- The closure under `applied-blocks`: one disjunct per rule, each its restricted left side and
`Y ∈ R` under `∃X`. -/
example : ((stepReading (stepText []) .appliedBlocks).find? (·.1 = 0)).map (·.2) =
    some ⟨[], .implies S (.next S (ev "Y" S)) (.or S [
      exX (.and S [.and S [L "b", ceilR "b"], .in S S (ev "Y" S) (R "b")]),
      exX (.and S [.and S [L "c", .not S (exX (L "b")), ceilR "c"], .in S S (ev "Y" S) (R "c")]),
      exX (.and S [.and S [L "d", .not S (.or S [exX (L "b"), exX (L "c")]), ceilR "d"],
        .in S S (ev "Y" S) (R "d")])]), []⟩ := by
  decide

/-- No rule is open, and every competitor's right side has R°. -/
example : stepOpen (stepText []) = [] ∧ rhsUnformed (stepText []) = [] := by
  decide

private def p (n : String) : Kore.AppPattern := ap "priority" [.string n]

/-- owise beside `priority{}("40")` (rule 4) beside rules of 40, 50 and 200: the point of
kk:t424-rewrite-owise-beside-another-priority bears.
Rule 4's own sentence is open (40 is below it at 200 only), and so are rules 2 and 3 (50 and 200:
rule 4 is below each at 40 only) and the closure. Rule 1 (40) keeps its form: rule 4 is below it
under neither number. The names are t424's two. -/
example : stepOpen (stepText [rw "b" [ap "owise", p "40"]]) =
    [.rule 2 (.dependsOn 4), .rule 3 (.dependsOn 4), .rule 4 (.clash [40] true), .closure S (.dependsOn 4)] ∧
    (StepOpen.rule 2 (.dependsOn 4)).keys (stepText [rw "b" [ap "owise", p "40"]]) =
      ["kk:t424-rewrite-owise-beside-another-priority#priority-attribute",
       "kk:t424-rewrite-owise-beside-another-priority#priority-owise"] ∧
    (stepSpec (stepText [rw "b" [ap "owise", p "40"]])).map (·.1) = [1] ∧
    stepReading (stepText [rw "b" [ap "owise", p "40"]]) .appliedBlocks = [] := by
  decide

/-- Two numbers both below every other rule's (10 and 20, below 40): nothing is open
(kk:t410-two-priority-attributes (4)). Rule 4 has no competitor under either number, and is one of
each other rule under both. One number stated twice is that number. -/
example : numOf [p "10", p "010"] = .is 10 ∧
    stepOpen (stepText [rw "b" [p "10", p "20"]]) = [] ∧
    (stepSpec (stepText [rw "b" [p "10", p "20"]])).map (·.1) = [4] ∧
    ((rules (stepText [rw "b" [p "10", p "20"]])).head?.map fun r =>
      (ruleState (rules (stepText [rw "b" [p "10", p "20"]])) r).toOption.map (·.map (·.ad.index))) =
        some (some [4]) := by
  decide

/-- A priority of another form (`"+5"`, `" 5"`, no string) beside rules of 40, 50 and 200: open
with no default, and so are every other rule of its sort and the closure there, named under
`kk:t409-priority-not-numeral`. -/
example : [numOf [p "+5"], numOf [p " 5"], numOf [ap "priority"], numOf [p "060"]] =
      [.unread false, .unread false, .unread false, .is 60] ∧
    stepOpen (stepText [rw "b" [p "+5"]]) =
      [.rule 1 (.dependsOn 4), .rule 2 (.dependsOn 4), .rule 3 (.dependsOn 4), .rule 4 .unread,
       .closure S (.dependsOn 4)] ∧
    (StepOpen.rule 1 (.dependsOn 4)).keys (stepText [rw "b" [p "+5"]]) = unreadKeys := by
  decide

/-- A text of the given rewrite axioms at `SortS{}`, indexed from 1. -/
private def onlyText (rs : List Kore.Sentence) : Kore.Definition :=
  ⟨[], [⟨⟨⟨"M"⟩⟩, [.sort ⟨⟨⟨"SortS"⟩⟩, [], []⟩,
    sym1 "a" [S] S [ap "constructor"], sym1 "b" [S] S [ap "constructor"],
    sym1 "c" [S] S [ap "constructor"]] ++ rs, []⟩]⟩

private def idxs (k : Kore.Definition) (l o : Bool) : List (Option (List Nat)) :=
  (rules k).map (competitorsUnder l o (rules k))

/-- kk:t409-priority-not-numeral, where it bears. Alone at its sort, the rule keeps its form: its
sentence (1) and the closure (0) are in spec.
Beside a rule of number 0, that rule's guard is open only under a negative numeral ("-1"): no
number from 0 up is below 0. The unread rule's own sentence is open beside any other rule. -/
example : stepOpen (onlyText [rw "b" [p "x1"]]) = [] ∧
    (stepSpec (onlyText [rw "b" [p "x1"]])).map (·.1) = [1, 0] ∧
    stepOpen (onlyText [rw "b" [p "0"], rw "c" [p "+5"]]) = [.rule 2 .unread, .closure S .unread] ∧
    stepOpen (onlyText [rw "b" [p "0"], rw "c" [p "-1"]]) =
      [.rule 1 (.dependsOn 2), .rule 2 .unread, .closure S (.dependsOn 2)] := by
  decide

/-- Two rules that each state two numbers, {40, 60} beside {50, 70}: one reading of
kk:t410-two-priority-attributes gives both their smaller numbers or both their larger, and the
first is below the second under each, so nothing is open (the test by candidates held both open).
{40, 60} beside {50, 55} parts: 40 is below 50 and 60 is not below 55. -/
example : below (.clash [40, 60] false) (.clash [50, 70] false) = .yes ∧
    belowC (.clash [40, 60] false) (.clash [50, 70] false) = .unsure ∧
    below (.clash [40, 60] false) (.clash [50, 55] false) = .unsure ∧
    stepOpen (onlyText [rw "b" [p "40", p "60"], rw "c" [p "50", p "70"]]) = [] ∧
    idxs (onlyText [rw "b" [p "40", p "60"], rw "c" [p "50", p "70"]]) false false = [some [], some [1]] ∧
    idxs (onlyText [rw "b" [p "40", p "60"], rw "c" [p "50", p "70"]]) true false = [some [], some [1]] := by
  decide

/-! ### The texts of t410, t424 and t422, as data

Each entry's `.kore` text has two rewrite axioms at `SortS{}`, `a => b` (r, index 1) and `a => c`
(r', index 2); here the left side is `a(X)`, which changes no number and no competitor. -/

/-- kk:t410-two-priority-attributes: r states 40 and 60, r' has 50. Under `priority-smaller` r has
no competitor and is r''s; under `priority-larger` r' is r's and has none (`[ruling.kore]`). Both
sentences and the closure are open, under t410's two names. -/
example :
    let k := onlyText [rw "b" [p "40", p "60"], rw "c" []]
    idxs k false false = [some [], some [1]] ∧ idxs k true false = [some [2], some []] ∧
    stepOpen k = [.rule 1 (.clash [40, 60] false), .rule 2 (.dependsOn 1),
      .closure S (.clash [40, 60] false)] ∧
    (stepOpen k).map (·.keys k) = List.replicate 3
      ["kk:t410-two-priority-attributes#priority-smaller", "kk:t410-two-priority-attributes#priority-larger"] := by
  decide

/-- kk:t424-rewrite-owise-beside-another-priority: r has owise and 40, r' has 50. Under
`priority-attribute` r has no competitor and is r''s; under `priority-owise` r' is r's
(`[ruling.kore]`). Open under t424's two names, whatever t410's reading. -/
example :
    let k := onlyText [rw "b" [ap "owise", p "40"], rw "c" [p "50"]]
    idxs k false false = [some [], some [1]] ∧ idxs k true false = [some [], some [1]] ∧
    idxs k false true = [some [2], some []] ∧
    stepOpen k = [.rule 1 (.clash [40] true), .rule 2 (.dependsOn 1), .closure S (.clash [40] true)] ∧
    (stepOpen k).map (·.keys k) = List.replicate 3
      ["kk:t424-rewrite-owise-beside-another-priority#priority-attribute",
       "kk:t424-rewrite-owise-beside-another-priority#priority-owise"] := by
  decide

/-- kk:t422-two-priority-attributes-one-number: "40" and "040" state one number, 40. No reading,
nothing open; r' (50) is guarded by r. -/
example :
    let k := onlyText [rw "b" [p "40", p "040"], rw "c" []]
    (rules k).map (fun r => numOf r.ad.ax.attributes) = [.is 40, .is 50] ∧ stepOpen k = [] ∧
    idxs k false false = [some [], some [1]] ∧ idxs k true true = [some [], some [1]] := by
  decide

/-- An axiom of either form alone at its sort keeps every sentence's form
(kk:c61-rule-owise-prio40-only; kk:t410-two-priority-attributes (4)), and so does one beside
numbers outside its interval only (owise and 40 beside 30 and 250). -/
example : stepOpen (onlyText [rw "b" [ap "owise", p "40"]]) = [] ∧
    stepOpen (onlyText [rw "b" [p "40", p "60"]]) = [] ∧
    stepOpen (onlyText [rw "b" [ap "owise", p "40"], rw "c" [p "30"], rw "c" [p "250"]]) = [] := by
  decide

/-- A variable named `Y` in a rule: the closure's `Y` is renamed. -/
example : ((closureAxiom? (rules (stepText [.axiom ⟨[], .rewrites S (ev "Y" S) (ev "Y" S), []⟩]))
    .appliedBlocks S).map fun ax => match ax.pattern with
      | .implies _ (.next _ y) _ => some y
      | _ => none) = some (some (ev "Y'" S)) := by
  decide

/-! ### The closure at every sort -/

private def T : Kore.KSort := srt "SortT"
private def noSucc (s : Kore.KSort) : Kore.Axiom := ⟨[], .implies s (.next s (ev "Y" s)) (.bottom s), []⟩
private def sortDecl (n : String) : Kore.Sentence := .sort ⟨⟨⟨n⟩⟩, [], []⟩

/-- Rules at one sort: one closure per declared sort, the other's `\bottom`, in spec. -/
example : closureSorts (stepText [sortDecl "SortT"]) (rules (stepText [sortDecl "SortT"])) = [S, T] ∧
    (stepSpec (stepText [sortDecl "SortT"])).map (·.1) = [1, 0] ∧
    (stepSpec (stepText [sortDecl "SortT"])).getLast? = some (0, noSucc T) ∧
    ((stepReading (stepText [sortDecl "SortT"]) .appliedBlocks).filter (·.1 = 0)).length = 1 := by
  decide

/-- No rules: `\bottom` at every sort, all in spec, nothing open. -/
example : let k : Kore.Definition := ⟨[], [⟨⟨⟨"M"⟩⟩, [sortDecl "SortS", sortDecl "SortT"], []⟩]⟩
    stepSpec k = [(0, noSucc S), (0, noSucc T)] ∧ stepReading k .appliedBlocks = [] ∧
      stepReading k .undefinedRhs = [] ∧ stepOpen k = [] := by
  decide

/-- A rule with sort parameters at a sort variable stands at every sort: the closures at `S` and at
`T`, and the guards of the rules it may compete with, are not formed. None is open. -/
example : let k := stepText [sortDecl "SortT",
      .axiom ⟨[⟨⟨⟨"Q"⟩⟩⟩], .rewrites (.var ⟨⟨⟨"Q"⟩⟩⟩) (ev "Z" (.var ⟨⟨⟨"Q"⟩⟩⟩)) (ev "Z" (.var ⟨⟨⟨"Q"⟩⟩⟩)), []⟩]
    stepOpen k = [] ∧ stepUnformed k =
      [.rule 3 (.dependsOn 4), .rule 4 .form, .closure S (.dependsOn 4), .closure T .form] := by
  decide

/-- A rule with a free set variable: its closure and the guards of the rules it competes with are
open, under `kk:t411-rewrite-free-set-variable`. -/
example : let k := stepText [.axiom ⟨[], .rewrites S (.var (.svar ⟨⟨⟨"V"⟩⟩, S⟩)) (ev "Z" S),
      [ap "priority" [.string "10"]]⟩]
    stepOpen k = [.rule 1 (.dependsOn 4), .rule 2 (.dependsOn 4), .rule 3 (.dependsOn 4), .rule 4 .setVar,
      .closure S (.dependsOn 4)] ∧ (StepOpen.closure S (.dependsOn 4)).keys k = setVarKeys := by
  decide

/-- A declared sort with sort parameters opens nothing, and its instances are sorts of the text,
nested ones too: each has its closure (`closureSchema_noRule`). -/
example : let k : Kore.Definition := ⟨[], [⟨⟨⟨"M"⟩⟩, [.sort ⟨⟨⟨"SortL"⟩⟩, [⟨⟨⟨"E"⟩⟩⟩], []⟩, sortDecl "SortT"], []⟩]⟩
    let L := fun (s : Kore.KSort) => Kore.KSort.ctor ⟨⟨"SortL"⟩⟩ [s]
    stepOpen k = [] ∧ stepUnformed k = [] ∧ groundSort k.sortDecls (L T) = true ∧
      groundSort k.sortDecls (L (L T)) = true ∧ groundSort k.sortDecls (L (.var ⟨⟨⟨"E"⟩⟩⟩)) = false ∧
      groundSort k.sortDecls (.ctor ⟨⟨"SortL"⟩⟩ []) = false := by
  decide

/-! ### t03's R° -/

private def Bo : Kore.KSort := srt "SortBool"
private def ensT : Kore.Pattern := .equals Bo S (f "p" [X]) (.dv Bo "true")

/-- R° of `\and(Q, E)` with E of the ensures form is Q; under `\exists ȳ` (t120's shape) it is
`\exists ȳ. Q`; with no `\and` it is R; another `\and` is open, never its first argument. -/
example : rhsCore? S (.and S [f "b" [X], ensT]) = some (f "b" [X]) ∧
    rhsCore? S (.and S [f "b" [X], .top S]) = some (f "b" [X]) ∧
    rhsCore? S (.exist S (evarK "Z" S) (.and S [f "b" [ev "Z" S], ensT])) =
      some (.exist S (evarK "Z" S) (f "b" [ev "Z" S])) ∧
    rhsCore? S (f "b" [X]) = some (f "b" [X]) ∧
    rhsCore? S (.or S [f "b" [X], f "c" [X]]) = some (.or S [f "b" [X], f "c" [X]]) ∧
    rhsCore? S (.and S [f "b" [X], f "c" [X]]) = none ∧
    rhsCore? S (.and S [f "b" [X], .top S, .top S]) = none := by
  decide

/-- The chosen forms: none is left. -/
example : chosenForms = [] := by
  decide

/-- More than one `sortInjection{}()` symbol: the text is in `stepOpen`. -/
example : stepOpen ⟨[], [⟨⟨⟨"M"⟩⟩, [sym1 "i1" [] S [ap "sortInjection"], sym1 "i2" [] S [ap "sortInjection"]],
    []⟩]⟩ = [.injections ["i1", "i2"]] := by
  decide

/-- The image of `\next`'s signature at both sorts of a text with two. -/
example : (nextArityItems ⟨[], [⟨⟨⟨"M"⟩⟩, [sortDecl "SortS", sortDecl "SortT"], []⟩]⟩).map (·.label) =
    ["arity • at SortS{}", "arity • at SortT{}"] := by
  decide

/-! ### The subsort chain A < B < C, and D < C -/

private def A : Kore.KSort := srt "SortA"
private def B : Kore.KSort := srt "SortB"
private def C : Kore.KSort := srt "SortC"
private def D : Kore.KSort := srt "SortD"
private def sv (n : String) : Kore.SortVar := ⟨⟨⟨n⟩⟩⟩

private def subAx (a b : Kore.KSort) : Kore.Sentence :=
  .axiom ⟨[sv "R"], .exist (.var (sv "R")) (evarK "Val" b)
    (.equals b (.var (sv "R")) (ev "Val" b) (injApp "inj" a b (ev "From" a))), [⟨⟨⟨"subsort"⟩⟩, [a, b], []⟩]⟩

private def injSym (n : String) : Kore.Sentence :=
  .symbol ⟨⟨⟨⟨⟨n⟩⟩, [sv "From", sv "To"]⟩⟩, [.var (sv "From")], .var (sv "To"), [ap "sortInjection"]⟩

/-- A text over A < B < C, D < C, with: `e` a constructor; `g` with `unit{}()` on its declaration (as
kompile writes it, kk:t406-ctor-algebraic-attribute [ruling.kore] (1)); `q` assoc, with `functional{}()` only; `o1` and `o2`
an overload family (`symbol-overload`); `fn` a function; `hk` hooked; `par` with a sort parameter;
`dotk` at SortK. -/
private def injText : Kore.Definition :=
  ⟨[], [⟨⟨⟨"M"⟩⟩, [
    injSym "inj",
    sym1 "e" [] C [ap "constructor"], sym1 "g" [C, C] C [ap "constructor", ap "unit" [f "e" []]],
    sym1 "q" [C, C] C [ap "functional"],
    sym1 "o1" [C] C [ap "constructor"], sym1 "o2" [B] C [ap "constructor"],
    sym1 "fn" [C] C [ap "function"],
    .hookedSymbol ⟨⟨⟨⟨⟨"hk"⟩⟩, []⟩⟩, [C], C, [ap "hook" [.string "X.y"]]⟩,
    .symbol ⟨⟨⟨⟨⟨"par"⟩⟩, [sv "S"]⟩⟩, [C], C, []⟩,
    sym1 "dotk" [] sortK [ap "constructor"],
    .axiom ⟨[sv "R"], .equals C (.var (sv "R")) (f "g" [ev "K" C, f "e" []]) (ev "K" C), [ap "unit"]⟩,
    .axiom ⟨[sv "R"], .equals C (.var (sv "R")) (f "q" [f "q" [ev "X" C, ev "Y" C], ev "Z" C])
      (f "q" [ev "X" C, f "q" [ev "Y" C, ev "Z" C]]), [ap "assoc"]⟩,
    .axiom ⟨[sv "R"], .equals C (.var (sv "R")) (f "o1" [injApp "inj" B C (ev "K0" B)]) (f "o2" [ev "K0" B]),
      [⟨⟨⟨"symbol-overload"⟩⟩, [], [f "o1" [], f "o2" []]⟩]⟩,
    subAx A B, subAx B C, subAx D C], []⟩]⟩

/-- The relation: the written pairs and A < C. -/
example : subsortRel injText = [(A, B), (B, C), (D, C), (A, C)] := by decide

/-- The triangle at the one chain A < B < C, t399 (5)'s form. -/
example : (injAxioms injText).take 1 =
    [⟨[sv "R"], .equals C (.var (sv "R")) (injApp "inj" B C (injApp "inj" A B (ev "X" A)))
      (injApp "inj" A C (ev "X" A)), []⟩] := by decide

/-- One triangle, four injectivity sentences, and the injections into C from D apart from those from
B and from A (no common lower sort); B and A into C share A, so they are not apart. -/
example : (injAxioms injText).length = 1 + 4 + 2 ∧
    (injAxioms injText).drop 5 =
    [⟨[], .not C (.and C [injApp "inj" B C (ev "X0" B), injApp "inj" D C (ev "Y0" D)]), []⟩,
     ⟨[], .not C (.and C [injApp "inj" D C (ev "X0" D), injApp "inj" A C (ev "Y0" A)]), []⟩] := by
  decide

/-- Two symbols with `sortInjection{}()`: not ruled (t399 (4)), no injection sentence. -/
example : injAxioms { injText with modules := injText.modules.map fun m =>
    { m with sentences := injSym "inj2" :: m.sentences } } = [] ∧
    ctorApartAxioms { injText with modules := injText.modules.map fun m =>
      { m with sentences := injSym "inj2" :: m.sentences } } = [] := by decide

/-- t401 (1) in spec: the constructor `e` and the assoc symbol `q` apart from each injection into C,
`c(X1, …, Xn)` against `inj{S',C}(Y0)`. Out: `inj` (sortInjection), `g` (unit), `o1` and `o2`
(named by a symbol-overload axiom), `fn` (function), `hk` (hooked), `par` (a sort parameter: open). -/
example : ctorApartAxioms injText =
    [⟨[], .not C (.and C [f "e" [], injApp "inj" B C (ev "Y0" B)]), []⟩,
     ⟨[], .not C (.and C [f "e" [], injApp "inj" D C (ev "Y0" D)]), []⟩,
     ⟨[], .not C (.and C [f "e" [], injApp "inj" A C (ev "Y0" A)]), []⟩,
     ⟨[], .not C (.and C [f "q" [ev "X1" C, ev "X2" C], injApp "inj" B C (ev "Y0" B)]), []⟩,
     ⟨[], .not C (.and C [f "q" [ev "X1" C, ev "X2" C], injApp "inj" D C (ev "Y0" D)]), []⟩,
     ⟨[], .not C (.and C [f "q" [ev "X1" C, ev "X2" C], injApp "inj" A C (ev "Y0" A)]), []⟩] ∧
    paramOpen injText = [("kk:t401-inj-ctor-distinct", "par"), ("kk:t400-ctor-functional", "par")] := by decide

/-- The head of an injectivity sentence `\implies(\and(h(…), h(…)), …)`. -/
private def injectiveAt? (ax : Kore.Axiom) : Option String :=
  match ax.pattern with
  | .implies _ (.and _ [.app h _ _, .app _ _ _]) _ => some h.ident.name
  | _ => none

/-- The `ctorNoConfusion` reading (t396) skips the constructor `g` carrying `unit{}(e{}())`
(kk:t100-ctor-unit [ruling.kore] (4)). On this text it supplies injectivity at `e`, `o1`, `o2`
and `dotk`, and t399 supplies it at the four injections. t401 admits `q` for apartness only,
and t400's value sentences supply no injectivity. -/
example : ((readingAxioms injText .ctorNoConfusion ++ injAxioms injText ++ ctorApartAxioms injText ++
      readingAxioms injText .ctorsForSort ++ ((ConvReading.ctorOneValue :: ConvReading.ctorDefined ::
        [.overloadEqual, .overloadEqualCoveredOnly, .overloadDistinct, .overloadAsWritten]).flatMap
          fun C => (convReadingAxioms injText C).map (·.2))).filterMap injectiveAt?) =
    ["e", "o1", "o2", "dotk", "inj", "inj", "inj", "inj"] := by decide

/-- The overload family `o1`, `o2`: out of t401's scope, and t407's readings state nothing (no form). -/
example : overloadNamed injText "o1" ∧ overloadNamed injText "o2" ∧ !overloadNamed injText "e" ∧
    [ConvReading.overloadEqual, .overloadEqualCoveredOnly, .overloadDistinct, .overloadAsWritten].all
      (fun C => (convReadingAxioms injText C).isEmpty) := by decide

/-- t400's test: in, `e`, `g` (unit is not excluded), `q` (no constructor{}() read), `o1`, `o2`; out,
`inj`, `fn`, `hk`, `par` (open) and `dotk` (SortK). Its two readings' sentences at `q` and `e`. -/
example : (oneValueSyms injText).map (·.name) = ["e", "g", "q", "o1", "o2"] ∧
    oneValueAx ⟨"q", [], [C, C], C, false, []⟩ =
      ⟨[sv "R"], .exist (.var (sv "R")) (evarK "Val" C)
        (.equals C (.var (sv "R")) (ev "Val" C) (f "q" [ev "K0" C, ev "K1" C])), []⟩ ∧
    (convReadingAxioms injText .ctorDefined).head? = some (0, ⟨[sv "R"], .ceil C (.var (sv "R")) (f "e" []), []⟩) := by
  decide

/-- No sortInjection symbol, no injection sentences. -/
example : injAxioms (stepText []) = [] := by decide

/-- The two no-confusion sentences and one-step coverage of the sequence constructors. -/
example : let KI := srt "SortKItem"
    readingAxioms ⟨[], [⟨⟨⟨"M"⟩⟩, [
      sym1 "kseq" [KI, sortK] sortK [ap "constructor"], sym1 "dotk" [] sortK [ap "constructor"]], []⟩]⟩ .ctorsForSort =
    [⟨[], .not sortK (.and sortK [f "kseq" [ev "X0" KI, ev "X1" sortK], f "dotk" []]), []⟩,
     ⟨[], .implies sortK (.and sortK [f "kseq" [ev "X0" KI, ev "X1" sortK], f "kseq" [ev "Y0" KI, ev "Y1" sortK]])
       (f "kseq" [.and KI [ev "X0" KI, ev "Y0" KI], .and sortK [ev "X1" sortK, ev "Y1" sortK]]), []⟩,
     ⟨[], .or sortK [f "dotk" [], .exist sortK (evarK "X0" KI)
       (.exist sortK (evarK "X1" sortK) (f "kseq" [ev "X0" KI, ev "X1" sortK]))], []⟩] := by
  decide

/-- A third constructor of SortK keeps the two no-confusion sentences but prevents two-head coverage.
A sequence signature without the constructor attributes contributes no items. -/
example : let seq := sym1 "kseq" [srt "SortKItem", sortK] sortK
    let dot := sym1 "dotk" [] sortK [ap "constructor"]
    let text := fun ds => (⟨[], [⟨⟨⟨"M"⟩⟩, ds, []⟩]⟩ : Kore.Definition)
    readingAxioms (text [seq [ap "constructor"], dot, sym1 "third" [] sortK [ap "constructor"]])
      .ctorsForSort = (readingAxioms (text [seq [ap "constructor"], dot]) .ctorsForSort).take 2 ∧
    readingAxioms (text [seq [], dot]) .ctorsForSort = [] := by decide


/-! ### Equations: the priority restriction, on the catalogue's shapes as Lean data -/

private def X0 : Kore.Pattern := ev "X0" S
private def X0r : Kore.Pattern := ev "X0'''" S
private def isA (x : Kore.Pattern) : Kore.Pattern := .in S S x (f "a" [])
private def written (rhs : String) : Kore.Pattern :=
  .implies S (isA X0) (.equals S S (f "f" [X0]) (f rhs []))
/-- `f(X0) = rhs` where `X0` is `a`, with attributes. -/
private def eqn (rhs : String) (ats : List Kore.AppPattern) : Kore.Sentence := .axiom ⟨[], written rhs, ats⟩
private def eqText (axs : List Kore.Sentence) : Kore.Definition :=
  ⟨[], [⟨⟨⟨"M"⟩⟩, [.sort ⟨⟨⟨"SortS"⟩⟩, [], []⟩,
    sym1 "a" [] S [ap "constructor"], sym1 "b" [] S [ap "constructor"],
    sym1 "c" [] S [ap "constructor"], sym1 "f" [S] S [ap "function"]] ++ axs, []⟩]⟩
private def eqSents (k : Kore.Definition) : List (Option Kore.Pattern) :=
  (eqns k).map fun e => (eqAxiom? (eqns k) e).map (·.pattern)
private def eqWhy (k : Kore.Definition) : List (Option OpenWhy) :=
  (eqns k).map fun e => match eqState (eqns k) e with
    | .error w => some w
    | .ok _ => none
/-- A sibling with the same premise applies at `X0` under some matching. -/
private def sib : Kore.Pattern := .exist S (evarK "X0'''" S) (.and S [isA X0r, .in S S X0 X0r])
private def restricted (rhs : String) (sibs : Kore.Pattern) : Kore.Pattern :=
  .implies S (.and S [isA X0, .not S sibs]) (.equals S S (f "f" [X0]) (f rhs []))

/-- kk:t426-eq-owise-beside-numbered-sibling's shape: e (250) is restricted by e' (owise, 200),
which is unchanged. -/
example : eqSents (eqText [eqn "b" [p "250"], eqn "c" [ap "owise"]]) =
    [some (restricted "b" sib), some (written "c")] := by decide +kernel

/-- kk:t425-eq-owise-beside-another-priority's shape: owise and `priority{}("40")` on e, beside e'
of 50. Both sentences are open, e by its two numbers. -/
example : eqSents (eqText [eqn "b" [ap "owise", p "40"], eqn "c" [p "50"]]) = [none, none] ∧
    (eqWhy (eqText [eqn "b" [ap "owise", p "40"], eqn "c" [p "50"]])).head? =
      some (some (.clash [40] true)) ∧
    eqClashKeys [40] true = ["kk:t425-eq-owise-beside-another-priority#priority-attribute",
      "kk:t425-eq-owise-beside-another-priority#priority-owise"] := by decide +kernel

/-- Each named reading of a doubly marked equation keeps its own premise and restricts
exactly the larger-numbered sibling. -/
example :
    let k := eqText [eqn "b" [ap "owise", p "40"], eqn "c" [p "50"]]
    (eqNumberReading k (Num.equationReading false)).map (·.2.pattern) =
      [written "b", restricted "c" sib] ∧
    (eqNumberReading k (Num.equationReading true)).map (·.2.pattern) =
      [restricted "b" sib, written "c"] ∧
    eqNumberReading k Num.equationPolicy = eqNumberReading k (Num.equationReading false) := by decide +kernel

/-- Numbers 40, 50 and 200 (kk:t12-eq-priority-owise's order): the first as written, the second
restricted by the first, the owise one by both. -/
example : eqSents (eqText [eqn "a" [p "40"], eqn "b" [], eqn "c" [ap "owise"]]) =
    [some (written "a"), some (restricted "b" sib), some (restricted "c" (.or S [sib, sib]))] := by
  decide +kernel

/-- kk:t214-eq-nonexec-owise's shape, in-order: an equation axiom with `non-executable{}()` (50)
restricts its owise sibling as any sibling of a smaller number does. -/
example : eqSents (eqText [eqn "b" [ap "non-executable"], eqn "c" [ap "owise"]]) =
    [some (written "b"), some (restricted "c" sib)] := by decide +kernel

/-- kk:t214-eq-nonexec-owise's shape in spec: the axiom with `non-executable{}()` has no
competitor, so it is in spec as written; its owise sibling's sentence is the entry's point, in
neither spec nor silent. `in-order` states it restricted, `outside-order` as written. -/
example :
    let k := eqText [eqn "b" [ap "non-executable"], eqn "c" [ap "owise"]]
    (eqSpec k).map (·.2.pattern) = [written "b"] ∧ eqOpen k = [.nonExec 2] ∧
    (eqOpen k).map (·.keys k) = [nonExecKeys] ∧
    (eqReading k true).map (·.2.pattern) = [restricted "c" sib] ∧
    (eqReading k false).map (·.2.pattern) = [written "c"] := by decide +kernel

/-- An axiom with `non-executable{}()` and a competitor (40 below its 50) is the entry's point
too: `in-order` restricts it, `outside-order` leaves it as written. -/
example :
    let k := eqText [eqn "a" [p "40"], eqn "b" [ap "non-executable"]]
    (eqSpec k).map (·.2.pattern) = [written "a"] ∧ eqOpen k = [.nonExec 2] ∧
    (eqReading k true).map (·.2.pattern) = [restricted "b" sib] ∧
    (eqReading k false).map (·.2.pattern) = [written "b"] := by decide +kernel

/-- Without the attribute every sentence is in spec, none open, and the two readings state
nothing (kk:t12-eq-priority-owise's order; kk:t426-eq-owise-beside-numbered-sibling's shape). The
written axioms are left out of `specSentences` under kk:t12-eq-priority-owise. -/
example :
    let k := eqText [eqn "b" [p "250"], eqn "c" [ap "owise"]]
    (eqSpec k).map (·.2.pattern) = [restricted "b" sib, written "c"] ∧ eqOpen k = [] ∧
    eqReading k true = [] ∧ eqReading k false = [] ∧
    (droppedAxioms k).map (·.2) = ["kk:t12-eq-priority-owise", "kk:t12-eq-priority-owise"] := by
  decide +kernel

/-- kk:t425-eq-owise-beside-another-priority's shape: both sentences open, under its readings. -/
example :
    let k := eqText [eqn "b" [ap "owise", p "40"], eqn "c" [p "50"]]
    eqSpec k = [] ∧ eqOpen k = [.state 1 (.clash [40] true), .state 2 (.dependsOn 1)] ∧
    (eqOpen k).map (·.keys k) = List.replicate 2 (eqClashKeys [40] true) := by decide +kernel

/-- A bare `\equals` with `priority{}("40")` is no equation axiom: it is not ranked, and the
equation of 50 beside it is as written. A simplification axiom likewise. -/
example : eqSents (eqText [.axiom ⟨[], .equals S S (f "f" [X0]) (f "b" []), [p "40"]⟩, eqn "c" []]) =
      [some (written "c")] ∧
    eqSents (eqText [eqn "b" [ap "simplification", p "40"], eqn "c" []]) = [some (written "c")] := by
  decide +kernel
end Tests

end KCore.Spec

