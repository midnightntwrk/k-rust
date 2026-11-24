/-
  The conventions of `spec k` (spike/Statements.lean; lane L2b): sentences a catalogue entry rules
  for a KORE text beyond what it writes, and the readings of the entries still open. Like
  `Spec.lean`, every definition here is a function of the KORE text (`Kore.Definition`) and of the
  catalogue's rulings only: no `Semantics` is built or read, and no item of Γ is reused. Each
  sentence is a KORE axiom, translated by the same `trAxiom` as the written ones.

  **The step (kk:t02-step-successors `[ruling.kore]`, with t04, t05, t06-t08, t246).**
  - A rule is a rewrite axiom `\rewrites{S}(L, R)` of the text that is no claim (`rules`).
  - Its number (`numOf`): `N` for `priority{}("N")`, 200 for `owise{}()`, 50 for neither (t04);
    where the marks state one number it is that number (t246); where they state two it is open
    (t112, t212, t213).
  - (1) and (3): the axiom enters as `\rewrites{S}(\and{S}(L, \not{S}(A_p), \ceil{S,S}(R)), R)`,
    `A_p` the disjunction over the rules of a smaller number of `∃x'. App'`, and as
    `\rewrites{S}(\and{S}(L, \ceil{S,S}(R)), R)` where there is none (A_p = ⊥: (1) leaves the axiom
    unchanged and (3) adds `⌈R⌉`).
  - App' is t03-applied-rule-blocks's open point, and its `[ruling.kore]` states both forms:
    `applied-blocks`: App' is the competitor's left side as written (configuration and
    `\equals(REQ, true)`, no ensures, t05); `undefined-rhs-does-not-block`: App' is that left side
    and `\ceil` of the competitor's right side without its ensures. So the sentences are a function
    of the reading (`T03`). A sentence the two readings give alike (a rule with no competitor) is in
    spec; the others enter through the reading's items.
  - (2) the closure, at each sort `S` of the rules:
    `\implies{S}(\next{S}(Y:S), \or{S}(…, ∃x̄_r. \and{S}(G_r, \in{S,S}(Y:S, R_r)), …))`, `G_r` the
    restricted left side of rule `r`, `x̄_r` its free variables, `Y` fresh. In spec where the
    readings give it alike, else through them.
  - (2) with no rules: the disjunction is empty, so the closure is `\implies{S}(\next{S}(Y:S),
    \bottom{S}())`. It is written at the configuration sort only (`configSort`: the result sort of
    the symbol the text's `topCellInitializer{}(c(…))` attribute names): KRS is still to rule which
    sorts get the closure when there are no rules.
  - Open (`stepOpen`, in neither spec nor the readings): a rule whose number is open or unread; a
    rule whose competitors depend on such a number (one that is smaller than its number at one
    candidate and not at another); a rule of a form a sentence cannot carry to another axiom (sort
    parameters, a free set variable); the closure at a sort with an open rule; and, where the text
    names no configuration sort, the closure at it.

  **Injections (kk:t399-inj-coherence-convention, kk:t401-inj-ctor-distinct).** The entries are
  settled; the KORE forms below marked "form chosen by KCore" are pending their `[ruling.kore]`
  (`chosenForms`). The subsort relation is the text's written subsort pairs (`subsort{A,B}()` on its
  axioms) closed under transitivity; the injection symbol is the text's symbol with
  `sortInjection{}()`.
  - the triangle at every chain `A < B < C`:
    `axiom{R} \equals{C,R}(inj{B,C}(inj{A,B}(T:A)), inj{A,C}(T:A))` (prelude.kore:51's form);
  - injectivity along the relation, in the no-confusion shape:
    `\implies{B}(\and{B}(inj{A,B}(X0), inj{A,B}(Y0)), inj{A,B}(\and{A}(X0, Y0)))`;
  - two injections into `S` from sorts with no common lower sort apart:
    `\not{S}(\and{S}(inj{S1,S}(X0), inj{S2,S}(Y0)))`.
  - Under the placeholder reading `kk:t401#scope-written-kore`: an injection into `S` (not `SortK`,
    `S` not below or equal to its source) apart from each constructor `c` of `S` (`constructor{}()`)
    that no `symbol-overload` axiom names and that heads the left side of no law axiom (`assoc`,
    `comm`, `idem`, `unit`): `\not{S}(\and{S}(c(X̄), inj{S',S}(Y0)))`.

  **`kk:t104#free-sequences`** (at K): `kseq` apart from `dotk`, and `kseq` injective, in the
  no-confusion shapes of `Spec.lean`. "Every element of K is a finite sequence" has no KORE form in
  the reading and is not written. `kk:t400#one-value` is not written: the shape is t400's
  (`\exists Val. Val = c(…)`) but which KORE symbols are "constructor productions" is not fixed by
  the KORE text (kseq and dotk carry `constructor{}()` and are no productions, t400 (2)).
-/
import KcoreSpec.Spec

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

/-- The text's rules: its rewrite axioms that are no claim (kk:t217). They are the axioms
`dropOf?` leaves out with `kk:t02`. -/
def rules (k : Kore.Definition) : List RuleAx :=
  k.axiomDecls.filterMap fun ad =>
    if hasAttr ad.ax.attributes "simplification" then none else ruleOf? ad

/-- A decimal numeral, digits only (no sign, no space): the priority `N` of `priority{}("N")`.
Digits only is a form chosen by KCore, pending kk:t04 `[ruling.kore]`. -/
def numeral? (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | cs => cs.foldl (fun acc c => acc.bind fun n =>
      if c.isDigit then some (10 * n + (c.toNat - '0'.toNat)) else none) (some 0)

/-- The numbers a rule's marks state, without repetition: `N` for each `priority{}("N")`, 200 for
`owise{}()`. `none` where a `priority` attribute is not of that form. The numeral is digits only
(`numeral?`): form chosen by KCore, pending kk:t04 `[ruling.kore]`. -/
def statedNums (as : List Kore.AppPattern) : Option (List Nat) := do
  let ps ← (as.filter (·.head.ident.name = "priority")).mapM fun a =>
    match a.sorts, a.args with
    | [], [.string n] => numeral? n
    | _, _ => none
  pure (ps ++ (if hasAttr as "owise" then [200] else [])).eraseDups

/-- A rule's number (kk:t02 (1), t04, t246): one number, two the marks state (open: t112, t212,
t213), or a `priority` attribute that is no numeral (unread). -/
inductive Num where
  | is (n : Nat)
  | clash (ns : List Nat)
  | unread
  deriving Repr, DecidableEq

def numOf (as : List Kore.AppPattern) : Num :=
  match statedNums as with
  | none => .unread
  | some [] => .is 50
  | some (n :: []) => .is n
  | some ns => .clash ns

/-- A rule whose left side can be carried into another axiom under `∃`: no sort parameters, no
free set variable. -/
def formOK (r : RuleAx) : Bool :=
  r.ad.ax.sortVars.isEmpty && (freeOf [] r.ad.ax.pattern).all fun
    | .evar .. => true
    | _ => false

/-- Whether `c` is a competitor of `r` at `r`'s number `p`: a rule of `r`'s sort, other than `r`,
of a smaller number. `unsure` where that, or carrying its App', is open. -/
inductive Comp where
  | yes
  | no
  | unsure
  deriving Repr, DecidableEq

def compAt (p : Nat) (r c : RuleAx) : Comp :=
  if c.ad.index = r.ad.index then .no
  else if c.sort = r.sort then
    match numOf c.ad.ax.attributes with
    | .is q => if q < p then (if formOK c then .yes else .unsure) else .no
    | .clash ns =>
      if ns.all (· < p) then (if formOK c then .yes else .unsure)
      else if ns.all (p ≤ ·) then .no else .unsure
    | .unread => .unsure
  else .no

/-- Why a rule's sentence is open. -/
inductive OpenWhy where
  /-- owise and priority state two numbers (t112, t212, t213) -/
  | clash (ns : List Nat)
  /-- a `priority` attribute that is no numeral -/
  | unread
  /-- sort parameters or a free set variable -/
  | form
  /-- a rule (by its axiom index) whose being a competitor is open -/
  | dependsOn (idx : Nat)
  deriving Repr, DecidableEq

/-- A rule's competitors, or why its sentence is open. -/
def ruleState (rs : List RuleAx) (r : RuleAx) : Except OpenWhy (List RuleAx) :=
  if !formOK r then .error .form
  else match numOf r.ad.ax.attributes with
    | .clash ns => .error (.clash ns)
    | .unread => .error .unread
    | .is p =>
      match rs.find? (compAt p r · = .unsure) with
      | some c => .error (.dependsOn c.ad.index)
      | none => .ok (rs.filter (compAt p r · = .yes))

/-! ## The restricted sentences -/

/-- kk:t03-applied-rule-blocks's two readings. -/
inductive T03 where
  | appliedBlocks
  | undefinedRhs
  deriving Repr, DecidableEq

/-- The right side without its ensures, for the written `\and{S}(Q, E)` (t03 `[ruling.kore]`: the
pattern of `b(10 /Int X)`). Other shapes have no stated form. -/
def rhsCore? : Kore.Pattern → Option Kore.Pattern
  | .and _ [q, _] => some q
  | _ => none

/-- App' of a competitor under a t03 reading. -/
def app? : T03 → RuleAx → Option Kore.Pattern
  | .appliedBlocks, c => some c.lhs
  | .undefinedRhs, c => (rhsCore? c.rhs).map fun q => .and c.sort [c.lhs, .ceil c.sort c.sort q]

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

/-- The restricted left side of a rule with competitors `cs` (kk:t02 (1), (3)). -/
def guardedLhs? (t : T03) (r : RuleAx) (cs : List RuleAx) : Option Kore.Pattern :=
  let ceilR : Kore.Pattern := .ceil r.sort r.sort r.rhs
  match cs with
  | [] => some (.and r.sort [r.lhs, ceilR])
  | _ => (cs.mapM (app? t)).map fun apps =>
      .and r.sort [r.lhs, .not r.sort (disjK r.sort (apps.map fun a => existsAll r.sort (freeEVars a) a)),
        ceilR]

/-- The restricted rule sentence under a t03 reading; `none` where it is open or not formed. -/
def ruleAxiom? (rs : List RuleAx) (t : T03) (r : RuleAx) : Option Kore.Axiom :=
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

/-- The closure's variable `Y` at sort `S`: fresh against every variable of the rules of `S`, so no
`∃x̄_r` captures it. -/
def closureY (rs : List RuleAx) (S : Kore.KSort) : Kore.Pattern :=
  let names := (rs.filter (·.sort = S)).flatMap fun r => (varsOf r.ad.ax.pattern).filterMap fun
    | .evar n _ => some n
    | _ => none
  .var (.evar (evarK (freshName names "Y") S))

/-- Rule `r`'s disjunct of the closure: `∃x̄_r. \and{S}(G_r, \in{S,S}(Y, R_r))`. -/
def closureDisjunct? (rs : List RuleAx) (t : T03) (S : Kore.KSort) (r : RuleAx) : Option Kore.Pattern := do
  let cs ← (ruleState rs r).toOption
  let g ← guardedLhs? t r cs
  pure (existsAll S (freeEVars r.ad.ax.pattern) (.and S [g, .in S S (closureY rs S) r.rhs]))

/-- The closure at sort `S` (kk:t02 (2)) under a t03 reading; `none` where a rule of `S` is open or
a sentence is not formed. -/
def closureAxiom? (rs : List RuleAx) (t : T03) (S : Kore.KSort) : Option Kore.Axiom :=
  ((rs.filter (·.sort = S)).mapM (closureDisjunct? rs t S)).map fun ds =>
    ⟨[], .implies S (.next S (closureY rs S)) (disjK S ds), []⟩

/-! ### The configuration sort -/

/-- Why the text names no configuration sort. -/
inductive ConfigWhy where
  /-- the text has no `topCellInitializer` attribute -/
  | noInitializer
  /-- a `topCellInitializer` attribute not of the form `topCellInitializer{}(c{…}(…))`, attributes
  naming two symbols, or a symbol named that is not declared with one result sort free of sort
  variables -/
  | unread
  deriving Repr, DecidableEq

/-- The text's `topCellInitializer` attributes, on the definition or on a module. -/
def initAttrs (k : Kore.Definition) : List Kore.AppPattern :=
  (k.attributes ++ k.modules.flatMap (·.attributes)).filter (·.head.ident.name = "topCellInitializer")

/-- The symbol `c` of `topCellInitializer{}(c{…}(…))`. -/
def initName? (a : Kore.AppPattern) : Option String :=
  match a.sorts, a.args with
  | [], [.app h _ _] => some h.ident.name
  | _, _ => none

/-- The one element of a list of one. -/
def one? {α : Type} : List α → Option α
  | [a] => some a
  | _ => none

/-- The configuration sort: the result sort of the symbol the text's `topCellInitializer`
attributes name. -/
def configSort (k : Kore.Definition) : Except ConfigWhy Kore.KSort :=
  match initAttrs k with
  | [] => .error .noInitializer
  | ats =>
    match (ats.mapM initName?).bind (one? ∘ dedup) with
    | none => .error .unread
    | some n =>
      match one? (dedup (((symDecls k).filter (·.name = n)).map (·.result))) with
      | some s => if (sortVarsOfList [s]).isEmpty then .ok s else .error .unread
      | none => .error .unread

/-- The sorts the closure is written at: the sorts of the rules, and the configuration sort. A sort
with no rule other than the configuration sort gets no closure: KRS is still to rule which sorts get
the closure when there are no rules; the configuration sort only until then. -/
def closureSorts (k : Kore.Definition) (rs : List RuleAx) : List Kore.KSort :=
  let ss := ruleSorts rs
  match configSort k with
  | .ok c => if ss.any (fun s => decide (s = c)) then ss else ss ++ [c]
  | .error _ => ss

/-- A step sentence left open, by the rule's axiom index or the closure's sort; or the closure at
the configuration sort, where the text names none. -/
inductive StepOpen where
  | rule (idx : Nat) (why : OpenWhy)
  | closure (S : Kore.KSort)
  | config (why : ConfigWhy)
  deriving Repr, DecidableEq

/-- The step sentences in neither spec nor a reading, each with why. -/
def stepOpen (k : Kore.Definition) : List StepOpen :=
  let rs := rules k
  rs.filterMap (fun r => match ruleState rs r with
    | .error w => some (.rule r.ad.index w)
    | .ok _ => none) ++
  (ruleSorts rs).filterMap (fun S =>
    if rs.any (fun r => decide (r.sort = S) && isOpen rs r) then some (.closure S) else none) ++
  match configSort k with
  | .error w => [.config w]
  | .ok _ => []

/-- Rules whose sentence (or closure, index 0) `undefined-rhs-does-not-block` does not form: a
competitor's right side is not of the written shape `\and{S}(Q, E)`. -/
def t03Unformed (k : Kore.Definition) : List Nat :=
  let rs := rules k
  rs.filterMap fun r =>
    if !isOpen rs r && (ruleAxiom? rs .undefinedRhs r).isNone then some r.ad.index else none

/-- A rule with no competitor: its sentence reads no App', so it is not t03's point
(`ruleAxiom_alike_of_none`). -/
def noCompetitor (rs : List RuleAx) (r : RuleAx) : Bool :=
  match ruleState rs r with
  | .ok [] => true
  | _ => false

/-- Every rule of `S` has no competitor: the closure at `S` is not t03's point
(`closureAxiom_alike_of_free`). -/
def closureFree (rs : List RuleAx) (S : Kore.KSort) : Bool :=
  (rs.filter (·.sort = S)).all (noCompetitor rs)

/-- The step sentences t03 does not reach: in spec. They include the closure at the configuration
sort where it has no rules (`stepSpec_config`). -/
def stepSpec (k : Kore.Definition) : List (Nat × Kore.Axiom) :=
  let rs := rules k
  (rs.filterMap fun r =>
    if noCompetitor rs r then (ruleAxiom? rs .appliedBlocks r).map (r.ad.index, ·) else none) ++
  (closureSorts k rs).filterMap fun S =>
    if closureFree rs S then (closureAxiom? rs .appliedBlocks S).map (0, ·) else none

/-- The step sentences of a t03 reading, those that read App'. -/
def stepReading (k : Kore.Definition) (t : T03) : List (Nat × Kore.Axiom) :=
  let rs := rules k
  (rs.filterMap fun r =>
    if noCompetitor rs r then none else (ruleAxiom? rs t r).map (r.ad.index, ·)) ++
  (closureSorts k rs).filterMap fun S =>
    if closureFree rs S then none else (closureAxiom? rs t S).map (0, ·)

/-! ## Injections -/

/-- The written subsort pairs: `(A, B)` for each attribute `subsort{A,B}()` of an axiom. This reading
of the subsort relation is a form chosen by KCore, pending kk:t399 `[ruling.kore]`. -/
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

/-- The text's injection symbol: the one declared with `sortInjection{}()`. This reading is a
form chosen by KCore, pending kk:t399 `[ruling.kore]`. -/
def injName? (k : Kore.Definition) : Option String :=
  ((symDecls k).find? fun d =>
    hasAttr d.attrs "sortInjection" && d.params.length == 2 && d.args.length == 1).map (·.name)

def injApp (n : String) (A B : Kore.KSort) (x : Kore.Pattern) : Kore.Pattern :=
  .app ⟨⟨n⟩⟩ [A, B] [x]

/-- The sort variables of sorts, as sort parameters. -/
def sortParams (ss : List Kore.KSort) : List Kore.SortVar :=
  (sortVarsOfList ss).eraseDups.filterMap fun
    | .sortVar n => some ⟨⟨⟨n⟩⟩⟩
    | _ => none

def ev (n : String) (s : Kore.KSort) : Kore.Pattern := .var (.evar (evarK n s))

/-- The triangle at the chain `a < b < c` (t399 `[ruling.kore]` (3), prelude.kore:51's form). -/
def triangleAx (n : String) (a b c : Kore.KSort) : Kore.Axiom :=
  let ps := sortParams [a, b, c]
  let R := freshR ps
  ⟨ps ++ [R], .equals c (.var R) (injApp n b c (injApp n a b (ev "T" a))) (injApp n a c (ev "T" a)), []⟩

/-- `inj{a,b}` one-to-one (t399 (3)), in the no-confusion shape. The shape is a
form chosen by KCore, pending kk:t399 `[ruling.kore]`. -/
def injectiveAx (n : String) (a b : Kore.KSort) : Kore.Axiom :=
  ⟨sortParams [a, b], .implies b (.and b [injApp n a b (ev "X0" a), injApp n a b (ev "Y0" a)])
    (injApp n a b (.and a [ev "X0" a, ev "Y0" a])), []⟩

/-- `inj{a,s}` and `inj{b,s}` apart (t401 (2)). The shape is a
form chosen by KCore, pending kk:t401 (2) `[ruling.kore]`. -/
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

/-- The injection sentences of the settled entries (t399, t401 (2)), in the forms `chosenForms`
lists. -/
def injAxioms (k : Kore.Definition) : List Kore.Axiom :=
  match injName? k with
  | none => []
  | some n =>
    let rel := subsortRel k
    (chains rel).map (fun (a, b, c) => triangleAx n a b c) ++
    rel.map (fun (a, b) => injectiveAx n a b) ++
    (apartPairs rel).map fun (a, b, s) => injApartAx n a b s

/-- The forms chosen by KCore, each pending its entry's `[ruling.kore]`: (the declaration that states
the form, the entry). A certified item that rests on one of these rests on a chosen form. -/
def chosenForms : List (String × String) :=
  [("KCore.Spec.injectiveAx", "kk:t399"),
   ("KCore.Spec.injApartAx", "kk:t401 (2)"),
   ("KCore.Spec.numeral?", "kk:t04"),
   ("KCore.Spec.subsortPairs", "kk:t399"),
   ("KCore.Spec.injName?", "kk:t399")]

/-! ### `kk:t401#scope-written-kore` (placeholder) -/

/-- The head of the left side of an equation. -/
def lawHead? : Kore.Pattern → Option String
  | .equals _ _ (.app h _ _) _ => some h.ident.name
  | _ => none

/-- A symbol that a `symbol-overload` axiom names, or whose law axiom (`assoc`, `comm`, `idem`,
`unit`) the text writes: out of the placeholder scope (t401 `[ruling.kore]` (4)). -/
def outOfScope (k : Kore.Definition) (c : String) : Bool :=
  k.axiomDecls.any fun ad =>
    (ad.ax.attributes.any fun a => a.head.ident.name = "symbol-overload" && a.args.any fun
      | .app h _ _ => h.ident.name = c
      | _ => false) ||
    (["assoc", "comm", "idem", "unit"].any (hasAttr ad.ax.attributes ·) && lawHead? ad.ax.pattern = some c)

def sortK : Kore.KSort := .ctor ⟨⟨"SortK"⟩⟩ []

/-- `c(X̄)` and `inj{s',s}(Y0)` apart (t401 (1)). -/
def ctorApartAx (n : String) (c : SymDecl) (s' s : Kore.KSort) : Kore.Axiom :=
  ⟨(c.params ++ sortParams [s', s]).eraseDups,
    .not s (.and s [appD c (argVars "X" c.args), injApp n s' s (ev "Y0" s')]), []⟩

def ctorApartAxioms (k : Kore.Definition) : List Kore.Axiom :=
  match injName? k with
  | none => []
  | some n =>
    let rel := subsortRel k
    let cs := (symDecls k).filter fun d => hasAttr d.attrs "constructor" && !outOfScope k d.name
    rel.flatMap fun (s', s) =>
      if s ≠ sortK ∧ !leS rel s s' then
        (cs.filter (·.result = s)).map fun c => ctorApartAx n c s' s
      else []

/-! ### `kk:t104#free-sequences` -/

def seqAxioms (k : Kore.Definition) : List Kore.Axiom :=
  let kitem : Kore.KSort := .ctor ⟨⟨"SortKItem"⟩⟩ []
  match (symDecls k).find? (fun d => d.name = "kseq" && d.params.isEmpty && d.args = [kitem, sortK] && d.result = sortK),
        (symDecls k).find? (fun d => d.name = "dotk" && d.params.isEmpty && d.args.isEmpty && d.result = sortK) with
  | some ks, some dk => [noConfusionPair ks dk, noConfusionSelf ks]
  | _, _ => []

/-! ## `specFull` and the conventions' readings -/

/-- The conventions in spec: the step sentences the t03 readings give alike, and the settled
injection sentences. -/
def convSentences (k : Kore.Definition) : List Item :=
  (stepSpec k).map (fun (i, ax) => axiomItem k ⟨i, "kk:t02", ax⟩) ++
  (injAxioms k).map (readingItem k "kk:t399/kk:t401")

/-- The text's theory: its kept written sentences and the conventions. -/
def specFull (k : Kore.Definition) : Premises KoreAML.Sym :=
  itemsPremises (specSentences k ++ convSentences k)

/-- The conventions' readings. The two t03 readings are alternatives. -/
inductive ConvReading where
  | t03AppliedBlocks
  | t03UndefinedRhs
  /-- placeholder (RULING-CORRECTIONS) -/
  | t401ScopeWrittenKore
  | t104FreeSequences
  deriving Repr, DecidableEq

def ConvReading.key : ConvReading → String
  | .t03AppliedBlocks => "kk:t03#applied-blocks"
  | .t03UndefinedRhs => "kk:t03#undefined-rhs-does-not-block"
  | .t401ScopeWrittenKore => "kk:t401#scope-written-kore"
  | .t104FreeSequences => "kk:t104#free-sequences"

def ConvReading.placeholder : ConvReading → Bool
  | .t401ScopeWrittenKore => true
  | _ => false

def convReadingItems (k : Kore.Definition) : ConvReading → List Item
  | .t03AppliedBlocks => (stepReading k .appliedBlocks).map fun (i, ax) => axiomItem k ⟨i, "kk:t03#applied-blocks", ax⟩
  | .t03UndefinedRhs =>
    (stepReading k .undefinedRhs).map fun (i, ax) => axiomItem k ⟨i, "kk:t03#undefined-rhs-does-not-block", ax⟩
  | .t401ScopeWrittenKore => (ctorApartAxioms k).map (readingItem k ConvReading.t401ScopeWrittenKore.key)
  | .t104FreeSequences => (seqAxioms k).map (readingItem k ConvReading.t104FreeSequences.key)

/-- The chosen readings, `Spec.lean`'s and the conventions'. -/
def readingsFull (k : Kore.Definition) (Rs : List ReadingId) (Cs : List ConvReading)
    (Hs : List HookReadingId) : Premises KoreAML.Sym := fun φ =>
  readingsP k Rs Hs φ ∨ ∃ C ∈ Cs, itemsPremises (convReadingItems k C) φ

/-! ## Generic facts -/

/-- A rule with no competitor has one sentence under both t03 readings. -/
theorem ruleAxiom_alike_of_none (rs : List RuleAx) (r : RuleAx) (h : ruleState rs r = .ok []) :
    ruleAxiom? rs .appliedBlocks r = ruleAxiom? rs .undefinedRhs r := by
  simp [ruleAxiom?, h, guardedLhs?]

/-- The rule sentences of spec are those of the rules with no competitor, unchanged but for `⌈R⌉`. -/
theorem ruleAxiom_none (rs : List RuleAx) (t : T03) (r : RuleAx) (h : ruleState rs r = .ok []) :
    ruleAxiom? rs t r =
      some ⟨[], .rewrites r.sort (.and r.sort [r.lhs, .ceil r.sort r.sort r.rhs]) r.rhs, r.ad.ax.attributes⟩ := by
  simp [ruleAxiom?, h, guardedLhs?]

/-- A rule whose own number is open has no sentence under any reading. -/
theorem ruleAxiom_clash (rs : List RuleAx) (t : T03) (r : RuleAx) (ns : List Nat)
    (h : numOf r.ad.ax.attributes = .clash ns) : ruleAxiom? rs t r = none := by
  unfold ruleAxiom? ruleState
  by_cases hf : formOK r <;> simp [hf, h]

theorem noCompetitor_state {rs : List RuleAx} {r : RuleAx} (h : noCompetitor rs r = true) :
    ruleState rs r = .ok [] := by
  unfold noCompetitor at h
  split at h
  · assumption
  · cases h

/-- A rule sentence in spec is each t03 reading's. -/
theorem stepSpec_rule_alike (rs : List RuleAx) (r : RuleAx) (h : noCompetitor rs r = true) (t : T03) :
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
    (t : T03) : closureAxiom? rs t S = closureAxiom? rs .appliedBlocks S := by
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
theorem closureAxiom_of_noRules (rs : List RuleAx) (t : T03) (S : Kore.KSort)
    (h : rs.filter (·.sort = S) = []) :
    closureAxiom? rs t S = some ⟨[], .implies S (.next S (ev "Y" S)) (.bottom S), []⟩ := by
  simp [closureAxiom?, closureY, h, disjK, freshName, freshName.go, ev]

/-- Where the text names a configuration sort with no rules, spec holds its closure: no
successors. -/
theorem stepSpec_config (k : Kore.Definition) (c : Kore.KSort) (hc : configSort k = .ok c)
    (h : (rules k).filter (·.sort = c) = []) :
    (0, ⟨[], .implies c (.next c (ev "Y" c)) (.bottom c), []⟩) ∈ stepSpec k := by
  have hfree : closureFree (rules k) c = true := by simp [closureFree, h]
  have hmem : c ∈ closureSorts k (rules k) := by
    simp only [closureSorts, hc]
    split
    · rename_i hany
      obtain ⟨s, hs, hsc⟩ := List.any_eq_true.mp hany
      have hsc : s = c := of_decide_eq_true hsc
      subst hsc
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (mem_of_mem_specDedup hs)
      exact absurd (List.mem_filter.mpr ⟨hr, decide_eq_true rfl⟩) (h ▸ List.not_mem_nil)
    · exact List.mem_append_right _ (List.mem_singleton_self c)
  unfold stepSpec
  refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨c, hmem, ?_⟩)
  simp [hfree, closureAxiom_of_noRules _ _ _ h]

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

/-- The numbers: 40, 50, 200; the owise/priority clash is open; a non-numeral is unread. -/
example : [numOf [ap "priority" [.string "40"]], numOf [], numOf [ap "owise"],
    numOf [ap "owise", ap "priority" [.string "200"]],
    numOf [ap "owise", ap "priority" [.string "40"]], numOf [ap "priority" [.string "x1"]]] =
    [.is 40, .is 50, .is 200, .is 200, .clash [40, 200], .unread] := by decide

/-- The written rewrite axioms are left out of the written part, citing kk:t02. -/
example : (droppedAxioms (stepText [])).map (fun p => (p.1.index, p.2)) =
    [(1, "kk:t02"), (2, "kk:t02"), (3, "kk:t02")] := by decide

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

/-- No rule is open, and every competitor's right side has the written shape; the text has no
`topCellInitializer`, so the closure at the configuration sort is open. -/
example : stepOpen (stepText []) = [.config .noInitializer] ∧ t03Unformed (stepText []) = [] := by
  decide

/-- An owise/priority clash (rule 4: owise and 40): open, and so is every rule whose competitors it
decides (rules 2 and 3, of 50 and 200, between its two numbers), and the closure. Rule 1 (40) is
unaffected: neither 40 nor 200 is below 40. -/
example : stepOpen (stepText [rw "b" [ap "owise", ap "priority" [.string "40"]]]) =
    [.rule 2 (.dependsOn 4), .rule 3 (.dependsOn 4), .rule 4 (.clash [40, 200]), .closure S,
      .config .noInitializer] := by
  decide

example : (stepSpec (stepText [rw "b" [ap "owise", ap "priority" [.string "40"]]])).map (·.1) = [1] ∧
    stepReading (stepText [rw "b" [ap "owise", ap "priority" [.string "40"]]]) .appliedBlocks = [] := by
  decide

/-- A variable named `Y` in a rule: the closure's `Y` is renamed. -/
example : ((closureAxiom? (rules (stepText [.axiom ⟨[], .rewrites S (ev "Y" S) (ev "Y" S), []⟩]))
    .appliedBlocks S).map fun ax => match ax.pattern with
      | .implies _ (.next _ y) _ => some y
      | _ => none) = some (some (ev "Y'" S)) := by
  decide

/-! ### The configuration sort -/

private def Cfg : Kore.KSort := srt "SortCfg"
private def initAttr (n : String) : Kore.AppPattern := ⟨⟨⟨"topCellInitializer"⟩⟩, [], [f n []]⟩
private def withInit (a : Kore.AppPattern) (k : Kore.Definition) : Kore.Definition :=
  { k with attributes := a :: k.attributes }
private def noSucc (s : Kore.KSort) : Kore.Axiom := ⟨[], .implies s (.next s (ev "Y" s)) (.bottom s), []⟩

/-- A text with a `topCellInitializer` and no rules: one closure sentence, in spec, whose right side
is `\bottom`; nothing in the readings, nothing open. -/
example : let k : Kore.Definition := ⟨[initAttr "init"], [⟨⟨⟨"M"⟩⟩,
      [.sort ⟨⟨⟨"SortCfg"⟩⟩, [], []⟩, sym1 "init" [] Cfg []], []⟩]⟩
    (configSort k).toOption = some Cfg ∧ stepSpec k = [(0, noSucc Cfg)] ∧ stepReading k .appliedBlocks = [] ∧
      stepReading k .undefinedRhs = [] ∧ stepOpen k = [] := by
  decide

/-- The initializer on a module: read alike. -/
example : (configSort ⟨[], [⟨⟨⟨"M"⟩⟩, [sym1 "init" [] Cfg []], [initAttr "init"]⟩]⟩).toOption = some Cfg := by
  decide

/-- The configuration sort is a sort of the rules: its closure is the one over its rules, and
nothing is added. -/
example : stepSpec (withInit (initAttr "initS") (stepText [sym1 "initS" [] S []])) = stepSpec (stepText []) ∧
    stepOpen (withInit (initAttr "initS") (stepText [sym1 "initS" [] S []])) = [] := by
  decide

/-- The configuration sort has no rule while `S` has: its closure is added after `S`'s. -/
example : (stepSpec (withInit (initAttr "init") (stepText [sym1 "init" [] Cfg []]))).map (·.1) = [1, 0] ∧
    (stepSpec (withInit (initAttr "init") (stepText [sym1 "init" [] Cfg []]))).getLast? =
      some (0, noSucc Cfg) := by
  decide

/-- An initializer naming no declared symbol, or two initializers naming two symbols: unread, and
no closure is added. -/
example : stepOpen (withInit (initAttr "init") (stepText [])) = [.config .unread] ∧
    stepSpec (withInit (initAttr "init") (stepText [])) = stepSpec (stepText []) ∧
    stepOpen (withInit (initAttr "init") (withInit (initAttr "initS")
      (stepText [sym1 "init" [] Cfg [], sym1 "initS" [] S []]))) = [.config .unread] := by
  decide

/-- The chosen forms and their entries. -/
example : chosenForms.map (·.2) = ["kk:t399", "kk:t401 (2)", "kk:t04", "kk:t399", "kk:t399"] := by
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

private def injText : Kore.Definition :=
  ⟨[], [⟨⟨⟨"M"⟩⟩, [
    .symbol ⟨⟨⟨⟨⟨"inj"⟩⟩, [sv "From", sv "To"]⟩⟩, [.var (sv "From")], .var (sv "To"), [ap "sortInjection"]⟩,
    sym1 "e" [] C [ap "constructor"], sym1 "g" [C, C] C [ap "constructor"],
    -- g's unit law: g is out of the placeholder scope
    .axiom ⟨[sv "R"], .equals C (.var (sv "R")) (f "g" [ev "K" C, f "e" []]) (ev "K" C), [ap "unit"]⟩,
    subAx A B, subAx B C, subAx D C], []⟩]⟩

/-- The relation: the written pairs and A < C. -/
example : subsortRel injText = [(A, B), (B, C), (D, C), (A, C)] := by decide

/-- The triangle at the one chain A < B < C. -/
example : (injAxioms injText).take 1 =
    [⟨[sv "R"], .equals C (.var (sv "R")) (injApp "inj" B C (injApp "inj" A B (ev "T" A)))
      (injApp "inj" A C (ev "T" A)), []⟩] := by decide

/-- One triangle, four injectivity sentences, and the injections into C from D apart from those from
B and from A (no common lower sort); B and A into C share A, so they are not apart. -/
example : (injAxioms injText).length = 1 + 4 + 2 ∧
    (injAxioms injText).drop 5 =
    [⟨[], .not C (.and C [injApp "inj" B C (ev "X0" B), injApp "inj" D C (ev "Y0" D)]), []⟩,
     ⟨[], .not C (.and C [injApp "inj" D C (ev "X0" D), injApp "inj" A C (ev "Y0" A)]), []⟩] := by
  decide

/-- Under the placeholder scope: `e` (a constructor of C with no law) apart from each injection into
C; `g` is not, since the text writes its unit law. -/
example : ctorApartAxioms injText =
    [⟨[], .not C (.and C [f "e" [], injApp "inj" B C (ev "Y0" B)]), []⟩,
     ⟨[], .not C (.and C [f "e" [], injApp "inj" D C (ev "Y0" D)]), []⟩,
     ⟨[], .not C (.and C [f "e" [], injApp "inj" A C (ev "Y0" A)]), []⟩] := by decide

/-- No sortInjection symbol, no injection sentences. -/
example : injAxioms (stepText []) = [] := by decide

/-- `free-sequences` at K: kseq apart from dotk, and kseq injective. -/
example : (seqAxioms ⟨[], [⟨⟨⟨"M"⟩⟩, [
    sym1 "kseq" [srt "SortKItem", sortK] sortK [ap "constructor"], sym1 "dotk" [] sortK [ap "constructor"]], []⟩]⟩).length = 2 := by
  decide

end Tests

end KCore.Spec
