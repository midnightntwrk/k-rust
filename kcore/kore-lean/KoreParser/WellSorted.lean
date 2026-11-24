/-
  The well-sortedness of a KORE definition's axioms and claims (new in the k-rust port).
  Released under MIT license as described in the file LICENSE.

  A valid KORE pattern meets the conditions of `haskell-backend/docs/kore-syntax.md:323-331`. This
  file decides three of them over every axiom and claim of a definition, reading the
  declarations from the definition itself:

  - **1a** (kore-syntax.md:325): in an application pattern, the number of sort parameters agrees with
    the symbol's or alias's declaration;
  - **1b** (kore-syntax.md:326): the number of arguments agrees with the declaration, and each
    argument's sort is the declared argument sort with the declaration's sort parameters
    instantiated by the application's sort arguments. Agreement is equality of sorts: KORE has no
    subsorting, and an injection is a symbol like any other;
  - **4** (kore-syntax.md:330): in a matching-logic pattern, each operand's sort is the sort its
    connective's argument sort parameter names: the one sort parameter of `\not`, `\and`, `\or`,
    `\implies`, `\iff`, `\exists`, `\forall`, `\next` and `\rewrites` (kore-syntax.md:187-208), which
    is the pattern's sort too; the first of the two of `\ceil`, `\floor`, `\equals` and `\in`, the
    second being the pattern's sort (the reading of kk:t412-ill-sorted-application, statement (3)).

  It also refuses a sort that is not declared with that number of parameters (conditions 2 and 3,
  kore-syntax.md:328-329) and an application of a symbol or alias that is not declared (condition
  3), so that the three conditions above are read against declarations that exist.

  What no condition states is accepted: a string literal has no sort, so it fails 1b or 4 where it
  is an argument or an operand, and is accepted at the top of an axiom; `\mu` and `\nu` have no sort
  parameter (kore-syntax.md:199-200), and are of their set variable's sort, their body unchecked;
  `\left-assoc` and `\right-assoc` are syntactic sugar for a chain of applications whose sorts the
  text does not state (kore-syntax.md:212-219): the symbol is checked against 1a and declared, each
  argument is checked inside, and the chain's argument sorts are not. Condition 5 (binders) and the
  definition's conditions (kore-syntax.md:301-318: sort variables in scope, uniqueness, aliases'
  bodies, imports) are not decided here. Declarations are read from the whole definition, as the
  names are unique in it (kore-syntax.md:309), not module by module.

  `wellSorted_occurs` states what a definition passing the check means, over a separate, check-free
  reading of a pattern's sort (`sortOf`): at every subpattern of every axiom and claim, the
  conditions hold (`LocallySorted`).
-/

import KoreParser.AST

set_option autoImplicit false

namespace Kore

/-! ## Sorts under substitution -/

mutual
  /-- `s` with each sort variable `σ` maps replaced by its image. -/
  def KSort.subst (σ : List (SortVar × KSort)) : KSort → KSort
    | .var v => (σ.lookup v).getD (.var v)
    | .ctor h as => .ctor h (KSort.substList σ as)
    termination_by structural s => s
  def KSort.substList (σ : List (SortVar × KSort)) : List KSort → List KSort
    | [] => []
    | s :: ss => KSort.subst σ s :: KSort.substList σ ss
    termination_by structural ss => ss
end

/-! ## Declarations -/

/-- A symbol's or alias's declaration: its sort parameters, argument sorts and result sort. -/
structure Signature where
  params : List SortVar
  args : List KSort
  result : KSort
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The sort an argument of the declaration at position `a` must have at the application's sort
arguments `ss`, and the application's sort: the declared sort with the parameters replaced. -/
def Signature.inst (g : Signature) (ss : List KSort) (a : KSort) : KSort := a.subst (g.params.zip ss)

/-- The declarations of a definition: each sort with its number of parameters, each symbol and
alias with its signature, in the definition's order. -/
structure Decls where
  sorts : List (SortIdent × Nat)
  syms : List (SymbolIdent × Signature)
  deriving Inhabited

/-- Every sentence of the definition, in file order. -/
def Definition.sentencesFlat (d : Definition) : List Sentence := (d.modules.map (·.sentences)).flatten

/-- The declarations the sentences make. -/
def declsOf (ss : List Sentence) : Decls where
  sorts := ss.filterMap fun
    | .sort x => some (x.sort, x.sortVars.length)
    | .hookedSort x => some (x.sort, x.sortVars.length)
    | _ => none
  syms := ss.filterMap fun
    | .symbol x => some (x.symbol.ident, ⟨x.symbol.sortVars, x.sorts, x.sort⟩)
    | .hookedSymbol x => some (x.symbol.ident, ⟨x.symbol.sortVars, x.sorts, x.sort⟩)
    | .alias x => some (x.alias.ident, ⟨x.alias.sortVars, x.sorts, x.sort⟩)
    | _ => none

/-- The definition's declarations (`declsOf` its sentences). -/
def Definition.decls (d : Definition) : Decls := declsOf d.sentencesFlat

/-- The declaration of the symbol or alias `h`: its first. -/
def Decls.sig? (D : Decls) (h : SymbolIdent) : Option Signature := D.syms.lookup h

mutual
  /-- Whether `s` is a sort variable or a declared sort applied to as many sorts as it has
  parameters, each such a sort. -/
  def Decls.sortOK (D : Decls) : KSort → Bool
    | .var _ => true
    | .ctor h as => D.sorts.lookup h == some as.length && D.sortsOK as
    termination_by structural s => s
  def Decls.sortsOK (D : Decls) : List KSort → Bool
    | [] => true
    | s :: ss => D.sortOK s && D.sortsOK ss
    termination_by structural ss => ss
end

/-! ## The sort of a pattern, with no check -/

/-- The sort a pattern is of, read off its head alone: a variable's sort; an application's declared
result sort at its sort arguments; a connective's own sort (the second sort of `\ceil`, `\floor`,
`\equals` and `\in`; the set variable's of `\mu` and `\nu`). `none` for a string literal, which has
no sort, and for an application of no declaration. -/
def sortOf (D : Decls) : Pattern → Option KSort
  | .var (.evar x) => some x.sort
  | .var (.svar x) => some x.sort
  | .app h ss _ => (D.sig? h).map fun g => g.inst ss g.result
  | .string _ => none
  | .top s | .bottom s | .not s _ | .and s _ | .or s _ | .implies s _ _ | .iff s _ _
  | .exist s _ _ | .forall s _ _ | .next s _ | .rewrites s _ _ | .dv s _ => some s
  | .mu x _ | .nu x _ => some x.sort
  | .ceil _ t _ | .floor _ t _ | .equals _ t _ _ | .in _ t _ _ => some t
  | .leftAssoc h ss _ | .rightAssoc h ss _ => (D.sig? h).map fun g => g.inst ss g.result

/-- Conditions 1a, 1b and 4 at a pattern's head, its operands' sorts read by `sortOf`. -/
def LocallySorted (D : Decls) : Pattern → Prop
  | .app h ss ps => ∃ g, D.sig? h = some g ∧ g.params.length = ss.length ∧
      ps.map (sortOf D) = g.args.map fun a => some (g.inst ss a)
  | .and s ps | .or s ps => ∀ p ∈ ps, sortOf D p = some s
  | .not s p | .exist s _ p | .forall s _ p | .next s p => sortOf D p = some s
  | .implies s p q | .iff s p q | .rewrites s p q => sortOf D p = some s ∧ sortOf D q = some s
  | .ceil s _ p | .floor s _ p => sortOf D p = some s
  | .equals s _ p q | .in s _ p q => sortOf D p = some s ∧ sortOf D q = some s
  | _ => True

/-- `Occurs q p`: `q` is a subpattern of `p` (`p` itself included). -/
inductive Occurs (q : Pattern) : Pattern → Prop where
  | refl : Occurs q q
  | app {h ss ps p} : p ∈ ps → Occurs q p → Occurs q (.app h ss ps)
  | not {s p} : Occurs q p → Occurs q (.not s p)
  | and {s ps p} : p ∈ ps → Occurs q p → Occurs q (.and s ps)
  | or {s ps p} : p ∈ ps → Occurs q p → Occurs q (.or s ps)
  | implies₁ {s p r} : Occurs q p → Occurs q (.implies s p r)
  | implies₂ {s p r} : Occurs q r → Occurs q (.implies s p r)
  | iff₁ {s p r} : Occurs q p → Occurs q (.iff s p r)
  | iff₂ {s p r} : Occurs q r → Occurs q (.iff s p r)
  | exist {s x p} : Occurs q p → Occurs q (.exist s x p)
  | «forall» {s x p} : Occurs q p → Occurs q (.forall s x p)
  | mu {x p} : Occurs q p → Occurs q (.mu x p)
  | nu {x p} : Occurs q p → Occurs q (.nu x p)
  | ceil {s t p} : Occurs q p → Occurs q (.ceil s t p)
  | floor {s t p} : Occurs q p → Occurs q (.floor s t p)
  | equals₁ {s t p r} : Occurs q p → Occurs q (.equals s t p r)
  | equals₂ {s t p r} : Occurs q r → Occurs q (.equals s t p r)
  | in₁ {s t p r} : Occurs q p → Occurs q (.in s t p r)
  | in₂ {s t p r} : Occurs q r → Occurs q (.in s t p r)
  | next {s p} : Occurs q p → Occurs q (.next s p)
  | rewrites₁ {s p r} : Occurs q p → Occurs q (.rewrites s p r)
  | rewrites₂ {s p r} : Occurs q r → Occurs q (.rewrites s p r)
  | leftAssoc {h ss ps p} : p ∈ ps → Occurs q p → Occurs q (.leftAssoc h ss ps)
  | rightAssoc {h ss ps p} : p ∈ ps → Occurs q p → Occurs q (.rightAssoc h ss ps)

/-! ## The check -/

/-- The condition a pattern fails, at its place in the pattern. -/
inductive Violation.Cause where
  /-- an application of a symbol or alias with no declaration (condition 3) -/
  | undeclaredSymbol (head : SymbolIdent)
  /-- a sort that is no declared sort at its number of parameters (conditions 2 and 3) -/
  | undeclaredSort (sort : KSort)
  /-- condition 1a: `head` applied to `found` sorts, declared with `expected` parameters -/
  | sortArgCount (head : SymbolIdent) (expected found : Nat)
  /-- condition 1b: `head` applied to `found` arguments, declared with `expected` -/
  | argCount (head : SymbolIdent) (expected found : Nat)
  /-- condition 1b: the argument at `position` (from 0) of `head` is of sort `found` (`none`: a
  string literal), where the declaration at the application's sorts asks for `expected` -/
  | argSort (head : SymbolIdent) (position : Nat) (expected : KSort) (found : Option KSort)
  /-- condition 4: the operand at `position` (from 0) of the connective `conn` is of sort `found`
  (`none`: a string literal), where the connective's argument sort parameter is `expected` -/
  | operandSort (conn : String) (position : Nat) (expected : KSort) (found : Option KSort)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A failed condition: the sentence it is in (its position among `Definition.sentencesFlat`) and
the cause. -/
structure Violation where
  sentence : Nat
  cause : Violation.Cause
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Every check of the list passes, else the first violation. -/
def allOK : List (Except Violation.Cause Unit) → Except Violation.Cause Unit
  | [] => .ok ()
  | .ok () :: xs => allOK xs
  | .error e :: _ => .error e

/-- `c` holds, else the violation `e`. -/
def require (c : Prop) [Decidable c] (e : Violation.Cause) : Except Violation.Cause Unit :=
  if c then .ok () else .error e

/-- `s` is a declared sort (`Decls.sortOK`), else the violation. -/
def checkSort (D : Decls) (s : KSort) : Except Violation.Cause Unit :=
  require (D.sortOK s = true) (.undeclaredSort s)

/-- Every sort of `ss` is declared. -/
def checkSorts (D : Decls) (ss : List KSort) : Except Violation.Cause Unit := allOK (ss.map (checkSort D))

/-- The operand at `i` of `conn`, `p`, is of sort `s`. -/
def expectOp (D : Decls) (conn : String) (i : Nat) (s : KSort) (p : Pattern) : Except Violation.Cause Unit :=
  require (sortOf D p = some s) (.operandSort conn i s (sortOf D p))

/-- Condition 1a, and 1b's number of arguments: `h{ss}(ps)` against its declaration `g`. -/
def checkArity (h : SymbolIdent) (g : Signature) (ss : List KSort) (ps : List Pattern) :
    Except Violation.Cause Unit :=
  allOK [require (g.params.length = ss.length) (.sortArgCount h g.params.length ss.length),
    require (ps.length = g.args.length) (.argCount h g.args.length ps.length)]

mutual
  /-- Whether `p` meets conditions 1a, 1b and 4 at each of its subpatterns, its operands' sorts read
  by `sortOf`, every sort and symbol in it declared; else the first violation, outermost and
  leftmost first, a subpattern checked before its sort is. -/
  def check (D : Decls) : Pattern → Except Violation.Cause Unit
    | .var (.evar x) => checkSort D x.sort
    | .var (.svar x) => checkSort D x.sort
    | .app h ss ps => match D.sig? h with
      | none => .error (.undeclaredSymbol h)
      | some g => allOK [checkSorts D ss, checkArity h g ss ps, checkArgs D h ss g 0 g.args ps]
    | .string _ => .ok ()
    | .top s | .bottom s | .dv s _ => checkSort D s
    | .not s p => allOK [checkSort D s, check D p, expectOp D "\\not" 0 s p]
    | .and s ps => allOK [checkSort D s, checkOps D "\\and" s 0 ps]
    | .or s ps => allOK [checkSort D s, checkOps D "\\or" s 0 ps]
    | .implies s p q => allOK [checkSort D s, check D p, expectOp D "\\implies" 0 s p,
        check D q, expectOp D "\\implies" 1 s q]
    | .iff s p q => allOK [checkSort D s, check D p, expectOp D "\\iff" 0 s p,
        check D q, expectOp D "\\iff" 1 s q]
    | .exist s x p => allOK [checkSort D s, checkSort D x.sort, check D p, expectOp D "\\exists" 1 s p]
    | .forall s x p => allOK [checkSort D s, checkSort D x.sort, check D p, expectOp D "\\forall" 1 s p]
    | .mu x p | .nu x p => allOK [checkSort D x.sort, check D p]
    | .ceil s t p => allOK [checkSort D s, checkSort D t, check D p, expectOp D "\\ceil" 0 s p]
    | .floor s t p => allOK [checkSort D s, checkSort D t, check D p, expectOp D "\\floor" 0 s p]
    | .equals s t p q => allOK [checkSort D s, checkSort D t, check D p, expectOp D "\\equals" 0 s p,
        check D q, expectOp D "\\equals" 1 s q]
    | .in s t p q => allOK [checkSort D s, checkSort D t, check D p, expectOp D "\\in" 0 s p,
        check D q, expectOp D "\\in" 1 s q]
    | .next s p => allOK [checkSort D s, check D p, expectOp D "\\next" 0 s p]
    | .rewrites s p q => allOK [checkSort D s, check D p, expectOp D "\\rewrites" 0 s p,
        check D q, expectOp D "\\rewrites" 1 s q]
    | .leftAssoc h ss ps | .rightAssoc h ss ps => match D.sig? h with
      | none => .error (.undeclaredSymbol h)
      | some g => allOK [checkSorts D ss,
          require (g.params.length = ss.length) (.sortArgCount h g.params.length ss.length),
          checkEach D ps]
    termination_by structural p => p
  /-- The arguments `ps` of `h{ss}`, from position `i`, against the declared argument sorts `as`
  at `ss` (the two lists of one length, `checkArity`). -/
  def checkArgs (D : Decls) (h : SymbolIdent) (ss : List KSort) (g : Signature) (i : Nat) :
      List KSort → List Pattern → Except Violation.Cause Unit
    | a :: as, p :: ps => allOK [check D p,
        require (sortOf D p = some (g.inst ss a)) (.argSort h i (g.inst ss a) (sortOf D p)),
        checkArgs D h ss g (i + 1) as ps]
    | _, _ => .ok ()
    termination_by structural _ ps => ps
  /-- The operands `ps` of `conn{s}`, from position `i`, each of sort `s`. -/
  def checkOps (D : Decls) (conn : String) (s : KSort) (i : Nat) :
      List Pattern → Except Violation.Cause Unit
    | [] => .ok ()
    | p :: ps => allOK [check D p, expectOp D conn i s p, checkOps D conn s (i + 1) ps]
    termination_by structural ps => ps
  /-- Each of `ps` checked, with no condition on its sort. -/
  def checkEach (D : Decls) : List Pattern → Except Violation.Cause Unit
    | [] => .ok ()
    | p :: ps => allOK [check D p, checkEach D ps]
    termination_by structural ps => ps
end

/-- The pattern of an axiom or a claim. -/
def Sentence.pattern? : Sentence → Option Pattern
  | .axiom a => some a.pattern
  | .claim c => some c.pattern
  | _ => none

/-- The sentences from position `i`, each axiom's and claim's pattern checked. -/
def checkSentences (D : Decls) (i : Nat) : List Sentence → Except Violation Unit
  | [] => .ok ()
  | s :: ss => match s.pattern? with
    | none => checkSentences D (i + 1) ss
    | some p => match check D p with
      | .error c => .error ⟨i, c⟩
      | .ok () => checkSentences D (i + 1) ss

/-- KORE's well-sortedness of a definition's axioms and claims: conditions 1a, 1b and 4 of a valid
pattern (kore-syntax.md:323-331) at every subpattern, against the definition's own declarations,
every sort and symbol in them declared; else the first violation, by sentence and in it outermost
and leftmost first. See the file's header for what it reads and what it leaves out. -/
def wellSorted (d : Definition) : Except Violation Unit := checkSentences d.decls 0 d.sentencesFlat

/-! ## What the check means -/

theorem allOK_ok {xs : List (Except Violation.Cause Unit)} :
    allOK xs = .ok () ↔ ∀ x ∈ xs, x = .ok () := by
  induction xs with
  | nil => simp [allOK]
  | cons x xs ih =>
    rcases x with e | ⟨⟩
    · simp [allOK]
    · simp [allOK, ih]

theorem require_ok {c : Prop} [Decidable c] {e : Violation.Cause} (h : require c e = .ok ()) : c := by
  unfold require at h; split at h <;> simp_all

theorem checkArgs_ok {D : Decls} {h : SymbolIdent} {ss : List KSort} {g : Signature} :
    ∀ {i : Nat} {as : List KSort} {ps : List Pattern}, checkArgs D h ss g i as ps = .ok () →
      ps.length = as.length →
      (∀ p ∈ ps, check D p = .ok ()) ∧ ps.map (sortOf D) = as.map fun a => some (g.inst ss a)
  | _, [], [], _, _ => by simp
  | _, a :: as, p :: ps, hc, hl => by
    simp only [checkArgs, allOK_ok, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hc
    obtain ⟨h₁, h₂, h₃⟩ := hc
    obtain ⟨ih₁, ih₂⟩ := checkArgs_ok h₃ (by simpa using hl)
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h₁
      · exact ih₁ q hq
    · simp [require_ok h₂, ih₂]
  | _, [], _ :: _, _, hl => by simp at hl
  | _, _ :: _, [], _, hl => by simp at hl

theorem checkOps_ok {D : Decls} {c : String} {s : KSort} :
    ∀ {i : Nat} {ps : List Pattern}, checkOps D c s i ps = .ok () →
      ∀ p ∈ ps, check D p = .ok () ∧ sortOf D p = some s
  | _, [], _ => by simp
  | _, p :: ps, hc => by
    simp only [checkOps, allOK_ok, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hc
    obtain ⟨h₁, h₂, h₃⟩ := hc
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨h₁, require_ok h₂⟩
    · exact checkOps_ok h₃ q hq

theorem checkEach_ok {D : Decls} : ∀ {ps : List Pattern}, checkEach D ps = .ok () →
    ∀ p ∈ ps, check D p = .ok ()
  | [], _ => by simp
  | p :: ps, hc => by
    simp only [checkEach, allOK_ok, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hc
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hc.1
    · exact checkEach_ok hc.2 q hq

/-- A pattern that passes the check meets the conditions at its head. -/
theorem check_locally {D : Decls} {p : Pattern} (h : check D p = .ok ()) : LocallySorted D p := by
  cases p with
  | app hd ss ps =>
    simp only [check] at h
    cases hg : D.sig? hd with
    | none => simp [hg] at h
    | some g =>
      simp only [hg, allOK_ok, checkArity, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at h
      obtain ⟨_, ⟨ha, hb⟩, hc⟩ := h
      have hpar := require_ok ha
      have hlen := require_ok hb
      exact ⟨g, hg, hpar, (checkArgs_ok hc hlen).2⟩
  | and s ps | or s ps =>
    simp only [check, allOK_ok, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    exact fun q hq => (checkOps_ok h.2 q hq).2
  | not s p | exist s x p | «forall» s x p | next s p | ceil s t p | floor s t p =>
    simp only [check, expectOp, allOK_ok, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at h
    simp only [LocallySorted]
    first | exact require_ok h.2.2 | exact require_ok h.2.2.2 | exact require_ok h.2.2.2.2
  | implies s p q | iff s p q | rewrites s p q =>
    simp only [check, expectOp, allOK_ok, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at h
    exact ⟨require_ok h.2.2.1, require_ok h.2.2.2.2⟩
  | equals s t p q | «in» s t p q =>
    simp only [check, expectOp, allOK_ok, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at h
    exact ⟨require_ok h.2.2.2.1, require_ok h.2.2.2.2.2⟩
  | _ => trivial

/-- A pattern that passes the check meets the conditions at every subpattern. -/
theorem check_occurs {D : Decls} {p q : Pattern} (h : check D p = .ok ()) (hq : Occurs q p) :
    LocallySorted D q := by
  induction hq with
  | refl => exact check_locally h
  | @app hd ss ps p' hm _ ih =>
    simp only [check] at h
    cases hg : D.sig? hd with
    | none => simp [hg] at h
    | some g =>
      simp only [hg, allOK_ok, checkArity, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at h
      exact ih ((checkArgs_ok h.2.2 (require_ok h.2.1.2)).1 p' hm)
  | @and s ps p' hm _ ih | @or s ps p' hm _ ih =>
    simp only [check, allOK_ok, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    exact ih (checkOps_ok h.2 p' hm).1
  | @leftAssoc hd ss ps p' hm _ ih | @rightAssoc hd ss ps p' hm _ ih =>
    simp only [check] at h
    cases hg : D.sig? hd with
    | none => simp [hg] at h
    | some g =>
      simp only [hg, allOK_ok, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at h
      exact ih (checkEach_ok h.2.2 p' hm)
  | _ _ ih =>
    simp only [check, allOK_ok, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    apply ih
    first
      | exact h.2 | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2.1
      | exact h.2.2.2.2.2.1 | exact h.2.2.2.2

theorem checkSentences_ok {D : Decls} : ∀ {i : Nat} {ss : List Sentence}, checkSentences D i ss = .ok () →
    ∀ s ∈ ss, ∀ p, s.pattern? = some p → check D p = .ok ()
  | _, [], _ => by simp
  | i, s :: ss, h => by
    intro s' hs' p hp
    unfold checkSentences at h
    cases hps : s.pattern? with
    | none =>
      simp only [hps] at h
      rcases List.mem_cons.mp hs' with rfl | hs'
      · simp [hps] at hp
      · exact checkSentences_ok h s' hs' p hp
    | some p₀ =>
      cases hc : check D p₀ with
      | error c => simp [hps, hc] at h
      | ok u =>
        simp only [hps, hc] at h
        rcases List.mem_cons.mp hs' with rfl | hs'
        · rw [hps] at hp; cases hp; cases u; exact hc
        · exact checkSentences_ok h s' hs' p hp

/-- What `wellSorted` means: at every subpattern of every axiom and claim of a definition it accepts,
conditions 1a, 1b and 4 hold against the definition's declarations, the operands' sorts read by the
check-free `sortOf`. -/
theorem wellSorted_occurs {d : Definition} (h : wellSorted d = .ok ()) {s : Sentence}
    (hs : s ∈ d.sentencesFlat) {p : Pattern} (hp : s.pattern? = some p) {q : Pattern} (hq : Occurs q p) :
    LocallySorted d.decls q :=
  check_occurs (checkSentences_ok h s hs p hp) hq

/-- In particular, every application in every axiom and claim of a definition `wellSorted` accepts
is of a declared symbol or alias, at its number of sort parameters, with its arguments at the
declared argument sorts instantiated by the application's sort arguments (conditions 1a and 1b). -/
theorem wellSorted_app {d : Definition} (h : wellSorted d = .ok ()) {s : Sentence}
    (hs : s ∈ d.sentencesFlat) {p : Pattern} (hp : s.pattern? = some p) {hd : SymbolIdent}
    {ss : List KSort} {ps : List Pattern} (hq : Occurs (.app hd ss ps) p) :
    ∃ g, d.decls.sig? hd = some g ∧ g.params.length = ss.length ∧
      ps.map (sortOf d.decls) = g.args.map fun a => some (g.inst ss a) :=
  wellSorted_occurs h hs hp hq

end Kore
