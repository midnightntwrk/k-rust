/-
  The conditions of a valid KORE pattern, against a set of declarations (new in the k-rust port).
  Released under MIT license as described in the file LICENSE.

  A valid KORE pattern meets the conditions of `haskell-backend/docs/kore-syntax.md:323-331`. This
  file decides them of one pattern against the declarations `D` in scope where it stands (the
  declarations a module's patterns are read against are `Definition.scopeDecls`,
  KoreParser/Validity.lean), and lists every fault (`check`, `binderFaults`):

  - **1a** (kore-syntax.md:325): in an application pattern, the number of sort parameters agrees with
    the symbol's or alias's declaration;
  - **1b** (kore-syntax.md:326): the number of arguments agrees with the declaration, and each
    argument's sort is the declared argument sort with the declaration's sort parameters
    instantiated by the application's sort arguments. Agreement is equality of sorts: KORE has no
    subsorting, and an injection is a symbol like any other;
  - **2** (kore-syntax.md:328): every occurrence of a declared sort has its declaration's number of
    sort parameters;
  - **3** (kore-syntax.md:329): every sort, symbol and alias the pattern uses has a declaration in
    scope (kk:t417-undeclared-use (2): "declared before being used" is declared in scope);
  - **4** (kore-syntax.md:330): in a matching-logic pattern, each operand's sort is the sort its
    connective's argument sort parameter names: the one sort parameter of `\not`, `\and`, `\or`,
    `\implies`, `\iff`, `\exists`, `\forall`, `\next` and `\rewrites` (kore-syntax.md:187-208), which
    is the pattern's sort too; the first of the two of `\ceil`, `\floor`, `\equals` and `\in`, the
    second being the pattern's sort (kk:t412-ill-sorted-application, statement (3));
  - **5** (kore-syntax.md:331): in a binder, every occurrence of the bound variable's name free in
    the body (not under an inner binder of that name) has the bound variable's sort
    (kk:t418-variable-binding (3)).

  What no condition states is accepted: a string literal has no sort, so it fails 1b or 4 where it
  is an argument or an operand, and is accepted at the top of an axiom; `\mu` and `\nu` have no sort
  parameter (kore-syntax.md:199-200), and are of their set variable's sort, their body unchecked
  against it; `\left-assoc` and `\right-assoc` are syntactic sugar for a chain of applications whose
  sorts the text does not state (kore-syntax.md:212-219): the symbol is checked against 1a and
  declared, each argument is checked inside, and the chain's argument sorts are not. A sort
  variable needs no declaration; whether it is bound by its sentence is a condition of the
  definition (Validity.lean).

  `check_occurs` states what a pattern with no fault means, over a separate, check-free reading of
  a pattern's sort (`sortOf`): at every subpattern, conditions 1a, 1b and 4 hold (`LocallySorted`).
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

mutual
  /-- The sort variables of a sort, in order, with repetitions. -/
  def KSort.vars : KSort → List SortVar
    | .var v => [v]
    | .ctor _ as => KSort.varsList as
    termination_by structural s => s
  def KSort.varsList : List KSort → List SortVar
    | [] => []
    | s :: ss => KSort.vars s ++ KSort.varsList ss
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

/-- A set of declarations: each sort with its number of parameters, each symbol and alias with its
signature, in order. -/
structure Decls where
  sorts : List (SortIdent × Nat)
  syms : List (SymbolIdent × Signature)
  deriving Inhabited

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

/-- The declaration of the symbol or alias `h`: its first. -/
def Decls.sig? (D : Decls) (h : SymbolIdent) : Option Signature := D.syms.lookup h

/-- Why an occurrence of a sort is not a sort of the declarations. -/
inductive SortFault where
  /-- the sort constructor has no declaration (pattern condition 3, definition condition 2b) -/
  | undeclared (sort : SortIdent)
  /-- the sort constructor is applied to `found` sorts, declared with `expected` parameters
  (pattern condition 2, definition condition 2b) -/
  | arity (sort : SortIdent) (expected found : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

mutual
  /-- Every sort constructor in `s` that has no declaration, or is not at its declaration's number
  of parameters, outermost first. A sort variable has none. -/
  def Decls.sortFaults (D : Decls) : KSort → List SortFault
    | .var _ => []
    | .ctor h as =>
      (match D.sorts.lookup h with
        | none => [.undeclared h]
        | some n => if n = as.length then [] else [.arity h n as.length]) ++ Decls.sortsFaults D as
    termination_by structural s => s
  def Decls.sortsFaults (D : Decls) : List KSort → List SortFault
    | [] => []
    | s :: ss => Decls.sortFaults D s ++ Decls.sortsFaults D ss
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

/-! ## The faults of a pattern -/

/-- A condition of a valid pattern that a pattern fails, at its place in the pattern. -/
inductive PatternFault where
  /-- condition 3: an application of a symbol or alias with no declaration in scope -/
  | undeclaredSymbol (head : SymbolIdent)
  /-- condition 3: an occurrence of a sort constructor with no declaration in scope -/
  | undeclaredSort (sort : SortIdent)
  /-- condition 2: an occurrence of the sort constructor `sort` at `found` sorts, declared with
  `expected` parameters -/
  | sortArity (sort : SortIdent) (expected found : Nat)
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
  /-- condition 5: a binder of the variable named `var` at sort `bound` (an element variable, or a
  set variable when `set`) whose body has a free occurrence of the name at sort `found` -/
  | binderSort (set : Bool) (var : Identifier) (bound found : KSort)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A sort fault as a pattern's: an undeclared sort is condition 3's, another number of sort
parameters condition 2's. -/
def SortFault.inPattern : SortFault → PatternFault
  | .undeclared h => .undeclaredSort h
  | .arity h e n => .sortArity h e n

/-- `c` holds, else the fault `e`. -/
def require (c : Prop) [Decidable c] (e : PatternFault) : List PatternFault := if c then [] else [e]

/-- The faults of the sort `s` (conditions 2 and 3). -/
def checkSort (D : Decls) (s : KSort) : List PatternFault := (D.sortFaults s).map SortFault.inPattern

/-- The faults of the sorts `ss`. -/
def checkSorts (D : Decls) (ss : List KSort) : List PatternFault := (D.sortsFaults ss).map SortFault.inPattern

/-- The operand at `i` of `conn`, `p`, is of sort `s`. -/
def expectOp (D : Decls) (conn : String) (i : Nat) (s : KSort) (p : Pattern) : List PatternFault :=
  require (sortOf D p = some s) (.operandSort conn i s (sortOf D p))

/-- Condition 1a, and 1b's number of arguments: `h{ss}(ps)` against its declaration `g`. -/
def checkArity (h : SymbolIdent) (g : Signature) (ss : List KSort) (ps : List Pattern) :
    List PatternFault :=
  require (g.params.length = ss.length) (.sortArgCount h g.params.length ss.length) ++
    require (ps.length = g.args.length) (.argCount h g.args.length ps.length)

mutual
  /-- Every fault of `p` against conditions 1a, 1b, 2, 3 and 4, its operands' sorts read by
  `sortOf`; outermost and leftmost first, a subpattern's faults before its sort's. -/
  def check (D : Decls) : Pattern → List PatternFault
    | .var (.evar x) => checkSort D x.sort
    | .var (.svar x) => checkSort D x.sort
    | .app h ss ps => match D.sig? h with
      | none => .undeclaredSymbol h :: (checkSorts D ss ++ checkEach D ps)
      | some g => checkSorts D ss ++ checkArity h g ss ps ++ checkArgs D h ss g 0 g.args ps
    | .string _ => []
    | .top s | .bottom s | .dv s _ => checkSort D s
    | .not s p => checkSort D s ++ check D p ++ expectOp D "\\not" 0 s p
    | .and s ps => checkSort D s ++ checkOps D "\\and" s 0 ps
    | .or s ps => checkSort D s ++ checkOps D "\\or" s 0 ps
    | .implies s p q => checkSort D s ++ check D p ++ expectOp D "\\implies" 0 s p ++
        check D q ++ expectOp D "\\implies" 1 s q
    | .iff s p q => checkSort D s ++ check D p ++ expectOp D "\\iff" 0 s p ++
        check D q ++ expectOp D "\\iff" 1 s q
    | .exist s x p => checkSort D s ++ checkSort D x.sort ++ check D p ++ expectOp D "\\exists" 1 s p
    | .forall s x p => checkSort D s ++ checkSort D x.sort ++ check D p ++ expectOp D "\\forall" 1 s p
    | .mu x p | .nu x p => checkSort D x.sort ++ check D p
    | .ceil s t p => checkSort D s ++ checkSort D t ++ check D p ++ expectOp D "\\ceil" 0 s p
    | .floor s t p => checkSort D s ++ checkSort D t ++ check D p ++ expectOp D "\\floor" 0 s p
    | .equals s t p q => checkSort D s ++ checkSort D t ++ check D p ++ expectOp D "\\equals" 0 s p ++
        check D q ++ expectOp D "\\equals" 1 s q
    | .in s t p q => checkSort D s ++ checkSort D t ++ check D p ++ expectOp D "\\in" 0 s p ++
        check D q ++ expectOp D "\\in" 1 s q
    | .next s p => checkSort D s ++ check D p ++ expectOp D "\\next" 0 s p
    | .rewrites s p q => checkSort D s ++ check D p ++ expectOp D "\\rewrites" 0 s p ++
        check D q ++ expectOp D "\\rewrites" 1 s q
    | .leftAssoc h ss ps | .rightAssoc h ss ps => match D.sig? h with
      | none => .undeclaredSymbol h :: (checkSorts D ss ++ checkEach D ps)
      | some g => checkSorts D ss ++
          require (g.params.length = ss.length) (.sortArgCount h g.params.length ss.length) ++
          checkEach D ps
    termination_by structural p => p
  /-- The arguments `ps` of `h{ss}`, from position `i`, against the declared argument sorts `as`
  at `ss`; arguments beyond the declared ones checked inside only (`checkArity` counts them). -/
  def checkArgs (D : Decls) (h : SymbolIdent) (ss : List KSort) (g : Signature) (i : Nat) :
      List KSort → List Pattern → List PatternFault
    | a :: as, p :: ps => check D p ++
        require (sortOf D p = some (g.inst ss a)) (.argSort h i (g.inst ss a) (sortOf D p)) ++
        checkArgs D h ss g (i + 1) as ps
    | [], p :: ps => check D p ++ checkArgs D h ss g (i + 1) [] ps
    | _, [] => []
    termination_by structural _ ps => ps
  /-- The operands `ps` of `conn{s}`, from position `i`, each of sort `s`. -/
  def checkOps (D : Decls) (conn : String) (s : KSort) (i : Nat) : List Pattern → List PatternFault
    | [] => []
    | p :: ps => check D p ++ expectOp D conn i s p ++ checkOps D conn s (i + 1) ps
    termination_by structural ps => ps
  /-- Each of `ps` checked, with no condition on its sort. -/
  def checkEach (D : Decls) : List Pattern → List PatternFault
    | [] => []
    | p :: ps => check D p ++ checkEach D ps
    termination_by structural ps => ps
end

/-! ## Variables and binders -/

mutual
  /-- The sorts at which the variable named `x` (an element variable, or a set variable when
  `set`) occurs free in `p`: not under a binder of that name, whatever the binder's sort. -/
  def Pattern.freeSorts (set : Bool) (x : Identifier) : Pattern → List KSort
    | .var (.evar y) => if !set && y.var.ident = x then [y.sort] else []
    | .var (.svar y) => if set && y.var.ident = x then [y.sort] else []
    | .app _ _ ps | .and _ ps | .or _ ps | .leftAssoc _ _ ps | .rightAssoc _ _ ps =>
      Pattern.freeSortsList set x ps
    | .string _ | .top _ | .bottom _ | .dv _ _ => []
    | .not _ p | .next _ p | .ceil _ _ p | .floor _ _ p => Pattern.freeSorts set x p
    | .implies _ p q | .iff _ p q | .rewrites _ p q | .equals _ _ p q | .in _ _ p q =>
      Pattern.freeSorts set x p ++ Pattern.freeSorts set x q
    | .exist _ y p | .forall _ y p => if !set && y.var.ident = x then [] else Pattern.freeSorts set x p
    | .mu y p | .nu y p => if set && y.var.ident = x then [] else Pattern.freeSorts set x p
    termination_by structural p => p
  def Pattern.freeSortsList (set : Bool) (x : Identifier) : List Pattern → List KSort
    | [] => []
    | p :: ps => Pattern.freeSorts set x p ++ Pattern.freeSortsList set x ps
    termination_by structural ps => ps
end

/-- The faults of a binder of the variable named `x` at sort `s` over the body `p` (condition 5):
each free occurrence of the name in the body at another sort. -/
def bindFaults (set : Bool) (x : Identifier) (s : KSort) (p : Pattern) : List PatternFault :=
  ((p.freeSorts set x).filter (· ≠ s)).map (.binderSort set x s)

mutual
  /-- Every binder of `p` that fails condition 5, outermost first. -/
  def binderFaults : Pattern → List PatternFault
    | .var _ | .string _ | .top _ | .bottom _ | .dv _ _ => []
    | .app _ _ ps | .and _ ps | .or _ ps | .leftAssoc _ _ ps | .rightAssoc _ _ ps => binderFaultsList ps
    | .not _ p | .next _ p | .ceil _ _ p | .floor _ _ p => binderFaults p
    | .implies _ p q | .iff _ p q | .rewrites _ p q | .equals _ _ p q | .in _ _ p q =>
      binderFaults p ++ binderFaults q
    | .exist _ y p | .forall _ y p => bindFaults false y.var.ident y.sort p ++ binderFaults p
    | .mu y p | .nu y p => bindFaults true y.var.ident y.sort p ++ binderFaults p
    termination_by structural p => p
  def binderFaultsList : List Pattern → List PatternFault
    | [] => []
    | p :: ps => binderFaults p ++ binderFaultsList ps
    termination_by structural ps => ps
end

mutual
  /-- The variables free in `p`, a variable being a name with its sort (kk:t419-alias-sentence (3)):
  a binder binds its variable at its sort only. In order, with repetitions. -/
  def Pattern.freeVars : Pattern → List VarPattern
    | .var v => [v]
    | .string _ | .top _ | .bottom _ | .dv _ _ => []
    | .app _ _ ps | .and _ ps | .or _ ps | .leftAssoc _ _ ps | .rightAssoc _ _ ps => Pattern.freeVarsList ps
    | .not _ p | .next _ p | .ceil _ _ p | .floor _ _ p => Pattern.freeVars p
    | .implies _ p q | .iff _ p q | .rewrites _ p q | .equals _ _ p q | .in _ _ p q =>
      Pattern.freeVars p ++ Pattern.freeVars q
    | .exist _ y p | .forall _ y p => (Pattern.freeVars p).filter (· ≠ .evar y)
    | .mu y p | .nu y p => (Pattern.freeVars p).filter (· ≠ .svar y)
    termination_by structural p => p
  def Pattern.freeVarsList : List Pattern → List VarPattern
    | [] => []
    | p :: ps => Pattern.freeVars p ++ Pattern.freeVarsList ps
    termination_by structural ps => ps
end

mutual
  /-- Every occurrence of a sort in `p`, in order: the sorts of its variables, the sort arguments of
  its applications and the sort parameters of its connectives. -/
  def Pattern.sorts : Pattern → List KSort
    | .var (.evar x) => [x.sort]
    | .var (.svar x) => [x.sort]
    | .app _ ss ps | .leftAssoc _ ss ps | .rightAssoc _ ss ps => ss ++ Pattern.sortsList ps
    | .string _ => []
    | .top s | .bottom s | .dv s _ => [s]
    | .not s p | .next s p => s :: Pattern.sorts p
    | .and s ps | .or s ps => s :: Pattern.sortsList ps
    | .implies s p q | .iff s p q | .rewrites s p q => s :: (Pattern.sorts p ++ Pattern.sorts q)
    | .exist s x p | .forall s x p => s :: x.sort :: Pattern.sorts p
    | .mu x p | .nu x p => x.sort :: Pattern.sorts p
    | .ceil s t p | .floor s t p => s :: t :: Pattern.sorts p
    | .equals s t p q | .in s t p q => s :: t :: (Pattern.sorts p ++ Pattern.sorts q)
    termination_by structural p => p
  def Pattern.sortsList : List Pattern → List KSort
    | [] => []
    | p :: ps => Pattern.sorts p ++ Pattern.sortsList ps
    termination_by structural ps => ps
end

mutual
  /-- `p` with every occurrence of a sort `s` replaced by `f s`. -/
  def Pattern.mapSorts (f : KSort → KSort) : Pattern → Pattern
    | .var (.evar x) => .var (.evar { x with sort := f x.sort })
    | .var (.svar x) => .var (.svar { x with sort := f x.sort })
    | .app h ss ps => .app h (ss.map f) (Pattern.mapSortsList f ps)
    | .leftAssoc h ss ps => .leftAssoc h (ss.map f) (Pattern.mapSortsList f ps)
    | .rightAssoc h ss ps => .rightAssoc h (ss.map f) (Pattern.mapSortsList f ps)
    | .string v => .string v
    | .top s => .top (f s)
    | .bottom s => .bottom (f s)
    | .dv s v => .dv (f s) v
    | .not s p => .not (f s) (Pattern.mapSorts f p)
    | .next s p => .next (f s) (Pattern.mapSorts f p)
    | .and s ps => .and (f s) (Pattern.mapSortsList f ps)
    | .or s ps => .or (f s) (Pattern.mapSortsList f ps)
    | .implies s p q => .implies (f s) (Pattern.mapSorts f p) (Pattern.mapSorts f q)
    | .iff s p q => .iff (f s) (Pattern.mapSorts f p) (Pattern.mapSorts f q)
    | .rewrites s p q => .rewrites (f s) (Pattern.mapSorts f p) (Pattern.mapSorts f q)
    | .exist s x p => .exist (f s) { x with sort := f x.sort } (Pattern.mapSorts f p)
    | .forall s x p => .forall (f s) { x with sort := f x.sort } (Pattern.mapSorts f p)
    | .mu x p => .mu { x with sort := f x.sort } (Pattern.mapSorts f p)
    | .nu x p => .nu { x with sort := f x.sort } (Pattern.mapSorts f p)
    | .ceil s t p => .ceil (f s) (f t) (Pattern.mapSorts f p)
    | .floor s t p => .floor (f s) (f t) (Pattern.mapSorts f p)
    | .equals s t p q => .equals (f s) (f t) (Pattern.mapSorts f p) (Pattern.mapSorts f q)
    | .in s t p q => .in (f s) (f t) (Pattern.mapSorts f p) (Pattern.mapSorts f q)
    termination_by structural p => p
  def Pattern.mapSortsList (f : KSort → KSort) : List Pattern → List Pattern
    | [] => []
    | p :: ps => Pattern.mapSorts f p :: Pattern.mapSortsList f ps
    termination_by structural ps => ps
end

/-! ## What a pattern with no fault means -/

theorem require_ok {c : Prop} [Decidable c] {e : PatternFault} (h : require c e = []) : c := by
  unfold require at h; split at h <;> simp_all

theorem checkEach_ok {D : Decls} : ∀ {ps : List Pattern}, checkEach D ps = [] →
    ∀ p ∈ ps, check D p = []
  | [], _ => by simp
  | p :: ps, hc => by
    simp only [checkEach, List.append_eq_nil_iff] at hc
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hc.1
    · exact checkEach_ok hc.2 q hq

theorem checkArgs_ok {D : Decls} {h : SymbolIdent} {ss : List KSort} {g : Signature} :
    ∀ {i : Nat} {as : List KSort} {ps : List Pattern}, checkArgs D h ss g i as ps = [] →
      ps.length = as.length →
      (∀ p ∈ ps, check D p = []) ∧ ps.map (sortOf D) = as.map fun a => some (g.inst ss a)
  | _, [], [], _, _ => by simp
  | _, a :: as, p :: ps, hc, hl => by
    simp only [checkArgs, List.append_eq_nil_iff] at hc
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hc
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
    ∀ {i : Nat} {ps : List Pattern}, checkOps D c s i ps = [] →
      ∀ p ∈ ps, check D p = [] ∧ sortOf D p = some s
  | _, [], _ => by simp
  | _, p :: ps, hc => by
    simp only [checkOps, List.append_eq_nil_iff] at hc
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hc
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨h₁, require_ok h₂⟩
    · exact checkOps_ok h₃ q hq

/-- A pattern with no fault meets the conditions at its head. -/
theorem check_locally {D : Decls} {p : Pattern} (h : check D p = []) : LocallySorted D p := by
  cases p with
  | app hd ss ps =>
    simp only [check] at h
    cases hg : D.sig? hd with
    | none => simp [hg] at h
    | some g =>
      simp only [hg, checkArity, List.append_eq_nil_iff] at h
      obtain ⟨⟨_, ha, hb⟩, hc⟩ := h
      exact ⟨g, hg, require_ok ha, (checkArgs_ok hc (require_ok hb)).2⟩
  | and s ps | or s ps =>
    simp only [check, List.append_eq_nil_iff] at h
    exact fun q hq => (checkOps_ok h.2 q hq).2
  | not s p | next s p =>
    simp only [check, expectOp, List.append_eq_nil_iff] at h
    simp only [LocallySorted]
    exact require_ok h.2
  | exist s x p | «forall» s x p | ceil s x p | floor s x p =>
    simp only [check, expectOp, List.append_eq_nil_iff] at h
    simp only [LocallySorted]
    exact require_ok h.2
  | implies s p q | iff s p q | rewrites s p q =>
    simp only [check, expectOp, List.append_eq_nil_iff] at h
    exact ⟨require_ok h.1.1.2, require_ok h.2⟩
  | equals s t p q | «in» s t p q =>
    simp only [check, expectOp, List.append_eq_nil_iff] at h
    exact ⟨require_ok h.1.1.2, require_ok h.2⟩
  | _ => trivial

/-- A pattern with no fault meets the conditions at every subpattern. -/
theorem check_occurs {D : Decls} {p q : Pattern} (h : check D p = []) (hq : Occurs q p) :
    LocallySorted D q := by
  induction hq with
  | refl => exact check_locally h
  | @app hd ss ps p' hm _ ih =>
    simp only [check] at h
    cases hg : D.sig? hd with
    | none => simp [hg] at h
    | some g =>
      simp only [hg, checkArity, List.append_eq_nil_iff] at h
      exact ih ((checkArgs_ok h.2 (require_ok h.1.2.2)).1 p' hm)
  | @and s ps p' hm _ ih | @or s ps p' hm _ ih =>
    simp only [check, List.append_eq_nil_iff] at h
    exact ih (checkOps_ok h.2 p' hm).1
  | @leftAssoc hd ss ps p' hm _ ih | @rightAssoc hd ss ps p' hm _ ih =>
    simp only [check] at h
    cases hg : D.sig? hd with
    | none => simp [hg] at h
    | some g =>
      simp only [hg, List.append_eq_nil_iff] at h
      exact ih (checkEach_ok h.2 p' hm)
  | _ _ ih =>
    simp only [check, List.append_eq_nil_iff] at h
    apply ih
    first
      | exact h.2 | exact h.1.2 | exact h.1.1.2 | exact h.1.1.1.2 | exact h.1.1.1.1.2
      | exact h.1.1.1.1.1.2 | exact h.1.1.1.1.1.1.2 | exact h.1.1.1.1.1.1.1.2

end Kore
