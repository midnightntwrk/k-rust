/-
  The validity of a KORE definition (new in the k-rust port).
  Released under MIT license as described in the file LICENSE.

  A valid KORE definition meets the conditions of `haskell-backend/docs/kore-syntax.md:301-318`, its
  patterns those of :323-331 (KoreParser/WellSorted.lean), each pattern read against the
  declarations in scope in its module (:320). `violations` lists every condition a definition fails;
  `valid` reports the first of them in the order the catalogue's validity entries state. Each
  condition is ruled by one entry (`Condition.entry`), which says whether a text that fails it would
  still have a definite theory (`Condition.noMeaning` false) or none:

  - kk:t414-duplicate-declaration: a name given twice. No meaning: two declarations of one name
    that differ (condition 3), a symbol or alias declaring one sort parameter twice (2a), two
    modules of one name (5). A definite theory: two declarations that are the same declaration up
    to the names of their sort parameters and, for aliases, a renaming of the left side's variables
    (3), a sort and a symbol or alias of one name (3), a
    sentence's sort variable list naming a variable twice (1b).
  - kk:t418-variable-binding: a sort variable a sentence uses and its list does not hold (1a, no
    meaning); a binder whose variable's name occurs free in the body at another sort (pattern 5, a
    definite theory).
  - kk:t415-import-order: an import of a module the text does not define (6a, no meaning); of a
    module defined later, or of the importing module itself (6a), or after another sentence of the
    module (6b): a definite theory.
  - kk:t416-undeclared-in-scope: a symbol or alias sentence's argument or result sort with no
    declaration in scope at its number of parameters (2b). No meaning.
  - kk:t417-undeclared-use: a pattern's symbol, alias or sort with no declaration in scope
    (pattern 3). No meaning.
  - kk:t412-ill-sorted-application: pattern conditions 1a, 1b, 2 and 4. No meaning.
  - kk:t419-alias-sentence: an alias sentence's left side not distinct variables (4a), not of the
    declared number and sorts (4b), its right side not of the declared result sort (4c), or with a
    free variable the left side does not have (4d). No meaning.

  The scope of a module (kore-syntax.md:320) is its own declarations and those of the modules it
  imports, transitively, each import naming the text's first module of that name, wherever it
  stands (kk:t415-import-order (2)); an import of a module the text does not define adds nothing.

  The order (kk:t414-duplicate-declaration reason (5)): t414, t418, t415, t416, t417, t412, t419;
  within one entry the conditions of no meaning before those of a definite theory; then the text's
  order. `violations` lists the violations in the text's order (module by module, a module's name
  before its sentences, sentence by sentence, a pattern's faults outermost and leftmost first);
  `firstBy` takes the first of the least rank (`firstBy_spec`, `valid_first`).
-/

import KoreParser.WellSorted

set_option autoImplicit false

namespace Kore

/-! ## The entries and the conditions -/

/-- The catalogue entries that rule KORE's validity conditions, in the order of reason (5) of
kk:t414-duplicate-declaration. -/
inductive Entry where
  | duplicateDeclaration
  | variableBinding
  | importOrder
  | undeclaredInScope
  | undeclaredUse
  | illSortedApplication
  | aliasSentence
  deriving Repr, BEq, DecidableEq, Inhabited

/-- An entry's place in the order. -/
def Entry.rank : Entry → Nat
  | .duplicateDeclaration => 0
  | .variableBinding => 1
  | .importOrder => 2
  | .undeclaredInScope => 3
  | .undeclaredUse => 4
  | .illSortedApplication => 5
  | .aliasSentence => 6

/-- The entry's full catalogue id. -/
def Entry.id : Entry → String
  | .duplicateDeclaration => "t414-duplicate-declaration"
  | .variableBinding => "t418-variable-binding"
  | .importOrder => "t415-import-order"
  | .undeclaredInScope => "t416-undeclared-in-scope"
  | .undeclaredUse => "t417-undeclared-use"
  | .illSortedApplication => "t412-ill-sorted-application"
  | .aliasSentence => "t419-alias-sentence"

/-- The entry that rules a pattern fault: condition 3 kk:t417-undeclared-use, 5
kk:t418-variable-binding, 1a, 1b, 2 and 4 kk:t412-ill-sorted-application. -/
def PatternFault.entry : PatternFault → Entry
  | .undeclaredSymbol _ | .undeclaredSort _ => .undeclaredUse
  | .binderSort .. => .variableBinding
  | .sortArity .. | .sortArgCount .. | .argCount .. | .argSort .. | .operandSort .. => .illSortedApplication

/-- Whether a text with the fault has no meaning: all but condition 5 (kk:t418-variable-binding (3)). -/
def PatternFault.noMeaning : PatternFault → Bool
  | .binderSort .. => false
  | _ => true

/-- Why an alias sentence `alias g{V⃗}(A⃗) : R where g{V⃗}(X⃗) := P` fails condition 4. -/
inductive AliasFault where
  /-- 4a: the left side's argument at `position` is no variable -/
  | lhsNotVariable (position : Nat)
  /-- 4a: two of the left side's variables, of one kind (element or set variable), have the name
  `name` -/
  | lhsRepeated (name : Identifier)
  /-- 4b: the left side has `found` variables, the declaration `expected` argument sorts -/
  | lhsCount (expected found : Nat)
  /-- 4b: the left side's variable at `position` is of sort `found`, declared `expected` -/
  | lhsSort (position : Nat) (expected found : KSort)
  /-- 4c: the right side is of sort `found` (`none`: a string literal or an undeclared head),
  declared `expected` -/
  | rhsSort (expected : KSort) (found : Option KSort)
  /-- 4d: the variable `var` is free in the right side and none of the left side's -/
  | freeVariable (var : VarPattern)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A condition of a valid definition that the text fails, with what it concerns. -/
inductive Condition where
  /-- definition 1a: the sentence uses the sort variable `v`, which its list does not hold -/
  | unboundSortVar (v : SortVar)
  /-- definition 1b: the sentence's sort variable list names `v` again -/
  | repeatedSortVar (v : SortVar)
  /-- definition 2a: the symbol or alias declares the sort parameter `v` again -/
  | repeatedSortParam (v : SortVar)
  /-- definition 2b: the argument or result sort `sort` of a symbol or alias sentence has no
  declaration in scope at its number of parameters (`fault`) -/
  | sortOutOfScope (sort : KSort) (fault : SortFault)
  /-- definition 3: `name` is declared again, in the category of its declaration at `earlier`
  (sort, or symbol and alias); `same`: the two are the same declaration (`DeclKind.same`), up to
  the names of their sort parameters and, for aliases, a renaming of the left side's variables -/
  | redeclared (name : String) (earlier : Nat) (same : Bool)
  /-- definition 3: `name` is declared as a sort and as a symbol or alias, the other at `earlier` -/
  | sharedName (name : String) (earlier : Nat)
  /-- definition 4: the alias sentence fails `fault` -/
  | alias (fault : AliasFault)
  /-- definition 5: a module of the name `name` already stands at `earlier` (its index) -/
  | repeatedModule (name : ModuleName) (earlier : Nat)
  /-- definition 6a: the import names a module the text does not define -/
  | importUndefined (name : ModuleName)
  /-- definition 6a: the import names the module at `at`, which is the importing one or later -/
  | importNotEarlier (name : ModuleName) (at_ : Nat)
  /-- definition 6b: the import stands after another sentence of its module -/
  | importLate (name : ModuleName)
  /-- a condition of a valid pattern (WellSorted.lean) -/
  | pattern (fault : PatternFault)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The entry that rules a condition. -/
def Condition.entry : Condition → Entry
  | .unboundSortVar _ => .variableBinding
  | .repeatedSortVar _ | .repeatedSortParam _ | .redeclared .. | .sharedName .. | .repeatedModule .. =>
    .duplicateDeclaration
  | .sortOutOfScope .. => .undeclaredInScope
  | .alias _ => .aliasSentence
  | .importUndefined _ | .importNotEarlier .. | .importLate _ => .importOrder
  | .pattern f => f.entry

/-- Whether a text that fails the condition has no meaning (`false`: it would have a definite
theory, and is invalid all the same), as its entry rules. -/
def Condition.noMeaning : Condition → Bool
  | .unboundSortVar _ => true
  | .repeatedSortVar _ => false
  | .repeatedSortParam _ => true
  | .sortOutOfScope .. => true
  | .redeclared _ _ same => !same
  | .sharedName .. => false
  | .alias _ => true
  | .repeatedModule .. => true
  | .importUndefined _ => true
  | .importNotEarlier .. => false
  | .importLate _ => false
  | .pattern f => f.noMeaning

/-- A condition's place in the order: its entry's, the conditions of no meaning first. -/
def Condition.rank (c : Condition) : Nat := 2 * c.entry.rank + if c.noMeaning then 0 else 1

/-- A condition the text fails, where: the module's index, and the sentence's position in the
file, its modules' sentences counted in order from 0 (`none`: the module as a whole). -/
structure Violation where
  module : Nat
  sentence : Option Nat
  cond : Condition
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ## The first in an order -/

/-- The first element of `xs` of the least rank `r`. -/
def firstBy {α : Type} (r : α → Nat) : List α → Option α
  | [] => none
  | a :: as => match firstBy r as with
    | none => some a
    | some b => if r b < r a then some b else some a

/-- `firstBy` finds an element exactly where there is one. -/
theorem firstBy_eq_none {α : Type} (r : α → Nat) : ∀ {xs : List α}, firstBy r xs = none ↔ xs = []
  | [] => by simp [firstBy]
  | a :: as => by
    simp only [firstBy, reduceCtorEq, iff_false]
    split
    · simp
    · split <;> simp

/-- `firstBy` is the first element of the least rank: of no lesser rank than any element, and of
less rank than each element before it. -/
theorem firstBy_spec {α : Type} (r : α → Nat) : ∀ {xs : List α} {v : α}, firstBy r xs = some v →
    ∃ i : Nat, xs[i]? = some v ∧ (∀ w ∈ xs, r v ≤ r w) ∧
      ∀ j : Nat, j < i → ∀ w, xs[j]? = some w → r v < r w
  | [], _, h => by simp [firstBy] at h
  | a :: as, v, h => by
    cases hb : firstBy r as with
    | none =>
      simp only [firstBy, hb, Option.some.injEq] at h
      subst h
      have : as = [] := (firstBy_eq_none r).mp hb
      subst this
      exact ⟨0, rfl, by simp, by simp⟩
    | some b =>
      simp only [firstBy, hb] at h
      obtain ⟨i, hi, hle, hlt⟩ := firstBy_spec r hb
      by_cases hba : r b < r a
      · simp only [hba, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨i + 1, by simpa using hi, ?_, ?_⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact Nat.le_of_lt hba
          · exact hle w hw
        · intro j hj w hw
          cases j with
          | zero => simp at hw; subst hw; exact hba
          | succ j => exact hlt j (by omega) w (by simpa using hw)
      · simp only [hba, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨0, rfl, ?_, by simp⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.le_refl _
        · exact Nat.le_trans (Nat.le_of_not_lt hba) (hle w hw)

/-! ## Scope -/

/-- The index of the text's first module named `n`. -/
def Definition.moduleIndex? (d : Definition) (n : ModuleName) : Option Nat :=
  d.modules.findIdx? (·.name == n)

/-- The modules the module at `j` imports, by index, those the text defines. -/
def Definition.importsOf (d : Definition) (j : Nat) : List Nat :=
  match d.modules[j]? with
  | none => []
  | some m => m.sentences.filterMap fun
    | .import x => d.moduleIndex? x.module
    | _ => none

/-- Whether `x` is among `xs`, by `DecidableEq` (which the kernel reduces, where a derived `BEq` of
a nested inductive such as `KSort` it does not). -/
def memD {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | y :: ys => decide (x = y) || memD x ys

/-- `xs` with each element kept at its first occurrence only. -/
def dedup {α : Type} [DecidableEq α] (xs : List α) : List α :=
  xs.foldl (fun acc x => if memD x acc then acc else acc ++ [x]) []

/-- The modules reached from `todo`, `seen` those reached so far (`todo` among them): each step
takes one module of `todo` and adds the modules it imports. -/
def Definition.reach (d : Definition) : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | _, [], seen => seen
  | n + 1, j :: todo, seen =>
    let new := dedup ((d.importsOf j).filter (!memD · seen))
    d.reach n (todo ++ new) (seen ++ new)

/-- The modules in scope in the module at `i` (kore-syntax.md:320): itself and those it imports,
transitively. Each module enters `todo` once, so the number of modules bounds the steps. -/
def Definition.scope (d : Definition) (i : Nat) : List Nat := d.reach (d.modules.length + 1) [i] [i]

/-- The declarations in scope in the module at `i`. -/
def Definition.scopeDecls (d : Definition) (i : Nat) : Decls :=
  declsOf ((d.scope i).flatMap fun j => (d.modules[j]?.map (·.sentences)).getD [])

/-! ## Declarations, by name -/

/-- What a sentence declares under a name: a sort with its number of parameters, a symbol (hooked
or not) or an alias with its signature, an alias with its two sides too. -/
inductive DeclKind where
  | sort (params : Nat)
  | symbol (g : Signature)
  | alias (g : Signature) (lhs : AppPattern) (rhs : Pattern)
  deriving Inhabited

/-- A sort's name and a symbol's are of two categories (kk:t414-duplicate-declaration (3)). -/
def DeclKind.isSort : DeclKind → Bool
  | .sort _ => true
  | _ => false

/-- The renaming of `g'`'s sort parameters into `g`'s, by position. -/
def paramRenaming (g g' : Signature) : List (SortVar × KSort) := g'.params.zip (g.params.map .var)

/-- `v` under the renaming `σ`, a list of pairs (variable, its new name) read first to last; `v`
itself where `σ` does not rename it. Compared by `DecidableEq`. -/
def VarPattern.renameBy (σ : List (VarPattern × VarPattern)) (v : VarPattern) : VarPattern :=
  ((σ.find? fun e => decide (e.1 = v)).map (·.2)).getD v

/-- `v` with the name `n`, of its kind and sort. -/
def VarPattern.withName : VarPattern → Identifier → VarPattern
  | .evar x, n => .evar { x with var := ⟨n⟩ }
  | .svar x, n => .svar { x with var := ⟨n⟩ }

/-- The name `DeclKind.same` gives the variable at position `i` of an alias's left side. It holds a
space, which no KORE identifier does, so no variable of a text has it and no binder of a text binds
it: renaming to it captures no occurrence. -/
def leftVarName (i : Nat) : Identifier := ⟨s!"left variable {i}"⟩

/-- The name `Pattern.alphaForm` gives a binder under `d` enclosing binders. Like `leftVarName`, no
KORE identifier has it; binders at one depth never nest, and binders at two depths have two names,
so renaming to it captures no occurrence. -/
def boundVarName (d : Nat) : Identifier := ⟨s!"bound variable {d}"⟩

mutual
  /-- `p` up to α-equivalence, under `d` enclosing binders: each binder's variable renamed to
  `boundVarName d`, of its kind and sort, at the binder and at the occurrences it binds; each free
  variable that `σ` renames replaced by its new name. A binder of a variable shadows `σ`'s renaming
  of it. A variable is a name with its kind and sort, as `Pattern.freeVars` reads it. Two patterns
  that differ only in the names of their bound variables have one `alphaForm`. -/
  def Pattern.alphaForm (σ : List (VarPattern × VarPattern)) (d : Nat) : Pattern → Pattern
    | .var v => .var (v.renameBy σ)
    | .app h ss ps => .app h ss (Pattern.alphaFormList σ d ps)
    | .leftAssoc h ss ps => .leftAssoc h ss (Pattern.alphaFormList σ d ps)
    | .rightAssoc h ss ps => .rightAssoc h ss (Pattern.alphaFormList σ d ps)
    | .string v => .string v
    | .top s => .top s
    | .bottom s => .bottom s
    | .dv s v => .dv s v
    | .not s p => .not s (Pattern.alphaForm σ d p)
    | .next s p => .next s (Pattern.alphaForm σ d p)
    | .and s ps => .and s (Pattern.alphaFormList σ d ps)
    | .or s ps => .or s (Pattern.alphaFormList σ d ps)
    | .implies s p q => .implies s (Pattern.alphaForm σ d p) (Pattern.alphaForm σ d q)
    | .iff s p q => .iff s (Pattern.alphaForm σ d p) (Pattern.alphaForm σ d q)
    | .rewrites s p q => .rewrites s (Pattern.alphaForm σ d p) (Pattern.alphaForm σ d q)
    | .exist s x p =>
      let x' : EVar := { x with var := ⟨boundVarName d⟩ }
      .exist s x' (Pattern.alphaForm ((.evar x, .evar x') :: σ) (d + 1) p)
    | .forall s x p =>
      let x' : EVar := { x with var := ⟨boundVarName d⟩ }
      .forall s x' (Pattern.alphaForm ((.evar x, .evar x') :: σ) (d + 1) p)
    | .mu x p =>
      let x' : SVar := { x with var := ⟨boundVarName d⟩ }
      .mu x' (Pattern.alphaForm ((.svar x, .svar x') :: σ) (d + 1) p)
    | .nu x p =>
      let x' : SVar := { x with var := ⟨boundVarName d⟩ }
      .nu x' (Pattern.alphaForm ((.svar x, .svar x') :: σ) (d + 1) p)
    | .ceil s t p => .ceil s t (Pattern.alphaForm σ d p)
    | .floor s t p => .floor s t (Pattern.alphaForm σ d p)
    | .equals s t p q => .equals s t (Pattern.alphaForm σ d p) (Pattern.alphaForm σ d q)
    | .in s t p q => .in s t (Pattern.alphaForm σ d p) (Pattern.alphaForm σ d q)
    termination_by structural p => p
  def Pattern.alphaFormList (σ : List (VarPattern × VarPattern)) (d : Nat) : List Pattern → List Pattern
    | [] => []
    | p :: ps => Pattern.alphaForm σ d p :: Pattern.alphaFormList σ d ps
    termination_by structural ps => ps
end

/-- The renaming of the variables an alias's left side `args` declares: each to the name of its
first position there, of its kind and sort. -/
def leftRenaming (args : List Pattern) : List (VarPattern × VarPattern) :=
  args.zipIdx.filterMap fun
    | (.var v, i) => some (v, v.withName (leftVarName i))
    | _ => none

/-- An alias's two sides up to α-equivalence, the left side binding its declared variables in both:
each renamed by `leftRenaming` at the occurrences the left side binds (in the right side, where no
inner binder of the variable shadows it), and each inner binder's variable renamed by its depth
(`Pattern.alphaForm`). Two aliases whose sides differ only by a renaming of the left side's
variables, each to one of the same kind and sort, and in the names of inner binders' variables,
have the same `aliasSides`; a variable of the other kind or of another sort, or a renaming that an
inner binder would capture, keeps them apart. -/
def aliasSides (l : AppPattern) (r : Pattern) : Pattern × Pattern :=
  let σ := leftRenaming l.args
  (l.toPattern.alphaForm σ 0, r.alphaForm σ 0)

/-- `l` with every occurrence of a sort `s` replaced by `f s`. -/
def AppPattern.mapSorts (f : KSort → KSort) (l : AppPattern) : AppPattern :=
  { l with sorts := l.sorts.map f, args := Pattern.mapSortsList f l.args }

/-- Whether two declarations of one name are the same declaration (kk:t414-duplicate-declaration
(3)): of one category, with as many sort parameters, and with the same argument and result sorts
once the later's sort parameters are renamed into the earlier's. For an alias, also the same two
sides up to those names and a renaming of the variables its left side declares, each to a variable
of the same kind (element or set) and the same sort, the two sides compared up to α-equivalence:
the renaming reaches only the occurrences the left side binds, and inner binders' variables may be
named otherwise (`aliasSides`). Hookedness and attributes are no part of it (`Sentence.decl?`). -/
def DeclKind.same : DeclKind → DeclKind → Bool
  | .sort n, .sort n' => n == n'
  | .symbol g, .symbol g' =>
    g.params.length == g'.params.length &&
      decide (KSort.substList (paramRenaming g g') g'.args = g.args) &&
      decide (KSort.subst (paramRenaming g g') g'.result = g.result)
  | .alias g l r, .alias g' l' r' =>
    let ρ := KSort.subst (paramRenaming g g')
    g.params.length == g'.params.length &&
      decide (KSort.substList (paramRenaming g g') g'.args = g.args) &&
      decide (ρ g'.result = g.result) &&
      decide (aliasSides (l'.mapSorts ρ) (r'.mapSorts ρ) = aliasSides l r)
  | _, _ => false

/-- What a sentence declares, by name. -/
def Sentence.decl? : Sentence → Option (String × DeclKind)
  | .sort x => some (x.sort.ident.name, .sort x.sortVars.length)
  | .hookedSort x => some (x.sort.ident.name, .sort x.sortVars.length)
  | .symbol x => some (x.symbol.ident.ident.name, .symbol ⟨x.symbol.sortVars, x.sorts, x.sort⟩)
  | .hookedSymbol x => some (x.symbol.ident.ident.name, .symbol ⟨x.symbol.sortVars, x.sorts, x.sort⟩)
  | .alias x => some (x.alias.ident.ident.name, .alias ⟨x.alias.sortVars, x.sorts, x.sort⟩ x.app x.body)
  | _ => none

/-- A declaration of the text: its name, its sentence's position in the file, and what it declares. -/
structure DeclEntry where
  name : String
  index : Nat
  kind : DeclKind
  deriving Inhabited

/-- Every sentence of the definition, in file order: a violation's `sentence` is its position here. -/
def Definition.sentencesFlat (d : Definition) : List Sentence := (d.modules.map (·.sentences)).flatten

/-- The position in the file of the first sentence of the module at `i`. -/
def Definition.offset (d : Definition) (i : Nat) : Nat := ((d.modules.take i).map (·.sentences.length)).sum

/-- Every declaration of the text, in the text's order. -/
def Definition.declEntries (d : Definition) : List DeclEntry :=
  d.modules.zipIdx.flatMap fun (m, i) => m.sentences.zipIdx.filterMap fun (s, j) =>
    s.decl?.map fun (n, k) => ⟨n, d.offset i + j, k⟩

/-- Condition 3 at the declaration of `n` as `k` at position `at_`, against the declarations `es`:
the first earlier declaration of the name in its category, else in the other. -/
def nameViolation (es : List DeclEntry) (at_ : Nat) (n : String) (k : DeclKind) : List Condition :=
  match es.find? (fun e => e.index < at_ && e.name == n && e.kind.isSort == k.isSort) with
  | some e => [.redeclared n e.index (e.kind.same k)]
  | none => match es.find? (fun e => e.index < at_ && e.name == n) with
    | some e => [.sharedName n e.index]
    | none => []

/-! ## The conditions of a sentence -/

/-- The elements of `xs` that stand again after an earlier occurrence (each such occurrence). -/
def repeats {α : Type} [DecidableEq α] : List α → List α → List α
  | _, [] => []
  | seen, x :: xs => if memD x seen then x :: repeats seen xs else repeats (x :: seen) xs

/-- Definition 1a: the sort variables the sorts `ss` use that `bound` does not hold, each once. -/
def unbound (bound : List SortVar) (ss : List KSort) : List Condition :=
  (dedup ((KSort.varsList ss).filter (!memD · bound))).map .unboundSortVar

/-- Definition 2b: each of the sorts `ss` with no declaration in `D` at its number of parameters,
with its first fault. -/
def outOfScope (D : Decls) (ss : List KSort) : List Condition :=
  ss.filterMap fun s => (D.sortFaults s).head?.map (.sortOutOfScope s)

/-- The conditions of a valid pattern that `p` fails, against `D`. -/
def patternConds (D : Decls) (p : Pattern) : List Condition :=
  (check D p ++ binderFaults p).map .pattern

/-- The name of a variable. -/
def VarPattern.name : VarPattern → Identifier
  | .evar x => x.var.ident
  | .svar x => x.var.ident

/-- A variable's kind (`true`: a set variable) with its name: two variables of one kind and name
are one name given twice. -/
def VarPattern.kindName : VarPattern → Bool × Identifier
  | .evar x => (false, x.var.ident)
  | .svar x => (true, x.var.ident)

/-- The sort of a variable. -/
def VarPattern.sort : VarPattern → KSort
  | .evar x => x.sort
  | .svar x => x.sort

/-- The left side's arguments, each a variable, else its position. -/
def lhsVars : Nat → List Pattern → List (Except Nat VarPattern)
  | _, [] => []
  | i, .var v :: ps => .ok v :: lhsVars (i + 1) ps
  | i, _ :: ps => .error i :: lhsVars (i + 1) ps

/-- Definition 4 of the alias sentence `x`, its right side's sort read against `D`. -/
def aliasConds (D : Decls) (x : SentenceAlias) : List Condition :=
  let args : List (Except Nat VarPattern) := lhsVars 0 x.app.args
  let vs : List VarPattern := args.filterMap (·.toOption)
  let notVar : List AliasFault := args.filterMap fun
    | .error i => some (.lhsNotVariable i)
    | .ok _ => none
  -- an element variable `X:S` and a set variable `@X:S` are two variables: names are compared
  -- within a kind
  let repeated : List AliasFault :=
    (dedup (repeats [] (vs.map VarPattern.kindName))).map fun (_, n) => .lhsRepeated n
  let count : List AliasFault :=
    if x.app.args.length = x.sorts.length then [] else [.lhsCount x.sorts.length x.app.args.length]
  let sorts : List AliasFault := (vs.zip x.sorts).zipIdx.filterMap fun ((v, a), i) =>
    if v.sort = a then none else some (.lhsSort i a v.sort)
  let rhs : List AliasFault :=
    if sortOf D x.body = some x.sort then [] else [.rhsSort x.sort (sortOf D x.body)]
  let free : List AliasFault := (dedup (x.body.freeVars.filter (!memD · vs))).map .freeVariable
  (notVar ++ repeated ++ count ++ sorts ++ rhs ++ free).map .alias

/-- Whether a sentence is an import. -/
def Sentence.isImport : Sentence → Bool
  | .import _ => true
  | _ => false

/-- The patterns of a sentence that are patterns of the theory: an axiom's, a claim's, an alias's
right side (kk:t412-ill-sorted-application (3)). -/
def Sentence.patterns : Sentence → List Pattern
  | .axiom a => [a.pattern]
  | .claim c => [c.pattern]
  | .alias x => [x.body]
  | _ => []

/-- Every condition the sentence `s` fails: the sentence at position `j` of the module at `i`
(`m`), at position `at_` in the file, against the declarations in scope `D` and the text's
declarations `es`. -/
def sentenceConds (d : Definition) (es : List DeclEntry) (D : Decls) (i : Nat) (m : Module)
    (at_ j : Nat) (s : Sentence) : List Condition :=
  let named := match s.decl? with
    | some (n, k) => nameViolation es at_ n k
    | none => []
  named ++ match s with
  | .import x =>
    (match d.moduleIndex? x.module with
      | none => [.importUndefined x.module]
      | some j' => if j' < i then [] else [.importNotEarlier x.module j']) ++
    (if (m.sentences.take j).any (!·.isImport) then [.importLate x.module] else [])
  | .sort x => (repeats [] x.sortVars).map .repeatedSortVar
  | .hookedSort x => (repeats [] x.sortVars).map .repeatedSortVar
  | .symbol x => (repeats [] x.symbol.sortVars).map .repeatedSortParam ++
      unbound x.symbol.sortVars (x.sorts ++ [x.sort]) ++ outOfScope D (x.sorts ++ [x.sort])
  | .hookedSymbol x => (repeats [] x.symbol.sortVars).map .repeatedSortParam ++
      unbound x.symbol.sortVars (x.sorts ++ [x.sort]) ++ outOfScope D (x.sorts ++ [x.sort])
  | .alias x => (repeats [] x.alias.sortVars).map .repeatedSortParam ++
      unbound x.alias.sortVars (x.sorts ++ [x.sort] ++ x.app.toPattern.sorts ++ x.body.sorts) ++
      outOfScope D (x.sorts ++ [x.sort]) ++ patternConds D x.body ++ aliasConds D x
  | .axiom a => (repeats [] a.sortVars).map .repeatedSortVar ++ unbound a.sortVars a.pattern.sorts ++
      patternConds D a.pattern
  | .claim c => (repeats [] c.sortVars).map .repeatedSortVar ++ unbound c.sortVars c.pattern.sorts ++
      patternConds D c.pattern

/-- Every condition the module at `i` (`m`) fails, and its sentences, in order. -/
def moduleViolations (d : Definition) (es : List DeclEntry) (m : Module) (i : Nat) : List Violation :=
  let D := d.scopeDecls i
  let off := d.offset i
  ((match d.moduleIndex? m.name with
    | some j => if j < i then [⟨i, none, .repeatedModule m.name j⟩] else []
    | none => []) : List Violation) ++
  m.sentences.zipIdx.flatMap fun (s, j) => (sentenceConds d es D i m (off + j) j s).map (⟨i, some (off + j), ·⟩)

/-- Every condition of a valid definition and of a valid pattern that the text fails, in the text's
order. -/
def violations (d : Definition) : List Violation :=
  let es := d.declEntries
  d.modules.zipIdx.flatMap fun (m, i) => moduleViolations d es m i

/-- A violation's place in the order (`Condition.rank`). -/
def Violation.rank (v : Violation) : Nat := v.cond.rank

/-- KORE's validity of a definition: every condition of kore-syntax.md's Validity
(kore-syntax.md:301-331) holds, each pattern read against its module's scope; else the first
violation in the order of the validity entries, then the text's (`valid_first`). -/
def valid (d : Definition) : Except Violation Unit :=
  match firstBy Violation.rank (violations d) with
  | none => .ok ()
  | some v => .error v

/-! ## What `valid` means -/

/-- A valid text fails no condition. -/
theorem valid_iff {d : Definition} : valid d = .ok () ↔ violations d = [] := by
  unfold valid
  constructor
  · intro h
    cases hf : firstBy Violation.rank (violations d) with
    | none => exact (firstBy_eq_none _).mp hf
    | some v => rw [hf] at h; cases h
  · intro h; rw [(firstBy_eq_none _).mpr h]

/-- The violation `valid` reports is the first of the least rank among all the text's violations:
in the order of the validity entries, none comes before it, and every violation before it in the
text's order is of a later rank. -/
theorem valid_first {d : Definition} {v : Violation} (h : valid d = .error v) :
    ∃ i : Nat, (violations d)[i]? = some v ∧ (∀ w ∈ violations d, v.rank ≤ w.rank) ∧
      ∀ j : Nat, j < i → ∀ w, (violations d)[j]? = some w → v.rank < w.rank := by
  unfold valid at h
  cases hf : firstBy Violation.rank (violations d) with
  | none => rw [hf] at h; cases h
  | some v' => rw [hf] at h; cases h; exact firstBy_spec _ hf

theorem sentenceConds_patterns {d : Definition} {es : List DeclEntry} {D : Decls} {i : Nat}
    {m : Module} {at_ j : Nat} {s : Sentence} (h : sentenceConds d es D i m at_ j s = [])
    {p : Pattern} (hp : p ∈ s.patterns) : check D p = [] := by
  unfold sentenceConds at h
  rw [List.append_eq_nil_iff] at h
  have h := h.2
  cases s <;> simp only [Sentence.patterns, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    subst hp <;> simp only [patternConds, List.append_eq_nil_iff, List.map_eq_nil_iff] at h <;>
    first | exact h.1.2.1 | exact h.2.1 | exact h.1.2.1

/-- What `valid` means of a pattern: at every subpattern of every axiom, claim and alias right side
of a valid text, conditions 1a, 1b and 4 hold against the declarations in scope in its module, the
operands' sorts read by the check-free `sortOf`. -/
theorem wellSorted_occurs {d : Definition} (h : valid d = .ok ()) {i : Nat} {m : Module}
    (hm : d.modules[i]? = some m) {s : Sentence} (hs : s ∈ m.sentences) {p : Pattern}
    (hp : p ∈ s.patterns) {q : Pattern} (hq : Occurs q p) : LocallySorted (d.scopeDecls i) q := by
  have hv := valid_iff.mp h
  unfold violations at hv
  rw [List.flatMap_eq_nil_iff] at hv
  have hmod := hv (m, i) (List.mem_zipIdx_iff_getElem?.mpr hm)
  unfold moduleViolations at hmod
  rw [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hmod
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hs
  have hsen := hmod.2 (s, j) (List.mem_zipIdx_iff_getElem?.mpr hj)
  rw [List.map_eq_nil_iff] at hsen
  exact check_occurs (sentenceConds_patterns hsen hp) hq

/-- In particular, every application in every pattern of a valid text is of a symbol or alias
declared in scope, at its number of sort parameters, with its arguments at the declared argument
sorts instantiated by the application's sort arguments (pattern conditions 1a and 1b). -/
theorem wellSorted_app {d : Definition} (h : valid d = .ok ()) {i : Nat} {m : Module}
    (hm : d.modules[i]? = some m) {s : Sentence} (hs : s ∈ m.sentences) {p : Pattern}
    (hp : p ∈ s.patterns) {hd : SymbolIdent} {ss : List KSort} {ps : List Pattern}
    (hq : Occurs (.app hd ss ps) p) :
    ∃ g, (d.scopeDecls i).sig? hd = some g ∧ g.params.length = ss.length ∧
      ps.map (sortOf (d.scopeDecls i)) = g.args.map fun a => some (g.inst ss a) :=
  wellSorted_occurs h hm hs hp hq

end Kore
