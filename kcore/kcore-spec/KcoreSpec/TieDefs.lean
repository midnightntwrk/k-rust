/-
  The statement definitions of the per-sentence tie between a KORE text `k` and a definition `d`:
  what "entailed at values" means (`AtValues`, `EntailsAtValues`, and for a sentence with free set
  variables `SetVarsAtValues`, `EntailsAtSetValues`, `SetVarsAtMostOne`), the agreement of the attributes
  the translation does not read (`attrsAgree`), the symbols a sentence applies (`symbolsOf`) and the
  items of the signature that are about a name the text does not declare (`surplusItem`), and the
  classes of an account with their directions (`tieClasses`).

  None of them unfolds `Parse.parse` or `Definition.emit`: each reads the two literals.
-/
import KcoreSpec.Faithful
import KcoreSpec.Definition
import KcoreSpec.RuleNumber

set_option autoImplicit false

namespace KCore

open ML Faithful

/-! ## Entailed at values -/

/-- The valuation `e` sends each free element variable of the axiom `a` to the element of a ground
value of the variable's sort: in the interpretation `I`, the variable's index in the axiom's table
holds an element that the pattern of some value `v` of that sort denotes. -/
def AtValues (c : Semantics) {M : Type} (I : Interpretation KoreAML.Sym M) (e : Valuation M)
    (a : Kore.Axiom) : Prop :=
  ∀ n s, KoreAML.VarKey.evar n s ∈ (KoreAML.freeOf [] a.pattern).eraseDups →
    ∃ (v : GroundTerm) (S : Srt), srtOf c S = s ∧ c.sortOf v = some S ∧
      (den c v).interpret I e (e.evalEvar ((KoreAML.tableOf a.sortVars a.pattern).ev (.evar n s)))

/-- `φ` holds in every model of `Γ c` at every valuation that sends the free element variables of
the axiom `ad` to values (`AtValues`). Weaker than `Γ c ⊧ φ`, which asks it at every valuation: the
graph of an interpreted symbol is stated at values, and a model may hold elements of a sort that
are no value's. -/
def EntailsAtValues (c : Semantics) (ad : KoreAML.AxiomDecl) (φ : KoreAML.P) : Prop :=
  ∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M), I ⊧ᴵP Γ c →
    ∀ e, AtValues c I e ad.ax → ∀ m, φ.interpret I e m

/-- The valuation `e` sends each free set variable of the axiom `a` into the values of the
variable's sort: every element of the set is one that the pattern of some ground value of that
sort denotes. -/
def SetVarsAtValues (c : Semantics) {M : Type} (I : Interpretation KoreAML.Sym M) (e : Valuation M)
    (a : Kore.Axiom) : Prop :=
  ∀ n s, KoreAML.VarKey.svar n s ∈ (KoreAML.freeOf [] a.pattern).eraseDups →
    ∀ m, e.evalSvar ((KoreAML.tableOf a.sortVars a.pattern).sv (.svar n s)) m →
      ∃ (v : GroundTerm) (S : Srt), srtOf c S = s ∧ c.sortOf v = some S ∧ (den c v).interpret I e m

/-- `EntailsAtValues` for an axiom with free set variables: `φ` holds in every model of `Γ c` at
every valuation that sends the free element variables of the axiom `ad` to values (`AtValues`) and
each of its free set variables to a set of elements of values (`SetVarsAtValues`). A model may hold
elements of a sort that are no value's, and a set variable may hold them as an element variable
may. -/
def EntailsAtSetValues (c : Semantics) (ad : KoreAML.AxiomDecl) (φ : KoreAML.P) : Prop :=
  ∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M), I ⊧ᴵP Γ c →
    ∀ e, AtValues c I e ad.ax → SetVarsAtValues c I e ad.ax → ∀ m, φ.interpret I e m

/-- Each free set variable of the axiom `a` holds at most one element under the valuation `e`. -/
def SetVarsAtMostOne {M : Type} (e : Valuation M) (a : Kore.Axiom) : Prop :=
  ∀ n s, KoreAML.VarKey.svar n s ∈ (KoreAML.freeOf [] a.pattern).eraseDups →
    ∀ m m', e.evalSvar ((KoreAML.tableOf a.sortVars a.pattern).sv (.svar n s)) m →
      e.evalSvar ((KoreAML.tableOf a.sortVars a.pattern).sv (.svar n s)) m' → m = m'

/-- What is entailed at values is entailed at set values: the second asks it at fewer valuations. -/
theorem entailsAtSetValues_of {c : Semantics} {ad : KoreAML.AxiomDecl} {φ : KoreAML.P}
    (h : EntailsAtValues c ad φ) : EntailsAtSetValues c ad φ :=
  fun M inst I hI e hav _ m => h M inst I hI e hav m

/-- For an axiom without a free set variable the two are the same statement: `SetVarsAtValues`
holds of every valuation. -/
theorem entailsAtValues_of_noSetVar {c : Semantics} {ad : KoreAML.AxiomDecl} {φ : KoreAML.P}
    (hno : ∀ n s, KoreAML.VarKey.svar n s ∉ (KoreAML.freeOf [] ad.ax.pattern).eraseDups)
    (h : EntailsAtSetValues c ad φ) : EntailsAtValues c ad φ :=
  fun M inst I hI e hav m => h M inst I hI e hav (fun n s hn => absurd hn (hno n s)) m

/-! ## The symbols a sentence applies -/

mutual
  /-- The names of the symbols a pattern applies, in order of occurrence, with repetitions (the
  injection `inj` among them; the sort arguments of an application are not listed). -/
  def symbolsOf : Kore.Pattern → List String
    | .app h _ ps | .leftAssoc h _ ps | .rightAssoc h _ ps => h.ident.name :: symbolsOfList ps
    | .var _ | .string _ | .top _ | .bottom _ | .dv _ _ => []
    | .not _ p | .next _ p | .exist _ _ p | .forall _ _ p | .mu _ p | .nu _ p | .ceil _ _ p
    | .floor _ _ p => symbolsOf p
    | .and _ ps | .or _ ps => symbolsOfList ps
    | .implies _ p q | .iff _ p q | .rewrites _ p q | .equals _ _ p q | .in _ _ p q =>
      symbolsOf p ++ symbolsOf q
    termination_by structural p => p
  def symbolsOfList : List Kore.Pattern → List String
    | [] => []
    | p :: ps => symbolsOf p ++ symbolsOfList ps
    termination_by structural ps => ps
end

/-! ## The signature's surplus -/

/-- A registry sort as a KORE sort, under the registry's name. -/
def regSrtK (s : Srt) : Kore.KSort := KoreAML.srt (regSortNames.getD s "")

/-- The item of the signature `it` is about a registry name the text `k` does not declare at that
shape: the sort constant of a registry sort that `k` declares with no sort parameter under no
declaration, or the arity of an interpreted hooked symbol (`hookSigs`) that `k` declares with no
sort parameter under no declaration. A name the text declares with sort parameters (`SortMInt{S}`,
`Lblite{S}`) is not declared at the shape the item states, so its item is surplus too. -/
def surplusItem (k : Kore.Definition) (it : KoreAML.Item) : Bool :=
  let N := Parse.namesOf k
  (List.range nRegSorts).any (fun s =>
    let n := "Sort" ++ N.sortNameOf s
    !(k.sortDecls.any fun sd => sd.name == n && sd.params.isEmpty) &&
      it.pat == (KoreAML.sortConstantItem ⟨n, [], false⟩).pat) ||
  hookSigs.any (fun h =>
    let n := registrySpelling N.syms (regSymNames.getD h.name "")
    !(k.symbolDecls.any fun sd => sd.name == n && sd.params.isEmpty) &&
      it.pat == (KoreAML.arityItem ⟨n, [], h.args.map (fun s => KoreAML.srt (N.sortNameOf s)), KoreAML.srt (N.sortNameOf h.result), false, []⟩).pat)

/-! ## Attribute agreement

The translation of a sentence reads no attribute. What a definition takes from attributes is
compared with the text here: which symbols are constructors, functions and hooked symbols and with
which hook, which symbols build a collection sort, and the priorities of rules and equations. -/

namespace AttrsAgree

/-- The argument of the attribute `a`, where it is one string (`hook{}("MAP.concat")`). -/
def strArg (as : List Kore.AppPattern) (a : String) : Option String :=
  (as.find? (·.head.ident.name == a)).bind fun p => match p.args with
    | [.string s] => some s
    | _ => none

/-- The argument of the attribute `a`, where it is one symbol applied to nothing
(`unit{}(Lbl'Stop'Map{}())`). -/
def symArg (as : List Kore.AppPattern) (a : String) : Option String :=
  (as.find? (·.head.ident.name == a)).bind fun p => match p.args with
    | [.app h _ []] => some h.ident.name
    | _ => none

def has (as : List Kore.AppPattern) (a : String) : Bool := as.any (·.head.ident.name == a)

/-- A symbol declaration: its name and attributes. -/
def symDecls (k : Kore.Definition) : List (String × List Kore.AppPattern) :=
  k.modules.flatMap fun m => m.sentences.filterMap fun
    | .symbol s => some (s.symbol.ident.ident.name, s.attributes)
    | .hookedSymbol s => some (s.symbol.ident.ident.name, s.attributes)
    | _ => none

/-- A sort declaration: its name (with `Sort`) and attributes. -/
def sortDecls (k : Kore.Definition) : List (String × List Kore.AppPattern) :=
  k.modules.flatMap fun m => m.sentences.filterMap fun
    | .sort s => some (s.sort.ident.name, s.attributes)
    | .hookedSort s => some (s.sort.ident.name, s.attributes)
    | _ => none

/-- The number a non-empty string of decimal digits writes. Read off the string's characters, so
that the kernel reduces it at a literal (it does not reduce `String.toNat?`). -/
def digitsNat (s : String) : Option Nat :=
  let cs := s.toList
  if cs.isEmpty || !cs.all Char.isDigit then none
  else some (cs.foldl (fun a ch => a * 10 + (ch.toNat - 48)) 0)

/-- The priority an equation's attributes state: 200 for `owise`, n for `priority{}("n")`, 50
otherwise. The equations' check (`prios`, `findEqn`) reads it; the reader refuses an equation whose
`owise` stands beside another number (`owisePriority`), so of a read equation it is the one number
stated. A rewrite axiom's number is read by `rewritePrioOf`, as the reader reads it. -/
def prioOf (as : List Kore.AppPattern) : Nat :=
  if has as "owise" then 200 else match (strArg as "priority").bind digitsNat with
    | some n => n
    | none => 50

/-- The symbol at the head of an equation's left side: `\implies{R}(prem, \equals{s, R}(f(…), _))`
or `\equals{s, R}(f(…), _)`. -/
def eqnHead : Kore.Pattern → Option String
  | .implies _ _ (.equals _ _ (.app h _ _) _) => some h.ident.name
  | .equals _ _ (.app h _ _) _ => some h.ident.name
  | _ => none

def isRewrite : Kore.Pattern → Bool
  | .rewrites _ _ _ => true
  | _ => false

/-- A sort-parametric symbol declaration (`symbol f{S₁,…,Sₙ}(…) : … […]`, n > 0): its name and
attributes. -/
def paramSymDecls (k : Kore.Definition) : List (String × List Kore.AppPattern) :=
  k.modules.flatMap fun m => m.sentences.filterMap fun
    | .symbol s => if s.symbol.sortVars.isEmpty then none else some (s.symbol.ident.ident.name, s.attributes)
    | .hookedSymbol s => if s.symbol.sortVars.isEmpty then none else some (s.symbol.ident.ident.name, s.attributes)
    | _ => none

/-- The declared name of the instance the semantics names `m` (`f` of `f{X₁,…,Xₙ}`, as
`instHeadName` writes an instance); none where `m` does not end with a closing brace. KORE's
identifiers hold no brace, so a name with braces is no declared symbol's. -/
def instBase (m : String) : Option String :=
  let l := m.toList
  if l.getLast? == some '}' then some (String.ofList (l.takeWhile (· != '{'))) else none

/-- The instances of sort-parametric symbols among the semantics' own symbols, each as its name in
the semantics and the attributes of the text's sort-parametric declaration of its declared name
(`instBase`, `paramSymDecls`). In KORE one sentence `symbol f{S}(…) : … [as]` declares the symbol
`f{s}` at every sort `s`, and no other sentence declares one of them: the attributes an instance
is declared with are that sentence's. -/
def instDecls (k : Kore.Definition) (c : Semantics) : List (String × List Kore.AppPattern) :=
  match paramSymDecls k with
  | [] => []
  | ps => c.symNames.filterMap fun m =>
      (instBase m).bind fun f => (ps.find? (·.1 == f)).map fun p => (m, p.2)

/-- The symbols the attributes are compared at: each declaration of the text at its declared name
(`symDecls`), and each instance of a sort-parametric declaration that the semantics has, at the
instance's name with the declaration's attributes (`instDecls`). The semantics names an own symbol
of a sort-parametric declaration by its instance, never by the declared name, so no row of
`symDecls` compares an own symbol at the declared name. A registry symbol of `hookSigs` plainly
named like the declaration is compared with that row by `hooks` only where the text also declares
the name with no sort parameter. -/
def symDeclsAt (k : Kore.Definition) (c : Semantics) : List (String × List Kore.AppPattern) :=
  symDecls k ++ instDecls k c

/-- `constructor{}` is on exactly the symbols the semantics has as constructors, at each
declaration and at each instance of a sort-parametric one (`symDeclsAt`). -/
def ctors (k : Kore.Definition) (c : Semantics) : Bool :=
  (symDeclsAt k c).all fun (n, as) => has as "constructor" == c.ctorSigs.any (c.symName ·.name == n)

/-- A law sentence: an equation without premise between terms, marked `assoc`, `comm`, `unit` or
`idem`, that states no priority (no `owise`, no `priority`). It states a law of the symbol at its
head, and is no equation of it. -/
def isLaw (a : Kore.Axiom) : Bool :=
  (has a.attributes "assoc" || has a.attributes "comm" || has a.attributes "unit" || has a.attributes "idem") &&
    !has a.attributes "owise" && !has a.attributes "priority" &&
  match a.pattern with
  | .equals _ _ (.app _ _ _) _ => true
  | _ => false

/-- The name a sort argument of an instance takes among the semantics' names: `X` for the sort
constructor `SortX{}` applied to no sort; none for a sort variable or an applied sort constructor. -/
def instSortName (s : Kore.KSort) : Option String :=
  match s with
  | .ctor h [] =>
    let l := h.ident.name.toList
    if l.take 4 == ['S', 'o', 'r', 't'] then some (String.ofList (l.drop 4)) else none
  | _ => none

/-- The name of the symbol `h` applied at the sort arguments `ss`, as the semantics names an
instance of a sort-parametric symbol: `h{X₁,…,Xₙ}` (`instSortName`). In KORE `h{SortK{}}` and
`h{SortInt{}}` are distinct symbols, and a sentence with one at its head states nothing of the
other; at a sort variable the head names no one instance, and this is none. -/
def instHeadName (h : Kore.SymbolIdent) (ss : List Kore.KSort) : Option String :=
  (ss.mapM instSortName).map fun xs => h.ident.name ++ "{" ++ ",".intercalate xs ++ "}"

/-- The symbol at the head of an equation's left side (`eqnHead`'s forms) is `n`: by its declared
name, or, where it is applied at sort arguments, by its instance's name (`instHeadName`). -/
def eqnHeadIs (n : String) : Kore.Pattern → Bool
  | .implies _ _ (.equals _ _ (.app h ss _) _) | .equals _ _ (.app h ss _) _ =>
    h.ident.name == n || (match ss with
      | [] => false
      | _ => instHeadName h ss == some n)
  | _ => false

/-- The text's equations of the symbol `n`: the axioms with `n` at the head of their left side
(`eqnHeadIs`: a declared symbol, or one of its instances at sort arguments, where `n` names it as
the semantics names an instance) that are no law sentence (`isLaw`) and no `simplification`
sentence. A sentence carrying `simplification` is a lemma about the symbol at its head and no
equation of it: the attribute alone tells the two apart, for a symbol with other equations and for
one without. For a declared name the equations of all its instances are its equations; for an
instance's name, only the equations at that instance's sort arguments. -/
def eqnsOf (k : Kore.Definition) (n : String) : List Kore.Axiom :=
  (k.axiomDecls.map (·.ax)).filter fun a =>
    eqnHeadIs n a.pattern && !isLaw a && !has a.attributes "simplification"

/-- A function of the semantics is declared `function{}`, without a hook or with a `hook`
attribute that names no registry hook (`regHookOf`): of such a symbol the registry states nothing,
so what the theory holds of it is what the text states, its equations. A symbol declared
`function{}` without a hook that the theory has as a constructor, function, parameter or
overloading symbol is a function of the semantics, or a function without equations: a symbol the
theory has only as a parameter that no registry hook interprets (`impl = none`) and that is no
open generator (`raw = false`), of which the text states no equation (`eqnsOf`; a law sentence is
no equation, and neither is a `simplification` sentence, a lemma that a tie's account holds as a
parameter lemma, a hypothesis on the interpretation). Such a parameter's value is the
interpretation's, as is the value of a function where no clause applies, which with no clause is
everywhere. Two kinds of symbol declared `function{}` without a hook are not compared here: one
the theory does not have (its sentences have no direction), and one the registry interprets
(`hookSigs`), which `hooks` admits only where the registry holds it under no hook name (a library
function such as `freshInt`, which the text defines by an equation and the theory states by its
graph; the equation is a library sentence of the tie, entailed at values). An instance of a
sort-parametric declaration is compared at its own name with the declaration's attributes
(`symDeclsAt`), and its equations are those at its sort arguments (`eqnsOf`): one instance may be
a function and another a function without equations. -/
def fns (k : Kore.Definition) (c : Semantics) : Bool :=
  (symDeclsAt k c).all fun (n, as) =>
    let fn := has as "function" && !has as "hook"
    let isFn := c.allFns.any (c.symName ·.label == n)
    let own := (c.ctorSigs ++ c.params.map (·.sig) ++ c.ovlSigs).any (c.symName ·.name == n)
    let par := !(c.ctorSigs ++ c.ovlSigs).any (c.symName ·.name == n) &&
      (c.params.all fun p => c.symName p.sig.name != n || (p.impl.isNone && !p.raw)) && (eqnsOf k n).isEmpty
    (!isFn || (has as "function" && (!has as "hook" || (strArg as "hook").any (regHookOf · == none)))) &&
      (!(fn && own) || isFn || par)

/-- The interpreted hooked symbol `g` is one the registry holds under no hook name
(`regHookNames`): a function of the library's text with equations and no `hook` attribute. -/
def libFn (g : CtorSig) : Bool := !regHookNames.any (·.1 == g.name)

/-- A symbol declared with `hook{}("h")` that the theory has as an interpreted hooked symbol is the
one of `h`'s registry hook (`regHookOf`), and one it has as a parameter symbol has `impl` `h`'s
registry hook. One it has as a function is compared by `fns`, which admits it where `h` names
no registry hook. A symbol declared without a hook is an interpreted hooked symbol only where the
registry holds it under no hook name (`libFn`) and the text declares it `function{}`; it is a
parameter symbol only where no registry hook interprets the parameter (`impl = none`), the text
states no equation of it (`eqnsOf`, which leaves out a `simplification` sentence: a lemma with the
parameter at its head is a parameter lemma of a tie's account, a hypothesis on the
interpretation), and it is an open generator (`raw`) exactly where the text does not declare it
`function{}`: an open generator is a parameter declared without hook and without function, and a
parameter declared `function{}` without hook is a function without equations. An instance of a
sort-parametric declaration is compared at its own name with the declaration's attributes
(`symDeclsAt`). An interpreted hooked symbol is compared with a row only where the text declares
the row's name with no sort parameter (`plain`, the negation of `surplusItem`'s condition on the
name): a declaration `f{S}` with sort parameters declares its instances `f{s}` and no symbol `f`
applied to no sort, so the registry's symbol plainly named `f` is not the one it declares, and its
items are surplus; the instances' rows keep both comparisons. -/
def hooks (k : Kore.Definition) (c : Semantics) : Bool :=
  (symDeclsAt k c).all (fun (n, as) =>
    let plain := k.symbolDecls.any fun sd => sd.name == n && sd.params.isEmpty
    match strArg as "hook" with
    | some h =>
      (hookSigs.all fun g => c.symName g.name != n || regHookOf h == some g.name || !plain) &&
      (c.params.all fun p => c.symName p.sig.name != n || p.impl == regHookOf h)
    | none =>
      (hookSigs.all fun g => c.symName g.name != n || (libFn g && has as "function") || !plain) &&
      c.params.all fun p => c.symName p.sig.name != n ||
        (p.impl.isNone && (p.raw != has as "function") && (eqnsOf k n).isEmpty))

/-- A sort declared with `unit`, `element` and `concat` is a collection sort of the semantics with
those three symbols, and each of the semantics' own collection sorts is declared so. -/
def colls (k : Kore.Definition) (c : Semantics) : Bool :=
  let declared := (sortDecls k).filterMap fun (n, as) =>
    match symArg as "unit", symArg as "element", symArg as "concat" with
    | some u, some e, some cc => some (n, u, e, cc)
    | _, _, _ => none
  let own := fun (cs : CollSig) =>
    ("Sort" ++ c.sortName cs.sort, c.symName cs.unit, c.symName cs.elem, c.symName cs.concat)
  declared.all (fun x => c.allColls.any fun cs => own cs == x) &&
    c.colls.all fun cs => declared.contains (own cs)

/-- The id an axiom's attributes state (`UNIQUE'Unds'ID{}("…")`). -/
def uidOf (as : List Kore.AppPattern) : Option String := strArg as "UNIQUE'Unds'ID"

/-- The number of the text's rewrite axiom whose id is `u`, as the reader reads it (`rulePrio`,
KcoreSpec/Parse.lean): the least number its marks state (`Spec.Num.least` of `Spec.numOf`,
KcoreSpec/RuleNumber.lean), 50 where they state none that is read. Both read the marks by one
definition, so a rule the reader reads at its least stated number (owise beside `priority{}("40")`:
40, where the whole text orders its rules alike under every uniform reading, `Spec.settled_lt_iff`)
agrees here with the axiom it is read from. -/
def rewritePrioOf (k : Kore.Definition) (u : String) : Option Nat :=
  ((k.axiomDecls.map (·.ax)).find? fun a => isRewrite a.pattern && uidOf a.attributes == some u).map
    fun a => (Spec.numOf a.attributes).least

/-- Each rule's priority is the priority of the text's rewrite axiom it is read from, the axiom
whose id the rule's presentation holds (`RulePres.info`; the rules a reading makes of one axiom,
`orSplit`'s, each hold that axiom's id), and every rewrite axiom of the text is read as some rule.
For each function of the semantics, the priorities of the text's equations of the function
(`eqnsOf`: with the function at the head of their left side, for an instance of a sort-parametric
function at that instance's sort arguments, no law sentence, which states a law and no
priority, and no `simplification` sentence, which is a lemma and no clause) are its clauses'
priorities, as lists up to order. The semantics need not hold a function's clauses in text order, so which equation has
which priority is not compared here. It is decided where a tie pairs each clause's item with its
sentence: for an `owise` equation by the pattern, which states the exclusion; for two equations of
one function with distinct `priority{}` numbers, where the text states the attribute only, by the
priorities of the paired sentences in the items' order, which a tie of such a text states. -/
def prios (k : Kore.Definition) (d : Definition) : Bool :=
  let c := d.sem
  let axs := k.axiomDecls.map (·.ax)
  d.pres.rules.length == c.rules.length &&
  ((c.rules.zip d.pres.rules).all fun (r, rp) => rewritePrioOf k rp.info.uid == some r.prio) &&
  ((axs.filter (isRewrite ·.pattern)).all fun a => d.pres.rules.any fun rp => uidOf a.attributes == some rp.info.uid) &&
  c.allFns.all fun f =>
    ((eqnsOf k (c.symName f.label)).map (prioOf ·.attributes)).isPerm (f.clauses.map (·.prio))

end AttrsAgree

/-- **The attributes agree**: what the definition `d` holds that the text `k` states by attribute
only is what the attributes say (`AttrsAgree.ctors`, `fns`, `hooks`, `colls`, `prios`). It does
not read `Fn.total`: that a function of the semantics is `total` exactly where the text declares it
so, by its `functional` sentence at no sort argument or by `total{}` or `functional{}` on its
declaration, is `AttrsAgree.totals` (KcoreSpec/TieTotals.lean), a check of its own. -/
def attrsAgree (k : Kore.Definition) (d : Definition) : Bool :=
  AttrsAgree.ctors k d.sem && AttrsAgree.fns k d.sem && AttrsAgree.hooks k d.sem &&
    AttrsAgree.colls k d.sem && AttrsAgree.prios k d

/-! ## The classes of a tie and their directions -/

/-- What a tie shows of a sentence `s` of a class, for every interpretation of the hooks. -/
inductive TieDir where
  /-- An item of `Γ` is the translation of `s`, as written or with its variables renamed: `Γ` entails
  `s`, and the item is a consequence of `s`. -/
  | equal
  /-- `Γ ⊧ tr s`. -/
  | entailed
  /-- `tr s` entails the item `Γ` holds for `s`, which says less than `s`: it adds a premise to it,
  or a disjunct. -/
  | weaker
  /-- `tr s` holds in every model of `Γ` at the valuations that send its variables to values
  (`EntailsAtValues`). -/
  | atValues
  /-- `Γ` does not hold `s`: it is owed as a hypothesis (`FnHyp` for a function's `functional`
  sentence, `FnLaws` for a law, `OpenTotal` for an open generator's `functional` sentence,
  `ParamsTotal` for the `functional` sentence of a parameter the text declares total, and for the
  parameter lemmas one `H` that meets the hypothesis on the functions (`FnHyp`) and at which each
  lemma holds at values, `EntailsAtValues (c.withHooks H) s (tr s)`). -/
  | hypothesis
  /-- `Γ` with `s` has no model. -/
  | refuted
  /-- `s` applies a symbol `Γ` does not have: no statement relates them. -/
  | none
  deriving DecidableEq, Repr

/-- **The classes of a tie's account, each with its direction.** A text's account lists its
sentences under these names, in this order; the account of a text with an overload axiom lists one
class more, and an account lists apart the sentences that are in no class (both after the list).
- function equation: an equation of a function of the semantics that is no priority equation: an
  `owise` equation, or one of priority 50 (its `priority{}`, 50 without one) whose item negates no
  clause. `Γ`'s item is its translation;
- rewrite rule: `Γ`'s item has the premise that the right side with the `ensures` is defined;
- priority equation: an equation of a function that is not `owise` and whose item adds the
  negations of the clauses of a smaller priority that are not `aside` (its own priority is its
  `priority{}`, 50 without one), or whose `priority{}` is not 50;
- constructor functional, subsort, injectivity, distinctness, no junk: the constructor sentences;
- function functional: the `functional` sentence of a function of the semantics;
- hooked functional: the `functional` sentence of a symbol the registry interprets;
- collection law: associativity and the units of a collection's concatenation;
- library: an equation or a lemma of the builtin library over symbols `Γ` has, but for a
  `simplification` sentence applying a parameter symbol no registry hook interprets (a parameter
  lemma);
- set idempotence: `_Set_(K, K) = K`, against which `Γ` states the concatenation of two sets with
  a common member undefined;
- set-variable lemma: a lemma of K's builtin files, the library's or one read as the definition's
  own, over set variables that `Γ` refutes at a valuation sending each free set variable to a set
  of values (`SetVarsAtValues`);
- function law: a law sentence (`AttrsAgree.isLaw`) whose head is a function or a parameter that is
  no open generator: the sentence of a law of the definition (`Definition.laws`), owed as `FnLaws`;
- open generator law: the `assoc` or `idem` sentence of an open generator, of which `Γ`'s law item
  is the translation;
- open generator functional: the `functional` sentence of an open generator, owed as `OpenTotal`;
- parameter functional: the `functional` sentence of a parameter symbol no registry hook interprets
  that the text declares total (`Definition.totalParams`), which the reader reads as that
  declaration; `Γ` states the parameter's graph at values from the interpretation, so the sentence
  holds at values where `H` gives it a value at every argument list of its sorts: owed as
  `ParamsTotal`, the hypothesis on `H` the statements take;
- parameter lemma: a sentence the reader leaves out of `Γ` (a lemma), or a `simplification`
  sentence of K's builtin library, which the reader reads as the library's text and of which `Γ`
  holds no item, whose truth at values reads a value the interpretation gives: it applies a
  parameter symbol no registry hook interprets (`impl = none`), whose value is the
  interpretation's everywhere, or, named so by the tie, a function of the semantics at arguments
  none of its clauses decides, where `Γ` states the function's rest (`Semantics.fnRest`) from the
  interpretation, or a hook at a point its text leaves open (`Semantics.fallback`): owed as a
  hypothesis on `H` at values: some `H` meets the hypothesis on the functions (`FnHyp`) and at it
  every sentence of the class holds at the valuations sending its variables to values
  (`EntailsAtValues (c.withHooks H) s (tr s)`). `Γ` states a parameter's graph, a function's rest
  and a hook's open point at values only and says nothing of them at an element of a sort that is
  no value's, so the sentence is not owed at every valuation;
- user lemma: a sentence of the user's text that the reader leaves out of `Γ` as a lemma
  (`InertReason.simplification`) and that is no parameter lemma, proved
  `Γ (c.withHooks H) ⊧ tr s` for every `H`;
- user lemma at values: the same, where the sentence holds at the valuations sending its variables
  to values (`EntailsAtValues`), because it rests on an interpreted symbol's graph;
- no direction: a sentence that applies a symbol `Γ` does not have.

A sentence of the classes hooked functional and library whose truth at values reads the
interpretation at a silent point (the `functional` sentence of a symbol of `totalSilentKeys`; a
sentence of `libSentences`) is shown at values for the interpretations meeting its condition
(`Semantics.silentTotal`; its conjunct of `Semantics.libAdmitted`), not for every one, and an
account counts it apart; the second equation of `countAllOccurrences` (domains.md 1898-1899) is
refuted and recorded.

The account of a text with an overload axiom, `f(lift K̄) = lift(g(K̄))` for an overloading symbol
`f` and a symbol `g` it overloads, lists these classes with one more before no direction (the list
`tieClassesOvl`): overload equation, of direction `entailed`. `Γ`'s overload item states the
equation at every element and the sentence within `f`'s result sort, so `Γ` entails the sentence
and the item is not its translation.

Three kinds of sentence are in no class, and an account lists each apart with its theorems:
- the no-confusion sentence of an overloading symbol and a symbol it overloads, which states the
  two disjoint where the overload axiom equates them: `Γ` with it has no model;
- KItem's no-junk sentence that leaves out the injection from a sort the reading holds below KItem
  (`Parse.ReadingNote.tokKItem`): the sentence entails `Γ`'s no-junk item of KItem, which adds that
  injection's disjunct (the direction `weaker`), and where a sort it leaves out has a value, `Γ`
  with the sentence has no model;
- the `functional` sentence, the injectivity sentence and the distinctness sentences of an
  overloading symbol one of whose overloads is a function of the semantics
  (`Parse.ReadingNote.overloadFunction`): at the arguments no overload covers, the `functional`
  sentence entails `Γ`'s item, and the injectivity and distinctness sentences entail theirs with
  the `functional` sentences (the direction `weaker`); at a covered argument each is owed as a
  hypothesis on `H` over values (`Faithful.OvlFnTotal`, `OvlFnInj`, `OvlFnDist`), under which it
  holds at values in every model of `Γc`, and against a witness at values of which no model of `Γc`
  satisfies it. -/
def tieClasses : List (String × TieDir) :=
  [("function equation", .equal), ("rewrite rule", .weaker), ("priority equation", .weaker),
   ("constructor functional", .entailed), ("subsort", .entailed), ("injectivity", .entailed),
   ("distinctness", .entailed), ("no junk", .entailed), ("function functional", .hypothesis),
   ("hooked functional", .atValues), ("collection law", .atValues), ("library", .atValues),
   ("set idempotence", .refuted), ("set-variable lemma", .refuted), ("function law", .hypothesis),
   ("open generator law", .equal), ("open generator functional", .hypothesis),
   ("parameter functional", .hypothesis), ("parameter lemma", .hypothesis), ("user lemma", .entailed), ("user lemma at values", .atValues),
   ("no direction", .none)]

/-! ## The no-direction class is closed -/

/-- Where the members of `l` in `p` are exactly those not in `q`, every member outside `p` is in
`q`: from an account's statement that the no-direction class holds exactly the sentences that
apply a symbol the theory lacks, every sentence outside it applies the theory's symbols only. -/
theorem tieAbsent_of_account {α : Type} (l : List α) (p q : α → Bool)
    (h : l.all (fun a => p a != q a) = true) : (l.filter (fun a => !p a)).all q = true := by
  refine List.all_eq_true.mpr fun a ha => ?_
  have hm : a ∈ l := (List.mem_filter.mp ha).1
  have hp : (!p a) = true := (List.mem_filter.mp ha).2
  have hpq : (p a != q a) = true := List.all_eq_true.mp h a hm
  cases hpa : p a with
  | true => rw [hpa] at hp; exact absurd hp (by decide)
  | false =>
    rw [hpa] at hpq
    cases hqa : q a with
    | true => rfl
    | false => rw [hqa] at hpq; exact absurd hpq (by decide)

end KCore
