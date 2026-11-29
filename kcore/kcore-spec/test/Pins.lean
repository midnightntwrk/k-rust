/-
  The headline statements of KCore, restated in full. Each restatement is checked against the
  library's declaration: a definition by `rfl` against its body written out (a structure by an `Iff`
  with its fields, `StepBy`), a theorem by its proof term at the type written out. A change to what
  one of them says makes this file fail to compile; a change that keeps the meaning (a renamed bound
  variable, a body unfolded into an equal helper) does not.

  Every root of the review cone (v) (test/roots.toml) is restated here, each beside the other
  declarations of its part below. The headline definitions and the hypotheses of the theorems
  (`SoundC`, `CompleteC`, `ExactC`, `StepIs`, `coreOK`, `FnHyp` with `OpenTotal` and `FnLaws`,
  `Consistent`, `StepDecided`, `ClausePreDecided`, `ClausePostDecided`, `FnDet`, `FnSolves`). The
  statement definitions of the tie to a KORE text (C14): the theory `Γ` and the translation
  (`KoreAML.trAxiom`, `KoreAML.Theory.ofDefinition`, `KoreAML.instItem`), `AtValues`,
  `EntailsAtValues`, `EntailsAtValuesΓc`, `SetVarsAtValues`, `EntailsAtSetValues`,
  `SetVarsAtMostOne`, `symbolsOf`, the heads `appHeadsOf`, `gammaHead`, `gammaHeads`,
  `gammaHasHead`, `surplusItem`, `attrsAgree` with the checks it is made of, the classes of an
  account with their directions (`tieClasses`, `tieClassesOvl`), and what the classes owe on the
  interpretation (`ParamsTotal`, `OvlFnTotal`, `OvlFnInj`, `OvlFnDist`), and the `total` flag
  against the text (`AttrsAgree.totals`, `AttrsAgree.fnlHead`). Outside the cone and restated by
  body all the same (kcore/core-manifest.toml, [tree].left_out): the conditions on the
  interpretation that C14 part 2 puts in place of "for every H" where a sentence reads it
  (`Semantics.silentTotal` with `totalSilentKeys`; `Semantics.libAdmitted` with its six sentences'
  conditions, `Semantics.hv`, `Semantics.rootAt2` and `libRootFloat`), with the theorem that one
  interpretation meets them in every semantics with `coreOK` (`libAdmitted_lib_of_coreOK`). The registry family's two
  statements at the decided check (`RegistryConservative`, `ExactOwn`, with `Γown`, `Detached`,
  `RegistryItem`, `psyms`, `detachedB` and the checks it is made of, `DetachedB.names` and
  `Semantics.clausesPreTop`). The rows' statements: `kore.k`'s three (`KK.SuccsSound`,
  `KK.SuccsStuck`, `KK.SuccsComplete`, with `KK.SuccsAt`, `KK.d₀`, `KK.K₀`, `KK.Sig`, `KK.St` and
  `CoherentAll`, and `KK.encodable`, the definitions they apply to), what row imp's statements are written with (`Semantics.withHooks`, `Total`,
  `CExec.execReady`), and what the consumer's statement is made of: the all-path claims
  (`Reachability.AllPath`, `CPath`, `Progress`), the terms of a sort (`Tm` with its constructors,
  `Srt.k`, `Srt.kitem`, `Srt.ident`, `Srt.top`), the other library definitions it names itself
  (`Step` by its one constructor, `Config`, `GroundTerm` by its six constructors,
  `Semantics.sortOf` by its equations, `HookParams`, `Definition` with its projection `sem`, `Srt`,
  and by their numbers `Srt.int`, `Srt.map`, `Srt.counter` and `topCellSort`) and `eventually`. The
  consumer's statement, which is about ref-kimp's semantics, is pinned in test/PinsKimp.lean.

  What the restated bodies mention and no root is (`Γstep`, `den`, `KoreAML.denB`,
  `NotApplies`, `RuleApplies`, `Holds`, `Eval`, `confined`, `ruleRight`, `applies`, `prioRuleK`,
  `boolClosed`, the conjuncts of `coreOK`, the parts of `Γ`, and the like) is in cone (v), which
  kcore/core-cone.txt holds and integration's cone row compares by the text of each declaration,
  not restated here; `Clause.DecidesAt`, `Clause.Gives`, `AgreeOff` and `Clause.exsFree`, which
  `FnSolves` reads, are restated too. The `₀` declarations, which no root reaches, are in cone (vi)
  of test/ReviewCone.lean only, which is written to .lake and is neither committed nor frozen: those
  restated here (`SoundC₀`, `CompleteC₀`, `StepIs₀`, `NotApplies₀`, `applies₀`, `prioRuleK₀`, with
  `Semantics.plain`) are pinned by their bodies, the others by nothing (kcore/core-manifest.toml,
  [tree].left_out).

  The axioms of every theorem pinned here are exactly `propext`, `Classical.choice` and
  `Quot.sound` (`#guard_msgs` fails the file on any other list). Run from kcore-spec, after the
  library:

      lake env lean test/Pins.lean
-/
import KcoreSpec

set_option autoImplicit false

namespace KCore.Pins

open KCore ML Faithful

/-! ## The definitions -/

example (c : Semantics) : SoundC c =
    ((∃ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M), I ⊧ᴵP (Γc c ∪ Γstep c)) ∧
      ∀ (x y : Config c) (r : Rule) (σ : Subst), StepBy c r σ x y →
        (Γc c ⊧ (den c x.val ⇒ KoreAML.sNext (famEx c r σ))) ∧
        (Γc c ⊧ (den c y.val ⇒ famEx c r σ))) := rfl

example (c : Semantics) (ref : OutFn) : CompleteC c ref =
    (OutIs c ref → ∀ x : Config c, (Γc c ∪ Γstep c) ⊧
      (den c x.val ⇒ KoreAML.allNext (KoreAML.disjList ((ref x.val).map (Outcome.pat c))))) := rfl

example (c : Semantics) : ExactC c = (∀ x y : Config c,
    Step c x y ↔ ∃ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M),
      (I ⊧ᴵP (Γc c ∪ Γstep c)) ∧ ¬ (I ⊧ᴵ (den c x.val ⇒ ∼ KoreAML.sNext (den c y.val)))) := rfl

example (c : Semantics) (ref : OutFn) : OutIs c ref = (∀ x : Config c,
    (∀ y, .val y ∈ ref x.val ↔
       ∃ (hy : c.sortOf y = some topCellSort) (r : Rule) (σ : Subst),
         r.opens = [] ∧ StepBy c r σ x ⟨y, hy⟩) ∧
    (∀ r σ, .fam r σ ∈ ref x.val → r ∈ c.rules ∧ r.opens ≠ [] ∧ Unblocked c r σ x.val) ∧
    (∀ r ∈ c.rules, r.opens ≠ [] → ∀ σ, Unblocked c r σ x.val →
       ∃ σ', (∀ i ∈ varOccs r.lhs, σ'.lookup i = σ.lookup i) ∧ .fam r σ' ∈ ref x.val)) := rfl

example : OutFn = (GroundTerm → List Outcome) := rfl
example (c : Semantics) (y : GroundTerm) : Outcome.pat c (.val y) = den c y := rfl
example (c : Semantics) (r : Rule) (σ : Subst) : Outcome.pat c (.fam r σ) = famOpen c r σ := rfl

example (c : Semantics) (r : Rule) (σ : Subst) : famEx c r σ =
    (let C := srtOf c topCellSort
     let vs := canonVars c r.vars
     let fixed := (List.range r.vars.length).filter fun i => !r.exs.contains i
     KoreAML.denB (KoreAML.existsAll C ((fixed.filterMap (vs[·]?)).map KoreAML.Var.kore)
       (.and C (fixK c r σ fixed ++ [ruleRight c r])))) := rfl

example (c : Semantics) (r : Rule) (σ : Subst) : famOpen c r σ =
    (let C := srtOf c topCellSort
     let vs := canonVars c r.vars
     let outer := (List.range r.vars.length).filter fun i => !r.exs.contains i
     KoreAML.denB (KoreAML.existsAll C ((outer.filterMap (vs[·]?)).map KoreAML.Var.kore)
       (.and C (fixK c r σ (varOccs r.lhs) ++ [reqPat c C (r.req.map (Term.kore c vs))] ++
         Cond.conj c vs C r.pre ++ [ruleRight c r])))) := rfl

example (c : Semantics) (r : Rule) (σ : Subst) (x : GroundTerm) : Unblocked c r σ x =
    (c.WellSortedAt r.vars (varOccs r.lhs) σ ∧ PatVal c σ r.lhs x ∧
      ∀ r' ∈ c.rules, r'.prio < r.prio → NotApplies c r' x) := rfl

/-- `StepBy` is a structure: its fields, by the two anonymous constructors. -/
example (c : Semantics) (r : Rule) (σ : Subst) (x y : Config c) : StepBy c r σ x y ↔
    (r ∈ c.rules ∧ c.WellSorted r.vars σ ∧ PatVal c σ r.lhs x.val ∧
     (∀ t, r.req = some t → EvalTerm c σ t (some (bool true))) ∧
     Holds c r.vars.length σ r.pre true ∧ EvalTerm c σ r.rhs (some y.val) ∧
     (∀ t, r.ens = some t → EvalTerm c σ t (some (bool true))) ∧
     Holds c r.vars.length σ r.post true ∧
     ∀ r' ∈ c.rules, r'.prio < r.prio → NotApplies c r' x.val) :=
  ⟨fun ⟨a, b, d, e, f, g, h, i, j⟩ => ⟨a, b, d, e, f, g, h, i, j⟩,
   fun ⟨a, b, d, e, f, g, h, i, j⟩ => ⟨a, b, d, e, f, g, h, i, j⟩⟩

example (c : Semantics) (x : GroundTerm) : StepDecided c x =
    (∀ r ∈ c.rules, (∀ r' ∈ c.rules, r'.prio < r.prio → ¬ RuleApplies c r' x) →
      (∀ σ, c.WellSortedAt r.vars r.leftVars σ → PatVal c σ r.lhs x →
        (∀ t, r.req = some t → ∃ v, EvalTerm c σ t v) ∧ ∃ b, Holds c r.vars.length σ r.pre b) ∧
      (∀ σ, c.WellSorted r.vars σ → PatVal c σ r.lhs x →
        (∀ t, r.req = some t → EvalTerm c σ t (some (bool true))) → Holds c r.vars.length σ r.pre true →
          (∃ v, EvalTerm c σ r.rhs v) ∧ (∀ e, r.ens = some e → ∃ w, EvalTerm c σ e w) ∧
          ∃ b, Holds c r.vars.length σ r.post b)) := rfl

example (c : Semantics) : FnHyp c =
    ((∀ fn ∈ c.fns, ∀ vs, c.sortsOf vs = some fn.args → ∃ r, Eval c fn.label vs r) ∧
      (∀ fn ∈ c.fns, fn.total = true → ∀ vs, c.sortsOf vs = some fn.args → ∃ v, Eval c fn.label vs (some v)) ∧
      (∀ fn ∈ c.fns, ClausesAgree c fn) ∧
      (∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, MatchIndependent c cl) ∧
      OpenDecided c ∧ OpenLaws c) := rfl

example (c : Semantics) (cl : Clause) : MatchIndependent c cl =
    (Coherent c cl cl ∧
      (cl.exs ≠ [] → ∀ f fn vs σ, c.lookupFn f = some fn → cl ∈ fn.clauses →
        cl.Decides c fn σ vs → ∃ r, cl.Res c σ r)) := rfl

example : ∀ {c : Semantics} {cl : Clause}, cl.exs = [] → (MatchIndependent c cl ↔ Coherent c cl cl) :=
  @matchIndependent_iff_noExs

example (c : Semantics) (cl cl' : Clause) : CoherentPlain c cl cl' =
    (∀ vs σ σ', cl.AppliesAt c σ vs → cl'.AppliesAt c σ' vs →
      (∀ t, cl.req = some t → HDet c σ t) →
      ((∀ t, cl.ens = some t → EvalTerm c σ t (some (bool true))) → HDet c σ cl.rhs) →
      (∀ t, cl.ens = some t → HDet c σ t) →
      (∃ f fn, c.lookupFn f = some fn ∧ cl ∈ fn.clauses ∧ cl' ∈ fn.clauses ∧
        cl.Decides c fn σ vs ∧ cl'.Decides c fn σ' vs) →
      (cl.rhs = cl'.rhs ∧ cl.ens = cl'.ens ∧ (∀ i ∈ varOccs cl.rhs, σ.lookup i = σ'.lookup i) ∧
        ∀ t, cl.ens = some t → ∀ i ∈ varOccs t, σ.lookup i = σ'.lookup i) ∨
      ∀ r r',
        ((∀ t, cl.ens = some t → EvalTerm c σ t (some (bool true))) ∧ EvalTerm c σ cl.rhs r ∨
          ∃ t w, cl.ens = some t ∧ EvalTerm c σ t w ∧ w ≠ some (bool true) ∧ r = none) →
        ((∀ t, cl'.ens = some t → EvalTerm c σ' t (some (bool true))) ∧ EvalTerm c σ' cl'.rhs r' ∨
          ∃ t w, cl'.ens = some t ∧ EvalTerm c σ' t w ∧ w ≠ some (bool true) ∧ r' = none) →
        r = r') := rfl

example : ∀ {c : Semantics} {cl cl' : Clause}, cl.exs = [] → cl'.exs = [] → cl.post = .top → cl'.post = .top →
    (Coherent c cl cl' ↔ CoherentPlain c cl cl') := @coherent_iff_noExs

example (c : Semantics) : OpenDecided c =
    ((∀ r ∈ c.rules, r.needsWitness c = true → r.CondDecided c) ∧
      (∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, cl.needsWitness c = true → cl.CondDecided c)) := rfl

example (c : Semantics) : OpenLaws c =
    (∀ k ∈ c.params, k.raw = true →
      (k.assoc = true → OpenAssoc c k.sig.name k.sig.result) ∧
      (k.idem = true → OpenIdem c k.sig.name k.sig.result)) := rfl

example (c : Semantics) : OpenTotal c =
    (∀ k ∈ c.params, k.raw = true → ∀ vs, c.sortsOf vs = some k.sig.args →
      (c.paramVal k.sig.name vs).isSome = true) := rfl

example (c : Semantics) (f : Sym) (s : Srt) : OpenAssoc c f s =
    (∀ a b d, c.sortsOf [a, b, d] = some [s, s, s] →
      (c.paramVal f [a, b]).bind (fun ab => c.paramVal f [ab, d]) =
      (c.paramVal f [b, d]).bind (fun bd => c.paramVal f [a, bd])) := rfl

example (c : Semantics) (f : Sym) (s : Srt) : OpenIdem c f s =
    (∀ a, c.sortOf a = some s → c.paramVal f [a, a] = some a) := rfl

example (c : Semantics) (l : LawEq) : LawAt c l =
    (∀ σ, c.WellSorted l.vars σ → ∀ r, EvalTerm c σ l.lhs r ↔ EvalTerm c σ l.rhs r) := rfl

example (c : Semantics) (ls : List LawEq) : FnLaws c ls = (∀ l ∈ ls, LawAt c l) := rfl

example (c : Semantics) (r : Rule) : r.needsWitness c =
    (r.reqOpen && r.reqClosed && !r.openCondVars.all fun i => (r.vars[i]?.map c.confined).getD false) := rfl

example (c : Semantics) (cl : Clause) : cl.needsWitness c =
    (cl.reqOpen && cl.reqClosed && !cl.openCondVars.all fun i => (cl.vars[i]?.map c.confined).getD false) := rfl

example (c : Semantics) (r : Rule) : r.Witnessed c =
    (∃ σ, c.WellSortedAt r.vars r.condVars σ ∧
      (∀ t, r.req = some t → EvalTerm c σ t (some (bool true))) ∧ Holds c r.vars.length σ r.pre true) := rfl

example (c : Semantics) (cl : Clause) : cl.Witnessed c =
    (∃ σ, c.WellSortedAt cl.vars cl.condVars σ ∧
      (∀ t, cl.req = some t →
        EvalTerm c σ t (some (bool true)) ∧ ∀ r, EvalTerm c σ t r → r = some (bool true)) ∧
      Holds c cl.vars.length σ cl.pre true ∧
      ∀ b, Holds c cl.vars.length σ cl.pre b → b = true) := rfl

example (c : Semantics) (r : Rule) : r.condK c =
    (let C := srtOf c topCellSort
     let vs := canonVars c r.vars
     KoreAML.existsAll C
       ((((List.range r.vars.length).filter r.condVars.contains).filterMap (vs[·]?)).map KoreAML.Var.kore)
       (.and C ([reqPat c C (r.req.map (Term.kore c vs))] ++ Cond.conj c vs C r.pre))) := rfl

example (c : Semantics) (cl : Clause) : cl.condK c =
    (let B := srtOf c Srt.bool
     let vs := canonVars c cl.vars
     KoreAML.existsAll B
       ((((List.range cl.vars.length).filter cl.condVars.contains).filterMap (vs[·]?)).map KoreAML.Var.kore)
       (.and B ([reqPat c B (cl.req.map (Term.kore c vs))] ++ Cond.conj c vs B cl.pre))) := rfl

example (c : Semantics) (r : Rule) : r.Refuted c = (Γc c ⊧ ∼ KoreAML.denB (r.condK c)) := rfl
example (c : Semantics) (cl : Clause) : cl.Refuted c = (Γc c ⊧ ∼ KoreAML.denB (cl.condK c)) := rfl
example (c : Semantics) (r : Rule) : r.CondDecided c = (r.Witnessed c ∨ r.Refuted c) := rfl
example (c : Semantics) (cl : Clause) : cl.CondDecided c = (cl.Witnessed c ∨ cl.Refuted c) := rfl
example (c : Semantics) : Γc c = (Γ c ∪ Γcl c) := rfl
example (c : Semantics) : Γcl c =
    (fun φ => c.readsConfined = true ∧ c.litSort Srt.bool = true ∧ φ = boolClosed c) := rfl

example (c : Semantics) : c.plain =
    (c.rules.all (fun r => r.exs.isEmpty && r.pre.isTop && r.post.isTop &&
      binds r.vars.length (varOccs r.lhs)) &&
    c.fns.all (fun f => f.clauses.all fun cl => !cl.aside && cl.exs.isEmpty && cl.pre.isTop &&
      cl.post.isTop && binds cl.vars.length (varOccsList cl.pats)) &&
    c.params.all (fun k => !k.raw) && c.lib.carriers.isEmpty &&
    c.ovls.all (fun o => o.over.all fun g => !(c.fns.any (·.label == g)))) := rfl

example (c : Semantics) : SoundC₀ c =
    ((∃ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M), I ⊧ᴵP (Γ c ∪ Γstep c)) ∧
      ∀ x y : Config c, Step₀ c x y → Γ c ⊧ (den c x.val ⇒ KoreAML.sNext (den c y.val))) := rfl

example (c : Semantics) (ref : StepFn) : CompleteC₀ c ref =
    (StepIs₀ c ref → ∀ x : Config c,
      (Γ c ∪ Γstep c) ⊧ (den c x.val ⇒ KoreAML.allNext (KoreAML.disjList ((ref x.val).map (den c))))) := rfl

example (c : Semantics) : Consistent c =
    (∃ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M), I ⊧ᴵP (Γc c ∪ Γstep c)) := rfl

/-- `FnDet`: every function has at most one result at each argument list. -/
example (c : Semantics) : FnDet c = (∀ f vs r r', Eval c f vs r → Eval c f vs r' → r = r') := rfl

/-- `ClausePreDecided`: each clause's predicate has a truth value wherever its patterns match. -/
example (c : Semantics) : ClausePreDecided c =
    (∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, ∀ σ vs, c.WellSortedAt cl.vars cl.leftVars σ → PatVals c σ cl.pats vs →
      ∃ b, Holds c cl.vars.length σ cl.pre b) := rfl

/-- `ClausePostDecided`: each clause's right-side predicate has a truth value at each well-sorted
instance. -/
example (c : Semantics) : ClausePostDecided c =
    (∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, ∀ σ, c.WellSorted cl.vars σ → ∃ b, Holds c cl.vars.length σ cl.post b) := rfl

/-- `FnSolves`: where a clause decides, the function's values are the values the instances of that
clause's right side give. `Clause.DecidesAt`, `Clause.Gives`, `AgreeOff` and `Clause.exsFree`,
which it reads, are restated below. -/
example (c : Semantics) : FnSolves c =
    (∀ fn ∈ c.fns, ∀ vs, c.sortsOf vs = some fn.args → ∀ cl ∈ fn.clauses, ∀ σ,
      cl.DecidesAt c fn σ vs → ∀ v, Eval c fn.label vs (some v) ↔
        ∃ σ', AgreeOff cl.exsFree σ σ' ∧ c.WellSorted cl.vars σ' ∧ cl.Gives c σ' v) := rfl

/-- Where no clause has an existential variable and every right side's predicate is `\top`,
`FnSolves` is: where a clause decides, the function's values are that clause's right-hand side's
where its `ensures` evaluates to `true`. -/
example : ∀ {c : Semantics}, (∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, cl.exs = [] ∧ cl.post = .top) →
    (FnSolves c ↔
      ∀ fn ∈ c.fns, ∀ vs, c.sortsOf vs = some fn.args → ∀ cl ∈ fn.clauses, ∀ σ,
        cl.DecidesAt c fn σ vs → ∀ v, Eval c fn.label vs (some v) ↔
          EvalTerm c σ cl.rhs (some v) ∧ ∀ t, cl.ens = some t → EvalTerm c σ t (some (bool true))) :=
  @fnSolves_iff_noExs

example (c : Semantics) (cl : Clause) (σ : Subst) (v : GroundTerm) : cl.Gives c σ v =
    (EvalTerm c σ cl.rhs (some v) ∧ (∀ t, cl.ens = some t → EvalTerm c σ t (some (bool true))) ∧
      Holds c cl.vars.length σ cl.post true) := rfl

example (is : List Nat) (σ σ' : Subst) : AgreeOff is σ σ' = (∀ i, i ∉ is → σ'.lookup i = σ.lookup i) := rfl

example (cl : Clause) : cl.exsFree = cl.exs.filter (!cl.leftVars.contains ·) := rfl

example (c : Semantics) (fn : Fn) (cl : Clause) (σ : Subst) (vs : List GroundTerm) :
    cl.DecidesAt c fn σ vs =
    (cl.AppliesAt c σ vs ∧
      ∀ cl' ∈ fn.clauses, cl'.aside = false → cl'.prio < cl.prio →
        ∀ σ', c.WellSortedAt cl'.vars cl'.leftVars σ' → PatVals c σ' cl'.pats vs →
          ¬ ((∀ t, cl'.req = some t → EvalTerm c σ' t (some (bool true))) ∧
             Holds c cl'.vars.length σ' cl'.pre true)) := rfl

/-- `StepIs`: `ref` lists exactly the configurations `Step` reaches in one step. -/
example (c : Semantics) (ref : StepFn) : StepIs c ref =
    ∀ (x : Config c) (y : GroundTerm), y ∈ ref x.val ↔ ∃ hy : c.sortOf y = some topCellSort, Step c x ⟨y, hy⟩ :=
  rfl

/-- `StepFn`: a step function on ground values. -/
example : StepFn = (GroundTerm → List GroundTerm) := rfl

/-- `Semantics.coreOK`: the five decidable conditions. -/
example (c : Semantics) : c.coreOK =
    (c.sortedOK && c.faithCoreOK && c.predsApart && c.idsOK && c.overloadsOK) := rfl

/-! The old texts no root of the cone reaches through a definition. -/

example (c : Semantics) (r : Rule) (x : GroundTerm) : NotApplies₀ c r x =
    (∀ σ, c.WellSorted r.vars σ → PatVal c σ r.lhs x → RuleReqFails₀ c σ r) := rfl

example (c : Semantics) (ref : StepFn) : StepIs₀ c ref =
    (∀ (x : Config c) (y : GroundTerm), y ∈ ref x.val ↔
      ∃ hy : c.sortOf y = some topCellSort, Step₀ c x ⟨y, hy⟩) := rfl

example (c : Semantics) (r : Rule) (rp : RulePres) : applies₀ c r rp =
    (let C := srtOf c topCellSort
     let vs := KoreAML.varList (r.vars.map c.sortName) rp.names
     KoreAML.existsAll C (vs.map KoreAML.Var.kore)
       (.and C [Term.kore c vs r.lhs, reqPat c C (r.req.map (Term.kore c vs))])) := rfl

example (c : Semantics) (r : Rule) : prioRuleK₀ c r =
    (let C := srtOf c topCellSort
     let vs := canonVars c r.vars
     let comps := (c.rules.filter (·.prio < r.prio)).map fun r' => applies₀ c r' (canonRulePres r')
     let right : Kore.Pattern := .and C [Term.kore c vs r.rhs, reqPat c C (r.ens.map (Term.kore c vs))]
     let rightDef : Kore.Pattern := .ceil C C right
     if comps.isEmpty then
       .rewrites C (.and C [Term.kore c vs r.lhs, reqPat c C (r.req.map (Term.kore c vs)), rightDef]) right
     else .rewrites C (.and C [Term.kore c vs r.lhs, reqPat c C (r.req.map (Term.kore c vs)),
         .not C (anyOfC C comps), rightDef]) right) := rfl

/-! ## The tie's statement definitions (C14) and the classes' directions -/

example (c : Semantics) {M : Type} (I : Interpretation KoreAML.Sym M) (e : Valuation M) (a : Kore.Axiom) :
    AtValues c I e a =
    (∀ n s, KoreAML.VarKey.evar n s ∈ (KoreAML.freeOf [] a.pattern).eraseDups →
      ∃ (v : GroundTerm) (S : Srt), srtOf c S = s ∧ c.sortOf v = some S ∧
        (den c v).interpret I e (e.evalEvar ((KoreAML.tableOf a.sortVars a.pattern).ev (.evar n s)))) := rfl

example (c : Semantics) (ad : KoreAML.AxiomDecl) (φ : KoreAML.P) : EntailsAtValues c ad φ =
    (∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M), I ⊧ᴵP Γ c →
      ∀ e, AtValues c I e ad.ax → ∀ m, φ.interpret I e m) := rfl

example (c : Semantics) {M : Type} (I : Interpretation KoreAML.Sym M) (e : Valuation M) (a : Kore.Axiom) :
    SetVarsAtValues c I e a =
    (∀ n s, KoreAML.VarKey.svar n s ∈ (KoreAML.freeOf [] a.pattern).eraseDups →
      ∀ m, e.evalSvar ((KoreAML.tableOf a.sortVars a.pattern).sv (.svar n s)) m →
        ∃ (v : GroundTerm) (S : Srt), srtOf c S = s ∧ c.sortOf v = some S ∧ (den c v).interpret I e m) := rfl

example (c : Semantics) (ad : KoreAML.AxiomDecl) (φ : KoreAML.P) : EntailsAtSetValues c ad φ =
    (∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M), I ⊧ᴵP Γ c →
      ∀ e, AtValues c I e ad.ax → SetVarsAtValues c I e ad.ax → ∀ m, φ.interpret I e m) := rfl

example {M : Type} (e : Valuation M) (a : Kore.Axiom) : SetVarsAtMostOne e a =
    (∀ n s, KoreAML.VarKey.svar n s ∈ (KoreAML.freeOf [] a.pattern).eraseDups →
      ∀ m m', e.evalSvar ((KoreAML.tableOf a.sortVars a.pattern).sv (.svar n s)) m →
        e.evalSvar ((KoreAML.tableOf a.sortVars a.pattern).sv (.svar n s)) m' → m = m') := rfl

example (h : Kore.SymbolIdent) (ss : List Kore.KSort) (ps : List Kore.Pattern) :
    symbolsOf (.app h ss ps) = h.ident.name :: symbolsOfList ps ∧
    symbolsOf (.leftAssoc h ss ps) = h.ident.name :: symbolsOfList ps ∧
    symbolsOf (.rightAssoc h ss ps) = h.ident.name :: symbolsOfList ps := ⟨rfl, rfl, rfl⟩
example (v : Kore.VarPattern) (str : String) (s s' : Kore.KSort) :
    symbolsOf (.var v) = [] ∧ symbolsOf (.string str) = [] ∧ symbolsOf (.top s) = [] ∧
    symbolsOf (.bottom s) = [] ∧ symbolsOf (.dv s' str) = [] := ⟨rfl, rfl, rfl, rfl, rfl⟩
example (s s' : Kore.KSort) (x : Kore.EVar) (X : Kore.SVar) (p : Kore.Pattern) :
    symbolsOf (.not s p) = symbolsOf p ∧ symbolsOf (.next s p) = symbolsOf p ∧
    symbolsOf (.exist s x p) = symbolsOf p ∧ symbolsOf (.forall s x p) = symbolsOf p ∧
    symbolsOf (.mu X p) = symbolsOf p ∧ symbolsOf (.nu X p) = symbolsOf p ∧
    symbolsOf (.ceil s s' p) = symbolsOf p ∧ symbolsOf (.floor s s' p) = symbolsOf p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
example (s s' : Kore.KSort) (p q : Kore.Pattern) (ps : List Kore.Pattern) :
    symbolsOf (.and s ps) = symbolsOfList ps ∧ symbolsOf (.or s ps) = symbolsOfList ps ∧
    symbolsOf (.implies s p q) = symbolsOf p ++ symbolsOf q ∧ symbolsOf (.iff s p q) = symbolsOf p ++ symbolsOf q ∧
    symbolsOf (.rewrites s p q) = symbolsOf p ++ symbolsOf q ∧
    symbolsOf (.equals s s' p q) = symbolsOf p ++ symbolsOf q ∧
    symbolsOf (.in s s' p q) = symbolsOf p ++ symbolsOf q ∧
    symbolsOfList [] = [] ∧ symbolsOfList (p :: ps) = symbolsOf p ++ symbolsOfList ps :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example (h : Kore.SymbolIdent) (ss : List Kore.KSort) (ps : List Kore.Pattern) :
    appHeadsOf (.app h ss ps) = (h.ident.name, ss) :: appHeadsOfList ps ∧
    appHeadsOf (.leftAssoc h ss ps) = (h.ident.name, ss) :: appHeadsOfList ps ∧
    appHeadsOf (.rightAssoc h ss ps) = (h.ident.name, ss) :: appHeadsOfList ps := ⟨rfl, rfl, rfl⟩
example (v : Kore.VarPattern) (str : String) (s s' : Kore.KSort) :
    appHeadsOf (.var v) = [] ∧ appHeadsOf (.string str) = [] ∧ appHeadsOf (.top s) = [] ∧
    appHeadsOf (.bottom s) = [] ∧ appHeadsOf (.dv s' str) = [] := ⟨rfl, rfl, rfl, rfl, rfl⟩
example (s s' : Kore.KSort) (x : Kore.EVar) (X : Kore.SVar) (p : Kore.Pattern) :
    appHeadsOf (.not s p) = appHeadsOf p ∧ appHeadsOf (.next s p) = appHeadsOf p ∧
    appHeadsOf (.exist s x p) = appHeadsOf p ∧ appHeadsOf (.forall s x p) = appHeadsOf p ∧
    appHeadsOf (.mu X p) = appHeadsOf p ∧ appHeadsOf (.nu X p) = appHeadsOf p ∧
    appHeadsOf (.ceil s s' p) = appHeadsOf p ∧ appHeadsOf (.floor s s' p) = appHeadsOf p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
example (s s' : Kore.KSort) (p q : Kore.Pattern) (ps : List Kore.Pattern) :
    appHeadsOf (.and s ps) = appHeadsOfList ps ∧ appHeadsOf (.or s ps) = appHeadsOfList ps ∧
    appHeadsOf (.implies s p q) = appHeadsOf p ++ appHeadsOf q ∧
    appHeadsOf (.iff s p q) = appHeadsOf p ++ appHeadsOf q ∧
    appHeadsOf (.rewrites s p q) = appHeadsOf p ++ appHeadsOf q ∧
    appHeadsOf (.equals s s' p q) = appHeadsOf p ++ appHeadsOf q ∧
    appHeadsOf (.in s s' p q) = appHeadsOf p ++ appHeadsOf q ∧
    appHeadsOfList [] = [] ∧ appHeadsOfList (p :: ps) = appHeadsOf p ++ appHeadsOfList ps :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example (c : Semantics) (f : Sym) : gammaHead c f =
    match instDecode? (c.symName f) with
    | some (h, xs) => (h, xs.map KoreAML.srt)
    | none => (c.symName f, []) := rfl
example (c : Semantics) : gammaHeads c =
    (kernelSyms c).map (fun k => gammaHead c k.name) ++
      c.subsorts.map fun (a, b) => ("inj", [KoreAML.srt (c.sortName a), KoreAML.srt (c.sortName b)]) := rfl
example (c : Semantics) (h : String × List Kore.KSort) :
    gammaHasHead c h = (gammaHeads c).any fun g => decide (g = h) := rfl

example (s : Srt) : regSrtK s = KoreAML.srt (regSortNames.getD s "") := rfl

example (k : Kore.Definition) (it : KoreAML.Item) : surplusItem k it =
    (let N := Parse.namesOf k
     (List.range nRegSorts).any (fun s =>
      let n := "Sort" ++ N.sortNameOf s
      !(k.sortDecls.any fun sd => sd.name == n && sd.params.isEmpty) &&
        it.pat == (KoreAML.sortConstantItem ⟨n, [], false⟩).pat) ||
    hookSigs.any (fun h =>
      let n := registrySpelling N.syms (regSymNames.getD h.name "")
      !(k.symbolDecls.any fun sd => sd.name == n && sd.params.isEmpty) &&
        it.pat == (KoreAML.arityItem ⟨n, [], h.args.map (fun s => KoreAML.srt (N.sortNameOf s)),
          KoreAML.srt (N.sortNameOf h.result), false, []⟩).pat)) := rfl

section AttrsAgreePins
open AttrsAgree

example (k : Kore.Definition) (d : Definition) : attrsAgree k d =
    (ctors k d.sem && fns k d.sem && hooks k d.sem && colls k d.sem && prios k d) := rfl

example (as : List Kore.AppPattern) (a : String) : strArg as a =
    ((as.find? (·.head.ident.name == a)).bind fun p => match p.args with
      | [.string s] => some s
      | _ => none) := rfl

example (as : List Kore.AppPattern) (a : String) : symArg as a =
    ((as.find? (·.head.ident.name == a)).bind fun p => match p.args with
      | [.app h _ []] => some h.ident.name
      | _ => none) := rfl

example (as : List Kore.AppPattern) (a : String) : has as a = as.any (·.head.ident.name == a) := rfl

example (k : Kore.Definition) : symDecls k =
    (k.modules.flatMap fun m => m.sentences.filterMap fun
      | .symbol s => some (s.symbol.ident.ident.name, s.attributes)
      | .hookedSymbol s => some (s.symbol.ident.ident.name, s.attributes)
      | _ => none) := rfl

example (k : Kore.Definition) : AttrsAgree.sortDecls k =
    (k.modules.flatMap fun m => m.sentences.filterMap fun
      | .sort s => some (s.sort.ident.name, s.attributes)
      | .hookedSort s => some (s.sort.ident.name, s.attributes)
      | _ => none) := rfl

example (s : String) : digitsNat s =
    (let cs := s.toList
     if cs.isEmpty || !cs.all Char.isDigit then none
     else some (cs.foldl (fun a ch => a * 10 + (ch.toNat - 48)) 0)) := rfl

example (as : List Kore.AppPattern) (h : (Spec.numOf as).cands.isSome) :
    prioOf as = (Spec.numOf as).least := by
  cases hn : Spec.numOf as <;> simp_all [prioOf, Spec.Num.cands]

-- The tie reads a lone numeric string argument even on a sort-parameterized mark.
example : let as := [{ (KoreAML.attrStr "priority" "40") with sorts := [KoreAML.srt "Int"] }]
    prioOf as = 40 ∧ (Spec.numOf as).least = 50 := by decide

example (s s' s'' : Kore.KSort) (prem rhs : Kore.Pattern) (h : Kore.SymbolIdent) (ss : List Kore.KSort)
    (ps : List Kore.Pattern) :
    eqnHead (.implies s prem (.equals s' s'' (.app h ss ps) rhs)) = some h.ident.name ∧
    eqnHead (.equals s' s'' (.app h ss ps) rhs) = some h.ident.name ∧
    eqnHead (.rewrites s prem rhs) = none ∧ eqnHead (.and s ps) = none := ⟨rfl, rfl, rfl, rfl⟩

example (s : Kore.KSort) (p q : Kore.Pattern) :
    isRewrite (.rewrites s p q) = true ∧ isRewrite (.implies s p q) = false ∧ isRewrite (.equals s s p q) = false :=
  ⟨rfl, rfl, rfl⟩

example (a : Kore.Axiom) : isLaw a =
    ((has a.attributes "assoc" || has a.attributes "comm" || has a.attributes "unit" || has a.attributes "idem") &&
      !has a.attributes "owise" && !has a.attributes "priority" &&
    match a.pattern with
    | .equals _ _ (.app _ _ _) _ => true
    | _ => false) := rfl

example (s : Kore.KSort) : instSortName s =
    match s with
    | .ctor h [] =>
      let l := h.ident.name.toList
      if l.take 4 == ['S', 'o', 'r', 't'] then some (String.ofList (l.drop 4)) else none
    | _ => none := rfl

example (h : Kore.SymbolIdent) (ss : List Kore.KSort) : instHeadName h ss =
    (ss.mapM instSortName).map (fun xs => h.ident.name ++ "{" ++ ",".intercalate xs ++ "}") := rfl

example (s s' s'' : Kore.KSort) (prem rhs : Kore.Pattern) (h : Kore.SymbolIdent) (ss : List Kore.KSort)
    (ps : List Kore.Pattern) (n : String) :
    let m := h.ident.name == n || (match ss with | [] => false | _ => instHeadName h ss == some n)
    eqnHeadIs n (.implies s prem (.equals s' s'' (.app h ss ps) rhs)) = m ∧
    eqnHeadIs n (.equals s' s'' (.app h ss ps) rhs) = m ∧
    eqnHeadIs n (.rewrites s prem rhs) = false ∧ eqnHeadIs n (.and s ps) = false := ⟨rfl, rfl, rfl, rfl⟩

example (k : Kore.Definition) (n : String) : eqnsOf k n =
    (k.axiomDecls.map (·.ax)).filter (fun a =>
      eqnHeadIs n a.pattern && !isLaw a && !has a.attributes "simplification") := rfl

example (k : Kore.Definition) : paramSymDecls k =
    (k.modules.flatMap fun m => m.sentences.filterMap fun
      | .symbol s => if s.symbol.sortVars.isEmpty then none else some (s.symbol.ident.ident.name, s.attributes)
      | .hookedSymbol s => if s.symbol.sortVars.isEmpty then none else some (s.symbol.ident.ident.name, s.attributes)
      | _ => none) := rfl

example (m : String) : instBase m =
    (let l := m.toList
     if l.getLast? == some '}' then some (String.ofList (l.takeWhile (· != '{'))) else none) := rfl

example (k : Kore.Definition) (c : Semantics) : instDecls k c =
    (match paramSymDecls k with
     | [] => []
     | ps => c.symNames.filterMap fun m =>
         (instBase m).bind fun f => (ps.find? (·.1 == f)).map fun p => (m, p.2)) := rfl

example (k : Kore.Definition) (c : Semantics) : symDeclsAt k c = symDecls k ++ instDecls k c := rfl

example (k : Kore.Definition) (c : Semantics) : ctors k c =
    ((symDeclsAt k c).all fun (n, as) => has as "constructor" == c.ctorSigs.any (c.symName ·.name == n)) := rfl

example (k : Kore.Definition) (c : Semantics) : fns k c =
    ((symDeclsAt k c).all fun (n, as) =>
      let fn := has as "function" && !has as "hook"
      let isFn := c.allFns.any (c.symName ·.label == n)
      let own := (c.ctorSigs ++ c.params.map (·.sig) ++ c.ovlSigs).any (c.symName ·.name == n)
      let par := !(c.ctorSigs ++ c.ovlSigs).any (c.symName ·.name == n) &&
        (c.params.all fun p => c.symName p.sig.name != n || (p.impl.isNone && !p.raw)) && (eqnsOf k n).isEmpty
      (!isFn || (has as "function" && (!has as "hook" || (strArg as "hook").any (regHookOf · == none)))) &&
        (!(fn && own) || isFn || par)) := rfl

example (g : CtorSig) : libFn g = !regHookNames.any (·.1 == g.name) := rfl

example (k : Kore.Definition) (c : Semantics) : hooks k c =
    ((symDeclsAt k c).all (fun (n, as) =>
      let plain := k.symbolDecls.any fun sd => sd.name == n && sd.params.isEmpty
      match strArg as "hook" with
      | some h =>
        (hookSigs.all fun g => c.symName g.name != n || regHookOf h == some g.name || !plain) &&
        (c.params.all fun p => c.symName p.sig.name != n || p.impl == regHookOf h)
      | none =>
        (hookSigs.all fun g => c.symName g.name != n || (libFn g && has as "function") || !plain) &&
        c.params.all fun p => c.symName p.sig.name != n ||
          (p.impl.isNone && (p.raw != has as "function") && (eqnsOf k n).isEmpty))) := rfl

example (k : Kore.Definition) (c : Semantics) : colls k c =
    (let declared := (AttrsAgree.sortDecls k).filterMap fun (n, as) =>
       match symArg as "unit", symArg as "element", symArg as "concat" with
       | some u, some e, some cc => some (n, u, e, cc)
       | _, _, _ => none
     let own := fun (cs : CollSig) =>
       ("Sort" ++ c.sortName cs.sort, c.symName cs.unit, c.symName cs.elem, c.symName cs.concat)
     declared.all (fun x => c.allColls.any fun cs => own cs == x) &&
       c.colls.all fun cs => declared.contains (own cs)) := rfl

example (as : List Kore.AppPattern) : uidOf as = strArg as "UNIQUE'Unds'ID" := rfl

example (k : Kore.Definition) (u : String) : rewritePrioOf k u =
    ((k.axiomDecls.map (·.ax)).find? fun a => isRewrite a.pattern && uidOf a.attributes == some u).map
      fun a => (Spec.numOf a.attributes).least := rfl

example (k : Kore.Definition) (d : Definition) : prios k d =
    (let c := d.sem
     let axs := k.axiomDecls.map (·.ax)
     d.pres.rules.length == c.rules.length &&
     ((c.rules.zip d.pres.rules).all fun (r, rp) => rewritePrioOf k rp.info.uid == some r.prio) &&
     ((axs.filter (isRewrite ·.pattern)).all fun a => d.pres.rules.any fun rp => uidOf a.attributes == some rp.info.uid) &&
     c.allFns.all fun f =>
       ((eqnsOf k (c.symName f.label)).map (prioOf ·.attributes)).isPerm (f.clauses.map (·.prio))) := rfl

end AttrsAgreePins

/-! `AttrsAgree.totals` (KcoreSpec/TieTotals.lean), the `total` flag against the text, a check of its
own beside `attrsAgree`, which does not read `Fn.total`. -/
section TotalsAgreePins
open AttrsAgree

example (p : Kore.Pattern) : fnlHead p =
    (match p with
      | .exist _ _ (.equals _ _ (.var _) (.app h [] _)) => some h.ident.name
      | _ => none) := rfl

example (s s' s'' t : Kore.KSort) (x : Kore.EVar) (v : Kore.VarPattern) (h : Kore.SymbolIdent)
    (ss : List Kore.KSort) (ps : List Kore.Pattern) :
    fnlHead (.exist s x (.equals s' s'' (.var v) (.app h [] ps))) = some h.ident.name ∧
    fnlHead (.exist s x (.equals s' s'' (.var v) (.app h (t :: ss) ps))) = none ∧
    fnlHead (.exist s x (.equals s' s'' (.app h [] ps) (.var v))) = none ∧
    fnlHead (.equals s' s'' (.var v) (.app h [] ps)) = none := ⟨rfl, rfl, rfl, rfl⟩

example (k : Kore.Definition) (c : Semantics) : totals k c =
    (let hs := (k.axiomDecls.map (·.ax)).filterMap (fnlHead ·.pattern)
     let ds := symDeclsAt k c
     c.fns.all fun f =>
       f.total == (hs.contains (c.symName f.label) ||
         ds.any fun (m, as) => m == c.symName f.label && (has as "total" || has as "functional"))) := rfl

end TotalsAgreePins

example : tieClasses =
    [("function equation", .equal), ("rewrite rule", .weaker), ("priority equation", .weaker),
     ("constructor functional", .entailed), ("subsort", .entailed), ("injectivity", .entailed),
     ("distinctness", .entailed), ("no junk", .entailed), ("function functional", .hypothesis),
     ("hooked functional", .atValues), ("collection law", .atValues), ("library", .atValues),
     ("set idempotence", .refuted), ("set-variable lemma", .refuted), ("function law", .hypothesis),
     ("open generator law", .equal), ("open generator functional", .hypothesis),
     ("parameter functional", .hypothesis), ("parameter lemma", .hypothesis), ("user lemma", .entailed), ("user lemma at values", .atValues),
     ("no direction", .none)] := rfl

/-- The directions, by their constructors: seven, in this order. -/
example : (TieDir.equal.ctorIdx, TieDir.entailed.ctorIdx, TieDir.weaker.ctorIdx, TieDir.atValues.ctorIdx,
    TieDir.hypothesis.ctorIdx, TieDir.refuted.ctorIdx, TieDir.none.ctorIdx) = (0, 1, 2, 3, 4, 5, 6) := rfl
example (d : TieDir) : d.ctorIdx < 7 := by cases d <;> decide

/-- The theory and the translation of a text the tie compares (`Γ`, `KoreAML.trAxiom`,
`KoreAML.Theory.ofDefinition`, `KoreAML.instItem`), the tie at values over `Γc`, the classes of an
account with an overload axiom (`tieClassesOvl`, by its text and as the list it is), and what the
classes owe on the interpretation (`ParamsTotal`, `OvlFnTotal`, `OvlFnInj`, `OvlFnDist`; `OpenTotal`
and `FnLaws` are restated with `FnHyp` above). -/
example (c : Semantics) : Γ c = (ΓSig c ∪ ΓCons c ∪ ΓDomains c ∪ ΓColls c ∪ ΓFns c ∪ ΓRules c ∪ ΓFallback c) := rfl

example (c : Semantics) (ad : KoreAML.AxiomDecl) (φ : KoreAML.P) : EntailsAtValuesΓc c ad φ =
    (∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M), I ⊧ᴵP Γc c →
      ∀ e, AtValues c I e ad.ax → ∀ m, φ.interpret I e m) := rfl

example : tieClassesOvl =
    tieClasses.filter (·.1 != "no direction") ++ [("overload equation", .entailed), ("no direction", .none)] := rfl
example : tieClassesOvl =
    [("function equation", .equal), ("rewrite rule", .weaker), ("priority equation", .weaker),
     ("constructor functional", .entailed), ("subsort", .entailed), ("injectivity", .entailed),
     ("distinctness", .entailed), ("no junk", .entailed), ("function functional", .hypothesis),
     ("hooked functional", .atValues), ("collection law", .atValues), ("library", .atValues),
     ("set idempotence", .refuted), ("set-variable lemma", .refuted), ("function law", .hypothesis),
     ("open generator law", .equal), ("open generator functional", .hypothesis),
     ("parameter functional", .hypothesis), ("parameter lemma", .hypothesis), ("user lemma", .entailed), ("user lemma at values", .atValues),
     ("overload equation", .entailed), ("no direction", .none)] := by decide

example (c : Semantics) (tp : List Sym) (H : HookParams) : ParamsTotal c tp H =
    (∀ k ∈ c.params, k.impl = none → k.sig.name ∈ tp → ∀ vs, c.sortsOf vs = some k.sig.args →
      ∃ v, H.app k.sig.name vs = some v ∧ c.sortOf v = some k.sig.result) := rfl

example (c : Semantics) (o : OvlSig) : OvlFnTotal c o =
    (∀ vs kg, c.sortsOf vs = some o.sig.args → c.fnCover o.sig.name vs = some kg →
      ∃ v, Eval c kg.name (stripAll kg.args o.sig.args vs) (some v)) := rfl
example (c : Semantics) (o : OvlSig) : OvlFnInj c o =
    (∀ us vs v, c.sortsOf us = some o.sig.args → c.sortsOf vs = some o.sig.args →
      OvlFnRes c o us (some v) → OvlFnRes c o vs (some v) → us = vs) := rfl
example (c : Semantics) (o : OvlSig) (k : CtorSig) : OvlFnDist c o k =
    (∀ us ws, c.sortsOf us = some o.sig.args → c.sortsOf ws = some k.args →
      ¬ OvlFnRes c o us (some (.ctor k.name ws))) := rfl

/-! The conditions on the interpretation that C14 part 2 (amended 2026-11-21) puts in place of
"for every H" for a sentence whose truth reads the interpretation at a silent point:
`Semantics.silentTotal` (KcoreSpec/ParamsTotal.lean) and `Semantics.libAdmitted`
(KcoreSpec/LibAdmitted.lean), with the declarations they are made of. They are not in the cone
(kcore/core-manifest.toml, [tree].left_out); a body asking more of H would make the statements
taken under them say less with every file green, which these restatements exclude. -/
section LibAdmittedPins

example : totalSilentKeys =
    [bytes2Int, int2Bytes, floatIsInfinite,
     floatFloor, floatCeil, floatTrunc, stringCountAll, stringReplaceAll] := rfl

example (c : Semantics) : c.silentTotal =
    (∀ k ∈ hookSigs, k.name ∈ totalSilentKeys → ∀ vs, c.sortsOf vs = some k.args →
      hook k.name vs = some none → silent k.name vs = true → (c.fallback k.name vs).isSome = true) := rfl

example : libRootFloat = 235 := rfl
example : regSymNames[libRootFloat]? =
    some "LblrootFloat'LParUndsCommUndsRParUnds'FLOAT'Unds'Float'Unds'Float'Unds'Int" := libRootFloat_name

example (c : Semantics) (f : Sym) (vs : List GroundTerm) : c.hv f vs = (c.hookRes f vs).join := rfl

example (c : Semantics) (F : GroundTerm) : c.rootAt2 F =
    (c.hooks.app libRootFloat [F, int 2]).filter fun v => c.sortOf v == some Srt.float := rfl

example (c : Semantics) : c.isInfiniteEq =
    (∀ F, c.sortOf F = some Srt.float → hook floatIsInfinite [F] = some none →
      c.hv floatIsInfinite [F] =
        (c.hv floatPrecision [F]).bind fun p => (c.hv floatExponentBits [F]).bind fun e =>
        (c.hv floatMaxValue [p, e]).bind fun m => (c.hv floatGt [F, m]).bind fun g =>
        (c.hv floatNeg [m]).bind fun m' => (c.hv floatLt [F, m']).bind fun l => c.hv boolOr [g, l]) := rfl

example (c : Semantics) : c.rfindCharEq =
    (∀ s1 s2 i, c.sortsOf [s1, s2, i] = some [Srt.string, Srt.string, Srt.int] →
      c.hv stringNe [s2, strV []] = some (bool true) → hook stringRfindChar [s1, s2, i] = some none →
      c.hv stringRfindChar [s1, s2, i] =
        (c.hv stringSubstr [s2, int 0, int 1]).bind fun h => (c.hv stringLength [s2]).bind fun n =>
        (c.hv stringSubstr [s2, int 1, n]).bind fun t =>
        (c.hv stringRfind [s1, h, i]).bind fun a => (c.hv stringRfindChar [s1, t, i]).bind fun b =>
        c.hv intMax [a, b]) := rfl

example (c : Semantics) : c.findCharEq =
    (∀ s1 s2 i, c.sortsOf [s1, s2, i] = some [Srt.string, Srt.string, Srt.int] →
      c.hv stringNe [s2, strV []] = some (bool true) → hook stringFindChar [s1, s2, i] = some none →
      c.hv stringFindChar [s1, s2, i] =
        (c.hv stringSubstr [s2, int 0, int 1]).bind fun h => (c.hv stringLength [s2]).bind fun n =>
        (c.hv stringSubstr [s2, int 1, n]).bind fun t =>
        (c.hv stringFind [s1, h, i]).bind fun a => (c.hv stringFindChar [s1, t, i]).bind fun b =>
        (c.hv intEq [a, int (-1)]).bind fun ea => (c.hv intEq [b, int (-1)]).bind fun eb =>
        (c.hv intMin [a, b]).bind fun m => (c.hv kIte [eb, a, m]).bind fun r => c.hv kIte [ea, b, r]) := rfl

example (c : Semantics) : c.sqrtFloatEq =
    (∀ F, c.sortOf F = some Srt.float → c.rootAt2 F = c.hv floatSqrt [F]) := rfl

example (c : Semantics) : c.replaceAllEq =
    (∀ s n r, c.sortsOf [s, n, r] = some [Srt.string, Srt.string, Srt.string] →
      hook stringReplaceAll [s, n, r] = some none →
      c.hv stringReplaceAll [s, n, r] =
        (c.hv stringCountAll [s, n]).bind fun k => c.hv stringReplace [s, n, r, k]) := rfl

example (c : Semantics) : c.rangeMapAssocEq =
    (∀ m n p, c.sortsOf [m, n, p] = some [Srt.rangeMap, Srt.rangeMap, Srt.rangeMap] →
      ((c.hv rmConcat [m, n]).bind fun x => c.hv rmConcat [x, p]) =
        ((c.hv rmConcat [n, p]).bind fun y => c.hv rmConcat [m, y])) := rfl

example (c : Semantics) : c.libAdmitted =
    (c.silentTotal ∧ c.isInfiniteEq ∧ c.rfindCharEq ∧ c.findCharEq ∧ c.sqrtFloatEq ∧
      c.replaceAllEq ∧ c.rangeMapAssocEq ∧ c.max11Zero ∧ c.mixedFloatValue) := rfl

end LibAdmittedPins

section TranslatePins
open KoreAML

example (decls : List SymbolDecl) (aliases : List String) (ad : AxiomDecl) : trAxiom decls aliases ad =
    (let a := ad.ax
     let t : VarTable := tableOf a.sortVars a.pattern
     let free := (a.sortVars.map sortVarKey ++ freeOf [] a.pattern).eraseDups
     let ws := free.map (guardOf t)
     let top := match KoreAML.sortOf decls a.pattern with
       | some s => inhOf (trSort t s)
       | none => sym (.untranslated "sort of the axiom")
     let attrs := attrNames a.attributes |>.filter (fun n =>
       !(n.startsWith "org'Stop'kframework" || n == "UNIQUE'Unds'ID"))
     { label := s!"axiom {ad.index} ({ad.module}){if attrs.isEmpty then "" else s!" {attrs}"}"
       rule := "T-axiom"
       names := t.map VarKey.name
       pat := conjList ws ⇒ (tr ⟨t, aliases⟩ a.pattern ≡ top) }) := rfl

example (d : Kore.Definition) : Theory.ofDefinition d =
    (let sorts := d.sortDecls
     let syms := d.symbolDecls
     let aliases := d.aliasNames
     let axs := d.axiomDecls
     let nextSorts := (axs.flatMap fun ad => (nextSortsOf ad.ax.pattern).map (ad.ax.sortVars, ·))
       |>.foldl (fun acc x => if acc.any (fun y => decide (y.2 = x.2)) then acc else acc ++ [x]) []
     let lits := (axs.flatMap fun ad => dvLitsOf ad.ax.pattern).eraseDups
     { signature :=
         [definednessItem]
         ++ sorts.map sortConstantItem
         ++ sorts.map nonemptyItem
         ++ [sortsItem sorts]
         ++ syms.map arityItem
         ++ [ceilArityItem, ceilDefItem]
         ++ nextSorts.map (fun (vs, s) => nextArityItem vs s)
         ++ lits.map dvArityItem
       axioms := axs.map (trAxiom syms aliases) }) := rfl

example (k : Kore.Definition) (it : Item) : instItem k it =
    k.symbolDecls.any fun sd => !sd.params.isEmpty &&
      match instSortsOf sd.params.length it.pat with
      | some ss => ss.length == sd.params.length &&
          ss.all (fun s => k.sortDecls.any fun d => d.name == s && d.params.isEmpty) &&
          instOKB ss.length (arityBody sd) && it.pat == instSubst (ss.map sortSym) (arityBody sd)
      | none => false := rfl

end TranslatePins

/-! ## The registry family at detached names (C14): the theory without the premises that name
them, the two statements that removing them changes nothing, and the decided check the names pass -/

example (c : Semantics) : c.clausesPreTop = c.fns.all (fun f => f.clauses.all fun cl => cl.pre.isTop) :=
  rfl

example (c : Semantics) (D : KoreAML.Sym → Prop) (φ : KoreAML.P) : Γown c D φ =
    ((Γc c ∪ Γstep c) φ ∧ ∀ σ ∈ psyms φ, ¬ D σ) := rfl

example (c : Semantics) (D : KoreAML.Sym → Prop) : Detached c D =
    ((∀ σ, D σ → (∃ s, s < nRegSorts ∧ σ = .sort ("Sort" ++ c.sortName s)) ∨
                 (∃ k ∈ hookSigs, σ = .symbol (c.symName k.name))) ∧
     (∀ k ∈ builtinColls, D (.sort ("Sort" ++ c.sortName k.sort)) → collAxioms c k = []) ∧
     ∀ φ, (Γc c ∪ Γstep c) φ → (∃ σ ∈ psyms φ, D σ) → RegistryItem c D φ) := rfl

example (c : Semantics) (D : KoreAML.Sym → Prop) : RegistryConservative c D =
    ∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M), (I ⊧ᴵP Γown c D) →
      ∃ (M' : Type) (_ : Inhabited M') (I' : Interpretation KoreAML.Sym M') (ι : M → M'),
        Function.Injective ι ∧ (I' ⊧ᴵP (Γc c ∪ Γstep c)) ∧
        (∀ σ, ¬ D σ → ∀ m, ι m ∈ I'.evalSymb σ ↔ m ∈ I.evalSymb σ) ∧
        (∀ a b m, ι m ∈ I'.evalApp (ι a) (ι b) ↔ m ∈ I.evalApp a b) := rfl

example (c : Semantics) (D : KoreAML.Sym → Prop) : ExactOwn c D = ∀ x y : Config c,
    Step c x y ↔ ∃ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M),
      (I ⊧ᴵP Γown c D) ∧ ¬ (I ⊧ᴵ (den c x.val ⇒ ∼ KoreAML.sNext (den c y.val))) := rfl

example (c : Semantics) (ss : List Srt) (ks : List Sym) (σ : KoreAML.Sym) : DetachedB.names c ss ks σ =
    ((∃ s ∈ ss, σ = .sort ("Sort" ++ c.sortName s)) ∨ (∃ k ∈ ks, σ = .symbol (c.symName k))) := rfl

example (c : Semantics) (ss : List Srt) (ks : List Sym) : detachedB c ss ks =
    (DetachedB.sortsB c ss ks && ks.all (fun k => hookSigs.any (·.name == k)) &&
      builtinColls.all (fun k => DetachedB.sOK c ss ks k.sort || (collAxioms c k).isEmpty) &&
      DetachedB.listsB c ss ks && DetachedB.valuesB c ss ks && DetachedB.graphsB c ss ks) := rfl

/-- The registry family and the symbols of a pattern, which `Detached` reads, and the checks
`detachedB` is made of. -/
example (c : Semantics) (D : KoreAML.Sym → Prop) (φ : KoreAML.P) : RegistryItem c D φ =
    (let Ds : Srt → Prop := fun s => s < nRegSorts ∧ D (.sort ("Sort" ++ c.sortName s))
     let Dk : CtorSig → Prop := fun k => k ∈ hookSigs ∧ D (.symbol (c.symName k.name))
     (∃ s, Ds s ∧ φ = (KoreAML.sortConstantItem (sortDeclOf c s)).pat) ∨
     (∃ k, Dk k ∧ φ = (symArityItem c k).pat) ∨
     (∃ (k : CtorSig) (vs : List GroundTerm) (r : Option GroundTerm),
         Dk k ∧ c.sortsOf vs = some k.args ∧ hook k.name vs = some r ∧
         (r = none → silent k.name vs = false) ∧
         φ = (KoreAML.den (symApp c k.name (GroundTerm.koreList c vs)) ≡ (match r with
           | some v => den c v
           | none => ⊥))) ∨
     (∃ (k : CtorSig) (vs : List GroundTerm),
         Dk k ∧ c.sortsOf vs = some k.args ∧ hook k.name vs = some none ∧ silent k.name vs = true ∧
         φ = (KoreAML.den (symApp c k.name (GroundTerm.koreList c vs)) ≡ (match c.fallback k.name vs with
           | some v => den c v
           | none => ⊥))) ∨
     (∃ (v : GroundTerm) (s : Srt), Ds s ∧ c.sortOf v = some s ∧
         φ = KoreAML.sExists ⟨1⟩ (sortP (c.sortName s)) (den c v ≡ .evar ⟨1⟩)) ∨
     (∃ (v w : GroundTerm) (s : Srt), Ds s ∧ (distinctSorts c).contains s = true ∧
         c.sortOf v = some s ∧ c.sortOf w = some s ∧ GroundTerm.cmp v w ≠ .eq ∧
         φ = ∼(den c v ⋀ den c w)) ∨
     (∃ k ∈ builtinColls, Ds k.sort ∧ (φ = collNoJunk c k ∨ φ ∈ collAxioms c k))) := rfl

example (x : EVar) (X : SVar) (σ : KoreAML.Sym) (φ ψ : KoreAML.P) :
    psyms (.evar x) = [] ∧ psyms (.svar X) = [] ∧ psyms .bottom = [] ∧ psyms (.symbol σ) = [σ] ∧
    psyms (.application φ ψ) = psyms φ ++ psyms ψ ∧ psyms (.implication φ ψ) = psyms φ ++ psyms ψ ∧
    psyms (.existential x φ) = psyms φ ∧ psyms (.mu X φ) = psyms φ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

section DetachedBPins
open DetachedB
variable (c : Semantics) (ss : List Srt) (ks : List Sym)

example (σ : KoreAML.Sym) : isName c ss ks σ =
    match σ with
    | .sort n => ss.any fun s => "Sort" ++ c.sortName s == n
    | .symbol n => ks.any fun k => c.symName k == n
    | _ => false := rfl
example (φ : KoreAML.P) : clean c ss ks φ = (psyms φ).all fun σ => !isName c ss ks σ := rfl
example (s : Srt) : sOK c ss ks s = !isName c ss ks (.sort ("Sort" ++ c.sortName s)) := rfl
example (f : Sym) : kOK c ss ks f = !isName c ss ks (.symbol (c.symName f)) := rfl
example (f : Sym) : appOK c ss ks f =
    match instDecode? (c.symName f) with
    | some (h, xs) => !isName c ss ks (.symbol h) && xs.all fun x => !isName c ss ks (.sort ("Sort" ++ x))
    | none => kOK c ss ks f := rfl
example : valuesB c ss ks =
    ((c.ctorSigs ++ c.ovlSigs ++ c.params.map (·.sig)).all (fun k => kOK c ss ks k.name && k.args.all (sOK c ss ks)) &&
    c.subsorts.all (fun p => sOK c ss ks p.1 && sOK c ss ks p.2) &&
    c.allColls.all (fun k => !sOK c ss ks k.sort ||
      (kOK c ss ks k.unit && kOK c ss ks k.elem && kOK c ss ks k.concat && sOK c ss ks k.key &&
        k.val.all (sOK c ss ks))) &&
    !isName c ss ks (.symbol "inj")) := rfl
example : graphsB c ss ks =
    (hookSigs.all (fun k => !kOK c ss ks k.name ||
      (appOK c ss ks k.name && (k.result :: k.args).all (sOK c ss ks))) &&
    c.params.all (fun k => appOK c ss ks k.sig.name && (k.sig.result :: k.sig.args).all (sOK c ss ks)) &&
    c.allFns.all (fun f => appOK c ss ks f.label && (f.result :: f.args).all (sOK c ss ks))) := rfl
example : sortsB c ss ks =
    (ss.all (fun s => decide (s < nRegSorts)) &&
    (kernelSorts c).all (fun s => sOK c ss ks s || ss.contains s) &&
    !isName c ss ks (.sort ("Sort" ++ ""))) := rfl
example (φ : KoreAML.P) : regSig c ss ks φ =
    (ss.any (fun s => φ == (KoreAML.sortConstantItem (sortDeclOf c s)).pat) ||
    hookSigs.any (fun h => ks.contains h.name && φ == (symArityItem c h).pat)) := rfl
example : listsB c ss ks =
    ((sigItems c).all (fun it => clean c ss ks it.pat || regSig c ss ks it.pat) &&
    (consItemsK c ++ fnItems c ++ ruleItems c ++ [stepClosureItem c]).all (fun it => clean c ss ks it.pat) &&
    c.allColls.all (fun k =>
      if builtinColls.contains k && ss.contains k.sort then (collAxioms c k).isEmpty
      else clean c ss ks (collNoJunk c k) && (collAxioms c k).all (clean c ss ks)) &&
    clean c ss ks (boolClosed c)) := rfl

end DetachedBPins

/-! ## The rows' statements: `kore.k`'s step function (C10 part 2) and what the consumer's claim
statement is built from (C9 part 5; the statement itself, about ref-kimp's semantics, is pinned in
test/PinsKimp.lean) -/

/-- `KK.Sig`: its seven fields, in order, with their types. -/
example : (K : Semantics) → (succs : Sym) → (emb : KK.T → GroundTerm) → (embD : KK.D → GroundTerm) →
    (embSt : KK.St → GroundTerm) → (enc : GroundTerm → KK.T) → (encDef : Semantics → Option KK.D) →
    KK.Sig := @KK.Sig.mk
example (S : KK.Sig) : S = ⟨S.K, S.succs, S.emb, S.embD, S.embSt, S.enc, S.encDef⟩ := rfl

/-- `KK.St`: `stuck` and `next L`, nothing else. -/
example (s : KK.St) : s = .stuck ∨ ∃ L, s = .next L := by
  cases s with
  | stuck => exact .inl rfl
  | next L => exact .inr ⟨L, rfl⟩

example (d : Semantics) : KK.d₀ d = d.withHooks HookParams.none := rfl
example (S : KK.Sig) : KK.K₀ S = S.K.withHooks HookParams.none := rfl
example (S : KK.Sig) (E : KK.D) (x : GroundTerm) (r : Option GroundTerm) :
    KK.SuccsAt S E x r = Eval (S.K.withHooks HookParams.none) S.succs [S.embD E, S.emb (S.enc x)] r := rfl

example (S : KK.Sig) : KK.SuccsSound S =
    ∀ {d : Semantics} {E : KK.D}, CExec.execReady d = true → S.encDef d = some E →
      ∀ (x : Config (d.withHooks HookParams.none)) {L : List KK.T},
        KK.SuccsAt S E x.val (some (S.embSt (.next L))) → ∀ {y' : KK.T}, y' ∈ L →
        ∃ y : Config (d.withHooks HookParams.none), S.enc y.val = y' ∧ Step (d.withHooks HookParams.none) x y :=
  rfl

example (S : KK.Sig) : KK.SuccsStuck S =
    ∀ {d : Semantics} {E : KK.D}, CExec.execReady d = true → S.encDef d = some E →
      ∀ (x : Config (d.withHooks HookParams.none)), KK.SuccsAt S E x.val (some (S.embSt .stuck)) →
        ∀ r ∈ d.rules, NotApplies (d.withHooks HookParams.none) r x.val := rfl

example (S : KK.Sig) : KK.SuccsComplete S =
    ∀ {d : Semantics} {E : KK.D}, CExec.execReady d = true → CoherentAll (d.withHooks HookParams.none) →
      S.encDef d = some E → ∀ {x y : Config (d.withHooks HookParams.none)} {s : GroundTerm},
        KK.SuccsAt S E x.val (some s) → Step (d.withHooks HookParams.none) x y →
        ∃ L, s = S.embSt (.next L) ∧ S.enc y.val ∈ L := rfl

/-- `KK.encodable`, which definitions the three statements apply to (`KK.encDef d` is `some` exactly
where it holds, `KK.encDef_isSome`, pinned in test/PinsKk.lean): its eleven conditions, each a
cone declaration through it. -/
example (d : Semantics) : KK.encodable d = (KK.ovlsOK d && KK.paramsOK d && KK.appsOK d && KK.headsOK d &&
    KK.litsOK d && KK.subsortsOK d && KK.colPatsOK d && KK.asOK d && KK.ensOK d && KK.shapesOK d &&
    KK.collFormOK d) := rfl

/-- `CoherentAll`, the hypothesis of `SuccsComplete`. -/
example (c : Semantics) : CoherentAll c =
    ∀ f fn, c.lookupFn f = some fn → ∀ cl ∈ fn.clauses, ∀ cl' ∈ fn.clauses,
      (cl.prio = cl'.prio ∨ (cl.aside = true ∧ cl.prio < cl'.prio) ∨
        (cl'.aside = true ∧ cl'.prio < cl.prio)) →
      Coherent c cl cl' := rfl

/-- The all-path claims the consumer's statement is made of: `Progress`, `CPath` by its two
constructors and nothing else, `AllPath`. -/
example {α : Type} (r : α → α → Prop) (x : α) : Reachability.Progress r x = ∃ y, r x y := rfl
example {α : Type} (r : α → α → Prop) (x : α) (l : List α) : Reachability.CPath r x l ↔
    (l = [x] ∧ ¬ Reachability.Progress r x) ∨ ∃ y l', l = x :: l' ∧ r x y ∧ Reachability.CPath r y l' :=
  ⟨fun h => by
    cases h with
    | stuck h => exact .inl ⟨rfl, h⟩
    | cons h hl => exact .inr ⟨_, _, rfl, h, hl⟩,
   fun h => by
    rcases h with ⟨rfl, h⟩ | ⟨y, l', rfl, h, hl⟩
    · exact .stuck h
    · exact .cons h hl⟩
example {α : Type} (r : α → α → Prop) (P Q : α → Prop) : Reachability.AllPath r P Q =
    ∀ x, P x → ∀ l, Reachability.CPath r x l → ∃ z ∈ l, Q z := rfl

/-- What the rows' statements are written with: a definition under an interpretation (`withHooks`),
`Total` and `CExec.execReady` (C9 parts 1 to 4), the terms of a sort the consumer's statement and
its instance write configurations with (`Tm`, its constructors and the four sorts they name), and
`eventually` with its binder `evVar`, the conclusion of the claim in matching logic. -/
example (c : Semantics) (H : HookParams) : c.withHooks H = { c with hooks := H } := rfl

example (c : Semantics) (f : Sym) : Total c f =
    (∀ fn, c.lookupFn f = some fn → ∀ vs, c.sortsOf vs = some fn.args → ∃ v, Eval c f vs (some v)) := rfl

example (c : Semantics) : CExec.execReady c =
    (c.sortedOK && c.srReady && c.matchReadyO &&
    c.allFns.all (fun fn => fn.clauses.all fun cl =>
      CExec.readyL c cl.vars cl.pats && binds cl.vars.length (varOccsList cl.pats)) &&
    c.rules.all (fun r => CExec.readyL c r.vars [r.lhs] && binds r.vars.length (varOccs r.lhs) &&
      CExec.predAtoms r.pre && CExec.predAtoms r.post) &&
    c.asideFree &&
    c.fns.all (fun f => f.clauses.all fun cl => cl.pre.isTop)) := rfl

example : (s : Srt) → (val : GroundTerm) → Tm s := @Tm.mk
example (s : Srt) (t : Tm s) : t = ⟨t.val⟩ := rfl
example (s : Srt) (v : GroundTerm) : (Tm.mk (s := s) v).val = v := rfl
example {a b : Srt} (t : Tm a) : (Tm.inj t : Tm b) = ⟨injNormal a b t.val⟩ := rfl
example (i : Tm Srt.kitem) (k : Tm Srt.k) : Tm.kseq i k = ⟨.ctor KCore.kseq [i.val, k.val]⟩ := rfl
example : Tm.dotk = ⟨.ctor KCore.dotk []⟩ := rfl
example (i : Int) : Tm.int i = ⟨KCore.int i⟩ := rfl
example (x : String) : Tm.ident x = ⟨.dv Srt.ident (.tok x)⟩ := rfl
example (es : List (Tm Srt.kitem × Tm Srt.kitem)) : Tm.map es =
    ⟨.map Srt.map (es.foldl (fun m e => insertE e.1.val e.2.val m) [])⟩ := rfl
example : (Srt.k, Srt.kitem, Srt.ident, Srt.top) = ((0 : Srt), (1 : Srt), (9 : Srt), (17 : Srt)) := rfl

/-- The other library definitions the consumer's statement names itself. A sort is a number, and the
registry numbers its terms carry: `Tm.int` gives a value of sort `Srt.int`, `Tm.map` a map of sort
`Srt.map`, the counter cell holds `Srt.counter`, and a configuration has sort `topCellSort`. -/
example : Srt = Nat := rfl
example : (Srt.int, Srt.map, Srt.counter, topCellSort) = ((3 : Srt), (6 : Srt), (19 : Srt), Srt.top) := rfl

/-- `GroundTerm`: its six constructors at their types, and nothing else. -/
example : (f : Sym) → (args : List GroundTerm) → GroundTerm := @GroundTerm.ctor
example : (a b : Srt) → (t : GroundTerm) → GroundTerm := @GroundTerm.inj
example : (s : Srt) → (lit : Lit) → GroundTerm := @GroundTerm.dv
example : (s : Srt) → (es : List (GroundTerm × GroundTerm)) → GroundTerm := @GroundTerm.map
example : (s : Srt) → (es : List GroundTerm) → GroundTerm := @GroundTerm.set
example : (s : Srt) → (es : List GroundTerm) → GroundTerm := @GroundTerm.list
example (t : GroundTerm) : (∃ f args, t = .ctor f args) ∨ (∃ a b u, t = .inj a b u) ∨
    (∃ s lit, t = .dv s lit) ∨ (∃ s es, t = .map s es) ∨ (∃ s es, t = .set s es) ∨
    (∃ s es, t = .list s es) := by
  cases t with
  | ctor f args => exact .inl ⟨f, args, rfl⟩
  | inj a b u => exact .inr (.inl ⟨a, b, u, rfl⟩)
  | dv s lit => exact .inr (.inr (.inl ⟨s, lit, rfl⟩))
  | map s es => exact .inr (.inr (.inr (.inl ⟨s, es, rfl⟩)))
  | set s es => exact .inr (.inr (.inr (.inr (.inl ⟨s, es, rfl⟩))))
  | list s es => exact .inr (.inr (.inr (.inr (.inr ⟨s, es, rfl⟩))))

/-- `HookParams`, an interpretation of the parameter symbols, is a structure of one field. -/
example : (app : Sym → List GroundTerm → Option GroundTerm) → HookParams := @HookParams.mk
example (H : HookParams) : H = ⟨H.app⟩ := rfl
example (f : Sym → List GroundTerm → Option GroundTerm) : (HookParams.mk f).app = f := rfl

/-- `Definition` is a structure of three fields; `sem`, which the statements read, is the first. -/
example : (sem : Semantics) → (pres : Presentation) → (cert : Certificates) → Definition :=
  @Definition.mk
example (d : Definition) : d = ⟨d.sem, d.pres, d.cert⟩ := rfl
example (s : Semantics) (p : Presentation) (k : Certificates) : (Definition.mk s p k).sem = s := rfl

/-- `Semantics.sortOf`, one equation per constructor of `GroundTerm`, with the two of `sortsOf`,
which it is defined with. -/
example (c : Semantics) (f : Sym) (ts : List GroundTerm) : c.sortOf (.ctor f ts) =
    match lookupSig c.ctorSigs f with
    | some k => if c.sortsOf ts == some k.args then some k.result else none
    | none => match c.lookupOvl f with
      | some o => if c.sortsOf ts == some o.sig.args && c.uncovered f ts then some o.sig.result
                  else none
      | none => match c.lookupOpen f with
        | some k => if c.sortsOf ts == some k.sig.args && c.keepsRaw f ts then some k.sig.result
                    else none
        | none => none := rfl
example (c : Semantics) (a b : Srt) (t : GroundTerm) : c.sortOf (.inj a b t) =
    if c.subsorts.contains (a, b) && !t.isInj && c.sortOf t == some a then some b else none := rfl
example (c : Semantics) (s : Srt) (lit : Lit) : c.sortOf (.dv s lit) =
    if dvOK c.lib s lit then some s else none := rfl
example (c : Semantics) (s : Srt) (es : List (GroundTerm × GroundTerm)) : c.sortOf (.map s es) =
    match c.collOf s with
    | some k => match k.val with
      | some vs => if (match k.kind with | .map => keysSorted es | .rangeMap => rangesOK es | _ => false)
                      && c.entriesOK k.key vs es then some s
                   else none
      | none => none
    | none => none := rfl
example (c : Semantics) (s : Srt) (es : List GroundTerm) : c.sortOf (.set s es) =
    match c.collOf s, c.sortsOf es with
    | some k, some ss => if k.kind == .set && elemsSorted es && ss.all (· == k.key) then some s
                         else none
    | _, _ => none := rfl
example (c : Semantics) (s : Srt) (es : List GroundTerm) : c.sortOf (.list s es) =
    match c.collOf s, c.sortsOf es with
    | some k, some ss => if k.kind == .list && ss.all (· == k.key) then some s else none
    | _, _ => none := rfl
example (c : Semantics) : c.sortsOf [] = some [] := rfl
example (c : Semantics) (t : GroundTerm) (ts : List GroundTerm) : c.sortsOf (t :: ts) =
    match c.sortOf t, c.sortsOf ts with
    | some s, some ss => some (s :: ss)
    | _, _ => none := rfl

/-- A configuration of `c` is a ground term of the configuration sort. -/
example (c : Semantics) : Config c = { t : GroundTerm // c.sortOf t = some topCellSort } := rfl

/-- `Step` by its one constructor and nothing else: the premises of `Step.rule`, written out. -/
example (c : Semantics) (x y : Config c) : Step c x y ↔
    ∃ (r : Rule) (σ : Subst), r ∈ c.rules ∧ c.WellSorted r.vars σ ∧ PatVal c σ r.lhs x.val ∧
      (∀ t, r.req = some t → EvalTerm c σ t (some (bool true))) ∧
      Holds c r.vars.length σ r.pre true ∧
      EvalTerm c σ r.rhs (some y.val) ∧
      (∀ t, r.ens = some t → EvalTerm c σ t (some (bool true))) ∧
      Holds c r.vars.length σ r.post true ∧
      (∀ r' ∈ c.rules, r'.prio < r.prio → NotApplies c r' x.val) :=
  ⟨fun h => by
    cases h with
    | rule r mem σ hσ hmatch hreq hpre heval hens hpost hprio =>
      exact ⟨r, σ, mem, hσ, hmatch, hreq, hpre, heval, hens, hpost, hprio⟩,
   fun ⟨r, σ, mem, hσ, hmatch, hreq, hpre, heval, hens, hpost, hprio⟩ =>
    .rule r mem σ hσ hmatch hreq hpre heval hens hpost hprio⟩

example (x : EVar) (X : SVar) (σ : KoreAML.Sym) (φ ψ : KoreAML.P) :
    evVar (.svar X) = ⟨X.val + 1⟩ ∧ evVar (.mu X φ) = ⟨max (X.val + 1) (evVar φ).val⟩ ∧
    evVar (.existential x φ) = evVar φ ∧
    evVar (.application φ ψ) = ⟨max (evVar φ).val (evVar ψ).val⟩ ∧
    evVar (.implication φ ψ) = ⟨max (evVar φ).val (evVar ψ).val⟩ ∧
    evVar (.evar x) = ⟨0⟩ ∧ evVar .bottom = ⟨0⟩ ∧ evVar (.symbol σ) = ⟨0⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example (φ : KoreAML.P) : eventually φ = .mu (evVar φ) (φ ⋁ KoreAML.sNext (.svar (evVar φ))) := rfl

/-! ## The theorems (each `example : <the type, written out> := @name`) -/

example : ∀ (c : Semantics), c.coreOK = true → FnHyp c → SoundC c := @sound_hyp

example : ∀ (c : Semantics) (ref : OutFn), c.coreOK = true → FnHyp c → CompleteC c ref := @complete_hyp

example : ∀ (c : Semantics), c.coreOK = true → FnHyp c → ExactC c := @exact_hyp

example : ∀ (c : Semantics) (h : c.coreOK = true)
    (x y : Config c) (r : Rule) (σ : Subst) (hs : StepBy c r σ x y)
    (hw : ∀ r' ∈ c.rules, r'.prio < r.prio → r'.needsWitness c = true →
      (∃ σ', PatVal c σ' r'.lhs x.val) → r'.CondDecided c)
    (hc : ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, cl.needsWitness c = true → cl.CondDecided c),
    (Γc c ⊧ (den c x.val ⇒ KoreAML.sNext (famEx c r σ))) ∧ (Γc c ⊧ (den c y.val ⇒ famEx c r σ)) := @sound_at

example : ∀ (c : Semantics) (h : c.coreOK = true) (x : Config c) (hd : StepDecided c x.val)
    (os : List Outcome)
    (hval : ∀ (y : Config c) (r : Rule) (σ : Subst), r.opens = [] → StepBy c r σ x y → .val y.val ∈ os)
    (hfam : ∀ r ∈ c.rules, r.opens ≠ [] → ∀ σ, Unblocked c r σ x.val →
      ∃ σ', (∀ i ∈ varOccs r.lhs, σ'.lookup i = σ.lookup i) ∧ .fam r σ' ∈ os)
    (hc : ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, cl.needsWitness c = true → cl.CondDecided c),
    (Γc c ∪ Γstep c) ⊧ (den c x.val ⇒ KoreAML.allNext (KoreAML.disjList (os.map (Outcome.pat c)))) :=
  @complete_at

example : ∀ (c : Semantics), c.coreOK = true → FnDet c → FnSolves c → ClausePreDecided c →
    ClausePostDecided c → OpenLaws c → Consistent c :=
  @consistent_of

example : ∀ (c : Semantics) (h : c.coreOK = true) (hf : FnHyp c)
    (T : Config c → Config c → Prop)
    (hsub : ∀ x y, T x y → Step c x y)
    (hall : ∀ x y r σ, StepBy c r σ x y → r.exs = [] → T x y)
    (hsome : ∀ x y r σ, StepBy c r σ x y → ∃ y' σ',
       (∀ i, ¬ i ∈ r.exs → σ'.lookup i = σ.lookup i) ∧ StepBy c r σ' x y' ∧ T x y'),
    ∃ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M), (I ⊧ᴵP (Γc c ∪ Γstep c)) ∧
      ∀ x y : Config c, T x y ↔ ¬ (I ⊧ᴵ (den c x.val ⇒ ∼ KoreAML.sNext (den c y.val))) := @has_model_choice

example : ∀ (c : Semantics) (h : c.coreOK = true) {x y : Config c} {r : Rule} {σ : Subst}
    (hs : StepBy c r σ x y) (hex : r.exs = [])
    (hc : ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, cl.needsWitness c = true → cl.CondDecided c),
    Γc c ⊧ (famEx c r σ ≡ den c y.val) := @famEx_closed

example : ∀ (c : Semantics) (ref : StepFn) (hop : ∀ r ∈ c.rules, r.opens = []),
    CompleteC c (fun x => (ref x).map Outcome.val) ↔
      (StepIs c ref → ∀ x : Config c, (Γc c ∪ Γstep c) ⊧
        (den c x.val ⇒ KoreAML.allNext (KoreAML.disjList ((ref x.val).map (den c))))) := @completeC_closed

example : ∀ {c : Semantics} (hp : c.plain = true) (x y : Config c), Step c x y ↔ Step₀ c x y := @step_plain

example : ∀ (d : Definition) (hwf : wf d = true) (hob : Obligations d)
    (hp : d.sem.plain = true) (hc : d.sem.readsConfined = false), SoundC₀ d.sem := @sound₀

example : ∀ (d : Definition) (ref : StepFn) (hwf : wf d = true) (hob : Obligations d)
    (hp : d.sem.plain = true) (hc : d.sem.readsConfined = false), CompleteC₀ d.sem ref := @complete₀

example : ∀ {c : Semantics} (hp : c.plain = true) (r : Rule) (hr : r ∈ c.rules),
    prioRuleK c r = prioRuleK₀ c r := @prioRuleK_plain

example : ∀ {c : Semantics} (h : c.readsConfined = false), Γc c = Γ c := @Γc_plain

example : ∀ {c : Semantics} (hp : c.plain = true) (f : Sym) (vs : List GroundTerm)
    (r : Option GroundTerm), Eval c f vs r ↔ Eval₀ c f vs r := @eval_plain

example : ∀ {c : Semantics} (hp : c.plain = true) (σ : Subst) (t : Term)
    (r : Option GroundTerm), EvalTerm c σ t r ↔ EvalTerm₀ c σ t r := @evalTerm_plain

example : ∀ {c : Semantics} (hp : c.plain = true), fnItems c = fnItems₀ c := @fnItems_plain

example : ∀ {c : Semantics} (hp : c.plain = true) (vs : List GroundTerm) (cl : Clause)
    (h : (cl.pre.isTop && binds cl.vars.length (varOccsList cl.pats)) = true),
    Fails c vs cl ↔ Fails₀ c vs cl := @fails_plain

example : ∀ (c : Semantics) (h : c.coreOK = true) (hp : c.plain = true)
    (x y : Config c) (hs : Step c x y), Γ c ⊧ (den c x.val ⇒ KoreAML.sNext (den c y.val)) := @sound_at_plain

example : ∀ (c : Semantics) (h : c.coreOK = true) (hp : c.plain = true) (x : Config c)
    (hd : StepDecided c x.val) (ys : List GroundTerm) (hys : ∀ y : Config c, Step c x y → y.val ∈ ys),
    (Γ c ∪ Γstep c) ⊧ (den c x.val ⇒ KoreAML.allNext (KoreAML.disjList (ys.map (den c)))) :=
  @complete_at_plain

example : ∀ (c : Semantics) (h : c.coreOK = true) (hf : FnHyp c) (x y : Config c)
    (r : Rule) (σ : Subst) (hs : ∃ y₀, StepBy c r σ x y₀)
    (hy : Γc c ⊧ (den c y.val ⇒ famEx c r σ)),
    ∃ σ', (∀ i, ¬ i ∈ r.exs → σ'.lookup i = σ.lookup i) ∧ StepBy c r σ' x y := @famEx_values

example : ∀ (c : Semantics) (h : c.coreOK = true) (hf : FnHyp c)
    (x : Config c) (r : Rule) (hr : r ∈ c.rules) (σ : Subst) (hu : Unblocked c r σ x.val)
    (hcf : ∀ i ∈ r.opens, (r.vars[i]?.map c.confined).getD false = true)
    (ys : List GroundTerm)
    (hys : ∀ y : Config c, (∃ σ', (∀ i ∈ varOccs r.lhs, σ'.lookup i = σ.lookup i) ∧ StepBy c r σ' x y) →
      y.val ∈ ys),
    Γc c ⊧ (famOpen c r σ ⇒ KoreAML.disjList (ys.map (den c))) := @famOpen_values

example : ∀ {c : Semantics} {x y : Config c}, Step c x y ↔ ∃ r σ, StepBy c r σ x y := @step_iff_by

example : ∀ {c : Semantics} {r : Rule}
    (h : binds r.vars.length (varOccs r.lhs) = true), r.needsWitness c = false := @needsWitness_of_binds

example : ∀ {c : Semantics} {cl : Clause}
    (h : binds cl.vars.length (varOccsList cl.pats) = true), cl.needsWitness c = false :=
  @Clause.needsWitness_of_binds

example : ∀ {c : Semantics}
    (hr : ∀ r ∈ c.rules, r.needsWitness c = false)
    (hc : ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, cl.needsWitness c = false), OpenDecided c := @openDecided_of_plain

example : ∀ {c : Semantics} (h : ∀ k ∈ c.params, k.raw = false), OpenLaws c := @openLaws_of_plain

example : ∀ {c : Semantics} (h : c.plain = true), c.readsConfined = false := @Semantics.readsConfined_of_plain

example : ∀ (c : Semantics) (r : Rule) (rp : RulePres)
    (h : (r.pre.isTop && binds r.vars.length (varOccs r.lhs)) = true), applies c r rp = applies₀ c r rp :=
  @applies_of_binds

example : ∀ {c : Semantics} {r : Rule} (hp : c.plain = true) (x : GroundTerm)
    (h : (r.pre.isTop && binds r.vars.length (varOccs r.lhs)) = true), NotApplies c r x ↔ NotApplies₀ c r x :=
  @notApplies_of_binds

example : ∀ {c : Semantics} (hd : FnDet c) (cl cl' : Clause), Coherent c cl cl' := @Coherent.of_fnDet

example : ∀ (c : Semantics) (h : c.coreOK = true) (hf : FnHyp c) (hp : c.plain = true), SoundC₀ c :=
  @sound_hyp₀

example : ∀ (c : Semantics) (ref : StepFn) (h : c.coreOK = true) (hf : FnHyp c)
    (hp : c.plain = true), CompleteC₀ c ref := @complete_hyp₀

example : ∀ {c : Semantics} (h : c.coreOK = true) (hr : CExec.execReady c = true) (hfd : FnDet c) {n : Nat}
    {x : Config c} (hf : CExec.outOfFuel c n x.val = false),
    ((Γ c ∪ Γstep c) ⊧
        (den c x.val ⇒ KoreAML.allNext (KoreAML.disjList ((CExec.successorsN c n x.val).map (den c))))) ∧
      ∀ y ∈ CExec.successorsN c n x.val, Γ c ⊧ (den c x.val ⇒ KoreAML.sNext (den c y)) := @CExec.run_exact

/-- The members of the executor's list at a fuel where nothing ran out are `Step`'s successors:
what the list of `CExec.run_exact` is, stated without reading `CExec.successorsN`'s body. -/
example : ∀ {c : Semantics} (hr : CExec.execReady c = true) (hfd : FnDet c) {n : Nat} {x y : Config c}
    (hf : CExec.outOfFuel c n x.val = false), Step c x y ↔ y.val ∈ CExec.successorsN c n x.val :=
  @CExec.step_iff_at

/-- The registry family is conservative at the names the decided check passes, in the model form,
for functions with at most one result at each argument list, whatever the clauses' predicates are. -/
example : ∀ (c : Semantics) (ss : List Srt) (ks : List Sym)
    (h : c.coreOK = true) (hf : FnDet c) (hd : detachedB c ss ks = true),
    RegistryConservative c (DetachedB.names c ss ks) := @registry_conservative

/-- The same, in the step form: no step at values rests on the family at those names. -/
example : ∀ (c : Semantics) (hpreTop : c.clausesPreTop = true) (ss : List Srt) (ks : List Sym)
    (h : c.coreOK = true) (hf : FnHyp c) (hd : detachedB c ss ks = true),
    ExactOwn c (DetachedB.names c ss ks) := @exact_own

/-- The decided check gives `Detached` at its names. -/
example : ∀ (c : Semantics) (ss : List Srt) (ks : List Sym) (h : c.coreOK = true)
    (hd : detachedB c ss ks = true), Detached c (DetachedB.names c ss ks) := @detached_of_decided

/-- One interpretation meets the conditions of `libAdmitted` in every semantics with `coreOK`: a
statement taken under them is not vacuous for want of an admitted H. -/
example : ∀ {c : Semantics}, c.coreOK = true → (c.withHooks HookParams.lib).libAdmitted :=
  @libAdmitted_lib_of_coreOK

/-! ## Their axioms: `#guard_msgs in #print axioms`, the list exactly -/

/-- info: 'KCore.sound_hyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.sound_hyp

/-- info: 'KCore.complete_hyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.complete_hyp

/-- info: 'KCore.exact_hyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.exact_hyp

/-- info: 'KCore.sound_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.sound_at

/-- info: 'KCore.complete_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.complete_at

/-- info: 'KCore.consistent_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.consistent_of

/-- info: 'KCore.has_model_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.has_model_choice

/-- info: 'KCore.famEx_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.famEx_closed

/-- info: 'KCore.completeC_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.completeC_closed

/-- info: 'KCore.step_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.step_plain

/-- info: 'KCore.sound₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.sound₀

/-- info: 'KCore.complete₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.complete₀

/-- info: 'KCore.prioRuleK_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.prioRuleK_plain

/-- info: 'KCore.Faithful.Γc_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.Faithful.Γc_plain

/-- info: 'KCore.eval_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.eval_plain

/-- info: 'KCore.evalTerm_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.evalTerm_plain

/-- info: 'KCore.fnItems_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.fnItems_plain

/-- info: 'KCore.fails_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.fails_plain

/-- info: 'KCore.sound_at_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.sound_at_plain

/-- info: 'KCore.complete_at_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.complete_at_plain

/-- info: 'KCore.famEx_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.famEx_values

/-- info: 'KCore.famOpen_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.famOpen_values

/-- info: 'KCore.step_iff_by' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.step_iff_by

/-- info: 'KCore.needsWitness_of_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.needsWitness_of_binds

/-- info: 'KCore.Clause.needsWitness_of_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.Clause.needsWitness_of_binds

/-- info: 'KCore.openDecided_of_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.openDecided_of_plain

/-- info: 'KCore.openLaws_of_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.openLaws_of_plain

/-- info: 'KCore.Semantics.readsConfined_of_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.Semantics.readsConfined_of_plain

/-- info: 'KCore.applies_of_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.applies_of_binds

/-- info: 'KCore.notApplies_of_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.notApplies_of_binds

/-- info: 'KCore.Coherent.of_fnDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.Coherent.of_fnDet

/-- info: 'KCore.coherent_iff_noExs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.coherent_iff_noExs

/-- info: 'KCore.sound_hyp₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.sound_hyp₀

/-- info: 'KCore.complete_hyp₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.complete_hyp₀

/-- info: 'KCore.CExec.run_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.CExec.run_exact

/-- info: 'KCore.CExec.step_iff_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.CExec.step_iff_at

/-- info: 'KCore.registry_conservative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.registry_conservative

/-- info: 'KCore.exact_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.exact_own

/-- info: 'KCore.detached_of_decided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.detached_of_decided

/-- info: 'KCore.libAdmitted_lib_of_coreOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.libAdmitted_lib_of_coreOK

end KCore.Pins
