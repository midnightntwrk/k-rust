/-
  The statements of row imp, pinned on the package `kcore gen --wf` writes for kimp read from
  kompile's own KORE (examples/ref-kimp/RefKimp/definition.kore): the types of `consistent`,
  `sound_at`, `complete_at` and `run_exact`, each checked by its proof term at the type written
  out. Each is stated for every interpretation `H` of the hooks, concludes `Consistent` of the
  semantics under `H` (alone, or beside its entailments), and has no hypothesis on the functions:
  `sound_at` takes a step, `complete_at` `StepDecided` at the configuration and a list holding its
  successors, `run_exact` a fuel at which nothing ran out. `sound_hyp` and `complete_hyp` stay
  stated with `FnHyp` as their hypothesis. `FnHyp` itself is a theorem of the package under every
  interpretation (`fnHyp_withHooks_defn`), and every function declared `[total]` is `Total` under
  every interpretation (`totals_withHooks`, C9 part 4), both pinned by their types. Their axioms are
  exactly `propext`, `Classical.choice`, `Quot.sound`. The consumer's statement (DONE-0 C9 part 5), `Claims.Expected.«sum-spec»`, written
  from K's claim `sum-spec` before any generator ran (examples/ref-kimp/User/SumSpecStmt.lean,
  which pins-kimp.sh builds over the generated package), is pinned by its body, and so is
  `Claims.ExpectedKore.«sum-spec»`, the statement of the claim's KORE sentence (the same with the
  target's counter existential). The statement `k2lean kcore-claims` writes from that sentence,
  `Claims.Generated.«sum-spec»` (examples/ref-kimp/User/SumSpecGen.lean), is `ExpectedKore.«sum-spec»`
  by `rfl`, and `Expected.«sum-spec»` implies `ExpectedKore.«sum-spec»` (`AllPath.mono`, the target's
  counter taken to be the left side's). `Expected.«sum-spec»` is proved (`Claims.sum_spec_holds`,
  User/SumSpecHolds.lean), and its matching-logic corollaries are pinned by their types
  (User/SumSpecML.lean): `stepDecided_all`, `complete_at`'s hypothesis at every configuration;
  `sum_spec_ml` (reach); `sum_spec_ml_closure` and `sum_spec_ml_stuck` (closure). The claim at one
  concrete initial configuration (User/SumSpecInstance.lean), `sum_spec_instance`, is pinned by its
  type with the configurations written out: at `N = 3`, `S = 0`, `K = .K`, `C = 0` the hypothesis
  `N ≥ 0` holds, the configuration `instCfg H` is the statement's left side there, and every
  complete path from it passes through the right side there; its axioms are exactly Lean's three.
  What the statements' terms denote in the text is pinned too: each of the eleven constructors of
  `RefKimp.Syntax` they are written with by its value at a symbol number, the four package sorts by
  their numbers, each of those numbers by the KORE name the package's semantics gives it, and the
  claim's left side, with the injections its coercions insert, as one ground term over numbers.
  test/pins-kimp.sh generates the package under the namespace `RefKimp` into .lake/pins/kimp,
  builds it and checks this file against it:

      gen/gen.sh examples/ref-kimp/RefKimp/definition.kore .lake/pins/kimp RefKimp --wf
      gen/build.sh .lake/pins/kimp User.SumSpecStmt User.SumSpecGen User.SumSpec User.SumSpecHolds User.SumSpecML User.SumSpecInstance
      LEAN_PATH=.lake/pins/kimp/.lake/build/lib/lean:$(lake env printenv LEAN_PATH) lean test/PinsKimp.lean
-/
import RefKimp.Sound
import RefKimp.FnHyp
import RefKimp.Facts.Terminates
import User.SumSpecStmt
import User.SumSpecGen
import User.SumSpecML
import User.SumSpecInstance

set_option autoImplicit false

namespace RefKimp.Pins

open KCore RefKimp
open KCore.Faithful (Γ Γstep)

example : ∀ H : HookParams, Consistent (defn.sem.withHooks H) := consistent

example : ∀ (H : HookParams) (x y : Config (defn.sem.withHooks H))
    (_hs : Step (defn.sem.withHooks H) x y),
    Consistent (defn.sem.withHooks H) ∧
      (Γ (defn.sem.withHooks H) ⊧
        (den (defn.sem.withHooks H) x.val ⇒ KoreAML.sNext (den (defn.sem.withHooks H) y.val))) :=
  sound_at

example : ∀ (H : HookParams) (x : Config (defn.sem.withHooks H))
    (_hd : StepDecided (defn.sem.withHooks H) x.val) (ys : List GroundTerm)
    (_hys : ∀ y : Config (defn.sem.withHooks H), Step (defn.sem.withHooks H) x y → y.val ∈ ys),
    Consistent (defn.sem.withHooks H) ∧
      ((Γ (defn.sem.withHooks H) ∪ Γstep (defn.sem.withHooks H)) ⊧
        (den (defn.sem.withHooks H) x.val ⇒
          KoreAML.allNext (KoreAML.disjList (ys.map (den (defn.sem.withHooks H)))))) :=
  complete_at

example : ∀ (H : HookParams) {n : Nat} {x : Config (defn.sem.withHooks H)}
    (_hfu : CExec.outOfFuel (defn.sem.withHooks H) n x.val = false),
    Consistent (defn.sem.withHooks H) ∧
      ((Γ (defn.sem.withHooks H) ∪ Γstep (defn.sem.withHooks H)) ⊧
        (den (defn.sem.withHooks H) x.val ⇒ KoreAML.allNext (KoreAML.disjList
          ((CExec.successorsN (defn.sem.withHooks H) n x.val).map (den (defn.sem.withHooks H)))))) ∧
      ∀ y ∈ CExec.successorsN (defn.sem.withHooks H) n x.val,
        (Γ (defn.sem.withHooks H) ⊧
          (den (defn.sem.withHooks H) x.val ⇒ KoreAML.sNext (den (defn.sem.withHooks H) y))) :=
  @run_exact

example : FnHyp defn.sem → SoundC defn.sem := sound_hyp

example : ∀ ref : OutFn, FnHyp defn.sem → CompleteC defn.sem ref := complete_hyp

/-- `FnHyp` of the definition's semantics under every interpretation, no fact being named. -/
example : ∀ H : HookParams, FnHyp (defn.sem.withHooks H) := fnHyp_withHooks_defn

/-- Every function declared `[total]` is `Total`, under every interpretation (C9 part 4). -/
example : ∀ (H : HookParams) (f : Sym) (fn : Fn), (defn.sem.withHooks H).lookupFn f = some fn →
    fn.total = true → Total (defn.sem.withHooks H) f := totals_withHooks

open KCore.Reachability RefKimp.Syntax in
/-- The consumer's statement: for every H, every complete path of the package's `Step` from the
claim's left side passes through its right side, for `N ≥ 0`. -/
example : Claims.Expected.«sum-spec» =
    ∀ (H : HookParams) (N S : Int) (K : Tm Srt.k) (C : Int) (_hreq : N ≥ 0),
      AllPath (Step (defn.sem.withHooks H))
        (fun x => x.val =
          («<generatedTop>»
            («<k>» (Tm.kseq
              («while(_)_» («!_» («_<=_» (Tm.ident "$n") (Tm.int 0)))
                («{_}» («__»
                  («_=_;» (Tm.ident "$s") («_+_» (Tm.ident "$s") (Tm.ident "$n")))
                  («_=_;» (Tm.ident "$n") («_+_» (Tm.ident "$n") (Tm.int (-1)))))))
              K))
            («<env>» (Tm.map [(Tm.ident "$n", Tm.int N), (Tm.ident "$s", Tm.int S)]))
            («<generatedCounter>» (Tm.int C))).val)
        (fun z => z.val =
          («<generatedTop>»
            («<k>» K)
            («<env>» (Tm.map [(Tm.ident "$n", Tm.int 0),
              (Tm.ident "$s", Tm.int (S + ((N + 1) * N).tdiv 2))]))
            («<generatedCounter>» (Tm.int C))).val) := rfl

open KCore.Reachability RefKimp.Syntax in
/-- The statement of the claim's KORE sentence: the same, with the target's counter existential. -/
example : Claims.ExpectedKore.«sum-spec» =
    ∀ (H : HookParams) (N S : Int) (K : Tm Srt.k) (C : Int) (_hreq : N ≥ 0),
      AllPath (Step (defn.sem.withHooks H))
        (fun x => x.val =
          («<generatedTop>»
            («<k>» (Tm.kseq
              («while(_)_» («!_» («_<=_» (Tm.ident "$n") (Tm.int 0)))
                («{_}» («__»
                  («_=_;» (Tm.ident "$s") («_+_» (Tm.ident "$s") (Tm.ident "$n")))
                  («_=_;» (Tm.ident "$n") («_+_» (Tm.ident "$n") (Tm.int (-1)))))))
              K))
            («<env>» (Tm.map [(Tm.ident "$n", Tm.int N), (Tm.ident "$s", Tm.int S)]))
            («<generatedCounter>» (Tm.int C))).val)
        (fun z => ∃ C' : Int, z.val =
          («<generatedTop>»
            («<k>» K)
            («<env>» (Tm.map [(Tm.ident "$n", Tm.int 0),
              (Tm.ident "$s", Tm.int (S + ((N + 1) * N).tdiv 2))]))
            («<generatedCounter>» (Tm.int C'))).val) := rfl

/-- The generated statement is the statement of the claim's KORE sentence. -/
example : Claims.Generated.«sum-spec» = Claims.ExpectedKore.«sum-spec» := rfl

/-- The pinned statement implies the statement of the claim's KORE sentence: the target's counter is
the left side's. -/
example : Claims.Expected.«sum-spec» → Claims.ExpectedKore.«sum-spec» :=
  fun h H N S K C hreq => (h H N S K C hreq).mono (fun _ hx => hx) (fun _ hz => ⟨C, hz⟩)

/-- The claim proved at every interpretation, with no hypothesis on the functions
(examples/ref-kimp/User/SumSpecHolds.lean). -/
example : Claims.Expected.«sum-spec» := Claims.sum_spec_holds

/-- `complete_at`'s hypothesis at every configuration, under every interpretation
(examples/ref-kimp/User/SumSpecML.lean). -/
example : ∀ (H : HookParams) (x : Config (defn.sem.withHooks H)),
    StepDecided (defn.sem.withHooks H) x.val :=
  stepDecided_all

open RefKimp.Syntax in
/-- The claim in matching logic, (reach): from the left side, `Γ` has a model and entails that the
right side is reached, `⟦x⟧ → eventually ⟦y⟧`. -/
example : ∀ (H : HookParams) (N S : Int) (K : Tm Srt.k) (C : Int) (_hN : N ≥ 0)
    (x : Config (defn.sem.withHooks H))
    (_hx : x.val =
      («<generatedTop>»
        («<k>» (Tm.kseq
          («while(_)_» («!_» («_<=_» (Tm.ident "$n") (Tm.int 0)))
            («{_}» («__»
              («_=_;» (Tm.ident "$s") («_+_» (Tm.ident "$s") (Tm.ident "$n")))
              («_=_;» (Tm.ident "$n") («_+_» (Tm.ident "$n") (Tm.int (-1)))))))
          K))
        («<env>» (Tm.map [(Tm.ident "$n", Tm.int N), (Tm.ident "$s", Tm.int S)]))
        («<generatedCounter>» (Tm.int C))).val),
    ∃ y : Config (defn.sem.withHooks H),
      y.val =
        («<generatedTop>»
          («<k>» K)
          («<env>» (Tm.map [(Tm.ident "$n", Tm.int 0),
            (Tm.ident "$s", Tm.int (S + ((N + 1) * N).tdiv 2))]))
          («<generatedCounter>» (Tm.int C))).val ∧
      Consistent (defn.sem.withHooks H) ∧
      (Γ (defn.sem.withHooks H) ⊧
        (den (defn.sem.withHooks H) x.val ⇒ eventually (den (defn.sem.withHooks H) y.val))) :=
  Claims.sum_spec_ml

/-- (closure), at a configuration with a successor: with the step's closure, every successor of `u`
is `Step`'s successor `v`. -/
example : ∀ (H : HookParams) (u v : Config (defn.sem.withHooks H))
    (_huv : Step (defn.sem.withHooks H) u v),
    Consistent (defn.sem.withHooks H) ∧
      ((Γ (defn.sem.withHooks H) ∪ Γstep (defn.sem.withHooks H)) ⊧
        (den (defn.sem.withHooks H) u.val ⇒
          KoreAML.allNext (KoreAML.disjList [den (defn.sem.withHooks H) v.val]))) :=
  Claims.sum_spec_ml_closure

/-- (closure), at a configuration without a successor. -/
example : ∀ (H : HookParams) (u : Config (defn.sem.withHooks H))
    (_hu : ∀ v : Config (defn.sem.withHooks H), ¬ Step (defn.sem.withHooks H) u v),
    Consistent (defn.sem.withHooks H) ∧
      ((Γ (defn.sem.withHooks H) ∪ Γstep (defn.sem.withHooks H)) ⊧
        (den (defn.sem.withHooks H) u.val ⇒ KoreAML.allNext (KoreAML.disjList []))) :=
  Claims.sum_spec_ml_stuck

open KCore.Reachability RefKimp.Syntax in
/-- The claim at one concrete initial configuration, under every interpretation
(examples/ref-kimp/User/SumSpecInstance.lean): at `N = 3`, `S = 0`, `K = .K`, `C = 0` the
hypothesis holds, `instCfg H` is the left side, and every complete path from it passes through the
right side, `.K` alone, `$n ↦ 0`, `$s ↦ 6` (`0 + (3 + 1) * 3 / 2`). -/
example : ∀ H : HookParams,
    (3 : Int) ≥ 0 ∧
      (Claims.instCfg H).val =
        («<generatedTop>»
          («<k>» (Tm.kseq
            («while(_)_» («!_» («_<=_» (Tm.ident "$n") (Tm.int 0)))
              («{_}» («__»
                («_=_;» (Tm.ident "$s") («_+_» (Tm.ident "$s") (Tm.ident "$n")))
                («_=_;» (Tm.ident "$n") («_+_» (Tm.ident "$n") (Tm.int (-1)))))))
            Tm.dotk))
          («<env>» (Tm.map [(Tm.ident "$n", Tm.int 3), (Tm.ident "$s", Tm.int 0)]))
          («<generatedCounter>» (Tm.int 0))).val ∧
      ∀ l, CPath (Step (defn.sem.withHooks H)) (Claims.instCfg H) l → ∃ z ∈ l, z.val =
        («<generatedTop>»
          («<k>» Tm.dotk)
          («<env>» (Tm.map [(Tm.ident "$n", Tm.int 0), (Tm.ident "$s", Tm.int 6)]))
          («<generatedCounter>» (Tm.int 0))).val :=
  Claims.sum_spec_instance

/-! ## What the statements' terms denote in the text

The statements above are written with the package's readable constructors, so they alone do not say
which KORE symbol a constructor applies. Here each constructor's value is written at a symbol
number, each package sort at its number, and each number at its KORE name under the package's
semantics; a package that gave a constructor another symbol, or a number another name, fails here. -/

open RefKimp.Syntax in
example (a : Tm (30 : KCore.Srt)) (b : Tm (32 : KCore.Srt)) (d : Tm (19 : KCore.Srt)) :
    («<generatedTop>» a b d : Tm (17 : KCore.Srt)).val = .ctor 71 [a.val, b.val, d.val] := rfl
open RefKimp.Syntax in
example (a : Tm (0 : KCore.Srt)) : («<k>» a : Tm (30 : KCore.Srt)).val = .ctor 388 [a.val] := rfl
open RefKimp.Syntax in
example (a : Tm (6 : KCore.Srt)) : («<env>» a : Tm (32 : KCore.Srt)).val = .ctor 390 [a.val] := rfl
open RefKimp.Syntax in
example (a : Tm (3 : KCore.Srt)) :
    («<generatedCounter>» a : Tm (19 : KCore.Srt)).val = .ctor 73 [a.val] := rfl
open RefKimp.Syntax in
example (a : Tm (34 : KCore.Srt)) : («!_» a : Tm (34 : KCore.Srt)).val = .ctor 392 [a.val] := rfl
open RefKimp.Syntax in
example (a b : Tm (34 : KCore.Srt)) :
    («_+_» a b : Tm (34 : KCore.Srt)).val = .ctor 423 [a.val, b.val] := rfl
open RefKimp.Syntax in
example (a b : Tm (34 : KCore.Srt)) :
    («_<=_» a b : Tm (34 : KCore.Srt)).val = .ctor 426 [a.val, b.val] := rfl
open RefKimp.Syntax in
example (a : Tm (9 : KCore.Srt)) (b : Tm (34 : KCore.Srt)) :
    («_=_;» a b : Tm (36 : KCore.Srt)).val = .ctor 429 [a.val, b.val] := rfl
open RefKimp.Syntax in
example (a b : Tm (36 : KCore.Srt)) :
    («__» a b : Tm (36 : KCore.Srt)).val = .ctor 432 [a.val, b.val] := rfl
open RefKimp.Syntax in
example (a : Tm (34 : KCore.Srt)) (b : Tm (36 : KCore.Srt)) :
    («while(_)_» a b : Tm (36 : KCore.Srt)).val = .ctor 436 [a.val, b.val] := rfl
open RefKimp.Syntax in
example (a : Tm (36 : KCore.Srt)) : («{_}» a : Tm (36 : KCore.Srt)).val = .ctor 437 [a.val] := rfl

/-- The package's sorts the constructors take and give, by number. -/
example : (RefKimp.Srt.KCell, RefKimp.Srt.EnvCell, RefKimp.Srt.Expr, RefKimp.Srt.Stmt) =
    ((30 : KCore.Srt), (32 : KCore.Srt), (34 : KCore.Srt), (36 : KCore.Srt)) := rfl

/-- The KORE symbol names of the eleven numbers, under every interpretation: the two cells of the
registry, then the package's own. -/
example : ∀ H : HookParams,
    [71, 73, 388, 390, 392, 423, 426, 429, 432, 436, 437].map (defn.sem.withHooks H).symName =
      ["Lbl'-LT-'generatedTop'-GT-'", "Lbl'-LT-'generatedCounter'-GT-'",
       "Lbl'-LT-'k'-GT-'", "Lbl'-LT-'env'-GT-'",
       "Lbl'BangUndsUnds'EXPR-SYNTAX'Unds'Expr'Unds'Expr",
       "Lbl'UndsPlusUndsUnds'EXPR-SYNTAX'Unds'Expr'Unds'Expr'Unds'Expr",
       "Lbl'Unds-LT-EqlsUndsUnds'EXPR-SYNTAX'Unds'Expr'Unds'Expr'Unds'Expr",
       "Lbl'UndsEqlsUndsSClnUnds'CALC-SYNTAX'Unds'Stmt'Unds'Id'Unds'Expr",
       "Lbl'UndsUndsUnds'CALC-SYNTAX'Unds'Stmt'Unds'Stmt'Unds'Stmt",
       "Lblwhile'LParUndsRParUndsUnds'IMP-SYNTAX'Unds'Stmt'Unds'Expr'Unds'Stmt",
       "Lbl'LBraUndsRBraUnds'IMP-SYNTAX'Unds'Stmt'Unds'Stmt"] :=
  fun _ => show [71, 73, 388, 390, 392, 423, 426, 429, 432, 436, 437].map defn.sem.symName = _ by
    decide +kernel

/-- The KORE sort names (without `Sort`) of the sort numbers the statements' terms carry, under
every interpretation: the registry's seven, then the package's four. -/
example : ∀ H : HookParams,
    [0, 1, 3, 6, 9, 17, 19, 30, 32, 34, 36].map (defn.sem.withHooks H).sortName =
      ["K", "KItem", "Int", "Map", "Id", "GeneratedTopCell", "GeneratedCounterCell",
       "KCell", "EnvCell", "Expr", "Stmt"] :=
  fun _ => show [0, 1, 3, 6, 9, 17, 19, 30, 32, 34, 36].map defn.sem.sortName = _ by
    decide +kernel

open RefKimp.Syntax in
/-- The claim's left side as one ground term: the constructors at their numbers and the injections
the coercions insert (an identifier and an integer into `Expr`, the statement into `KItem`, the
store's keys and values into `KItem`), each with its two sorts. -/
example (N S C : Int) (K : Tm Srt.k) :
    («<generatedTop>»
      («<k>» (Tm.kseq
        («while(_)_» («!_» («_<=_» (Tm.ident "$n") (Tm.int 0)))
          («{_}» («__»
            («_=_;» (Tm.ident "$s") («_+_» (Tm.ident "$s") (Tm.ident "$n")))
            («_=_;» (Tm.ident "$n") («_+_» (Tm.ident "$n") (Tm.int (-1)))))))
        K))
      («<env>» (Tm.map [(Tm.ident "$n", Tm.int N), (Tm.ident "$s", Tm.int S)]))
      («<generatedCounter>» (Tm.int C))).val =
    .ctor 71
      [.ctor 388 [.ctor 0
        [.inj 36 1 (.ctor 436
          [.ctor 392 [.ctor 426 [.inj 9 34 (.dv 9 (.tok "$n")), .inj 3 34 (.dv 3 (.int 0))]],
           .ctor 437 [.ctor 432
            [.ctor 429 [.dv 9 (.tok "$s"),
              .ctor 423 [.inj 9 34 (.dv 9 (.tok "$s")), .inj 9 34 (.dv 9 (.tok "$n"))]],
             .ctor 429 [.dv 9 (.tok "$n"),
              .ctor 423 [.inj 9 34 (.dv 9 (.tok "$n")), .inj 3 34 (.dv 3 (.int (-1)))]]]]]),
         K.val]],
       .ctor 390 [.map 6
        [(.inj 9 1 (.dv 9 (.tok "$n")), .inj 3 1 (.dv 3 (.int N))),
         (.inj 9 1 (.dv 9 (.tok "$s")), .inj 3 1 (.dv 3 (.int S)))]],
       .ctor 73 [.dv 3 (.int C)]] := rfl

/-- info: 'RefKimp.consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RefKimp.consistent

/-- info: 'RefKimp.sound_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RefKimp.sound_at

/-- info: 'RefKimp.complete_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RefKimp.complete_at

/-- info: 'RefKimp.run_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RefKimp.run_exact

/-- info: 'RefKimp.fnHyp_withHooks_defn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RefKimp.fnHyp_withHooks_defn

/-- info: 'RefKimp.totals_withHooks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RefKimp.totals_withHooks

/-- info: 'RefKimp.Claims.sum_spec_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RefKimp.Claims.sum_spec_instance

end RefKimp.Pins
