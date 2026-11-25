import KcoreSpec.ClosedEntail
import KcoreSpec.ConsEntail
import KcoreSpec.SpecConv

set_option autoImplicit false

/-- A declared nullary sort with the reader's sort name. -/
def KCore.NoModelCheck.declared (k : Kore.Definition) (n : String) : Bool :=
  k.sortDecls.any fun d => d.name == "Sort" ++ n && d.params.isEmpty

namespace KCore.HookEquationConflict
open ML KoreAML

abbrev S := sortP "Int"
abbrev R : P := .evar ⟨1⟩
abbrev X0 : P := .evar ⟨2⟩
abbrev X : P := .evar ⟨3⟩
abbrev X1 : P := .evar ⟨4⟩
abbrev lit (n : Int) := ClosedEntail.dvPat (Lit.int n).text "Int"
abbrev headP (f : String) := sym (.symbol f)

/-- The equation f(X, 1) = X at every integer X, in kompile's membership form. -/
def projection (f : String) : P :=
  let pre := sAnd (sTop R) (sAnd (sIn S R X0 X) (sAnd (sIn S R X1 (lit 1)) (sTop R)))
  guarded [sortGuard ⟨1⟩, (⟨2⟩ : EVar) ∈∈ inhOf S, (⟨3⟩ : EVar) ∈∈ inhOf S, (⟨4⟩ : EVar) ∈∈ inhOf S]
    (sImp R pre (sEquals S R (headP f ⬝ X0 ⬝ X1) (sAnd X (sTop S))) ≡ inhOf R)

/-- The hook gives f(0, 1) = 1. -/
def graph (f : String) : P :=
  guarded [sortGuard ⟨1⟩] (sEquals S R (headP f ⬝ lit 0 ⬝ lit 1) (lit 1) ≡ inhOf R)

def projectionHead? (ax : Kore.Axiom) : Option String :=
  match ax.pattern with
  | .implies _ _ (.equals _ _ (.app h _ [_,_]) (.and _ [.var _, .top _])) => some h.ident.name
  | _ => none

/-- A settled equation and an in-reach hook give different results at (0, 1).
The check reads the equation after priority restriction and verifies both translated sentences. -/
def check (k : Kore.Definition) : Bool :=
  (Spec.eqSpec k).any fun (i, ax) => (projectionHead? ax).any fun f =>
    decide ((Spec.axiomItem k ⟨i, "kk:t12-eq-priority-owise", ax⟩).pat = projection f) &&
    (Spec.symDecls k).any (fun d => d.name == f && decide (Spec.hookReach? k d = some .spec) &&
      (Spec.hookLitAxiom? d [.int 0, .int 1]).any fun a =>
        decide ((Spec.readingItem k "kk:t405-hook-attribute" a).pat = graph f)) &&
    NoModelCheck.declared k "Int" && (Spec.intSorts k).any (fun s => decide (s = srt "Int"))

end KCore.HookEquationConflict

namespace KCore.TotalEnsuresConflict
open ML KoreAML HookEquationConflict

abbrev B := sortP "Bool"
abbrev boolLit (b : Bool) := ClosedEntail.dvPat (Lit.bool b).text "Bool"

def ensuresLaw (f cmp : String) : P :=
  let pre := sAnd (sTop R) (sAnd (sIn S R X0 X) (sTop R))
  let post := sEquals B S (headP cmp ⬝ X ⬝ lit 0) (boolLit true)
  guarded [sortGuard ⟨1⟩, (⟨2⟩ : EVar) ∈∈ inhOf S, (⟨3⟩ : EVar) ∈∈ inhOf S]
    (sImp R pre (sEquals S R (headP f ⬝ X0) (sAnd X post)) ≡ inhOf R)

def functionalLaw (f : String) : P :=
  guarded [sortGuard ⟨1⟩, (⟨3⟩ : EVar) ∈∈ inhOf S]
    (sExists ⟨2⟩ S (sEquals S R X0 (headP f ⬝ X)) ≡ inhOf R)

def falseGraph (cmp : String) : P :=
  guarded [sortGuard ⟨1⟩] (sEquals B R (headP cmp ⬝ lit (-1) ⬝ lit 0) (boolLit false) ≡ inhOf R)

private def heads? (ax : Kore.Axiom) : Option (String × String) :=
  match ax.pattern with
  | .implies _ _ (.equals _ _ (.app f _ [_]) (.and _ [_, .equals _ _ (.app c _ [_,_]) (.dv _ "true")])) =>
    some (f.ident.name,c.ident.name)
  | _ => none

/-- A retained functional sentence requires a result where the equation's postcondition
compares a false hook application with true. The certificate instantiates the comparison at -1 and 0. -/
def check (k : Kore.Definition) : Bool :=
  (Spec.eqSpec k).any fun (i, ax) => (heads? ax).any fun (f,cmp) =>
    decide ((Spec.axiomItem k ⟨i, "kk:t12-eq-priority-owise", ax⟩).pat = ensuresLaw f cmp) &&
    (k.axiomDecls.any fun ad => match ad.ax.pattern with
      | .exist _ _ (.equals _ _ _ (.app h _ [_])) => h.ident.name == f && (Spec.dropOf? k ad).isNone &&
        decide ((Spec.axiomItem k ad).pat = functionalLaw f)
      | _ => false) &&
    ((Spec.symDecls k).any fun d => d.name == cmp && decide (Spec.hookReach? k d = some .spec) &&
      (Spec.hookLitAxiom? d [.int (-1), .int 0]).any fun a =>
        decide ((Spec.readingItem k "kk:t405-hook-attribute" a).pat = falseGraph cmp)) &&
    (NoModelCheck.declared k "Int" && NoModelCheck.declared k "Bool") &&
    (Spec.intSorts k).any (fun s => decide (s = srt "Int")) &&
    (Spec.hookedSorts k "BOOL.Bool").any (fun s => decide (s = srt "Bool"))

end KCore.TotalEnsuresConflict

namespace KCore.ConstructorEquationConflict
open ML KoreAML HookEquationConflict

structure Image where
  fn : String
  ctor : String
  arg : String
  result : String
  deriving Inhabited

def Image.gen (r : Image) : KoreAML.Gen := .ctor ⟨r.ctor, [r.arg], r.result⟩
def nullary (r : Image) (a : String) : KoreAML.Gen := .ctor ⟨a, [], r.result⟩

private def sortName? : Kore.KSort → Option String
  | .ctor c [] => (c.ident.name.dropPrefix? "Sort").map (·.toString)
  | _ => none

def image? (ax : Kore.Axiom) : Option Image := do
  let .implies _ _ (.equals s _ (.app f [] []) (.and _ [.app g [] [.var (.evar y)], .top _])) := ax.pattern | none
  return ⟨f.ident.name, g.ident.name, ← sortName? y.sort, ← sortName? s⟩

def const? (ax : Kore.Axiom) : Option String := do
  let .implies _ _ (.equals _ _ (.app _ [] []) (.and _ [.app a [] [], .top _])) := ax.pattern | none
  return a.ident.name

def eqLaw (r : Image) (a : Option String) : P :=
  let rhs := a.elim (headP r.ctor ⬝ X0) headP
  let gs := if a.isNone then [(⟨2⟩ : EVar) ∈∈ inhOf (sortP r.arg)] else []
  guarded (sortGuard ⟨1⟩ :: gs)
    (sImp R (sAnd (sTop R) (sTop R))
      (sEquals (sortP r.result) R (headP r.fn) (sAnd rhs (sTop (sortP r.result)))) ≡ inhOf R)

/-- Check the finite signature and kept axioms needed to interpret a constructor.
Check the signature before the written axioms, whose translations can be much larger. -/
def stated (k : Kore.Definition) (p : P) : Bool :=
  (Spec.specSentences k).any fun it => decide (it.pat = p)

def eqPat (k : Kore.Definition) (row : Nat × Kore.Axiom) : P :=
  (Spec.axiomItem k ⟨row.1, "kk:t12-eq-priority-owise", row.2⟩).pat

/-- f() = g(Y) for every Y, and f() = a for an inhabited nullary constructor disjoint from g. -/
def different (k : Kore.Definition) (r : Image) : Bool :=
  (Spec.eqSpec k).any fun row => (const? row.2).any fun a =>
    decide (eqPat k row = eqLaw r (some a)) &&
    (ConsEntail.distPremises r.result (nullary r a) r.gen false).all (stated k) &&
    stated k (ConsEntail.nonemptyPat r.arg)

/-- The declaration and the variable table used to instantiate the upper bound at two results of f(). -/
def boundAt (k : Kore.Definition) (r : Image) (d : Spec.SymDecl) : Bool :=
  let ax := Spec.functionBoundAxiom d
  let t := tableOf ax.sortVars ax.pattern
  Spec.hasFunctionBound d && decide (trSort t d.result = sortP r.result) &&
    decide (t.ev (sortVarKey (Spec.freshR d.params)) = ⟨1⟩) &&
    decide (t.ev (.evar "Y1" d.result) = ⟨2⟩) && decide (t.ev (.evar "Y2" d.result) = ⟨3⟩) &&
    decide (tr ⟨t,k.aliasNames⟩ (Spec.appD d (Spec.argVars "X" d.args)) = headP r.fn) &&
    decide (((ax.sortVars.map sortVarKey ++ freeOf [] ax.pattern).eraseDups.map (guardOf t)) =
      [sortGuard ⟨1⟩, (⟨2⟩ : EVar) ∈∈ inhOf (sortP r.result), (⟨3⟩ : EVar) ∈∈ inhOf (sortP r.result)])

/-- f() = g(Y) with Y ranging over the integers and g an injective, total constructor. -/
def same (k : Kore.Definition) (r : Image) : Bool :=
  r.arg == "Int" && NoModelCheck.declared k "Int" &&
    (Spec.intSorts k).any (fun s => decide (s = srt "Int")) &&
    (ConsEntail.injPremises r.result r.gen).all (stated k) &&
    (Spec.symDecls k).any (fun d => d.name == r.fn && boundAt k r d)

/-- The nullary application has a universal equation whose instances conflict. -/
def check (k : Kore.Definition) : Bool :=
  (Spec.eqSpec k).any fun row => (image? row.2).any fun r =>
    decide (eqPat k row = eqLaw r none) && NoModelCheck.declared k r.result &&
    (different k r || same k r)

end KCore.ConstructorEquationConflict

namespace KCore.IdempotentHookConflict
open ML KoreAML HookEquationConflict

def law (f : String) : P :=
  guarded [sortGuard ⟨1⟩, (⟨2⟩ : EVar) ∈∈ inhOf S] (sEquals S R (headP f ⬝ X0 ⬝ X0) X0 ≡ inhOf R)

def graph (f : String) : P :=
  guarded [sortGuard ⟨1⟩] (sEquals S R (headP f ⬝ lit 1 ⬝ lit 1) (lit 0) ≡ inhOf R)

/-- A written idempotency sentence gives 1 at (1, 1), where the hook gives 0. -/
def check (k : Kore.Definition) : Bool :=
  k.axiomDecls.any fun ad => (Spec.idemHead? ad.ax).any fun (f, s) =>
    decide (s = srt "Int") && (Spec.dropOf? k ad).isNone &&
    decide ((Spec.axiomItem k ad).pat = law f) &&
    ((Spec.symDecls k).any fun d => d.name == f && decide (Spec.hookReach? k d = some .spec) &&
      (Spec.hookLitAxiom? d [.int 1, .int 1]).any fun a =>
        decide ((Spec.readingItem k "kk:t405-hook-attribute" a).pat = graph f)) &&
    NoModelCheck.declared k "Int" && (Spec.intSorts k).any (fun t => decide (t = srt "Int"))

end KCore.IdempotentHookConflict

/-- Each alternative checks the theory sentences witnessing a contradiction. -/
def KCore.NoModelCheck.contradiction (k : Kore.Definition) : Bool :=
  TotalEnsuresConflict.check k || ConstructorEquationConflict.check k ||
    HookEquationConflict.check k || IdempotentHookConflict.check k
