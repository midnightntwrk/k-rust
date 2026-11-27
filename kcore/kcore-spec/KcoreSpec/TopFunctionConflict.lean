import KcoreSpec.SpecConv

set_option autoImplicit false

/-- A declared nullary sort with the reader's sort name. -/
def KCore.NoModelCheck.declared (k : Kore.Definition) (n : String) : Bool :=
  k.sortDecls.any fun d => d.name == "Sort" ++ n && d.params.isEmpty

namespace KCore.TopFunctionConflict
open ML KoreAML

private abbrev intSort := Cons.sortP "Int"
private abbrev predSort : P := .evar ⟨1⟩
private abbrev varPat (i : Nat) : P := .evar ⟨i⟩

/-- A unary equation at every integer, with top as its result and a trivial ensures. -/
def equation (f : String) : P :=
  let pre := sAnd (sTop predSort) (sAnd (sIn intSort predSort (varPat 2) (varPat 3)) (sTop predSort))
  let eq := sEquals intSort predSort (sym (.symbol f) ⬝ varPat 2) (sAnd (sTop intSort) (sTop intSort))
  guarded [sortGuard ⟨1⟩, (⟨2⟩ : EVar) ∈∈ inhOf intSort, (⟨3⟩ : EVar) ∈∈ inhOf intSort]
    (sImp predSort pre eq ≡ inhOf predSort)

/-- The bound on two results (variables 2 and 4) at the same integer argument (variable 3). -/
def bound (f : String) : P :=
  let app := sym (.symbol f) ⬝ varPat 3
  let pre := sAnd (sIn intSort predSort (varPat 2) app) (sIn intSort predSort (varPat 4) app)
  guarded [sortGuard ⟨1⟩, (⟨2⟩ : EVar) ∈∈ inhOf intSort,
      (⟨3⟩ : EVar) ∈∈ inhOf intSort, (⟨4⟩ : EVar) ∈∈ inhOf intSort]
    (sImp predSort pre (sEquals intSort predSort (varPat 2) (varPat 4)) ≡ inhOf predSort)

private def topHead? (ax : Kore.Axiom) : Option String := do
  let .implies _ _ (.equals _ _ (.app f _ [_]) (.and _ [.top _, .top _])) := ax.pattern | none
  return f.ident.name

/-- Both translated sentences must be present at the same symbol. In particular a restricted
equation with a false premise, a symbol without the bound, or a sort merely named Int cannot
supply this contradiction (kk:t306-eq-rhs-top-not, ruling (5)). -/
def check (k : Kore.Definition) : Bool :=
  (k.axiomDecls.any fun a => (topHead? a.ax).isSome) &&
  (Spec.eqSpec k).any fun row => (topHead? row.2).any fun f =>
    decide ((Spec.axiomItem k ⟨row.1, "kk:t12-eq-priority-owise", row.2⟩).pat = equation f) &&
    (Spec.symDecls k).any (fun d => d.name == f && Spec.hasFunctionBound d &&
      decide ((Spec.readingItem k "kk:t244-eq-many-valued-no-functional" (Spec.functionBoundAxiom d)).pat = bound f)) &&
    NoModelCheck.declared k "Int" && (Spec.intSorts k).any (fun s => decide (s = srt "Int"))

end KCore.TopFunctionConflict
