/-
  A restricted `[owise]` equation and Γ's item of it, side by side, with the comparisons `renLe`
  makes between them (lane L26; ticket fns-one-point).

  On the catalogue's `empty-module` (the tracked fixture), Γ's item of the `[owise]` equation of
  `isMap` and spec's sentence for the same axiom (kk:t12-eq-priority-owise `[ruling.kore]`, "The
  priority restriction of equations": the written premise and `\not{R}(A_p)`), and the
  comparisons `renLe` makes from the pair down to the first that fails (`failPath`): none now.

  What it printed before `renLe` had the one-point step (commit "kcore L26 (step 1)"): every
  comparison held down to one, under the negation the restriction adds. There `A_p`'s disjunct,
  `∃X0':SortK. ∃VarMap:SortMap. φ(X0', VarMap) ∧ X0 ∈ X0'` (the sibling applies at the argument
  `X0` under some matching: its own argument variable `X0'` bound, and equated with `X0` by
  `\in`), was compared with the operand of Γ's exclusion, `∃VarV0:SortMap. φ(X0, VarV0)`, which
  has the sibling's pattern at `X0` itself; `renLe` paired the binders `∃X0'` and `∃VarV0`, and
  the sort guards differed. The step owed was the one-point step, `∃x'. ψ(x') ∧ x ∈ x'` holds only
  what `ψ(x)` holds (OnePoint.lean), which `renLe` now takes at an existential on its smaller side.

  Spec's sentence entails Γ's item in every interpretation (the case (C)): the two differ in the
  premise only, and Γ's premise is inside spec's. Its operands are spec's written ones up to
  names, and the conjunct the restriction adds, `¬[R] A_p`, contains Γ's `¬[R] (E ∨[R] ⊥[R])`,
  `E` the exclusion: wherever `A_p`'s disjunct holds, its body holds at some `X0'`, the operand
  `X0 ∈ X0'` holds something there, so `X0'` denotes what `X0` does (`OnePoint.forcedBy_interp`),
  and the rest of the body is `E`'s at `X0`.

  `failPath` mirrors `renLe`'s cases but the one-point step: on a pair `renLe` refuses, an
  existential on the smaller side is followed into the bodies with the binders paired.

  It reads a tracked kompiled text (`test/fixtures/check-kk.sh` checks it against kompiled.toml),
  so it is a stage 2 check. Run from the package root: `lake env lean -j1 test/FnsOwiseDiagnosis.lean`.
-/
import KcoreSpec.Parse
import KcoreSpec.TieCheck

open KCore KCore.TieCheck KCore.Faithful KCore.Rename KCore.TieAlpha ML KoreAML

namespace FnsOwiseDiagnosis

/-- A comparison: its case, whether the sides are read the other way round (`g` is then the
larger's), and the two sides. -/
abbrev Step := String × Bool × P × P

def deepest (ps : List (List Step)) : List Step :=
  ps.foldl (fun best p => if p.length > best.length then p else best) []

/-- The comparisons `renLe` makes below a failing one, each with its case and its two sides (`g`
the smaller, `t` the larger), followed down to one that fails with no failing comparison below
it. Where a case asks for some operand among several, the one whose path is the longest is
followed. Empty where `renLe` holds. -/
partial def failPath (fl : Bool) (n : Nat) (ee : List (EVar × EVar)) (se : List (SVar × SVar)) (g t : P) :
    List Step :=
  if renLe n ee se g t then [] else
  let conj : Unit → List Step := fun _ =>
    match conjParts g, conjParts t with
    | none, none => match g, t with
      | .application a b, .application c d =>
        if !renLe n ee se a c then ("application, heads", fl, g, t) :: failPath fl n ee se a c
        else ("application, arguments", fl, g, t) :: failPath fl n ee se b d
      | .implication a b, .implication c d =>
        if !renLe n (sw ee) (sw se) c a then
          ("implication, premises", fl, g, t) :: failPath (!fl) n (sw ee) (sw se) c a
        else ("implication, conclusions", fl, g, t) :: failPath fl n ee se b d
      | .existential x a, .existential y b => ("∃, bodies with the binders paired", fl, g, t) :: failPath fl n ((x, y) :: ee) se a b
      | .mu X a, .mu Y b => ("μ, bodies with the binders paired", fl, g, t) :: failPath fl n ee ((X, Y) :: se) a b
      | _, _ => [("the shapes differ, or two variables do not correspond", fl, g, t)]
    | _, _ =>
      match (conjOps n t).find? fun b => !(conjOps n g).any fun a => renLe n ee se a b with
      | some b => ("conjunctions: an operand of the larger (t) contains no operand of the smaller (g)", fl, g, b) ::
          deepest ((conjOps n g).map fun a => failPath fl n ee se a b)
      | none => []
  match eqParts g, eqParts t with
  | some (a, b), some (a', b') =>
    if !renLe n ee se a a' then ("equations, left sides", fl, g, t) :: failPath fl n ee se a a'
    else if !renEq n ee se b b' then [("equations, right sides (renEq)", fl, b, b')]
    else [("equations: the larger's left side is neither within its right side nor within the smaller's left", fl, a', b')]
  | _, _ => match orParts g, orParts t with
    | some (i, _, _), some (j, _, _) =>
      if !renLe n ee se i j then ("disjunctions, sorts", fl, g, t) :: failPath fl n ee se i j
      else match (orChain i n g).find? fun a => !(orChain j n t).any fun b => renLe n ee se a b with
        | some a => ("disjunctions: an operand of the smaller (g) is in no operand of the larger (t)", fl, a, t) ::
            deepest ((orChain j n t).map fun b => failPath fl n ee se a b)
        | none => []
    | _, _ =>
      match notParts g, notParts t with
      | some (x, i), some (y, j) => match orParts x with
        | some (i', _, _) =>
          if !renLe n ee se i j then ("negations, sorts", fl, g, t) :: failPath fl n ee se i j
          else ("negation of a disjunction (g) and a negation (t): what t negates is in no operand of the disjunction g negates", fl, g, t) ::
            deepest ((orChain i' n x).map fun a => failPath (!fl) n (sw ee) (sw se) y a)
        | none => conj ()
      | _, _ => conj ()

/-- Spec's sentence of the axiom numbered `ax` (a convention's, the restricted equation), Γ's item
that applies `fn` under a negated premise, and `renLe`'s failing path between them, with the sides of its `last` comparisons (none: the cases only). -/
def report (path : String) (ax fn : String) (last : Nat) : IO Unit := do
  let .ok k := Kore.parseDefinition (← IO.FS.readFile path) | throw (IO.userError "KORE read error")
  let .ok d := Parse.parse k | throw (IO.userError "the reader refuses the text")
  let c := d.sem
  let Gi : List (String × List Item) := groups [] [] k
  let conv : List Item := Gi.flatMap fun (g : String × List Item) => if g.1 == "conv" then g.2 else []
  let some sp := conv.find? (fun (i : Item) => (i.label.splitOn s!"axiom {ax} ").length > 1)
    | throw (IO.userError "no such sentence in spec")
  let some it := (fnItems c).find? (fun (i : Item) =>
      ((Print.item i).splitOn s!"{fn} ").length > 1 && ((Print.item i).splitOn "¬[R]").length > 1)
    | throw (IO.userError "no such item")
  if last > 0 then
    IO.println s!"Γ's item:\n  {Print.item it}\nspec's sentence ({sp.label}):\n  {Print.item sp}"
  let steps := failPath false 200 (freeEnv sp.pat it.pat) (freeSEnv sp.pat it.pat) sp.pat it.pat
  IO.println "renLe's failing comparisons, outermost first (g of spec's sentence, t of Γ's item; swapped: the other way round):"
  if steps.isEmpty then IO.println "none: renLe certifies the pair"
  for (s, fl, _, _) in steps do
    IO.println s!"- {s}{if fl then " [swapped]" else ""}"
  for (s, fl, g, t) in steps.drop (steps.length - last) do
    let (ng, nt) := if fl then (it.names, sp.names) else (sp.names, it.names)
    IO.println s!"at: {s}{if fl then " [swapped]" else ""}\n    g: {Print.pp ng 0 g}\n    t: {Print.pp nt 0 t}"

/-! Both sides, and the sides of the last six failing comparisons. -/
#eval report "test/fixtures/kk-empty-module/definition.kore" "117" "isMap" 6

/--
info: renLe's failing comparisons, outermost first (g of spec's sentence, t of Γ's item; swapped: the other way round):
none: renLe certifies the pair
-/
#guard_msgs in
#eval report "test/fixtures/kk-empty-module/definition.kore" "117" "isMap" 0

end FnsOwiseDiagnosis
