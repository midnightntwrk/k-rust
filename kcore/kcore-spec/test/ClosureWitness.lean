import KcoreSpec.ClosureMatch

open KCore KCore.ClosureEntail KoreAML ML

/-- Two inputs of the same sort distinguish a preserved target from one using the other input.
The context records both inputs, so exchanging their binders cannot justify the exchange. -/
private def sharedArgument (useOther : Bool) (resultSort : String) : Bool := Id.run do
  let .ok k := Kore.parseDefinition ("[] module M sort A{} [] sort B{} [] " ++
    "symbol f{}(A{}) : " ++ resultSort ++ "{} [] endmodule []") | return false
  let A := sym (.sort "A")
  let B := sym (.sort "B")
  let x : EVar := ⟨1⟩
  let z : EVar := ⟨2⟩
  let v : EVar := ⟨3⟩
  let y : EVar := ⟨4⟩
  let app := sym (.symbol "f") ⬝ .evar x
  let ctx := fun (p : P) => sym (.symbol "pair") ⬝ p ⬝ .evar z
  let req := sTop A
  let side := sCeil A A (.evar x)
  let written := ((ctx app ⋀ req) ⋀ side) ⋀ (y ∈∈ (.evar x : P))
  let src := sExists x A (sExists z A written)
  let mem := sIn B A (.evar v) app
  let rhs : P := .evar (if useOther then z else x)
  let dst := sExists v B (sExists z A (sExists x A
    ((ctx (.evar v) ⋀ (req ⋀ (mem ⋀ side))) ⋀ (y ∈∈ rhs))))
  return cutDisjunctLe k [] src dst

#guard sharedArgument false "B"
#guard !sharedArgument true "B"
#guard !sharedArgument false "A"

/-- Exercise a single-rule closure with an application cut through the reader and the closure gate.
The same pair of translated disjuncts also tests the arity obligation and successor comparison. -/
def main (paths : List String) : IO Unit := do
  let [path] := paths | throw (IO.userError "expected a kompiled definition")
  let .ok k := Kore.parseDefinition (← IO.FS.readFile path) | throw (IO.userError "KORE parse failed")
  let .ok d := Parse.parse k | throw (IO.userError "semantics reader refused the definition")
  let c := d.sem
  let C := srtOf c topCellSort
  let [r] := Spec.rules k | throw (IO.userError "expected a single rule")
  let some ax := Spec.closureAxiom? [r] .appliedBlocks C | throw (IO.userError "missing closure")
  let .var (.evar y) := Spec.closureY [r] C | throw (IO.userError "missing successor variable")
  let some g := Spec.guardedLhs? .appliedBlocks r [] | throw (IO.userError "missing rule guard")
  let [q] := closureDisjuncts c | throw (IO.userError "expected a single generated disjunct")
  let t := tableOf [] ax.pattern
  let ee := [(t.ev (evarKey y), closureVar c)]
  let written := specDisjunct t k.aliasNames (Spec.freeEVars r.ad.ax.pattern) g y
  unless gates [.appliedRuleBlocks] k c && topMatch k c && cutDisjunctLe k ee (written r.rhs) q do
    throw (IO.userError "typed application cut did not certify the closure")
  let noArity := { k with modules := k.modules.map fun mod =>
    { mod with sentences := mod.sentences.filter fun
      | .symbol _ | .hookedSymbol _ => false
      | _ => true } }
  if cutDisjunctLe noArity ee (written r.rhs) q then
    throw (IO.userError "accepted the witness without its symbol arity")
  if cutDisjunctLe k ee (written (.top C)) q then
    throw (IO.userError "accepted an unconstrained successor")
