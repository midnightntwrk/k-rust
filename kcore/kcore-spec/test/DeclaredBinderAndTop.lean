import KcoreSpec.DeclaredRuleBinder
import KcoreSpec.Kore.KoreTerm
import KcoreSpec.NoModel
import KcoreSpec.Account
import KcoreSpec.Features

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace KCore.DeclaredBinderAndTop
open ML

kore_term intTop from "test/fixtures/kk-t306-eq-rhs-top-not/definition.kore"

theorem intTop_noModel {M : Type} [Inhabited M] (I : Interpretation KoreAML.Sym M) :
    ¬ (I ⊧ᴵP Spec.specFull intTop) :=
  TopFunctionConflict.check_noModel (by decide +kernel)

/- Only the e(y) branch needs a variable of Empty. The other disjunct and the vacuous
existential produce d and c(a), respectively. All three rewrite to b. -/
#eval show IO Unit from do
  let path := "test/fixtures/kk-t192-sort-no-constructor/definition.kore"
  let k ← IO.ofExcept (Kore.parseDefinition (← IO.FS.readFile path))
  let .ok d := Parse.parse k | throw (IO.userError "declared carrier refused")
  let branches := d.sem.rules.map fun r =>
    let names := fun (t : Term) => (t.syms.map d.sem.symName).filter
      (fun n => ["Lbla", "Lblb", "Lblc", "Lbld", "Lble"].contains n)
    (names r.lhs, names r.rhs, (r.vars.map d.sem.sortName).count "Empty")
  unless branches.length == 3 && branches.contains (["Lble"], ["Lblb"], 1) &&
      branches.contains (["Lbld"], ["Lblb"], 0) && branches.contains (["Lblc","Lbla"], ["Lblb"], 0) do
    throw (IO.userError s!"unexpected rule branches {repr branches}")

#eval show IO Unit from do
  let path := "test/fixtures/kk-t306-eq-rhs-top-not/definition.kore"
  let k ← IO.ofExcept (Kore.parseDefinition (← IO.FS.readFile path))
  let .error r := Parse.parse k | throw (IO.userError "accepted inconsistent integer equation")
  unless r.reason == .functionBoundConflict && (Parse.refusals k).map (·.reason) == [.functionBoundConflict] &&
      NoModelCheck.conflictScope? [] [] k == some .specFull do
    throw (IO.userError s!"missing specFull contradiction: {r.toText}")
  let unbounded (s : Kore.Sentence) : Kore.Sentence := match s with
    | .symbol d => if d.symbol.ident.ident.name == "Lblf" then
        .symbol { d with attributes := d.attributes.filter (·.head.ident.name != "function") }
      else s
    | _ => s
  let edited := { k with modules := k.modules.map fun m => { m with sentences := m.sentences.map unbounded } }
  if TopFunctionConflict.check edited then throw (IO.userError "top equation certified without its bound")
  let disabled (s : Kore.Sentence) : Kore.Sentence := match s with
    | .axiom ax => match ax.pattern with
      | .implies sort _ eq@(.equals _ _ (.app f _ _) _) =>
        if f.ident.name == "Lblf" then .axiom { ax with pattern := .implies sort (.bottom sort) eq } else s
      | _ => s
    | _ => s
  let guarded := { k with modules := k.modules.map fun m => { m with sentences := m.sentences.map disabled } }
  if TopFunctionConflict.check guarded then throw (IO.userError "top equation certified under a false premise")

end KCore.DeclaredBinderAndTop
