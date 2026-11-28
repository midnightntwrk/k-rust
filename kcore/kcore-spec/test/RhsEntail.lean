import KcoreSpec.RhsEntail
import KcoreSpec.Kore.Build

namespace RhsEntailTest
open KCore KoreAML RhsEntail

#check rhsEntailed_sound
#print axioms rhsEntailed_sound

private def B := srt "Bool"
private def topB := Kore.Pattern.top B
private def basePre := premise [] []
private def lit (b : Bool) := dv "Bool" (toString b)
private def boolEq (out : Kore.KSort) (p q : Kore.Pattern) := Kore.Pattern.equals B out p q

private def clause (pre rhs post : Kore.Pattern) :=
  equationAx "f" [] "Bool" pre rhs post []

private def item (pre rhs post : Kore.Pattern) : Item :=
  match clause pre rhs post with
  | .axiom ax => trAxiom [] [] ⟨0, "kernel", ax⟩
  | _ => ⟨"", "", [], .bottom⟩

private def text (rhs : Kore.Pattern) (total := false) : Kore.Definition :=
  let decls := [Kore.Sentence.hookedSort ⟨⟨⟨"SortBool"⟩⟩, [], [attrStr "hook" "BOOL.Bool"]⟩,
    symbolDecl "f" [] "Bool" [attr "function"]]
  ⟨[], [⟨⟨⟨"M"⟩⟩, decls ++ (if total then [functionalAx "f" [] "Bool"] else []) ++
    [clause basePre rhs topB], []⟩]⟩

private def expect (name : String) (wanted got : Bool) : IO Unit :=
  unless got == wanted do throw (IO.userError s!"{name}: expected {wanted}, got {got}")

#eval show IO Unit from do
  let k := text (.bottom B)
  expect "empty placeholder" true (rhsEntailed k (item basePre (lit true) (boolEq B (lit false) (lit true))))
  expect "inhabited placeholder" false (rhsEntailed k (item basePre (lit true) (boolEq B (lit true) (lit true))))

private def varB := ev "w" B
private def qualifying (out : Kore.KSort) (p : Kore.Pattern) := boolEq out p (lit true)
private def eligible (p : Kore.Pattern) := Kore.Pattern.and R [.ceil B R p, qualifying R p]

#eval show IO Unit from do
  let written := Kore.Pattern.exist B (evar "w" B) (.and B [varB, qualifying B varB])
  let k := text written true
  for b in [true, false] do
    let pre := Kore.Pattern.and R [basePre, eligible (lit b)]
    expect "literal branch" true (rhsEntailed k (item pre (lit b) topB))
  let whenTrue := Kore.Pattern.and R [basePre, eligible (lit true)]
  expect "wrong result in true branch" false (rhsEntailed k (item whenTrue (lit false) topB))
  let emptyPre := Kore.Pattern.and R [basePre, .not R (.exist R (evar "w" B) (eligible varB))]
  expect "empty branch" true (rhsEntailed k (item emptyPre (lit true) (boolEq B (lit false) (lit true))))

private def witness (post : Kore.Pattern) :=
  Kore.Pattern.exist B (evar "w" B) (.and B [varB, topB, post])

#eval show IO Unit from do
  let empty := Kore.Pattern.bottom B
  let k := text (.or B [empty, lit false])
  let mem := fun p => Kore.Pattern.in B B varB p
  expect "membership in union" true (rhsEntailed k (item basePre (witness (.or B [mem empty, mem (lit false)])) topB))
  expect "missing union alternative" false (rhsEntailed k (item basePre (witness (mem empty)) topB))

/- Exercise the settled-source lookup as well as the premise comparison. The lower
equation has both marks and keeps the negated application of its positive sibling. -/
#eval show IO Unit from do
  let var := fun n => ev n B
  let own := fun req n => Kore.Pattern.and R [req, argsConj 0 [("Bool",var n)]]
  let ex := fun n => Kore.Pattern.exist R (evar n B)
  let positive := fun n => qualifying R (var n)
  let blocked := fun p => Kore.Pattern.not R (anyOf [p])
  let srcHigh := own (positive "A") "A"
  let srcLow := Kore.Pattern.and R [blocked (ex "G" (own (positive "G") "G")), own (.top R) "Z"]
  let low := fun n => Kore.Pattern.and R [own (.top R) n, .not R (positive n)]
  let high := Kore.Pattern.and R [blocked (ex "W" (low "W")), own (positive "V") "V"]
  let eqn := fun pre rhs => equationAx "f" ["Bool"] "Bool" pre rhs topB
  let decls := [Kore.Sentence.sort ⟨⟨⟨"SortBool"⟩⟩, [], []⟩, symbolDecl "f" ["Bool"] "Bool" [attr "function"]]
  let theory := fun eqs => (⟨[], [⟨⟨⟨"M"⟩⟩, decls ++ eqs, []⟩]⟩ : Kore.Definition)
  let k := theory [eqn srcHigh (var "A") [], eqn srcLow (lit false) [attr "owise", attrStr "priority" "40"]]
  let generated := fun pre rhs => match eqn pre rhs [] with
    | .axiom ax => trAxiom [] [] ⟨0, "kernel", ax⟩
    | _ => ⟨"", "", [], .bottom⟩
  expect "marked clause" true (rhsEntailed k (generated (low "V") (lit false)))
  expect "restricted sibling" true (rhsEntailed k (generated high (var "V")))
  expect "missing guard" false (rhsEntailed k (generated (own (.top R) "V") (lit false)))
  let intersection := own (qualifying R (.and B [var "A", lit true])) "A"
  expect "conjunct-wise requires" true (rhsEntailed (theory [eqn intersection (lit true) []])
    (generated (own (positive "V") "V") (lit true)))

end RhsEntailTest
