import KcoreSpec.Parse

open KCore

namespace OverloadMeet

private def sumIE : Kore.SymbolIdent := ⟨⟨"LblsumIE"⟩⟩

/-- Add the other specialization to t197. Mirror sumEI's declaration and its overload equation
by exchanging the two arguments on both sides. The resulting family has no (Int, Int) member. -/
private def mirror : Kore.Sentence → List Kore.Sentence
  | .symbol d =>
    if d.symbol.ident.ident.name != "LblsumEI" then [] else
      [.symbol { d with symbol := { d.symbol with ident := sumIE }, sorts := d.sorts.reverse }]
  | .axiom a =>
    match Parse.overloadSyms? a.attributes, a.pattern with
    | some ("LblsumEE", "LblsumEI"), .equals s t (.app q [] lhs) (.app _ [] rhs) =>
      let attr : Kore.AppPattern := ⟨⟨⟨"symbol-overload"⟩⟩, [], [.app q [] [], .app sumIE [] []]⟩
      let pat := Kore.Pattern.equals s t (.app q [] lhs.reverse) (.app sumIE [] rhs.reverse)
      List.singleton (.axiom { a with pattern := pat, attributes := [attr] })
    | _, _ => []
  | _ => []

/-- A production below both arguments need not be at their meet. Here 42 and 43 are common
lower bounds of 40 and 41. Ordering 43 below 42 makes 42 the meet. -/
private def unaryFamily (args : List Srt) : List CtorSig :=
  args.zipIdx.map fun (s, i) => ⟨nRegSyms + i, [s], Srt.kitem⟩

private def sortOrder (edges : List (Srt × Srt)) : Semantics :=
  { lib := {}, sortNames := [], symNames := [], userSorts := [], ctors := [], fns := [],
    userSubsorts := edges, pgmSort := Srt.k, rules := [] }

private def bounds := [(42, 40), (42, 41), (43, 40), (43, 41)]

#guard !(sortOrder bounds).ovlMeetClosed (unaryFamily [40, 41, 42, 43])
#guard !(sortOrder ((43, 42) :: bounds)).ovlMeetClosed (unaryFamily [40, 41, 43])
#guard (sortOrder ((43, 42) :: bounds)).ovlMeetClosed (unaryFamily [40, 41, 42])
#guard (sortOrder []).ovlMeetClosed (unaryFamily [40, 41])

#eval show IO Unit from do
  let .ok k := Kore.parseDefinition (← IO.FS.readFile "test/fixtures/kk-t197-overload-ctor/definition.kore")
    | throw (IO.userError "t197 KORE parse failed")
  let .ok d := Parse.parse k | throw (IO.userError "t197 refused")
  let c := d.sem
  unless c.ovls.map (c.symName ·.sig.name) == ["LblsumEE"] && c.ovlFamilies.all (c.ovlMeetClosed ·) do
    throw (IO.userError "expected t197's meet-closed sum family")
  let some m := k.modules.getLast? | throw (IO.userError "t197 has no module")
  let extra := m.sentences.flatMap mirror
  unless extra.length == 2 do throw (IO.userError "expected one declaration and one overload equation")
  let fork := { k with modules := k.modules.dropLast ++ [{ m with sentences := m.sentences ++ extra }] }
  match Parse.parse fork with
  | .error r =>
    unless r.reason == .overloadMeetMissing && r.head == "LblsumEE" && r.index.isSome &&
        r.detail.contains "overload-uncovered-arguments" do
      throw (IO.userError s!"unexpected Q/L/R refusal: {repr r}")
  | .ok _ => throw (IO.userError "accepted Q/L/R without an (Int, Int) production")

end OverloadMeet
