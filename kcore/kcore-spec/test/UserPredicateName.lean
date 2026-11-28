import KcoreSpec.Parse

namespace KCore.UserPredicateName

open Parse KoreAML

/-- A declaration read as the text's own goes through the ordinary production reader,
which uses the written equations, unless it is a clauseless parameter or an overload. -/
theorem mem_prodSyms_of_user {E : Env} {l : List Kore.Sentence} {s : Kore.SentenceSymbol}
    (hm : .symbol s ∈ l) (hr : isReadIn (scanCtx l) (.symbol s) = true)
    (hu : scanUserSym (scanCtx l).generated.contains (.symbol s) = some s)
    (hc : s.symbol.ident.ident.name ∉ E.clauseless)
    (ho : s.symbol.ident.ident.name ∉ E.ovlNames) :
    s ∈ prodSyms (scan l) E := by
  have hs : s ∈ (scan l).userSyms :=
    List.mem_filterMap.mpr ⟨_, List.mem_filter.mpr ⟨hm, hr⟩, hu⟩
  simp [prodSyms, hs, hc, ho]

private def decl := symbolDecl "LblisWidget" ["K"] "Bool" [attr "function"]
private def sortDecl : Kore.Sentence := .sort ⟨⟨⟨"SortWidget"⟩⟩, [], []⟩
private def userNames (l : List Kore.Sentence) := (scan l).userSyms.map (·.symbol.ident.ident.name)
private def generatedNames (l : List Kore.Sentence) := (scan l).genSyms.map (·.symbol.ident.ident.name)

-- The symbol can precede its sort declaration. Only the sort declaration changes the reading.
#guard userNames [decl] == ["LblisWidget"] && (generatedNames [decl]).isEmpty
#guard (userNames [decl, sortDecl]).isEmpty && generatedNames [decl, sortDecl] == ["LblisWidget"]
#guard (declaredSortNames (scanText [])).contains "KItem"
#guard !genEqnFn (scan [decl]) "LblisWidget" && genEqnFn (scan [decl, sortDecl]) "LblisWidget"

-- MInt has a registry slot but no predicate. Without a declaration of MInt,
-- this function belongs to the text even during the scan, before it receives a number.
private def isMint := symbolDecl "LblisMInt" ["K"] "Bool" [attr "function"]
#guard userNames [isMint] == ["LblisMInt"] && (generatedNames [isMint]).isEmpty
#guard !isNoPredName { Names.empty with cellText := some (scanText []) } "LblisMInt"

/-- A hand-written module with an empty k cell, the generated counter, and a
plain sort Widget. Each initializer and the counter getter have one equation. -/
private def widgetText (body : String) : Except String Kore.Definition := do
  let k ← Kore.parseDefinition (r#"[] module WIDGET
    import K []
    sort SortWidget{} []
    sort SortKCell{} []
    sort SortGeneratedTopCell{} []
    sort SortGeneratedCounterCell{} []
    hooked-sort SortInt{} [hasDomainValues{}(), hook{}("INT.Int")]
    symbol Lbl'-LT-'k'-GT-'{}(SortK{}) : SortKCell{} [cell{}(), constructor{}(), functional{}(), injective{}()]
    symbol Lbl'-LT-'generatedCounter'-GT-'{}(SortInt{}) : SortGeneratedCounterCell{} [cell{}(), constructor{}(), functional{}(), injective{}()]
    symbol Lbl'-LT-'generatedTop'-GT-'{}(SortKCell{}, SortGeneratedCounterCell{}) : SortGeneratedTopCell{} [cell{}(), constructor{}(), functional{}(), injective{}()]
    symbol LblinitKCell{}() : SortKCell{} [function{}()]
    symbol LblinitGeneratedCounterCell{}() : SortGeneratedCounterCell{} [function{}()]
    symbol LblinitGeneratedTopCell{}() : SortGeneratedTopCell{} [function{}()]
    symbol LblgetGeneratedCounterCell{}(SortGeneratedTopCell{}) : SortGeneratedCounterCell{} [function{}()]
    "# ++ body ++ "\nendmodule []")
  let some m := k.modules.getLast? | throw "missing WIDGET"
  let eqn := fun f args res pats rhs =>
    equationAx f args res (KoreAML.premise args pats) rhs (.top (srt res)) [uidAttr f]
  let init := fun res rhs => eqn ("Lblinit" ++ res) [] res [] rhs
  let top := ap "Lbl'-LT-'generatedTop'-GT-'"
  let cell := ev "VarCell" (srt "GeneratedCounterCell")
  let eqs := [init "KCell" (ap "Lbl'-LT-'k'-GT-'" [ap "dotk" []]),
    init "GeneratedCounterCell" (ap "Lbl'-LT-'generatedCounter'-GT-'" [.dv (srt "Int") "0"]),
    init "GeneratedTopCell" (top [ap "LblinitKCell" [], ap "LblinitGeneratedCounterCell" []]),
    eqn "LblgetGeneratedCounterCell" ["GeneratedTopCell"] "GeneratedCounterCell"
      [top [ev "VarK" (srt "KCell"), cell]] cell]
  return { k with modules := preludeModules ++ [{ m with sentences := m.sentences ++ eqs }] }

/-- The clause counts in the semantics, then the numbers of declarations,
functional axioms and equations for the same symbol in the emitted module. -/
private def predicateSummary (d : KCore.Definition) (ss : List Kore.Sentence) (sort : String) :=
  let n := isLabel sort
  let fns := d.sem.allFns.filter fun f => d.sem.symName f.label == n
  (fns.map (·.clauses.length),
   (ss.filterMap scanSym).countP (·.symbol.ident.ident.name == n),
   (ss.filterMap functionalSym?).countP (·.1 == n),
   (ss.filterMap scanEqn).countP (·.fn == n))

/--
info: Widget ([], 0, 0, 0)
#Tok ([2], 1, 1, 2)
LblisWidget: no declaration in scope
-/
#guard_msgs in
#eval show IO Unit from do
  let k ← IO.ofExcept (widgetText "")
  let .ok d := Parse.parse k | throw (IO.userError "sort without predicate refused")
  unless d.sem.userSorts.any (d.sem.sortName · == "Widget") do throw (IO.userError "missing Widget")
  let some m := d.emit.modules.getLast? | throw (IO.userError "missing emitted module")
  IO.println s!"Widget {repr (predicateSummary d m.sentences "Widget")}"
  let java ← IO.ofExcept (← Kore.parseFile "f2-examples/hashsort.kompile.kore")
  let .ok dj := Parse.parse java | throw (IO.userError "declared #Tok predicate refused")
  let some mj := dj.emit.modules.getLast? | throw (IO.userError "missing emitted module")
  IO.println s!"#Tok {repr (predicateSummary dj mj.sentences "'Hash'Tok")}"
  let bad ← IO.ofExcept (widgetText "axiom{} LblisWidget{}(dotk{}()) []")
  let .error r := Parse.parse bad | throw (IO.userError "undeclared application accepted")
  unless r.reason == .undeclaredUse do throw (IO.userError s!"unexpected refusal: {repr r.reason}")
  IO.println r.detail

end KCore.UserPredicateName
