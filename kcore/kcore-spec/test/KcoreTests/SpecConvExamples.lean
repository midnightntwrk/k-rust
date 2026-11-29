import KcoreSpec.SpecConv

set_option autoImplicit false

namespace KCore.Spec

open ML KoreAML

section Tests

private def srt (n : String) : Kore.KSort := .ctor ⟨⟨n⟩⟩ []
private def ap (n : String) (args : List Kore.Pattern := []) : Kore.AppPattern := ⟨⟨⟨n⟩⟩, [], args⟩
private def S : Kore.KSort := srt "SortS"
private def X : Kore.Pattern := ev "X" S
private def f (n : String) (xs : List Kore.Pattern) : Kore.Pattern := .app ⟨⟨n⟩⟩ [] xs
private def sym1 (n : String) (as : List Kore.KSort) (r : Kore.KSort) (ats : List Kore.AppPattern) :
    Kore.Sentence := .symbol ⟨⟨⟨⟨⟨n⟩⟩, []⟩⟩, as, r, ats⟩

/-- `\rewrites{S}(\and{S}(a(X), \top), \and{S}(b(X), \top))` with attributes. -/
private def rw (b : String) (ats : List Kore.AppPattern) : Kore.Sentence :=
  .axiom ⟨[], .rewrites S (.and S [f "a" [X], .top S]) (.and S [f b [X], .top S]), ats⟩

private def stepText (extra : List Kore.Sentence) : Kore.Definition :=
  ⟨[], [⟨⟨⟨"M"⟩⟩, [.sort ⟨⟨⟨"SortS"⟩⟩, [], []⟩,
    sym1 "a" [S] S [ap "constructor"], sym1 "b" [S] S [ap "constructor"],
    sym1 "c" [S] S [ap "constructor"], sym1 "d" [S] S [ap "constructor"],
    -- 1: priority 40; 2: no mark (50); 3: owise (200)
    rw "b" [ap "priority" [.string "40"]], rw "c" [], rw "d" [ap "owise"]] ++ extra, []⟩]⟩

private def L (_ : String) : Kore.Pattern := .and S [f "a" [X], .top S]
private def R (b : String) : Kore.Pattern := .and S [f b [X], .top S]
private def ceilR (b : String) : Kore.Pattern := .ceil S S (R b)
private def appU (b : String) : Kore.Pattern := .and S [L b, .ceil S S (f b [X])]
private def exX (φ : Kore.Pattern) : Kore.Pattern := .exist S (evarK "X" S) φ

/-- The numbers: 40, 50, 200; owise beside 200 is 200; owise beside 40 states two; a non-numeral is
unread, and "-1" is a negative numeral ("-0" is not). -/
example : [numOf [ap "priority" [.string "40"]], numOf [], numOf [ap "owise"],
    numOf [ap "owise", ap "priority" [.string "200"]],
    numOf [ap "owise", ap "priority" [.string "40"]], numOf [ap "priority" [.string "x1"]],
    numOf [ap "priority" [.string "-1"]], numOf [ap "priority" [.string "-0"]]] =
    [.is 40, .is 50, .is 200, .is 200, .clash [40] true, .unread false, .unread true, .unread false] := by
  decide

/-- The written rewrite axioms are left out of the written part, citing kk:t02-step-successors. -/
example : (droppedAxioms (stepText [])).map (fun p => (p.1.index, p.2)) =
    [(1, "kk:t02-step-successors"), (2, "kk:t02-step-successors"), (3, "kk:t02-step-successors")] := by decide

/-- Spec: rule 1 (40) has no competitor, so its sentence reads no App': `⌈R⌉` only. -/
example : (stepSpec (stepText [])).map (·.1) = [1] := by decide

example : stepSpec (stepText []) =
    [(1, ⟨[], .rewrites S (.and S [L "b", ceilR "b"]) (R "b"), [ap "priority" [.string "40"]]⟩)] := by
  decide

/-- One rule with a priority competitor, under `applied-blocks`: rule 2 (50) is guarded by rule 1's
left side under `∃X`. -/
example : (stepReading (stepText []) .appliedBlocks).head? =
    some (2, ⟨[], .rewrites S (.and S [L "c", .not S (exX (L "b")), ceilR "c"]) (R "c"), []⟩) := by
  decide

/-- The same rule under `undefined-rhs-does-not-block`: the competitor's App' holds `⌈b(X)⌉`. -/
example : (stepReading (stepText []) .undefinedRhs).head? =
    some (2, ⟨[], .rewrites S (.and S [L "c", .not S (exX (appU "b")), ceilR "c"]) (R "c"), []⟩) := by
  decide

/-- The owise rule (200) is guarded by both rules of smaller number. -/
example : ((stepReading (stepText []) .appliedBlocks).find? (·.1 = 3)).map (·.2) =
    some ⟨[], .rewrites S (.and S [L "d", .not S (.or S [exX (L "b"), exX (L "c")]), ceilR "d"]) (R "d"),
      [ap "owise"]⟩ := by
  decide

/-- The closure under `applied-blocks`: one disjunct per rule, each its restricted left side and
`Y ∈ R` under `∃X`. -/
example : ((stepReading (stepText []) .appliedBlocks).find? (·.1 = 0)).map (·.2) =
    some ⟨[], .implies S (.next S (ev "Y" S)) (.or S [
      exX (.and S [.and S [L "b", ceilR "b"], .in S S (ev "Y" S) (R "b")]),
      exX (.and S [.and S [L "c", .not S (exX (L "b")), ceilR "c"], .in S S (ev "Y" S) (R "c")]),
      exX (.and S [.and S [L "d", .not S (.or S [exX (L "b"), exX (L "c")]), ceilR "d"],
        .in S S (ev "Y" S) (R "d")])]), []⟩ := by
  decide

/-- No rule is open, and every competitor's right side has R°. -/
example : stepOpen (stepText []) = [] ∧ rhsUnformed (stepText []) = [] := by
  decide

private def p (n : String) : Kore.AppPattern := ap "priority" [.string n]

/-- owise beside `priority{}("40")` (rule 4) beside rules of 40, 50 and 200: the point of
kk:t424-rewrite-owise-beside-another-priority bears.
Rule 4's own sentence is open (40 is below it at 200 only), and so are rules 2 and 3 (50 and 200:
rule 4 is below each at 40 only) and the closure. Rule 1 (40) keeps its form: rule 4 is below it
under neither number. The names are t424's two. -/
example : stepOpen (stepText [rw "b" [ap "owise", p "40"]]) =
    [.rule 2 (.dependsOn 4), .rule 3 (.dependsOn 4), .rule 4 (.clash [40] true), .closure S (.dependsOn 4)] ∧
    (StepOpen.rule 2 (.dependsOn 4)).keys (stepText [rw "b" [ap "owise", p "40"]]) =
      ["kk:t424-rewrite-owise-beside-another-priority#priority-attribute",
       "kk:t424-rewrite-owise-beside-another-priority#priority-owise"] ∧
    (stepSpec (stepText [rw "b" [ap "owise", p "40"]])).map (·.1) = [1] ∧
    stepReading (stepText [rw "b" [ap "owise", p "40"]]) .appliedBlocks = [] := by
  decide

/-- Two numbers both below every other rule's (10 and 20, below 40): nothing is open
(kk:t410-two-priority-attributes (4)). Rule 4 has no competitor under either number, and is one of
each other rule under both. One number stated twice is that number. -/
example : numOf [p "10", p "010"] = .is 10 ∧
    stepOpen (stepText [rw "b" [p "10", p "20"]]) = [] ∧
    (stepSpec (stepText [rw "b" [p "10", p "20"]])).map (·.1) = [4] ∧
    ((rules (stepText [rw "b" [p "10", p "20"]])).head?.map fun r =>
      (ruleState (rules (stepText [rw "b" [p "10", p "20"]])) r).toOption.map (·.map (·.ad.index))) =
        some (some [4]) := by
  decide

/-- A priority of another form (`"+5"`, `" 5"`, no string) beside rules of 40, 50 and 200: open
with no default, and so are every other rule of its sort and the closure there, named under
`kk:t409-priority-not-numeral`. -/
example : [numOf [p "+5"], numOf [p " 5"], numOf [ap "priority"], numOf [p "060"]] =
      [.unread false, .unread false, .unread false, .is 60] ∧
    stepOpen (stepText [rw "b" [p "+5"]]) =
      [.rule 1 (.dependsOn 4), .rule 2 (.dependsOn 4), .rule 3 (.dependsOn 4), .rule 4 .unread,
       .closure S (.dependsOn 4)] ∧
    (StepOpen.rule 1 (.dependsOn 4)).keys (stepText [rw "b" [p "+5"]]) = unreadKeys := by
  decide

/-- A text of the given rewrite axioms at `SortS{}`, indexed from 1. -/
private def onlyText (rs : List Kore.Sentence) : Kore.Definition :=
  ⟨[], [⟨⟨⟨"M"⟩⟩, [.sort ⟨⟨⟨"SortS"⟩⟩, [], []⟩,
    sym1 "a" [S] S [ap "constructor"], sym1 "b" [S] S [ap "constructor"],
    sym1 "c" [S] S [ap "constructor"]] ++ rs, []⟩]⟩

private def idxs (k : Kore.Definition) (l o : Bool) : List (Option (List Nat)) :=
  (rules k).map (competitorsUnder l o (rules k))

/-- kk:t409-priority-not-numeral, where it bears. Alone at its sort, the rule keeps its form: its
sentence (1) and the closure (0) are in spec.
Beside a rule of number 0, that rule's guard is open only under a negative numeral ("-1"): no
number from 0 up is below 0. The unread rule's own sentence is open beside any other rule. -/
example : stepOpen (onlyText [rw "b" [p "x1"]]) = [] ∧
    (stepSpec (onlyText [rw "b" [p "x1"]])).map (·.1) = [1, 0] ∧
    stepOpen (onlyText [rw "b" [p "0"], rw "c" [p "+5"]]) = [.rule 2 .unread, .closure S .unread] ∧
    stepOpen (onlyText [rw "b" [p "0"], rw "c" [p "-1"]]) =
      [.rule 1 (.dependsOn 2), .rule 2 .unread, .closure S (.dependsOn 2)] := by
  decide

/-- Two rules that each state two numbers, {40, 60} beside {50, 70}: one reading of
kk:t410-two-priority-attributes gives both their smaller numbers or both their larger, and the
first is below the second under each, so nothing is open (the test by candidates held both open).
{40, 60} beside {50, 55} parts: 40 is below 50 and 60 is not below 55. -/
example : below (.clash [40, 60] false) (.clash [50, 70] false) = .yes ∧
    belowC (.clash [40, 60] false) (.clash [50, 70] false) = .unsure ∧
    below (.clash [40, 60] false) (.clash [50, 55] false) = .unsure ∧
    stepOpen (onlyText [rw "b" [p "40", p "60"], rw "c" [p "50", p "70"]]) = [] ∧
    idxs (onlyText [rw "b" [p "40", p "60"], rw "c" [p "50", p "70"]]) false false = [some [], some [1]] ∧
    idxs (onlyText [rw "b" [p "40", p "60"], rw "c" [p "50", p "70"]]) true false = [some [], some [1]] := by
  decide

/-! ### The texts of t410, t424 and t422, as data

Each entry's `.kore` text has two rewrite axioms at `SortS{}`, `a => b` (r, index 1) and `a => c`
(r', index 2); here the left side is `a(X)`, which changes no number and no competitor. -/

/-- kk:t410-two-priority-attributes: r states 40 and 60, r' has 50. Under `priority-smaller` r has
no competitor and is r''s; under `priority-larger` r' is r's and has none (`[ruling.kore]`). Both
sentences and the closure are open, under t410's two names. -/
example :
    let k := onlyText [rw "b" [p "40", p "60"], rw "c" []]
    idxs k false false = [some [], some [1]] ∧ idxs k true false = [some [2], some []] ∧
    stepOpen k = [.rule 1 (.clash [40, 60] false), .rule 2 (.dependsOn 1),
      .closure S (.clash [40, 60] false)] ∧
    (stepOpen k).map (·.keys k) = List.replicate 3
      ["kk:t410-two-priority-attributes#priority-smaller", "kk:t410-two-priority-attributes#priority-larger"] := by
  decide

/-- kk:t424-rewrite-owise-beside-another-priority: r has owise and 40, r' has 50. Under
`priority-attribute` r has no competitor and is r''s; under `priority-owise` r' is r's
(`[ruling.kore]`). Open under t424's two names, whatever t410's reading. -/
example :
    let k := onlyText [rw "b" [ap "owise", p "40"], rw "c" [p "50"]]
    idxs k false false = [some [], some [1]] ∧ idxs k true false = [some [], some [1]] ∧
    idxs k false true = [some [2], some []] ∧
    stepOpen k = [.rule 1 (.clash [40] true), .rule 2 (.dependsOn 1), .closure S (.clash [40] true)] ∧
    (stepOpen k).map (·.keys k) = List.replicate 3
      ["kk:t424-rewrite-owise-beside-another-priority#priority-attribute",
       "kk:t424-rewrite-owise-beside-another-priority#priority-owise"] := by
  decide

/-- kk:t422-two-priority-attributes-one-number: "40" and "040" state one number, 40. No reading,
nothing open; r' (50) is guarded by r. -/
example :
    let k := onlyText [rw "b" [p "40", p "040"], rw "c" []]
    (rules k).map (fun r => numOf r.ad.ax.attributes) = [.is 40, .is 50] ∧ stepOpen k = [] ∧
    idxs k false false = [some [], some [1]] ∧ idxs k true true = [some [], some [1]] := by
  decide

/-- An axiom of either form alone at its sort keeps every sentence's form
(kk:c61-rule-owise-prio40-only; kk:t410-two-priority-attributes (4)), and so does one beside
numbers outside its interval only (owise and 40 beside 30 and 250). -/
example : stepOpen (onlyText [rw "b" [ap "owise", p "40"]]) = [] ∧
    stepOpen (onlyText [rw "b" [p "40", p "60"]]) = [] ∧
    stepOpen (onlyText [rw "b" [ap "owise", p "40"], rw "c" [p "30"], rw "c" [p "250"]]) = [] := by
  decide

/-- A variable named `Y` in a rule: the closure's `Y` is renamed. -/
example : ((closureAxiom? (rules (stepText [.axiom ⟨[], .rewrites S (ev "Y" S) (ev "Y" S), []⟩]))
    .appliedBlocks S).map fun ax => match ax.pattern with
      | .implies _ (.next _ y) _ => some y
      | _ => none) = some (some (ev "Y'" S)) := by
  decide

/-! ### The closure at every sort -/

private def T : Kore.KSort := srt "SortT"
private def noSucc (s : Kore.KSort) : Kore.Axiom := ⟨[], .implies s (.next s (ev "Y" s)) (.bottom s), []⟩
private def sortDecl (n : String) : Kore.Sentence := .sort ⟨⟨⟨n⟩⟩, [], []⟩

/-- Rules at one sort: one closure per declared sort, the other's `\bottom`, in spec. -/
example : closureSorts (stepText [sortDecl "SortT"]) (rules (stepText [sortDecl "SortT"])) = [S, T] ∧
    (stepSpec (stepText [sortDecl "SortT"])).map (·.1) = [1, 0] ∧
    (stepSpec (stepText [sortDecl "SortT"])).getLast? = some (0, noSucc T) ∧
    ((stepReading (stepText [sortDecl "SortT"]) .appliedBlocks).filter (·.1 = 0)).length = 1 := by
  decide

/-- No rules: `\bottom` at every sort, all in spec, nothing open. -/
example : let k : Kore.Definition := ⟨[], [⟨⟨⟨"M"⟩⟩, [sortDecl "SortS", sortDecl "SortT"], []⟩]⟩
    stepSpec k = [(0, noSucc S), (0, noSucc T)] ∧ stepReading k .appliedBlocks = [] ∧
      stepReading k .undefinedRhs = [] ∧ stepOpen k = [] := by
  decide

/-- A rule with sort parameters at a sort variable stands at every sort: the closures at `S` and at
`T`, and the guards of the rules it may compete with, are not formed. None is open. -/
example : let k := stepText [sortDecl "SortT",
      .axiom ⟨[⟨⟨⟨"Q"⟩⟩⟩], .rewrites (.var ⟨⟨⟨"Q"⟩⟩⟩) (ev "Z" (.var ⟨⟨⟨"Q"⟩⟩⟩)) (ev "Z" (.var ⟨⟨⟨"Q"⟩⟩⟩)), []⟩]
    stepOpen k = [] ∧ stepUnformed k =
      [.rule 3 (.dependsOn 4), .rule 4 .form, .closure S (.dependsOn 4), .closure T .form] := by
  decide

/-- A rule with a free set variable: its closure and the guards of the rules it competes with are
open, under `kk:t411-rewrite-free-set-variable`. -/
example : let k := stepText [.axiom ⟨[], .rewrites S (.var (.svar ⟨⟨⟨"V"⟩⟩, S⟩)) (ev "Z" S),
      [ap "priority" [.string "10"]]⟩]
    stepOpen k = [.rule 1 (.dependsOn 4), .rule 2 (.dependsOn 4), .rule 3 (.dependsOn 4), .rule 4 .setVar,
      .closure S (.dependsOn 4)] ∧ (StepOpen.closure S (.dependsOn 4)).keys k = setVarKeys := by
  decide

/-- A declared sort with sort parameters opens nothing, and its instances are sorts of the text,
nested ones too: each has its closure (`closureSchema_noRule`). -/
example : let k : Kore.Definition := ⟨[], [⟨⟨⟨"M"⟩⟩, [.sort ⟨⟨⟨"SortL"⟩⟩, [⟨⟨⟨"E"⟩⟩⟩], []⟩, sortDecl "SortT"], []⟩]⟩
    let L := fun (s : Kore.KSort) => Kore.KSort.ctor ⟨⟨"SortL"⟩⟩ [s]
    stepOpen k = [] ∧ stepUnformed k = [] ∧ groundSort k.sortDecls (L T) = true ∧
      groundSort k.sortDecls (L (L T)) = true ∧ groundSort k.sortDecls (L (.var ⟨⟨⟨"E"⟩⟩⟩)) = false ∧
      groundSort k.sortDecls (.ctor ⟨⟨"SortL"⟩⟩ []) = false := by
  decide

/-! ### t03's R° -/

private def Bo : Kore.KSort := srt "SortBool"
private def ensT : Kore.Pattern := .equals Bo S (f "p" [X]) (.dv Bo "true")

/-- R° of `\and(Q, E)` with E of the ensures form is Q; under `\exists ȳ` (t120's shape) it is
`\exists ȳ. Q`; with no `\and` it is R; another `\and` is open, never its first argument. -/
example : rhsCore? S (.and S [f "b" [X], ensT]) = some (f "b" [X]) ∧
    rhsCore? S (.and S [f "b" [X], .top S]) = some (f "b" [X]) ∧
    rhsCore? S (.exist S (evarK "Z" S) (.and S [f "b" [ev "Z" S], ensT])) =
      some (.exist S (evarK "Z" S) (f "b" [ev "Z" S])) ∧
    rhsCore? S (f "b" [X]) = some (f "b" [X]) ∧
    rhsCore? S (.or S [f "b" [X], f "c" [X]]) = some (.or S [f "b" [X], f "c" [X]]) ∧
    rhsCore? S (.and S [f "b" [X], f "c" [X]]) = none ∧
    rhsCore? S (.and S [f "b" [X], .top S, .top S]) = none := by
  decide

/-- The chosen forms: none is left. -/
example : chosenForms = [] := by
  decide

/-- More than one `sortInjection{}()` symbol: the text is in `stepOpen`. -/
example : stepOpen ⟨[], [⟨⟨⟨"M"⟩⟩, [sym1 "i1" [] S [ap "sortInjection"], sym1 "i2" [] S [ap "sortInjection"]],
    []⟩]⟩ = [.injections ["i1", "i2"]] := by
  decide

/-- The image of `\next`'s signature at both sorts of a text with two. -/
example : (nextArityItems ⟨[], [⟨⟨⟨"M"⟩⟩, [sortDecl "SortS", sortDecl "SortT"], []⟩]⟩).map (·.label) =
    ["arity • at SortS{}", "arity • at SortT{}"] := by
  decide

/-! ### The subsort chain A < B < C, and D < C -/

private def A : Kore.KSort := srt "SortA"
private def B : Kore.KSort := srt "SortB"
private def C : Kore.KSort := srt "SortC"
private def D : Kore.KSort := srt "SortD"
private def sv (n : String) : Kore.SortVar := ⟨⟨⟨n⟩⟩⟩

private def subAx (a b : Kore.KSort) : Kore.Sentence :=
  .axiom ⟨[sv "R"], .exist (.var (sv "R")) (evarK "Val" b)
    (.equals b (.var (sv "R")) (ev "Val" b) (injApp "inj" a b (ev "From" a))), [⟨⟨⟨"subsort"⟩⟩, [a, b], []⟩]⟩

private def injSym (n : String) : Kore.Sentence :=
  .symbol ⟨⟨⟨⟨⟨n⟩⟩, [sv "From", sv "To"]⟩⟩, [.var (sv "From")], .var (sv "To"), [ap "sortInjection"]⟩

/-- A text over A < B < C, D < C, with: `e` a constructor; `g` with `unit{}()` on its declaration (as
kompile writes it, kk:t406-ctor-algebraic-attribute [ruling.kore] (1)); `q` assoc, with `functional{}()` only; `o1` and `o2`
an overload family (`symbol-overload`); `fn` a function; `hk` hooked; `par` with a sort parameter;
`dotk` at SortK. -/
private def injText : Kore.Definition :=
  ⟨[], [⟨⟨⟨"M"⟩⟩, [
    injSym "inj",
    sym1 "e" [] C [ap "constructor"], sym1 "g" [C, C] C [ap "constructor", ap "unit" [f "e" []]],
    sym1 "q" [C, C] C [ap "functional"],
    sym1 "o1" [C] C [ap "constructor"], sym1 "o2" [B] C [ap "constructor"],
    sym1 "fn" [C] C [ap "function"],
    .hookedSymbol ⟨⟨⟨⟨⟨"hk"⟩⟩, []⟩⟩, [C], C, [ap "hook" [.string "X.y"]]⟩,
    .symbol ⟨⟨⟨⟨⟨"par"⟩⟩, [sv "S"]⟩⟩, [C], C, []⟩,
    sym1 "dotk" [] sortK [ap "constructor"],
    .axiom ⟨[sv "R"], .equals C (.var (sv "R")) (f "g" [ev "K" C, f "e" []]) (ev "K" C), [ap "unit"]⟩,
    .axiom ⟨[sv "R"], .equals C (.var (sv "R")) (f "q" [f "q" [ev "X" C, ev "Y" C], ev "Z" C])
      (f "q" [ev "X" C, f "q" [ev "Y" C, ev "Z" C]]), [ap "assoc"]⟩,
    .axiom ⟨[sv "R"], .equals C (.var (sv "R")) (f "o1" [injApp "inj" B C (ev "K0" B)]) (f "o2" [ev "K0" B]),
      [⟨⟨⟨"symbol-overload"⟩⟩, [], [f "o1" [], f "o2" []]⟩]⟩,
    subAx A B, subAx B C, subAx D C], []⟩]⟩

/-- The relation: the written pairs and A < C. -/
example : subsortRel injText = [(A, B), (B, C), (D, C), (A, C)] := by decide

/-- The triangle at the one chain A < B < C, t399 (5)'s form. -/
example : (injAxioms injText).take 1 =
    [⟨[sv "R"], .equals C (.var (sv "R")) (injApp "inj" B C (injApp "inj" A B (ev "X" A)))
      (injApp "inj" A C (ev "X" A)), []⟩] := by decide

/-- One triangle, four injectivity sentences, and the injections into C from D apart from those from
B and from A (no common lower sort); B and A into C share A, so they are not apart. -/
example : (injAxioms injText).length = 1 + 4 + 2 ∧
    (injAxioms injText).drop 5 =
    [⟨[], .not C (.and C [injApp "inj" B C (ev "X0" B), injApp "inj" D C (ev "Y0" D)]), []⟩,
     ⟨[], .not C (.and C [injApp "inj" D C (ev "X0" D), injApp "inj" A C (ev "Y0" A)]), []⟩] := by
  decide

/-- Two symbols with `sortInjection{}()`: not ruled (t399 (4)), no injection sentence. -/
example : injAxioms { injText with modules := injText.modules.map fun m =>
    { m with sentences := injSym "inj2" :: m.sentences } } = [] ∧
    ctorApartAxioms { injText with modules := injText.modules.map fun m =>
      { m with sentences := injSym "inj2" :: m.sentences } } = [] := by decide

/-- t401 (1) in spec: the constructor `e` and the assoc symbol `q` apart from each injection into C,
`c(X1, …, Xn)` against `inj{S',C}(Y0)`. Out: `inj` (sortInjection), `g` (unit), `o1` and `o2`
(named by a symbol-overload axiom), `fn` (function), `hk` (hooked), `par` (a sort parameter: open). -/
example : ctorApartAxioms injText =
    [⟨[], .not C (.and C [f "e" [], injApp "inj" B C (ev "Y0" B)]), []⟩,
     ⟨[], .not C (.and C [f "e" [], injApp "inj" D C (ev "Y0" D)]), []⟩,
     ⟨[], .not C (.and C [f "e" [], injApp "inj" A C (ev "Y0" A)]), []⟩,
     ⟨[], .not C (.and C [f "q" [ev "X1" C, ev "X2" C], injApp "inj" B C (ev "Y0" B)]), []⟩,
     ⟨[], .not C (.and C [f "q" [ev "X1" C, ev "X2" C], injApp "inj" D C (ev "Y0" D)]), []⟩,
     ⟨[], .not C (.and C [f "q" [ev "X1" C, ev "X2" C], injApp "inj" A C (ev "Y0" A)]), []⟩] ∧
    paramOpen injText = [("kk:t401-inj-ctor-distinct", "par"), ("kk:t400-ctor-functional", "par")] := by decide

/-- The head of an injectivity sentence `\implies(\and(h(…), h(…)), …)`. -/
private def injectiveAt? (ax : Kore.Axiom) : Option String :=
  match ax.pattern with
  | .implies _ (.and _ [.app h _ _, .app _ _ _]) _ => some h.ident.name
  | _ => none

/- The general overload and the anywhere equation give values at their left heads.
The specific overload, the head in the premise and the head of a simplification retain self-no-confusion.
Comparing the entire list also checks that the reading contributes no functional sentence. -/
#guard
  let inj := ap "injective"
  let both := [inj, ap "function", ap "anywhere"]
  let term := fun n => f n [X]
  let equation := fun l r => Kore.Pattern.equals S S l r
  let k := onlyText [
    sym1 "general" [S] S [inj], sym1 "specific" [S] S [inj],
    sym1 "guarded" [S] S both, sym1 "premise" [S] S both,
    sym1 "lemma" [S] S [inj], sym1 "functionOnly" [S] S [inj, ap "function"],
    sym1 "unmarked" [S] S [], sym1 "withUnit" [S, S] S [inj, ap "unit" [f "e" []]],
    sym1 "e" [] S [inj],
    .axiom ⟨[], equation (term "general") (term "specific"),
      [ap "symbol-overload" [f "general" [], f "specific" []]]⟩,
    .axiom ⟨[], .forall S (evarK "X" S) (.implies S (term "premise")
      (equation (.and S [.top S, term "guarded"]) X)), []⟩,
    .axiom ⟨[], equation (term "lemma") X, [ap "simplification"]⟩,
    .axiom ⟨[], .exist S (evarK "Y" S) (equation (term "specific") (ev "Y" S)), []⟩]
  let expected := (symDecls k).filter (fun d => ["specific", "premise", "lemma", "e"].contains d.name)
  readingAxioms k .injectiveAttr == expected.map noConfusionSelf

/- A single subsort edge leaves the injection its self-no-confusion sentence.
Adding a second edge materialises a triangle equation headed by the injection. -/
#guard
  let inj := match injSym "inj" with
    | .symbol d => Kore.Sentence.symbol { d with attributes := ap "injective" :: d.attributes }
    | s => s
  let k := onlyText [inj, subAx A B]
  readingAxioms k .injectiveAttr == ((symDecls k).filter (·.name == "inj")).map noConfusionSelf &&
    (readingAxioms (onlyText [inj, subAx A B, subAx B C]) .injectiveAttr).isEmpty

/-- The `ctorNoConfusion` reading (t396) skips the constructor `g` carrying `unit{}(e{}())`
(kk:t100-ctor-unit [ruling.kore] (4)). On this text it supplies injectivity at `e`, `o1`, `o2`
and `dotk`, and t399 supplies it at the four injections. t401 admits `q` for apartness only,
and t400's value sentences supply no injectivity. -/
example : ((readingAxioms injText .ctorNoConfusion ++ injAxioms injText ++ ctorApartAxioms injText ++
      readingAxioms injText .ctorsForSort ++ ((ConvReading.ctorOneValue :: ConvReading.ctorDefined ::
        [.overloadEqual, .overloadEqualCoveredOnly, .overloadDistinct, .overloadAsWritten]).flatMap
          fun C => (convReadingAxioms injText C).map (·.2))).filterMap injectiveAt?) =
    ["e", "o1", "o2", "dotk", "inj", "inj", "inj", "inj"] := by decide

/-- The overload family `o1`, `o2`: out of t401's scope, and t407's readings state nothing (no form). -/
example : overloadNamed injText "o1" ∧ overloadNamed injText "o2" ∧ !overloadNamed injText "e" ∧
    [ConvReading.overloadEqual, .overloadEqualCoveredOnly, .overloadDistinct, .overloadAsWritten].all
      (fun C => (convReadingAxioms injText C).isEmpty) := by decide

/-- t400's test: in, `e`, `g` (unit is not excluded), `q` (no constructor{}() read), `o1`, `o2`; out,
`inj`, `fn`, `hk`, `par` (open) and `dotk` (SortK). Its two readings' sentences at `q` and `e`. -/
example : (oneValueSyms injText).map (·.name) = ["e", "g", "q", "o1", "o2"] ∧
    oneValueAx ⟨"q", [], [C, C], C, false, []⟩ =
      ⟨[sv "R"], .exist (.var (sv "R")) (evarK "Val" C)
        (.equals C (.var (sv "R")) (ev "Val" C) (f "q" [ev "K0" C, ev "K1" C])), []⟩ ∧
    (convReadingAxioms injText .ctorDefined).head? = some (0, ⟨[sv "R"], .ceil C (.var (sv "R")) (f "e" []), []⟩) := by
  decide

/-- No sortInjection symbol, no injection sentences. -/
example : injAxioms (stepText []) = [] := by decide

/-- The two no-confusion sentences and one-step coverage of the sequence constructors. -/
example : let KI := srt "SortKItem"
    readingAxioms ⟨[], [⟨⟨⟨"M"⟩⟩, [
      sym1 "kseq" [KI, sortK] sortK [ap "constructor"], sym1 "dotk" [] sortK [ap "constructor"]], []⟩]⟩ .ctorsForSort =
    [⟨[], .not sortK (.and sortK [f "kseq" [ev "X0" KI, ev "X1" sortK], f "dotk" []]), []⟩,
     ⟨[], .implies sortK (.and sortK [f "kseq" [ev "X0" KI, ev "X1" sortK], f "kseq" [ev "Y0" KI, ev "Y1" sortK]])
       (f "kseq" [.and KI [ev "X0" KI, ev "Y0" KI], .and sortK [ev "X1" sortK, ev "Y1" sortK]]), []⟩,
     ⟨[], .or sortK [f "dotk" [], .exist sortK (evarK "X0" KI)
       (.exist sortK (evarK "X1" sortK) (f "kseq" [ev "X0" KI, ev "X1" sortK]))], []⟩] := by
  decide

/-- A third constructor of SortK keeps the two no-confusion sentences but prevents two-head coverage.
A sequence signature without the constructor attributes contributes no items. -/
example : let seq := sym1 "kseq" [srt "SortKItem", sortK] sortK
    let dot := sym1 "dotk" [] sortK [ap "constructor"]
    let text := fun ds => (⟨[], [⟨⟨⟨"M"⟩⟩, ds, []⟩]⟩ : Kore.Definition)
    readingAxioms (text [seq [ap "constructor"], dot, sym1 "third" [] sortK [ap "constructor"]])
      .ctorsForSort = (readingAxioms (text [seq [ap "constructor"], dot]) .ctorsForSort).take 2 ∧
    readingAxioms (text [seq [], dot]) .ctorsForSort = [] := by decide


/-! ### Equations: the priority restriction, on the catalogue's shapes as Lean data -/

private def X0 : Kore.Pattern := ev "X0" S
private def X0r : Kore.Pattern := ev "X0'''" S
private def isA (x : Kore.Pattern) : Kore.Pattern := .in S S x (f "a" [])
private def written (rhs : String) : Kore.Pattern :=
  .implies S (isA X0) (.equals S S (f "f" [X0]) (f rhs []))
/-- `f(X0) = rhs` where `X0` is `a`, with attributes. -/
private def eqn (rhs : String) (ats : List Kore.AppPattern) : Kore.Sentence := .axiom ⟨[], written rhs, ats⟩
private def eqText (axs : List Kore.Sentence) : Kore.Definition :=
  ⟨[], [⟨⟨⟨"M"⟩⟩, [.sort ⟨⟨⟨"SortS"⟩⟩, [], []⟩,
    sym1 "a" [] S [ap "constructor"], sym1 "b" [] S [ap "constructor"],
    sym1 "c" [] S [ap "constructor"], sym1 "f" [S] S [ap "function"]] ++ axs, []⟩]⟩
private def eqSents (k : Kore.Definition) : List (Option Kore.Pattern) :=
  (eqns k).map fun e => (eqAxiom? (eqns k) e).map (·.pattern)
/-- A sibling with the same premise applies at `X0` under some matching. -/
private def sib : Kore.Pattern := .exist S (evarK "X0'''" S) (.and S [isA X0r, .in S S X0 X0r])
private def restricted (rhs : String) (sibs : Kore.Pattern) : Kore.Pattern :=
  .implies S (.and S [isA X0, .not S sibs]) (.equals S S (f "f" [X0]) (f rhs []))

/-- kk:t426-eq-owise-beside-numbered-sibling's shape: e (250) is restricted by e' (owise, 200),
which is unchanged. -/
example : eqSents (eqText [eqn "b" [p "250"], eqn "c" [ap "owise"]]) =
    [some (restricted "b" sib), some (written "c")] := by decide +kernel

/-- Each named reading of a doubly marked equation keeps its own premise and restricts
exactly the larger-numbered sibling. -/
example :
    let k := eqText [eqn "b" [ap "owise", p "40"], eqn "c" [p "50"]]
    (eqNumberReading k (Num.equationReading false)).map (·.2.pattern) =
      [written "b", restricted "c" sib] ∧
    (eqNumberReading k (Num.equationReading true)).map (·.2.pattern) =
      [restricted "b" sib, written "c"] ∧
    eqNumberReading k Num.equationPolicy = eqNumberReading k (Num.equationReading false) := by decide +kernel

/-- Numbers 40, 50 and 200 (kk:t12-eq-priority-owise's order): the first as written, the second
restricted by the first, the owise one by both. -/
example : eqSents (eqText [eqn "a" [p "40"], eqn "b" [], eqn "c" [ap "owise"]]) =
    [some (written "a"), some (restricted "b" sib), some (restricted "c" (.or S [sib, sib]))] := by
  decide +kernel

/-- kk:t214-eq-nonexec-owise's shape, in-order: an equation axiom with `non-executable{}()` (50)
restricts its owise sibling as any sibling of a smaller number does. -/
example : eqSents (eqText [eqn "b" [ap "non-executable"], eqn "c" [ap "owise"]]) =
    [some (written "b"), some (restricted "c" sib)] := by decide +kernel

/-- kk:t214-eq-nonexec-owise's shape in spec: the axiom with `non-executable{}()` has no
competitor, so it is in spec as written; its owise sibling's sentence is the entry's point, in
neither spec nor silent. `in-order` states it restricted, `outside-order` as written. -/
example :
    let k := eqText [eqn "b" [ap "non-executable"], eqn "c" [ap "owise"]]
    (eqSpec k).map (·.2.pattern) = [written "b"] ∧ eqOpen k = [.nonExec 2] ∧
    (eqOpen k).map (·.keys k) = [nonExecKeys] ∧
    (eqReading k true).map (·.2.pattern) = [restricted "c" sib] ∧
    (eqReading k false).map (·.2.pattern) = [written "c"] := by decide +kernel

/-- An axiom with `non-executable{}()` and a competitor (40 below its 50) is the entry's point
too: `in-order` restricts it, `outside-order` leaves it as written. -/
example :
    let k := eqText [eqn "a" [p "40"], eqn "b" [ap "non-executable"]]
    (eqSpec k).map (·.2.pattern) = [written "a"] ∧ eqOpen k = [.nonExec 2] ∧
    (eqReading k true).map (·.2.pattern) = [restricted "b" sib] ∧
    (eqReading k false).map (·.2.pattern) = [written "b"] := by decide +kernel

/-- Without the attribute every sentence is in spec, none open, and the two readings state
nothing (kk:t12-eq-priority-owise's order; kk:t426-eq-owise-beside-numbered-sibling's shape). The
written axioms are left out of `specSentences` under kk:t12-eq-priority-owise. -/
example :
    let k := eqText [eqn "b" [p "250"], eqn "c" [ap "owise"]]
    (eqSpec k).map (·.2.pattern) = [restricted "b" sib, written "c"] ∧ eqOpen k = [] ∧
    eqReading k true = [] ∧ eqReading k false = [] ∧
    (droppedAxioms k).map (·.2) = ["kk:t12-eq-priority-owise", "kk:t12-eq-priority-owise"] := by
  decide +kernel

/-- In one text the policy selects the attribute at 40 and owise at 250.
The equation at 40 keeps its premise. Its sibling at 200 is restricted by that premise. -/
example :
    let k := eqText [eqn "b" [ap "owise", p "40"], eqn "c" [p "250", ap "owise"], eqn "a" [p "200"]]
    (eqSpec k).map (·.2.pattern) = [written "b", restricted "c" sib, restricted "a" sib] ∧
    eqOpen k = [] := by decide +kernel

/-- The smaller explicit rank guards the same sibling in both attribute orders. -/
example :
    let sentences := fun marks =>
      (convReadingAxioms (eqText [eqn "b" marks, eqn "c" []]) .prioritySmaller).map (·.2.pattern)
    sentences [p "60", p "40"] = [written "b", restricted "c" sib] ∧
      sentences [p "40", p "60"] = [written "b", restricted "c" sib] := by decide +kernel

/-- The policy chooses different sources in the same definition. -/
example :
    let k := onlyText [rw "b" [ap "owise", p "40"], rw "c" [p "250", ap "owise"], rw "b" [p "200"]]
    let rs := rules k
    let number := selectedRuleNumber [.rulePriorityAttribute, .rulePriorityOwise]
    rs.map (fun r => (ruleState rs r number).toOption.map (·.map (·.ad.index))) =
      [some [], some [1], some [1]] := by decide +kernel

/-- An unstated natural rank cannot precede rank zero, even when written "-1". -/
example :
    let k := onlyText [rw "b" [p "0"], rw "c" [p "-1"]]
    let rs := rules k
    rs.map (fun r => (ruleState rs r (selectedRuleNumber [.unstatedPriority])).toOption.map List.length) =
      [some 0, none] := by decide +kernel

/-- A bare `\equals` with `priority{}("40")` is no equation axiom: it is not ranked, and the
equation of 50 beside it is as written. A simplification axiom likewise. -/
example : eqSents (eqText [.axiom ⟨[], .equals S S (f "f" [X0]) (f "b" []), [p "40"]⟩, eqn "c" []]) =
      [some (written "c")] ∧
    eqSents (eqText [eqn "b" [ap "simplification", p "40"], eqn "c" []]) = [some (written "c")] := by
  decide +kernel
/-- The requires reading changes the high-priority rule and the premise that blocks
its sibling. The raw right-side equality is the same under both readings. -/
example :
    let B := KoreAML.srt "Bool"
    let pred := Kore.Pattern.ceil S B X
    let eq := Kore.Pattern.equals B S pred (.dv B "true")
    let raw := Kore.Sentence.axiom ⟨[], .rewrites S (.and S [X, eq]) (.and S [X, eq]), []⟩
    let rs := rules (onlyText [raw, rw "c" [p "60"]])
    let selected := rs.map RuleAx.withPredicateRequires
    let lhs := Kore.Pattern.and S [X, .in B S (.dv B "true") pred]
    rs.map (fun r => (ruleState rs r).toOption.map List.length) = [none, none] ∧
    selected.map (fun r => (ruleState selected r).toOption.map (·.map (·.lhs))) = [some [], some [lhs]] ∧
    selected.head?.map (fun r => (r.lhs, r.rhs)) = some (lhs, .and S [X, eq]) := by
  decide +kernel

/-- The smaller of 40 and 250 on a non-executable clause blocks rank 200.
Neither reading alone resolves the fallback's restriction. -/
example :
    let k := eqText [eqn "b" [ap "non-executable", p "250", p "40"], eqn "c" [ap "owise"]]
    (jointInOrder k [.prioritySmaller, .eqNonExecInOrder]).map (·.2.pattern) =
      [written "b", restricted "c" sib] := by decide +kernel

end Tests

end KCore.Spec
