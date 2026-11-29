import KcoreSpec.Spec

set_option autoImplicit false

namespace KCore.Spec

open ML KoreAML

section Tests

private def sv (n : String) : Kore.SortVar := ⟨⟨⟨n⟩⟩⟩
private def srt (n : String) : Kore.KSort := .ctor ⟨⟨n⟩⟩ []
private def ap (n : String) (args : List Kore.Pattern := []) : Kore.AppPattern := ⟨⟨⟨n⟩⟩, [], args⟩
private def kv (n : String) (s : Kore.KSort) : Kore.Pattern := .var (.evar (evarK n s))
private def cat (a b : Kore.Pattern) : Kore.Pattern := .app ⟨⟨"Lbl'Unds'Set'Unds'"⟩⟩ [] [a, b]

/-- `axiom{R} \equals{SortSet{},R}(_Set_(K,K), K) [idem{}()]`, K's name a parameter. -/
private def idemAx (x : String) : Kore.Axiom :=
  ⟨[sv "Q"], .equals (srt "SortSet") (.var (sv "Q")) (cat (kv x (srt "SortSet")) (kv x (srt "SortSet")))
    (kv x (srt "SortSet")), [ap "idem"]⟩

private def ctorA : Kore.SentenceSymbol :=
  ⟨⟨⟨⟨⟨"a"⟩⟩, []⟩⟩, [], srt "SortT", [ap "constructor", ap "functional"]⟩
private def ctorB : Kore.SentenceSymbol :=
  ⟨⟨⟨⟨⟨"b"⟩⟩, []⟩⟩, [srt "SortInt"], srt "SortT", [ap "constructor"]⟩

private def tdef (hookName : String) : Kore.Definition :=
  ⟨[], [⟨⟨⟨"M"⟩⟩, [
    .hookedSort ⟨⟨⟨"SortSet"⟩⟩, [], [ap "element" [.app ⟨⟨"LblSetItem"⟩⟩ [] []], ap "hook" [.string "SET.Set"]]⟩,
    .hookedSort ⟨⟨⟨"SortInt"⟩⟩, [], [ap "hook" [.string "INT.Int"]]⟩,
    .sort ⟨⟨⟨"SortT"⟩⟩, [], []⟩,
    .symbol ⟨⟨⟨⟨⟨"LblSetItem"⟩⟩, []⟩⟩, [srt "SortKItem"], srt "SortSet", []⟩,
    .hookedSymbol ⟨⟨⟨⟨⟨"Lbl'Unds'Set'Unds'"⟩⟩, []⟩⟩, [srt "SortSet", srt "SortSet"], srt "SortSet",
      [ap "hook" [.string hookName]]⟩,
    .hookedSymbol ⟨⟨⟨⟨⟨"plus"⟩⟩, []⟩⟩, [srt "SortInt", srt "SortInt"], srt "SortInt",
      [ap "hook" [.string "INT.add"]]⟩,
    .hookedSymbol ⟨⟨⟨⟨⟨"div"⟩⟩, []⟩⟩, [srt "SortInt", srt "SortInt"], srt "SortInt",
      [ap "hook" [.string "INT.tdiv"]]⟩,
    .symbol ctorA, .symbol ctorB,
    -- 1: the idem erratum
    .axiom (idemAx "K"),
    -- 2: a simplification
    .axiom ⟨[], .top (srt "SortT"), [ap "simplification"]⟩,
    -- 3: idem's shape with two different variables: not the form
    .axiom ⟨[sv "R"], .equals (srt "SortSet") (.var (sv "R"))
      (cat (kv "K" (srt "SortSet")) (kv "L" (srt "SortSet"))) (kv "K" (srt "SortSet")), []⟩,
    -- 4: a plain axiom
    .axiom ⟨[], .top (srt "SortT"), []⟩], []⟩]⟩

/- Compiler evidence for the t35 form: kompile k-7.1.337-4a46d1231473,
texts/t398-hooked-algebraic-attribute/kore.txt:20. krust kcompile also wrote it before
3f3f2ac9f (module_to_kore/axioms.rs). -/

/-- The simplification and the idem erratum are left out, each citing its ruling. -/
example : (droppedAxioms (tdef "SET.concat")).map (fun p => (p.1.index, p.2)) =
    [(1, "kk:t35-set-concat-overlap"), (2, "kk:t217-simp-ens")] := by decide

example : (keptAxioms (tdef "SET.concat")).map (·.index) = [3, 4] := by decide

/-- The same sentence at a symbol hooked elsewhere is user text and stays. -/
example : (keptAxioms (tdef "SET.union")).map (·.index) = [1, 3, 4] := by decide

/-- The form is keyed on `hook{}`, not on the keyword: declared with `symbol`, it is dropped alike. -/
example : (keptAxioms { tdef "SET.concat" with modules := (tdef "SET.concat").modules.map fun m =>
    { m with sentences := m.sentences.map fun
      | .hookedSymbol s => .symbol ⟨s.symbol, s.sorts, s.sort, s.attributes⟩
      | x => x } }).map (·.index) = [3, 4] := by decide

/-- The constructors' no-confusion items: each with itself, and `a` with `b`. -/
example : readingAxioms (tdef "SET.concat") .ctorNoConfusion =
    [⟨[], .implies (srt "SortT") (.and (srt "SortT") [.app ⟨⟨"a"⟩⟩ [] [], .app ⟨⟨"a"⟩⟩ [] []])
        (.app ⟨⟨"a"⟩⟩ [] []), []⟩,
     ⟨[], .implies (srt "SortT")
        (.and (srt "SortT") [.app ⟨⟨"b"⟩⟩ [] [kv "X0" (srt "SortInt")], .app ⟨⟨"b"⟩⟩ [] [kv "Y0" (srt "SortInt")]])
        (.app ⟨⟨"b"⟩⟩ [] [.and (srt "SortInt") [kv "X0" (srt "SortInt"), kv "Y0" (srt "SortInt")]]), []⟩,
     ⟨[], .not (srt "SortT") (.and (srt "SortT") [.app ⟨⟨"a"⟩⟩ [] [], .app ⟨⟨"b"⟩⟩ [] [kv "Y0" (srt "SortInt")]]), []⟩] := by
  decide

/-- Only `a` carries `functional`. -/
example : readingAxioms (tdef "SET.concat") .functionalAttr =
    [⟨[sv "R"], .exist (.var (sv "R")) (evarK "Val" (srt "SortT"))
      (.equals (srt "SortT") (.var (sv "R")) (kv "Val" (srt "SortT")) (.app ⟨⟨"a"⟩⟩ [] [])), []⟩] := by
  decide

private def hsym (n : String) (as : List Kore.KSort) (r : Kore.KSort) (attrs : List Kore.AppPattern) :
    Kore.Sentence :=
  .hookedSymbol ⟨⟨⟨⟨⟨n⟩⟩, []⟩⟩, as, r, attrs⟩
private def psym (n : String) (as : List Kore.KSort) (r : Kore.KSort) : Kore.Sentence :=
  .symbol ⟨⟨⟨⟨⟨n⟩⟩, []⟩⟩, as, r, []⟩
private def coll (n hk e : String) : Kore.Sentence :=
  .hookedSort ⟨⟨⟨n⟩⟩, [], [ap "element" [.app ⟨⟨e⟩⟩ [] []], ap "hook" [.string hk]]⟩
private def hk (h : String) : List Kore.AppPattern := [ap "hook" [.string h]]

/-- The library's Int and Set, `^Int`, and two cell collections: a map whose element takes the
key cell and the instance (t39's AcctCellMap) and a set whose element takes a cell. -/
private def hdef : Kore.Definition :=
  ⟨[], [⟨⟨⟨"M"⟩⟩, [
    .hookedSort ⟨⟨⟨"SortInt"⟩⟩, [], hk "INT.Int"⟩,
    .sort ⟨⟨⟨"SortKItem"⟩⟩, [], []⟩,
    coll "SortSet" "SET.Set" "LblSetItem",
    psym "LblSetItem" [srt "SortKItem"] (srt "SortSet"),
    hsym "Lbl'Unds'Set'Unds'" [srt "SortSet", srt "SortSet"] (srt "SortSet") (hk "SET.concat"),
    hsym "plus" [srt "SortInt", srt "SortInt"] (srt "SortInt") (hk "INT.add"),
    hsym "div" [srt "SortInt", srt "SortInt"] (srt "SortInt") (hk "INT.tdiv"),
    -- the keyword does not matter (t405 `[ruling.kore]` (2))
    .symbol ⟨⟨⟨⟨⟨"pow"⟩⟩, []⟩⟩, [srt "SortInt", srt "SortInt"], srt "SortInt", hk "INT.pow"⟩,
    coll "SortAcctCellMap" "MAP.Map" "LblAcctCellMapItem",
    psym "LblAcctCellMapItem" [srt "SortIdCell", srt "SortAcctCell"] (srt "SortAcctCellMap"),
    hsym "Lbl'Unds'AcctCellMap'Unds'" [srt "SortAcctCellMap", srt "SortAcctCellMap"]
      (srt "SortAcctCellMap") (hk "MAP.concat"),
    coll "SortXCellSet" "SET.Set" "LblXCellSetItem",
    psym "LblXCellSetItem" [srt "SortXCell"] (srt "SortXCellSet"),
    hsym "Lbl'Unds'XCellSet'Unds'" [srt "SortXCellSet", srt "SortXCellSet"] (srt "SortXCellSet")
      (hk "SET.concat"),
    -- the cells, as t39 and t261 write them: <accts> at the map, <acct> at (IdCell, BalCell),
    -- <xs> at the set, <x> : XCell
    .symbol ⟨⟨⟨⟨⟨"Lbl'-LT-'accts'-GT-'"⟩⟩, []⟩⟩, [srt "SortAcctCellMap"], srt "SortAcctsCell", [ap "cell"]⟩,
    .symbol ⟨⟨⟨⟨⟨"Lbl'-LT-'acct'-GT-'"⟩⟩, []⟩⟩, [srt "SortIdCell", srt "SortBalCell"], srt "SortAcctCell",
      [ap "cell"]⟩,
    .symbol ⟨⟨⟨⟨⟨"Lbl'-LT-'xs'-GT-'"⟩⟩, []⟩⟩, [srt "SortXCellSet"], srt "SortXsCell", [ap "cell"]⟩,
    .symbol ⟨⟨⟨⟨⟨"Lbl'-LT-'x'-GT-'"⟩⟩, []⟩⟩, [srt "SortInt"], srt "SortXCell", [ap "cell"]⟩], []⟩]⟩

private def declOf (n : String) : SymDecl :=
  ((symDecls hdef).find? (·.name = n)).getD ⟨"", [], [], srt "", false, []⟩
private def iv (n : String) : Kore.Pattern := .dv (srt "SortInt") n

/- The literal hook equations give add its values without any written equation.
An unknown hook at the same signature supplies no such equation. -/
#guard
  let int := srt "SortInt"
  let sym := fun n h => hsym n [int, int] int (ap "injective" :: hk h)
  let k := { hdef with modules := hdef.modules.map fun m =>
    { m with sentences := m.sentences ++ [sym "add" "INT.add", sym "other" "X.other"] } }
  readingAxioms k .injectiveAttr == ((symDecls k).filter (·.name == "other")).map noConfusionSelf

/-- `plus` (INT.add at Int) is in reach, and its model at literals is spec's: `plus(1, 2) = 3`. -/
example : hookReach? hdef (declOf "plus") = some .spec := by decide

example : hookLitAxiom? (declOf "plus") [.int 1, .int 2] =
    some ⟨[sv "R"], .equals (srt "SortInt") (.var (sv "R"))
      (.app ⟨⟨"plus"⟩⟩ [] [iv "1", iv "2"]) (iv "3"), []⟩ := by
  decide

/-- `/Int` by 0: no value, and the point is not silent, so `\not(\ceil(div(1, 0)))`. -/
example : hookLitAxiom? (declOf "div") [.int 1, .int 0] =
    some ⟨[sv "R"], .not (.var (sv "R"))
      (.ceil (srt "SortInt") (.var (sv "R")) (.app ⟨⟨"div"⟩⟩ [] [iv "1", iv "0"])), []⟩ := by
  decide

/-- At base −1 and an odd negative exponent the hook convention emits the sorted equation. -/
example : hookLitAxiom? (declOf "pow") [.int (-1), .int (-1)] =
    some ⟨[sv "R"], .equals (srt "SortInt") (.var (sv "R"))
      (.app ⟨⟨"pow"⟩⟩ [] [iv "-1", iv "-1"]) (iv "-1"), []⟩ := by decide

/-- At base 2 and exponent −1 the power is silent, so the convention emits no sentence. -/
example : hookReach? hdef (declOf "pow") = some .spec ∧
    (hook intPow [.dv Srt.int (.int 2), .dv Srt.int (.int (-1))]).any Option.isNone ∧
    hookLitAxiom? (declOf "pow") [.int 2, .int (-1)] = none := by
  decide

/-- The library Set's concatenation is in reach; its nilpotence is spec's. -/
example : hookReach? hdef (declOf "Lbl'Unds'Set'Unds'") = some .spec := by decide

example : nilpotentAxiom? hdef (declOf "Lbl'Unds'Set'Unds'") =
    let S := srt "SortSet"; let R : Kore.KSort := .var (sv "R")
    let eE : Kore.Pattern := .app ⟨⟨"LblSetItem"⟩⟩ [] [kv "E" (srt "SortKItem")]
    let f (x y : Kore.Pattern) : Kore.Pattern := .app ⟨⟨"Lbl'Unds'Set'Unds'"⟩⟩ [] [x, y]
    some ⟨[sv "R"], .forall R (evarK "E" (srt "SortKItem")) (.forall R (evarK "A" S)
      (.forall R (evarK "B" S) (.not R (.ceil S R (f (f eE (kv "A" S)) (f eE (kv "B" S))))))), []⟩ := by
  decide

/-- t39's and t261's shapes are cell collections' sorts; the library Set is not. -/
example : cellCollSort hdef (srt "SortAcctCellMap") ∧ cellCollSort hdef (srt "SortXCellSet") ∧
    !cellCollSort hdef (srt "SortSet") := by
  decide

/-- A Set whose element takes a cell, held by a cell symbol among other arguments, is no cell
collection's sort: (5)'s test asks for the cell's only argument. -/
private def hdefWide : Kore.Definition :=
  { hdef with modules := hdef.modules.map fun m => { m with sentences := m.sentences ++
    [coll "SortYCellSet" "SET.Set" "LblYCellSetItem",
     psym "LblYCellSetItem" [srt "SortYCell"] (srt "SortYCellSet"),
     .symbol ⟨⟨⟨⟨⟨"Lbl'-LT-'ys'-GT-'"⟩⟩, []⟩⟩, [srt "SortYCellSet", srt "SortInt"], srt "SortYsCell",
       [ap "cell"]⟩,
     .symbol ⟨⟨⟨⟨⟨"Lbl'-LT-'y'-GT-'"⟩⟩, []⟩⟩, [srt "SortInt"], srt "SortYCell", [ap "cell"]⟩] } }

example : !cellCollSort hdefWide (srt "SortYCellSet") ∧ cellCollSort hdefWide (srt "SortXCellSet") := by
  decide

/-- A cell map's and a cell set's concatenation are in t405's reach by (5), with no spec sentence:
the cell set's nilpotence (its form exists) goes to `kk:t207-hook-result-sort#hook-carries`, not to `hookSpec`. -/
example : hookReach? hdef (declOf "Lbl'Unds'AcctCellMap'Unds'") = some .cellColl ∧
    hookReach? hdef (declOf "Lbl'Unds'XCellSet'Unds'") = some .cellColl ∧
    (nilpotentAxiom? hdef (declOf "Lbl'Unds'XCellSet'Unds'")).isSome := by
  decide

/-- hdef with the written idem axiom at the library Set, the cell Set and the cell map; then at a
foreign sort (SET.concat hooked at Int, t207 (7)) and at a SET.Set sort whose element takes an Int,
neither KItem nor a cell (t405 (2)'s test fails it, and it is no cell collection); then SET.concat at
the cell map's sort, a cell collection of the other domain. -/
private def idemAt (f S : String) : Kore.Sentence :=
  .axiom ⟨[sv "R"], .equals (srt S) (.var (sv "R")) (.app ⟨⟨f⟩⟩ [] [kv "K" (srt S), kv "K" (srt S)])
    (kv "K" (srt S)), [ap "idem"]⟩
private def hdefIdem : Kore.Definition :=
  { hdef with modules := hdef.modules.map fun m => { m with sentences := m.sentences ++
    [idemAt "Lbl'Unds'Set'Unds'" "SortSet", idemAt "Lbl'Unds'XCellSet'Unds'" "SortXCellSet",
     idemAt "Lbl'Unds'AcctCellMap'Unds'" "SortAcctCellMap",
     hsym "fcat" [srt "SortInt", srt "SortInt"] (srt "SortInt") (hk "SET.concat"),
     idemAt "fcat" "SortInt",
     coll "SortQSet" "SET.Set" "LblQSetItem",
     psym "LblQSetItem" [srt "SortInt"] (srt "SortQSet"),
     hsym "qcat" [srt "SortQSet", srt "SortQSet"] (srt "SortQSet") (hk "SET.concat"),
     idemAt "qcat" "SortQSet",
     hsym "mcat" [srt "SortAcctCellMap", srt "SortAcctCellMap"] (srt "SortAcctCellMap") (hk "SET.concat"),
     idemAt "mcat" "SortAcctCellMap"] } }

/-- The erratum matches at the library Set only. The cell Set's idem sentence is held open under
kk:t207-hook-result-sort (5), and `dedup` gives it back. MAP.concat is no hook of either form, so the cell map's stays;
the foreign sort's and the Int-element Set's are held open at t207 (7), and no reading adds them back. -/
example : (droppedAxioms hdefIdem).map (fun p => (p.1.index, p.2)) =
      [(1, "kk:t35-set-concat-overlap"), (2, "kk:t207-hook-result-sort"), (4, "kk:t207-hook-result-sort"), (5, "kk:t207-hook-result-sort"), (6, "kk:t207-hook-result-sort")] ∧
    (keptAxioms hdefIdem).map (·.index) = [3] ∧
    (readingAxioms hdefIdem .cellSetDedup).length = 1 := by
  decide

/-- A SET hook at a cell collection's sort hooked MAP.Map is at no sort at which K's text states it
(t405 `[ruling.kore]` (2), (5): only the sort's own domain's hooks): outside the reach, t207 (7). -/
example : (((symDecls hdefIdem).find? (·.name = "mcat")).map (hookReach? hdefIdem)) = some (some .foreign) := by
  decide

/-- Int's token syntax, signs and leading zeros included. -/
example : intTok? "-007" = some (-7) ∧ intTok? "+5" = some 5 ∧ intTok? "5a" = none ∧
    intTok? "-" = none ∧ intTok? "" = none := by
  decide

example : intSorts hdef = [srt "SortInt"] := by decide

/-! ### L2h: D under either keyword, Bool, Int's no junk, t34, t36 -/

private def psort (n : String) (as : List Kore.AppPattern) : Kore.Sentence := .sort ⟨⟨⟨n⟩⟩, [], as⟩

/-- Int and Bool declared with plain `sort`, a second Int with `hooked-sort` and INT.sub, the
library List, Set and Map with their unit, element and concatenation, and a plain-`sort` Set. -/
private def ddef : Kore.Definition :=
  let KI := srt "SortKItem"
  ⟨[], [⟨⟨⟨"M"⟩⟩, [
    psort "SortInt" (hk "INT.Int"), psort "SortBool" (hk "BOOL.Bool"),
    .hookedSort ⟨⟨⟨"SortJ"⟩⟩, [], hk "INT.Int"⟩, psort "SortStr" (hk "STRING.String"),
    hsym "minus" [srt "SortJ", srt "SortJ"] (srt "SortJ") (hk "INT.sub"),
    .sort ⟨⟨⟨"SortKItem"⟩⟩, [], []⟩,
    coll "SortList" "LIST.List" "LblListItem",
    hsym "Lbl'Stop'List" [] (srt "SortList") (hk "LIST.unit"),
    hsym "LblListItem" [KI] (srt "SortList") (hk "LIST.element"),
    hsym "Lbl'Unds'List'Unds'" [srt "SortList", srt "SortList"] (srt "SortList") (hk "LIST.concat"),
    coll "SortSet" "SET.Set" "LblSetItem",
    hsym "Lbl'Stop'Set" [] (srt "SortSet") (hk "SET.unit"),
    hsym "LblSetItem" [KI] (srt "SortSet") (hk "SET.element"),
    hsym "Lbl'Unds'Set'Unds'" [srt "SortSet", srt "SortSet"] (srt "SortSet") (hk "SET.concat"),
    coll "SortMap" "MAP.Map" "Lbl'UndsPipe'-'-GT-Unds'",
    hsym "Lbl'Stop'Map" [] (srt "SortMap") (hk "MAP.unit"),
    hsym "Lbl'UndsPipe'-'-GT-Unds'" [KI, KI] (srt "SortMap") (hk "MAP.element"),
    hsym "Lbl'Unds'Map'Unds'" [srt "SortMap", srt "SortMap"] (srt "SortMap") (hk "MAP.concat"),
    psort "SortPSet" [ap "element" [.app ⟨⟨"LblPSetItem"⟩⟩ [] []], ap "hook" [.string "SET.Set"]],
    hsym "LblPSetItem" [KI] (srt "SortPSet") (hk "SET.element"),
    hsym "Lbl'Unds'PSet'Unds'" [srt "SortPSet", srt "SortPSet"] (srt "SortPSet") (hk "SET.concat")],
    []⟩]⟩

private def ddecl (n : String) : SymDecl :=
  ((symDecls ddef).find? (·.name = n)).getD ⟨"", [], [], srt "", false, []⟩

/-- Either keyword keys D: the plain-`sort` Int and the `hooked-sort` one; Bool and String by `sort`. -/
example : intSorts ddef = [srt "SortInt", srt "SortJ"] ∧ hookedSorts ddef "BOOL.Bool" = [srt "SortBool"] ∧
    hookedSorts ddef "STRING.String" = [srt "SortStr"] := by
  decide

/-- (2)'s test reads either keyword too: the plain-`sort` Set's SET.concat is in reach, and (4)'s
common-element sentence reaches it. -/
example : sortReach ddef Srt.set (srt "SortPSet") = some true ∧
    (nilpotentAxiom? ddef (ddecl "Lbl'Unds'PSet'Unds'")).isSome := by
  decide

/-- INT.sub closes the `hooked-sort` Int (t405 :381's form); the plain Int, with neither hook, has the
hypothesis instead. -/
example : intStepSyms ddef (srt "SortJ") = [ddecl "minus"] ∧
    intMuAx (srt "SortJ") "minus" =
      ⟨[], .mu ⟨⟨⟨"X"⟩⟩, srt "SortJ"⟩ (.or (srt "SortJ") [.dv (srt "SortJ") "0", .or (srt "SortJ")
        [.app ⟨⟨"minus"⟩⟩ [] [.var (.svar ⟨⟨⟨"X"⟩⟩, srt "SortJ"⟩), .dv (srt "SortJ") "1"],
         .app ⟨⟨"minus"⟩⟩ [] [.var (.svar ⟨⟨⟨"X"⟩⟩, srt "SortJ"⟩), .dv (srt "SortJ") "-1"]]]), []⟩ ∧
    domainConditionSorts ddef .intNoOther = [srt "SortInt"] := by
  decide

/-- INT.add at `hdef`'s Int gives the `\mu` sentence there. -/
example : (domainAxioms hdef).map (·.2) = [intMuAx (srt "SortInt") "plus"] := by decide

/-- Int's spellings: 7, 07, +7 one integer; 0 and -0 one integer; 7 and -7 apart. -/
example : intTok? "07" = intTok? "+7" ∧ intTok? "7" = intTok? "07" ∧ intTok? "-0" = intTok? "0" ∧
    intTok? "7" ≠ intTok? "-7" := by
  decide

/-- Bool: the four sentences, the last `\or{S}(\dv{S}("true"), \dv{S}("false"))`. -/
example : (domainAxioms ddef).take 4 = (boolAxioms (srt "SortBool")).map ("kk:t405-hook-attribute", ·) ∧
    (boolAxioms (srt "SortBool")).drop 3 =
      [⟨[], .or (srt "SortBool") [.dv (srt "SortBool") "true", .dv (srt "SortBool") "false"], []⟩] := by
  decide

/-- The library List, Set and Map are collections at their symbols; the plain-`sort` Set has no
unit, so no t34 sentence. -/
example : (collAts ddef).map (·.S) = [srt "SortList", srt "SortSet", srt "SortMap"] := by decide

/-- t34 (a) at the Set, (b)'s commutativity at the Set and List's value sentence. -/
example : let S := srt "SortSet"; let KI := srt "SortKItem"
    let c : CollAt := ⟨"SET.Set", S, "Lbl'Stop'Set", "LblSetItem", "Lbl'Unds'Set'Unds'"⟩
    collMuAx c = ⟨[], .mu ⟨⟨⟨"X"⟩⟩, S⟩ (.or S [.app ⟨⟨"Lbl'Stop'Set"⟩⟩ [] [],
      .exist S (evarK "E" KI) (.app ⟨⟨"Lbl'Unds'Set'Unds'"⟩⟩ []
        [.app ⟨⟨"LblSetItem"⟩⟩ [] [kv "E" KI], .var (.svar ⟨⟨⟨"X"⟩⟩, S⟩)])]), []⟩ ∧
    (collOrderAxs c).drop 3 = [⟨[sv "R"], .equals S (.var (sv "R"))
      (.app ⟨⟨"Lbl'Unds'Set'Unds'"⟩⟩ [] [kv "A" S, kv "B" S])
      (.app ⟨⟨"Lbl'Unds'Set'Unds'"⟩⟩ [] [kv "B" S, kv "A" S]), []⟩] ∧
    (collOrderAxs ⟨"LIST.List", srt "SortList", "u", "e", "f"⟩).drop 3 =
      [⟨[sv "R"], .exist (.var (sv "R")) (evarK "Z" (srt "SortList")) (.equals (srt "SortList")
        (.var (sv "R")) (kv "Z" (srt "SortList")) (.app ⟨⟨"f"⟩⟩ [] [kv "A" (srt "SortList"), kv "B" (srt "SortList")])), []⟩] := by
  decide

/-- t36 at the Map: no value at a shared key, a value at disjoint keys; the SET's disjoint union. -/
example : let S := srt "SortMap"; let KI := srt "SortKItem"; let R : Kore.KSort := .var (sv "R")
    let f (x y : Kore.Pattern) : Kore.Pattern := .app ⟨⟨"Lbl'Unds'Map'Unds'"⟩⟩ [] [x, y]
    let e (v : String) : Kore.Pattern := .app ⟨⟨"Lbl'UndsPipe'-'-GT-Unds'"⟩⟩ [] [kv "K" KI, kv v KI]
    (domainAxioms ddef).filter (·.1 = "kk:t36-map-concat") =
      [("kk:t36-map-concat", ⟨[sv "R"], .not R (.ceil S R (f (f (e "V1") (kv "A" S)) (f (e "V2") (kv "B" S)))), []⟩),
       ("kk:t36-map-concat", ⟨[sv "R"], .implies R
          (.not R (.exist R (evarK "W" KI) (.exist R (evarK "B" S) (.equals S R (kv "A" S) (f (e "W") (kv "B" S))))))
          (.exist R (evarK "Z" S) (.equals S R (kv "Z" S) (f (e "V") (kv "A" S)))), []⟩)] ∧
    ((domainAxioms ddef).filter (·.1 = "kk:t405-hook-attribute")).length = 4 + 1 + 1 := by
  decide

/-- The declarations of hdef have cell elements without element hooks and supply no hooked unit. -/
example : collAts hdef = [] := by decide

end Tests

end KCore.Spec
