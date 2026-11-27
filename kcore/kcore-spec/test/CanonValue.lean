import KcoreSpec.CellModel
import KcoreSpec.CanonValue
import KcoreSpec.CellCollectionTheory
import KcoreSpec.CellCollectionCert
import KcoreSpec.DecreasingL
import KcoreSpec.CollExecSound
import KcoreSpec.Cert
import KcoreSpec.CollExecCmd
import KcoreSpec.Fire
import KcoreSpec.KKEncDef

namespace CanonValueTest
open KCore KCore.CellCollection

private def K := nRegSorts
private def C := nRegSorts + 1
private def Y := nRegSorts + 2
private def D := nRegSorts + 3
private def I := Srt.kitem
private def cell : CtorSig := ⟨nRegSyms, [K], C⟩
private def k₀ := GroundTerm.ctor (nRegSyms + 1) []
private def k₁ := GroundTerm.ctor (nRegSyms + 2) []
private def x := GroundTerm.ctor cell.name [k₀]
private def x₁ := GroundTerm.ctor cell.name [k₁]

private def fixture (map : Bool) : Semantics :=
  { lib := {}, sortNames := ["Key","Cell","Collection","Above"],
    symNames := ["cell","k0","k1","unit","entry","concat"],
    userSorts := [K,C,Y,D], ctors := [cell,⟨nRegSyms+1,[],K⟩,⟨nRegSyms+2,[],K⟩],
    userSubsorts := [(C,Y),(Y,D)], fns := [], pgmSort := C, rules := [],
    colls := [⟨Y, if map then .map else .set, if map then K else C,
                if map then some C else none, nRegSyms+3,nRegSyms+4,nRegSyms+5⟩] }

private def row (map : Bool) : Row := ⟨C,Y,nRegSyms+4,if map then some K else none⟩
private def m := fixture true
private def s := fixture false
private def ms := [row true]
private def ss := [row false]

private def written (map : Bool) : Kore.Definition := Id.run do
  let A : Kore.SortVar := ⟨⟨⟨"A"⟩⟩⟩
  let B : Kore.SortVar := ⟨⟨⟨"B"⟩⟩⟩
  let inj : Kore.Sentence := .symbol {
    symbol := { ident := ⟨⟨"inj"⟩⟩, sortVars := [A,B] }
    sorts := [.var A], sort := .var B, attributes := [KoreAML.attr "sortInjection"] }
  let decl : Kore.Sentence := .hookedSort ⟨⟨⟨"SortCollection"⟩⟩, [],
    [KoreAML.attrStr "hook" (if map then "MAP.Map" else "SET.Set"),
     ⟨⟨⟨"element"⟩⟩, [], [KoreAML.ap "entry" []]⟩]⟩
  let attr := [KoreAML.attr "cell"]
  return ⟨[], [⟨⟨⟨"M"⟩⟩, [decl, inj, KoreAML.symbolDecl "cell" ["Key"] "Cell" attr,
    KoreAML.symbolDecl "parent" ["Collection"] "Top" attr,
    KoreAML.symbolDecl "entry" (if map then ["Key","Cell"] else ["Cell"]) "Collection" [],
    KoreAML.subsortAx "Cell" "Collection", KoreAML.subsortAx "Collection" "KItem"], []⟩]⟩

-- The declarations and generator checks admit actual rows of both kinds.
#guard admit (written true) m ms
#guard admit (written false) s ss
#guard !admit (written false) m ms
#guard !admit (written true) m (ms ++ ms)
#guard !admit (written true) { m with userSubsorts := (K,C) :: m.userSubsorts } ms

/-- C13 excludes every admitted collection edge from the raw-injection encoder. -/
theorem no_raw_encoding {c : Semantics} {rows : List Row} (h : Admitted c rows)
    {e : Row} (he : e ∈ rows) : KK.encDef c = none := by
  obtain ⟨edge, _, k, _, hk, _⟩ := h.typed e he
  have no : KK.encodable c ≠ true := fun yes => by
    have := (KK.encodable_colls_c13 yes).2.2.2 (e.cell,e.coll) edge
    rw [hk] at this
    contradiction
  simp [KK.encDef, no]

private def literalSet := { s with lib := { tokenSorts := [Y] } }
private def token := GroundTerm.dv Y (.tok "unrepresented")
example : sortOf literalSet ss token = some Y ∧ project literalSet ss C Y token = none ∧
    admit (written false) literalSet ss = false := by decide +kernel

-- Compare the emitted sentences to the two written-row schemas.
#guard (Spec.convReadingAxioms (written false) .oneCellCollection) ==
  [(0, Spec.cellSetAx "inj" "entry" (srtOf s C) (srtOf s Y))]
#guard (Spec.convReadingAxioms (written true) .oneCellCollection) ==
  [(0, Spec.cellMapAx "inj" "entry" "cell" (srtOf m C) (srtOf m Y) (srtOf m K) [])]
#guard [true,false].all fun map => (Spec.convReadingAxioms (written map) .cellCollectionApart) ==
  [(0, Spec.injApartAx "inj" (srtOf (fixture map) C) (srtOf (fixture map) Y) Spec.kItemSort)]

#guard [true,false].all fun map =>
  let k := written map
  let a := srtOf s C
  let b := srtOf s Y
  let i := Spec.kItemSort
  (Spec.writtenSubsort? k "inj" a b).isSome &&
    [Spec.injectiveAx "inj" a b, Spec.injectiveAx "inj" a i, Spec.injectiveAx "inj" b i,
     Spec.triangleAx "inj" a b i].all (Spec.injAxioms k).contains

private def mx := GroundTerm.map Y [(k₀,x)]
private def sx := GroundTerm.set Y [x]

example : embed? m ms C Y x = some mx ∧ embed? s ss C Y x = some sx ∧
    project m ms C Y mx = some x ∧ project s ss C Y sx = some x ∧
    project m ms Y I (.inj C I x) = some mx ∧ project s ss Y I (.inj C I x) = some sx := by
  decide +kernel

example : sortOf m ms (.inj C Y x) = none ∧ sortOf m ms (.inj Y D mx) = none ∧
    sortOf s ss (.inj C Y x) = none ∧ sortOf s ss (.inj Y I sx) = none ∧
    embed m ms D I (embed m ms Y D mx) = .inj C I x ∧
    project s ss Y D (.inj C D x) = some sx := by decide +kernel

private def outside (c : Semantics) (es : List Row) (v : GroundTerm) : Prop :=
  sortOf c es v = some Y ∧ project c es C Y v = none ∧
    embed? c es Y I v = some (.inj Y I v) ∧ project c es Y I (.inj Y I v) = some v

example : outside s ss (.set Y []) ∧ outside s ss (.set Y [x,x₁]) ∧
    outside m ms (.map Y [(k₁,x)]) ∧ outside m ms (.map Y [(k₀,x),(k₁,x₁)]) := by
  unfold outside
  decide +kernel

-- A subsort of the Set instance can reach the collection through the cell.
-- At the instance sort it has an ordinary tag. Its origin above the Set is K.
private def lower := { s with userSubsorts := (K,C) :: s.userSubsorts }
private def tagged := GroundTerm.inj K C k₀
private def singleton := GroundTerm.set Y [tagged]
#guard admit (written false) lower ss
example : embed? lower ss K Y k₀ = some singleton ∧ embed lower ss Y I singleton = .inj K I k₀ ∧
    project lower ss C Y singleton = some tagged ∧ project lower ss Y I (.inj K I k₀) = some singleton := by
  decide +kernel

-- With K < C < Y, consider f(inj{C,Y}(cell(k))) = f(inj{K,Y}(k)).
-- At k₀ the two ordinary tags weigh three and two. Both Set singletons weigh one.
private def callPattern := Term.inj C Y (.app cell.name [.var 0])
private def callArgument := Term.inj K Y (.var 0)
private def recur : Fn :=
  let f := nRegSyms + 6
  { label := f, args := [Y], result := Y, clauses := [
    { vars := [K], pats := [callPattern], req := none, rhs := .app f [callArgument], ens := none }] }
private def recursiveSet := { lower with fns := [recur], symNames := lower.symNames ++ ["f"] }

theorem singleton_call_weight :
    admit (written false) recursiveSet ss = true ∧
    sortOfTerm recursiveSet.patCtx [K] callPattern = some Y ∧
    sortOfTerm (recursiveSet.rhsCtx [⟨recur.label, [Y], Y⟩]) [K] (.app recur.label [callArgument]) = some Y ∧
    recursiveSet.decreasingOKL recur (some 0) = true ∧
    recursiveSet.decreasingOKL recur (some 0) ss = false ∧
    sortOf recursiveSet ss k₀ = some K ∧ sortOf recursiveSet ss x = some C ∧
    embed? recursiveSet ss C Y x = some sx ∧ embed? recursiveSet ss K Y k₀ = some singleton ∧
    sortOf recursiveSet ss sx = some Y ∧ sortOf recursiveSet ss singleton = some Y ∧
    sx ≠ singleton ∧ sx.weight = 1 ∧ singleton.weight = 1 ∧
    (embed recursiveSet [] K Y k₀).weight < (embed recursiveSet [] C Y x).weight := by
  decide +kernel

-- Testing just the target for a collection also misses the reverse weight change:
-- lifting the image singleton out of Y exposes the whole cell at D.
theorem singleton_lift_weight :
    rowAt ss D = none ∧ embed? lower ss Y D sx = some (.inj C D x) ∧
    sortOf lower ss (.inj C D x) = some D ∧ sx.weight + 1 < (GroundTerm.inj C D x).weight := by
  decide +kernel

-- Both injections in f(inj{D,I}(wrap(y))) = f(inj{Y,I}(y)) target I.
-- With y = SetItem(cell(k₀)), the lifted call argument exposes cell(k₀), while
-- the pattern keeps the singleton under wrap. They weigh three each.
private def wrap : CtorSig := ⟨nRegSyms + 6, [Y], D⟩
private def liftPattern := Term.inj D I (.app wrap.name [.var 0])
private def liftArgument := Term.inj Y I (.var 0)
private def liftCall : Fn :=
  let f := nRegSyms + 7
  { label := f, args := [I], result := I, clauses := [
    { vars := [Y], pats := [liftPattern], req := none, rhs := .app f [liftArgument], ens := none }] }
private def liftSet := { s with ctors := wrap :: s.ctors, fns := [liftCall], symNames := s.symNames ++ ["wrap","f"] }
private def wrapped := GroundTerm.ctor wrap.name [sx]

theorem singleton_call_at_ordinary_target :
    admit (written false) liftSet ss = true ∧ rowAt ss I = none ∧
    sortOfTerm liftSet.patCtx [Y] liftPattern = some I ∧
    sortOfTerm (liftSet.rhsCtx [liftCall.sig]) [Y] (.app liftCall.label [liftArgument]) = some I ∧
    liftSet.decreasingOKL liftCall (some 0) ss = false ∧
    sortOf liftSet ss sx = some Y ∧ sortOf liftSet ss wrapped = some D ∧
    project liftSet ss D I (.inj D I wrapped) = some wrapped ∧
    embed? liftSet ss D I wrapped = some (.inj D I wrapped) ∧
    embed? liftSet ss Y I sx = some (.inj C I x) ∧
    (GroundTerm.inj D I wrapped).weight = 3 ∧ (GroundTerm.inj C I x).weight = 3 ∧
    (embed liftSet [] Y I sx).weight < (embed liftSet [] D I wrapped).weight := by
  decide +kernel

-- Both ordinary sources embed into KItem while the Set row is admitted elsewhere.
private def ordinaryPattern := Term.inj C I (.app cell.name [.var 0])
private def ordinaryArgument := Term.inj K I (.var 0)
private def ordinaryCall : Fn :=
  { recur with args := [I], result := I, clauses := [
    { vars := [K], pats := [ordinaryPattern], req := none,
      rhs := .app recur.label [ordinaryArgument], ens := none }] }
private def ordinarySet := { recursiveSet with fns := [ordinaryCall] }

theorem ordinary_call_weight :
    admit (written false) ordinarySet ss = true ∧
    sortOfTerm ordinarySet.patCtx [K] ordinaryPattern = some I ∧
    sortOfTerm (ordinarySet.rhsCtx [ordinaryCall.sig]) [K]
      (.app ordinaryCall.label [ordinaryArgument]) = some I ∧
    ordinarySet.decreasingOKL ordinaryCall (some 0) ss = true ∧
    (embed ordinarySet ss K I k₀).weight < (embed ordinarySet ss C I x).weight := by
  decide +kernel

-- The curried application in the witnessed model follows the same graph.
private def modelInj (c : Semantics) (es : List Row) (a b : Srt) (v w : GroundTerm) : Prop :=
  (Faithful.Model.Witnessed.stdI_T c es (fun _ _ => False)).evalApp
    (.app .inj [.srt a,.srt b]) (.val v) (.val w)

example : modelInj m ms C Y x mx ∧ modelInj s ss C Y x sx ∧
    modelInj m ms Y I mx (.inj C I x) := ⟨rfl,rfl,rfl⟩

-- The same Y variable occurs first under an injection and then at its own sort.
-- Both enumerators must bind the whole singleton, and check the second occurrence.
private def repeated := [Term.inj Y I (.var 0), .var 0]

theorem repeated_singleton :
    Exec.matchL s 40 [] repeated [.inj C I x, sx] ss = [[(0,sx)]] ∧
    CExec.cmatch s [Y] repeated [.inj C I x, sx] ss = [[(0,sx)]] ∧
    Exec.matchL m 40 [] repeated [.inj C I x, mx] ms = [[(0,mx)]] ∧
    CExec.cmatch m [Y] repeated [.inj C I x, mx] ms = [[(0,mx)]] ∧
    Exec.matchL s 40 [] repeated [.inj C I x, .set Y []] ss = [] ∧
    CExec.cmatch m [Y] repeated [.inj C I x, .map Y [(k₁,x)]] ms = [] := by
  decide +kernel

-- The positive branch generated for isY reads the same singleton preimage.
private def isYPatterns : Option (List Term) := do
  let label ← predOf Y
  let f ← s.sortPreds.find? (·.label == label)
  return (← f.clauses.head?).pats

theorem generated_sort_predicate_match :
    isYPatterns.map (fun ps => CExec.cmatch s [Y] ps [.ctor kseq [.inj C I x, .ctor dotk []]] ss) =
      some [[(0,sx)]] := by decide +kernel

-- Compile the projection equation at the same numbered sorts as the witnessed
-- fixture, then execute its pattern and its returned variable.
private def projectionClause : Option Clause := do
  let name := KoreAML.projLabel "Collection"
  let v := KoreAML.ev "VarX" (KoreAML.srt "Collection")
  let eqn : Parse.RawEqn := ⟨name, [Parse.selectorPat "Collection" v], none, none, v,
    [KoreAML.uidAttr "projection"], none, false⟩
  guard (Parse.projEqnShape "Collection" eqn)
  let names : Parse.Names := {
    sorts := s.sortNames, syms := s.symNames ++ [name],
    cellPairs := [("Cell","Collection")] }
  return (← (Parse.clause? names "" eqn none).toOption).1

theorem compiled_projection_match :
    (projectionClause.bind fun cl => do
      let σ ← (CExec.cmatch s cl.vars cl.pats [.ctor kseq [.inj C I x, .ctor dotk []]] ss).head?
      CExec.patEval s σ cl.rhs ss) = some sx := by decide +kernel

-- Run the generated clauses through function evaluation, including their right sides.
private def selectorArg := [GroundTerm.ctor kseq [.inj C I x, .ctor dotk []]]
private def runProjection := do
  let cl ← projectionClause
  let label := nRegSyms + 6
  let fn : Fn := { label, args := [Srt.k], result := Y, clauses := [cl] }
  let c := { s with fns := [fn] }
  CExec.evalF c 40 label selectorArg ss

theorem singleton_selector_results :
    (predOf Y).bind (fun f => CExec.evalF s 40 f selectorArg ss) = some (some (bool true)) ∧
    runProjection = some (some sx) := by decide +kernel

-- At a Set concatenation, the written injection and the declared element
-- symbol both contribute the singleton. The frame is the disjoint empty Set.
private def entry := nRegSyms + 4
private def concat := nRegSyms + 5
private def setOps := { s with params := [
  { sig := ⟨entry, [C], Y⟩, impl := some setElem },
  { sig := ⟨concat, [Y,Y], Y⟩, impl := some setConcat }] }
private def inConcat (first : Term) := Term.app concat [first, .var 1]
private def injPart := inConcat (.inj C Y (.var 0))
private def elemPart := inConcat (.app entry [.var 0])
private def parts : Subst := [(1,.set Y []), (0,x)]

private def namedImage := Term.as (.inj C Y (.var 0)) 1
private def imageBindings : Subst := [(1,sx), (0,x)]

theorem fire_singleton_alias : PatValAt s ss imageBindings namedImage sx :=
  PatValAt.of_instP imageBindings namedImage (by decide +kernel) (by decide +kernel)

example : (Tm.injAt s ss (⟨x⟩ : Tm C) : Tm Y).val = sx ∧
    (Tm.injAt m ms (⟨mx⟩ : Tm Y) : Tm I).val = .inj C I x := by decide +kernel

-- Both patterns denote the same contained Set. The box is visible to the index;
-- neither the collection nor a child of its written injection has a fixed tag.
private def boxed := { setOps with ctors := wrap :: setOps.ctors }
private def boxedRule (p : Term) : Rule :=
  { vars := [K], lhs := .app wrap.name [p], rhs := .app wrap.name [p],
    req := none, ens := none, prio := 50 }
private def cellPat := Term.app cell.name [.var 0]
private def boxedRules := { boxed with rules := [
  boxedRule (.inj C Y cellPat), boxedRule (.app entry [cellPat])] }
private def probes : List (List Nat) := [[], [0], [0,0]]
private def index := Det.DetIndex.build boxedRules (tables boxedRules) probes ss

theorem singleton_index :
    admit (written false) boxedRules ss = true ∧
    Det.idxOK boxedRules (tables boxedRules) index ss = true ∧
    (index.keys == List.replicate 2 [some [.sym wrap.name], none, none]) = true ∧
    (index.cands 2 0 [some [.sym wrap.name], none, none]).contains 1 = true ∧
    (Det.witnessedKey ss (tables boxedRules) (.inj C I cellPat) [0] == some (.sym cell.name)) = true := by
  decide +kernel

private def certCore (map : Bool) : Semantics :=
  let c := fixture map
  { c with
    ctors := ⟨topLabel, [I], topCellSort⟩ :: c.ctors
    userSorts := topCellSort :: c.userSorts
    params := [{ sig := ⟨entry, if map then [K,C] else [C], Y⟩,
                 impl := some (if map then mapElem else setElem) }] }

private def certificateValue (map : Bool) (v : GroundTerm) :=
  let c := certCore map
  Cert.groundOf c [row map] (CExec.namesOf c) (v.kore c)

-- The same printed configuration can use the own Bool, an alias of the
-- Boolean carrier, and the displaced registry Bool. Each keeps its sort number.
#guard Id.run do
  let c : Semantics := { certCore false with
    sortNames := ["Bool", "Flag"]
    symNames := [regSymNames.getD dotk ""]
    lib := { carriers := [(nRegSorts + 1, Srt.bool)] } }
  let names := CExec.namesOf c
  let vs : List GroundTerm := [.dv nRegSorts (.tok "false"), .dv (nRegSorts + 1) (.bool false),
                                .dv Srt.bool (.bool false)]
  return names.sym? (c.symName dotk) == some dotk && names.sym? (c.symName nRegSyms) == some nRegSyms &&
    vs.all fun v => Cert.groundOf c [] names (v.kore c) == some v &&
      ((Parse.term names [] (v.kore c)).toOption.bind fun (t, _) => CExec.quickValue c t) == some v

private def configAt (a : Srt) (v : GroundTerm) := GroundTerm.ctor topLabel [.inj a I v]

private def singletonRule : Rule := {
  vars := [Y], lhs := .app topLabel [.inj Y I (.var 0)],
  rhs := .app topLabel [.inj Y I (.var 0)], req := none, ens := none, prio := 50 }
private def singletonRun := { certCore false with rules := [singletonRule] }
private def singletonConfig : ConfigAt singletonRun ss := ⟨configAt C x, by decide +kernel⟩

theorem singleton_step :
    StepByAt singletonRun ss singletonRule [(0,sx)] singletonConfig singletonConfig := by
  refine ⟨by simp [singletonRun], ?_, ?_, by simp [singletonRule], .top, ?_,
    by simp [singletonRule], .top, ?_⟩
  · intro i sort h
    cases i with
    | zero => cases h; exact ⟨sx,rfl,by decide +kernel⟩
    | succ i => simp [singletonRule] at h
  · exact CExec.patEval_sound (by decide +kernel)
  · exact .ctor (by decide +kernel) (.cons (.inj .var) .nil)
  · intro r hr hp
    have : r = singletonRule := by simpa [singletonRun] using hr
    subst r
    exact False.elim ((Nat.lt_irrefl _) hp)

theorem singleton_successors :
    CExec.readyL singletonRun singletonRule.vars [singletonRule.lhs] = true ∧
    Exec.successorsN singletonRun 40 singletonConfig.val ss = [singletonConfig.val] ∧
    CExec.successorsN singletonRun 40 singletonConfig.val ss = [singletonConfig.val] := by decide +kernel

-- The command's ground-term fast path reads the same two singleton spellings.
private def groundCell := Term.app cell.name [.app (nRegSyms+1) []]
private def fastImage (map explicitElement : Bool) :=
  let y := if explicitElement then
    Term.app entry (if map then [.app (nRegSyms+1) [], groundCell] else [groundCell])
    else Term.inj C Y groundCell
  CExec.quickValue (certCore map) (.app topLabel [.inj Y I y]) [row map]

#guard [true,false].all fun map => [true,false].all fun explicitElement =>
  fastImage map explicitElement == some (configAt C x)
#guard (CExec.quickValue (certCore false) (.inj D I (.inj C Y groundCell)) ss).isNone

-- A certificate can spell its singleton as an injection or a collection element.
-- Above the collection both yield the cell's direct injection. A Map with a different
-- stored key stays at the collection sort, and a false intermediate source is rejected.
theorem certificate_configurations :
    admit (written false) (certCore false) ss = true ∧
    admit (written true) (certCore true) ms = true ∧
    certificateValue false (configAt Y (.inj C Y x)) = some (configAt C x) ∧
    certificateValue false (configAt Y sx) = some (configAt C x) ∧
    certificateValue true (configAt Y (.inj C Y x)) = some (configAt C x) ∧
    certificateValue true (configAt Y mx) = some (configAt C x) ∧
    certificateValue true (configAt Y (.map Y [(k₁,x)])) = some (configAt Y (.map Y [(k₁,x)])) ∧
    certificateValue false (configAt D (.inj C Y x)) = none ∧
    sortOf (certCore true) ms (configAt C x) = some topCellSort := by decide +kernel

-- This non-ready pattern is unsupported, never a no-match verdict; milestone 5 files a row-edge injection as its canonical element.
theorem concat_injected_part :
    admit (written false) setOps ss = true ∧
    sortOfTerm setOps.patCtxNF [C,Y] injPart = some Y ∧
    Exec.wellSortedWith setOps ss [C,Y] parts = true ∧ sortOf setOps ss sx = some Y ∧
    PatValAt setOps ss parts injPart sx ∧
    CExec.cmatch setOps [C,Y] [elemPart] [sx] ss = [parts] ∧
    CExec.readyL setOps [C,Y] [injPart] = false ∧
    CExec.cmatchP setOps [C,Y] 40 [] injPart sx ss = [] ∧
    CExec.cmatch setOps [C,Y] [injPart] [sx] ss = [] := by
  refine ⟨?_, ?_, ?_, ?_, CExec.patEval_sound ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

-- Typed certificates read the t244 function bounds on the unit and Map entry.
-- With the unit's bound absent only element-not-unit still passes.
private def boundedText (map unitBound : Bool) : Kore.Definition :=
  let dom := if map then "MAP" else "SET"
  let attrs (op : String) (bound : Bool) :=
    [KoreAML.attrStr "hook" (dom ++ "." ++ op)] ++ (if bound then [KoreAML.attr "function"] else [])
  let sorts := ["SortCell","SortKey"].map fun n => Kore.Sentence.sort ⟨⟨⟨n⟩⟩, [], []⟩
  let decls := [KoreAML.symbolDecl "unit" [] "Collection" (attrs "unit" unitBound),
    KoreAML.symbolDecl "entry" (if map then ["Key","Cell"] else ["Cell"]) "Collection" (attrs "element" true),
    KoreAML.symbolDecl "concat" ["Collection","Collection"] "Collection" (attrs "concat" true)]
  let k := written map
  { k with modules := k.modules.map fun m => { m with sentences := sorts ++ (m.sentences.filter fun
    | .symbol d => d.symbol.ident.ident.name != "entry"
    | _ => true) ++ decls } }

private def certified (map unitBound : Bool) : List Bool :=
  let c := fixture map
  c.colls.flatMap fun s =>
    let pats := if map then [Faithful.mapElemNotUnitAx c s, Faithful.mapUnitSplitAx c s,
      Faithful.mapElemAtomAx c s, Faithful.mapDecompAx c s]
      else [Faithful.setElemNotUnitAx c s, Faithful.setUnitSplitAx c s,
        Faithful.setElemAtomAx c s, Faithful.setDecompAx c s]
    pats.map fun p => CellCollectionCert.cellCert [] [] (boundedText map unitBound) ⟨"", "Coll-Axiom", [], p⟩

#guard certified true true == [true,true,true,true]
#guard certified false true == [true,true,false,false]
#guard certified true false == [true,false,false,false]

private def hookCertified (map unitBound : Bool) : List Bool :=
  let c := fixture map
  c.colls.flatMap fun s =>
    [Faithful.setElemAtomAx c s, Faithful.setDecompAx c s].map fun p =>
      CellCollectionCert.hookCellCert [] [] (boundedText map unitBound) ⟨"", "Coll-Axiom", [], p⟩

#guard hookCertified false true == [true,true]
#guard hookCertified false false == [false,false]
#guard hookCertified true true == [false,false]

end CanonValueTest
