import KcoreSpec.SchemaObligations

set_option autoImplicit false

namespace KCore.SchemaFallbackTest
open TieCheck Faithful KoreAML ML

-- Keep the point-by-point audit in designs/schema-fallback-silent-points.md exhaustive.
-- Group order follows the table; a duplicated or missing signature changes the multiset.
#guard (silentTable.map Prod.fst).mergeSort ==
    [listGet, listRange, listSet, listMake, listUpdateAll, listFill,
     rmConcat, rmLookup, rmFindRange, rmElem, rmUpdate, rmRemove, rmRemoveAll,
     intPow, intPowMod, stringChr, stringOrd, stringReplace, stringSubstr, stringFind,
     stringFindChar, stringRfind, stringRfindChar, string2Int, string2Base, string2Bool,
     stringCountAll, stringReplaceAll, bytesMemset, bytes2Int, int2Bytes,
     floatRound, int2Float, floatMaxValue, floatMinValue, floatAdd, floatSub,
     floatMul, floatDiv, floatRem, floatNeg, floatAbs, floatFloor, floatCeil,
     floatTrunc, floatSqrt, floatIsInfinite].mergeSort

private def sem : Semantics :=
  { lib := {}, sortNames := [], symNames := [], userSorts := [], ctors := [], fns := []
    userSubsorts := [], pgmSort := Srt.k, rules := [] }

private def text (body : String) : Option Kore.Definition :=
  (Kore.parseDefinition ("[] module M\n" ++ body ++ "\nendmodule []")).toOption

private def power := sem.symName intPow
private def powerDecl :=
  "hooked-sort SortInt{} [hook{}(\"INT.Int\")]\nhooked-symbol " ++ power ++
    "{}(SortInt{},SortInt{}) : SortInt{} [hook{}(\"INT.pow\")]\n"
private def negativePower (n : Int) :=
  power ++ "{}(\\dv{SortInt{}}(\"" ++ toString n ++ "\"),\\dv{SortInt{}}(\"-1\"))"
private def undefinedAtTwo :=
  "axiom{R} \\not{R}(\\ceil{SortInt{},R}(" ++ negativePower 2 ++ ")) []"
private def checksTwo (k : Kore.Definition) :=
  literalUndefinedCheck [] [] k sem intPow [(Srt.int, .int 2), (Srt.int, .int (-1))] Srt.int

-- A registry default and the hook declaration leave the tuple without a certificate.
-- The independently written sorted sentence supplies one, at exactly its arguments.
#guard (text powerDecl).map (fun k => silentBottomAt k sem intPow [int 2, int (-1)] && !checksTwo k) == some true
#guard (text (powerDecl ++ undefinedAtTwo)).map (fun k => checksTwo k &&
  !literalUndefinedCheck [] [] k sem intPow [(Srt.int, .int 1), (Srt.int, .int (-1))] Srt.int) == some true

-- The parameter may also return a well-sorted value at the same silent point.
#guard (text powerDecl).map (fun k => silentBottomAt k sem intPow [int 1, int (-1)] &&
  !silentBottomAt k (sem.withHooks ⟨fun _ _ => some (int 1)⟩) intPow [int 1, int (-1)]) == some true

-- The retained BYTES head has no silent disjunct at a semantics with the enum shapes.
private def bytesDecl :=
  "hooked-sort SortBytes{} [hook{}(\"BYTES.Bytes\")]\nsort SortEndianness{} []\n" ++
  "sort SortSignedness{} []\nhooked-sort SortInt{} [hook{}(\"INT.Int\")]\nhooked-symbol " ++
  sem.symName bytes2Int ++
  "{}(SortBytes{},SortEndianness{},SortSignedness{}) : SortInt{} [hook{}(\"BYTES.bytes2int\")]"
#guard (text bytesDecl).map (fun k => !silentHooksDetached k && silentHooksCovered k sem &&
  schemaGoals k sem == [.domains]) == some true

private abbrev A := nRegSorts
private abbrev B := nRegSorts + 1
private abbrev C := nRegSorts + 2
private def chain : Semantics := { sem with
  userSorts := [A, B, C], userSubsorts := [(A, B), (A, C), (B, C)]
  ctors := [⟨nRegSyms, [], A⟩, ⟨nRegSyms + 1, [Srt.int], B⟩] }
private def atB : Fn :=
  { label := nRegSyms + 2, args := [C], result := B
    clauses := [{ vars := [B], pats := [.inj B C (.var 0)], req := none, pre := .top, rhs := .var 0, ens := none }] }

-- The single B clause covers A through the triangle. With A and B incomparable,
-- injecting the nullary A constructor into C gives a genuinely uncovered call.
#guard injectionsCovered chain atB
#guard !functionArgsCovered { chain with userSubsorts := [(A, C), (B, C)] } atB

/-- In every model realizing the unit-base registry reading the owned bottom graph refutes
SchemaFallback. The integer singleton comes from the hooked Int declaration. -/
theorem unitPower_conflict {k : Kore.Definition} {c : Semantics}
    {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading} {Hs : List Spec.HookReadingId}
    (hb : silentBottomAt k c intPow [int 1, int (-1)] = true)
    (hs : srt (c.sortName Srt.int) ∈ Spec.intSorts k)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k)
    (hpow : I ⊧ᴵ (KoreAML.den (symApp c intPow (GroundTerm.koreList c [int 1, int (-1)])) ≡ KCore.den c (int 1))) :
    ¬ SchemaFallback Rs Cs Hs k c := by
  have hD := defOK_of (sat_definedness hI)
  have hone := value_of_domainLiteral (s := Srt.int) (l := .int 1) (.inl ⟨hs, by decide⟩) hI
  obtain ⟨a, _, he⟩ := interp_sExists.mp (hone val0 default)
  have hv := ((interp_equal hD).mp he a).mpr (by simp)
  exact not_schemaFallback_of_silentValue hb hI (((interp_equal hD).mp (hpow _ a) a).mpr hv)


/-! An in-reach FLOAT.abs declaration, without any written literal or equation.
All its stated literal graphs hold on a singleton. The silent application at +0
has an element there, contrary to the owned bottom graph. -/

private def absText : Kore.Definition := by_elab
  let src := "[] module M hooked-sort SortFloat{} [hook{}(\"FLOAT.Float\")] hooked-symbol " ++
    sem.symName floatAbs ++ "{}(SortFloat{}) : SortFloat{} [function{}(), hook{}(\"FLOAT.abs\")] endmodule []"
  match Kore.parseDefinition src with
  | .ok k => return Lean.toExpr k
  | .error e => throwError "{e}"

private def present : KoreAML.Sym → Bool
  | .next => false
  | _ => true

private def world : Interpretation KoreAML.Sym Unit :=
  ⟨fun s _ => present s = true, fun _ _ _ => True⟩

-- Closed truth on the singleton with no next step. An unknown set variable
-- makes the certificate incomplete. A constant fixed-point body suffices here.
private def truth : P → Option Bool
  | .bottom => some false
  | .symbol s => some (present s)
  | .evar _ => some true
  | .svar _ => none
  | .application l r => return (← truth l) && (← truth r)
  | .implication l r => return !(← truth l) || (← truth r)
  | .existential _ p | .mu _ p => truth p

private theorem eval_truth {p : P} {b : Bool} (h : truth p = some b)
    (e : Valuation Unit) (m : Unit) : p.interpret world e m ↔ b = true := by
  induction p generalizing e b with
  | bottom => cases h; simp
  | symbol s => cases h; rfl
  | evar x => cases h; exact ⟨fun _ => rfl, fun _ => Subsingleton.elim ..⟩
  | svar => cases h
  | application l r il ir =>
    cases hl : truth l <;> cases hr : truth r <;> simp [truth, hl, hr] at h
    subst b
    rw [interpret_app, Bool.and_eq_true]
    constructor
    · rintro ⟨a, c, ha, hc, _⟩
      cases a; cases c; cases m
      exact ⟨(il hl e).mp ha, (ir hr e).mp hc⟩
    · rintro ⟨hl', hr'⟩
      exact ⟨m, m, (il hl e).mpr hl', (ir hr e).mpr hr', trivial⟩
  | implication l r il ir =>
    cases hl : truth l <;> cases hr : truth r <;> simp [truth, hl, hr] at h
    subst b
    rw [interpret_impl, il hl, ir hr]
    rename_i a b
    cases a <;> cases b <;> decide
  | existential x p ih =>
    constructor
    · rintro ⟨a, ha⟩; exact (ih h _).mp ha
    · intro hb; exact ⟨(), (ih h _).mpr hb⟩
  | mu X p ih =>
    cases m
    constructor
    · intro hm
      exact hm (fun _ => b = true) (fun a ha => by cases a; exact (ih h _).mp ha)
    · intro hb B hp; exact hp () ((ih h _).mpr hb)

private theorem full {p : P} (h : truth p = some true) : world ⊧ᴵ p :=
  fun e m => (eval_truth h e m).mpr rfl

private abbrev F := Spec.namedSort "SortFloat"
private def absDecl := (Spec.symDecls absText)[0]'(by decide)
private abbrev absSig : CtorSig := ⟨floatAbs, [Srt.float], Srt.float⟩

private theorem float_ground {s : Kore.KSort} (h : Spec.groundSort absText.sortDecls s = true) : s = F := by
  cases s with
  | var => cases h
  | ctor c args =>
    rw [show absText.sortDecls = [⟨"SortFloat", [], true⟩] from rfl, Spec.groundSort] at h
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hn, ha⟩, _⟩ := h
    cases args with
    | cons => contradiction
    | nil =>
      obtain ⟨⟨n⟩⟩ := c
      change "SortFloat" = n at hn
      subst n
      rfl

private theorem abs_graph (ls : List Lit) (ax : Kore.Axiom) (h : Spec.hookLitAxiom? absDecl ls = some ax) :
    world ⊧ᴵ (Spec.readingItem absText "kk:t405-hook-attribute" ax).pat := by
  unfold Spec.hookLitAxiom? at h
  rw [show Spec.hookOf? absDecl = some (floatAbs, absSig) by decide] at h
  simp only [bind, Option.bind, guard, pure] at h
  split at h <;> simp_all only [Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq]
  rename_i hg
  split at hg <;> try contradiction
  rename_i ok
  have hn : ls.length = 1 := ok.1.1
  obtain ⟨l, rfl⟩ := List.length_eq_one_iff.mp hn
  unfold Spec.litRhs? at h
  split at h <;> try contradiction
  rename_i hpat
  split at hpat <;> try contradiction
  · split at hpat <;> try contradiction
    cases hpat
    cases h
    exact full rfl

private theorem abs_model : world ⊧ᴵP theory [] [] [] absText := by
  intro p hp
  rcases hp with h | h
  case inr =>
    change Spec.readingsFull absText [] [] [] p at h
    simp [Spec.readingsFull, Spec.liveReadings, Spec.readingsP] at h
  rcases h with ((⟨it, hi, rfl⟩ | ⟨x, rfl⟩) | hh | hcl | ⟨l, rfl⟩ | ⟨it, hi, rfl⟩)
  · apply full
    have all : (Spec.specSentences absText ++ Spec.convSentences absText).all
      (fun i => truth i.pat == some true) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp all _ hi)
  · exact full rfl
  · rcases hh with ⟨d, hd, _, h⟩ | ⟨s, hs, _⟩ | ⟨s, hs, _⟩ | ⟨c, hc, _⟩ | ⟨d, hd, b, hb, _⟩
    · obtain rfl : d = absDecl := List.mem_singleton.mp (show d ∈ [absDecl] from hd)
      rcases h with ⟨_, ls, ax, hax, rfl⟩ | ⟨ax, hn, _⟩
      · exact abs_graph ls ax hax
      · have : Spec.nilpotentAxiom? absText absDecl = none := by decide
        rw [this] at hn; contradiction
    · change s ∈ ([] : List Kore.KSort) at hs; contradiction
    · change s ∈ ([] : List Kore.KSort) at hs; contradiction
    · change c ∈ ([] : List Spec.CollSignature) at hc; contradiction
    · obtain rfl : d = absDecl := List.mem_singleton.mp (show d ∈ [absDecl] from hd)
      have : Spec.iteCondition? absText absDecl = none := by decide
      rw [this] at hb; contradiction
  · obtain ⟨s, hs, ha | ⟨ax, _, hx, rfl⟩⟩ := hcl
    · obtain ⟨_, rfl⟩ := ha
      cases float_ground hs
      exact full (by decide)
    · cases float_ground hs
      have h := Option.some.inj (hx.symm.trans (by rfl : Spec.closureAxiom? (Spec.rules absText) .appliedBlocks F = some _))
      subst ax
      exact full (by decide)
  · exact full rfl
  · apply full
    have all : (Spec.functionBoundItems absText).all (fun i => truth i.pat == some true) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp all _ hi)

-- The declaration is in reach. Its finite and infinite sentences all hold in
-- the model, including every positive graph at every literal spelling.
example : Spec.hookReach? absText absDecl = some .spec := by decide

theorem abs_zero_not_entailed : ¬ SchemaFallback [] [] [] absText sem := by
  let vs := [GroundTerm.dv Srt.float (.float 1 1 0)]
  have hb : silentBottomAt absText sem floatAbs vs = true := by decide +kernel
  let lhs := KoreAML.den (symApp sem floatAbs (GroundTerm.koreList sem vs))
  have ha : lhs.interpret world val0 () := (eval_truth (p := lhs) (b := true) rfl val0 ()).mpr rfl
  exact not_schemaFallback_of_silentValue (k := absText) (c := sem) (f := floatAbs) (vs := vs)
    (I := world) (e := val0) (a := ()) hb abs_model ha

end KCore.SchemaFallbackTest
