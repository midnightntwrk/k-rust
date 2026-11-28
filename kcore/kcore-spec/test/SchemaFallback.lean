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
     floatMul, floatDiv, floatRem, floatAbs, floatFloor, floatCeil,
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
#guard (text powerDecl).map (fun k => silentBottomAt k sem intPow [int 2, int (-1)] &&
  !silentBottomAt k (sem.withHooks ⟨fun _ _ => some (int 1)⟩) intPow [int 2, int (-1)]) == some true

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

/-- The fixed unit power rules out a silent bottom graph under every hook parameter. -/
theorem unitPower_not_silentBottom (k : Kore.Definition) (c : Semantics)
    (hh : (hook intPow [int 1, int (-1)] == some none) = false) :
    silentBottomAt k c intPow [int 1, int (-1)] = false := by
  simp only [silentBottomAt, hh, Bool.and_false, Bool.false_and]


/-! An in-reach FLOAT.abs declaration, without any written literal or equation.
The signed infinity sentences exclude the singleton interpretation. The application at +0
has an owned bottom graph when the evaluator supplies no value. -/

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

private abbrev F := Spec.namedSort "SortFloat"
private def absDecl := (Spec.symDecls absText)[0]'(by decide)

example : Spec.hookReach? absText absDecl = some .spec := by decide

/-- Opposite infinities in a declared Float sort rule out the singleton interpretation. -/
theorem abs_singleton_excluded : ¬ (world ⊧ᴵP theory [] [] [] absText) := by
  let ax := Spec.dvApartAx F "Infinity" "-Infinity"
  let p := (Spec.readingItem absText "kk:t405-hook-attribute" ax).pat
  have apart : Spec.dvInfinitySentences absText p :=
    ⟨F, List.Mem.head _, "Infinity", "-Infinity", ⟨false, 53, 11⟩, ⟨true, 53, 11⟩, by decide, by decide,
      .inr (.inl ⟨by decide, rfl⟩)⟩
  intro h
  have sat : world ⊧ᴵ p := h _ (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inr apart))))))))
  exact Bool.noConfusion ((eval_truth (p := p) (b := false) (by decide) val0 ()).mp (sat val0 ()))

/-- A model realizing a value at positive zero contradicts the owned bottom graph there. -/
theorem abs_zero_conflict {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP theory [] [] [] absText) {e : Valuation M} {a : M}
    (ha : (KoreAML.den (symApp sem floatAbs (GroundTerm.koreList sem
      [.dv Srt.float (.float 1 1 0)]))).interpret I e a) : ¬ SchemaFallback [] [] [] absText sem :=
  not_schemaFallback_of_silentValue (by decide +kernel) hI ha

end KCore.SchemaFallbackTest
