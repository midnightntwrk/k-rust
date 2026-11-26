import KcoreSpec.FunctionBound

set_option autoImplicit false

namespace KCore.CellCollectionCert

open ML Faithful KoreAML TieCheck CollAxEntail CollDistinctSem
open KoreAML.Cons (sortP)

/-- The function bound at the nullary unit or the binary Map element, including the
translated application's variables and the guards needed to instantiate the bound. -/
private def boundAt (k : Kore.Definition) (f S : String) (args : List String) (d : Spec.SymDecl) : Bool :=
  let ax := Spec.functionBoundAxiom d
  let t := tableOf ax.sortVars ax.pattern
  let vs := Cons.xs 2 args.length
  let last : EVar := ⟨args.length + 3⟩
  let allowed := sortGuard ⟨1⟩ :: Cons.memGuards (⟨2⟩ :: vs ++ [last]) (S :: args ++ [S])
  d.name == f && Spec.hasFunctionBound d && decide (trSort t d.result = sortP S) &&
    decide (t.ev (sortVarKey (Spec.freshR d.params)) = ⟨1⟩) &&
    decide (t.ev (.evar "Y1" d.result) = ⟨2⟩) && decide (t.ev (.evar "Y2" d.result) = last) &&
    decide (tr ⟨t,k.aliasNames⟩ (Spec.appD d (Spec.argVars "X" d.args)) =
      Cons.genPat S (.ctor ⟨f,args,S⟩) (vs.map .evar)) &&
    (ax.sortVars.map sortVarKey ++ freeOf [] ax.pattern).all (fun v => allowed.contains (guardOf t v))

private def hasBound (k : Kore.Definition) (f S : String) (args : List String) : Bool :=
  (Spec.symDecls k).any (boundAt k f S args)

private theorem length_of_fields {M : Type} {R : String → M → Prop} {as : List String} {bs : List M}
    (h : All2 R as bs) : bs.length = as.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem fields_snoc {M : Type} {R : String → M → Prop} {as : List String} {bs : List M}
    {s : String} {b : M} (h : All2 R as bs) (hb : R s b) : All2 R (as ++ [s]) (bs ++ [b]) := by
  induction h with
  | nil => exact .cons hb .nil
  | cons hx _ ih => exact .cons hx ih

private theorem bound_unique {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) (hD : DefOK I) {S f : String}
    (hS : I ⊧ᴵ ConsEntail.sortConstPat S) {args : List String} (hb : hasBound k f S args = true)
    {vals : List M} {a b : M} (ht : All2 (fun T x => InS I T x) args vals)
    (ha : InS I S a) (hb' : InS I S b) (fa : SymE I f vals a) (fb : SymE I f vals b) : a = b := by
  obtain ⟨d, hd, bound⟩ := List.any_eq_true.mp hb
  simp only [boundAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at bound
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hf⟩,hsort⟩,hR⟩,h1⟩,h2⟩,happ⟩,hguards⟩ := bound
  obtain ⟨σ, hσ, hσs⟩ := ConsEntail.sortOf hD hS
  let vs := Cons.xs 2 args.length
  let e := listVal ([σ,a] ++ vals ++ [b])
  have hl : vals.length = args.length := length_of_fields ht
  have he : vs.map e.evalEvar = vals := by
    rw [show vs = Cons.xs 2 args.length from rfl, listVal_xs _ _ _ (by simp [hl]; omega)]
    simp [← hl]
  have e2 : e.evalEvar ⟨2⟩ = a := rfl
  have elast : e.evalEvar ⟨args.length + 3⟩ = b := by
    simp [e, listVal, ← hl, List.getD_eq_getElem?_getD]
  have hin : ∀ {x}, InS I S x → Inh I σ x := fun hx => (interp_inhOf_of (hσ KoreAML.val0)).mp hx
  have law := FunctionBound.atMostOne_of_function hI hd hf e
  dsimp only at law
  rw [hsort, hR, h1, h2, happ, e2, elast] at law
  refine law σ hσs (hσ e) hσs a (hin ha) ?_ (hin ha) (hin hb') ?_ ?_
  · intro v hv
    rcases List.mem_cons.mp (hguards v hv) with eq | hm
    · rw [eq, sortGuard, interp_member hD]
      exact interp_sortsDomain.mpr hσs
    · let ws : List EVar := ⟨2⟩ :: vs ++ [⟨args.length+3⟩]
      have hw : ws.map e.evalEvar = a :: vals ++ [b] := by simp [ws, he, e2, elast]
      have hts : All2 (fun T x => InS I T x) (S :: args ++ [S]) (a :: vals ++ [b])  := .cons ha (fields_snoc ht hb')
      rw [← hw] at hts
      have guards {us : List EVar} {ss : List String} (ht' : All2 (fun T x => InS I T x) ss (us.map e.evalEvar)) :
          ∀ w ∈ Cons.memGuards us ss, w.interpret I e a := by
        induction us generalizing ss with
        | nil => simp [Cons.memGuards]
        | cons v us ih =>
          cases ht' with | cons hv ht' =>
            intro w hw
            rcases List.mem_cons.mp (show w ∈ _ :: Cons.memGuards us _ from hw) with rfl | hw
            · exact (interp_member hD).mpr ((inS_iff e).mpr hv)
            · exact ih ht' w hw
      exact guards hts _ hm
  · rw [interp_genPat_vars, he]
    exact fa
  · rw [interp_genPat_vars, he]
    exact fb

/-- The signature is checked against t405's cell collection declarations. -/
structure Row where
  map : Bool
  S : String
  K : String
  V : String
  u : String
  e : String
  cc : String

def Row.signature (r : Row) : Spec.CollSignature :=
  ⟨⟨if r.map then "MAP.Map" else "SET.Set", fieldSort r.S, r.u, r.e, r.cc⟩,
    some (fieldSort r.K, fieldSort r.V)⟩

private def rowOf (c : Spec.CollSignature) : Option Row := do
  let (k,v) ← c.cellArgs
  return ⟨c.dom == "MAP.Map", ← KoreAML.Parse.sortName? c.S, ← KoreAML.Parse.sortName? k,
    ← KoreAML.Parse.sortName? v, c.unit, c.elem, c.concat⟩

inductive Kind where
  | elemNotUnit | unitSplit | mapElemAtom | mapDecomp
  deriving DecidableEq

private def Row.fields (r : Row) := cond r.map [r.K,r.V] [r.K]

def Kind.pat (r : Row) : Kind → P
  | .elemNotUnit => elemNotUnitPat r.fields r.u r.e
  | .unitSplit => CollTerms.unitSplitPat r.S r.u r.cc
  | .mapElemAtom => CollAxSetMap.mapElemAtomPat r.K r.V r.S r.u r.e r.cc
  | .mapDecomp => CollAxSetMap.mapDecompPat r.K r.V r.S r.e r.cc

private def Row.common (r : Row) : List P :=
  [ceilDefItem.pat, ConsEntail.sortConstPat r.S, ConsEntail.sortConstPat r.K, ConsEntail.sortConstPat r.V,
    elemArityPat r.S r.fields r.e]

private def Row.structural (r : Row) :=
  CollTerms.structuralPremises r.map r.S r.K r.V r.u r.e r.cc

private def Row.union (r : Row) :=
  [unitRightPrem r.S r.u r.cc, CollAxSetMap.commPrem r.S r.cc,
    CollAxSetMap.mapSharedKeyPrem r.S r.K r.V r.e r.cc, CollAxSetMap.mapDisjointPrem r.S r.K r.V r.e r.cc]

private def Kind.extra (r : Row) : Kind → List P
  | .elemNotUnit => [unitRightPrem r.S r.u r.cc]
  | .unitSplit => r.structural
  | .mapElemAtom | .mapDecomp => r.structural ++ r.union

private def Kind.bounds (k : Kore.Definition) (r : Row) : Kind → Bool
  | .elemNotUnit => true
  | .unitSplit => hasBound k r.u r.S []
  | .mapElemAtom | .mapDecomp => r.map && hasBound k r.u r.S [] && hasBound k r.e r.S [r.K,r.V]

private theorem common_facts {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) (hD : DefOK I) {r : Row}
    (hr : r.signature ∈ Spec.collAts k) (hu : k.aliasNames.contains r.u = false)
    (he : k.aliasNames.contains r.e = false) (hcc : k.aliasNames.contains r.cc = false)
    (common : ∀ φ ∈ r.common, I ⊧ᴵ φ) :
    (I ⊧ᴵ ceilDefItem.pat) ∧ (I ⊧ᴵ ConsEntail.sortConstPat r.S) ∧ (I ⊧ᴵ elemArityPat r.S r.fields r.e) ∧
      CollDistinct I false r.S r.fields r.u r.e r.cc := by
  have hc : I ⊧ᴵ ceilDefItem.pat := common _ (.head _)
  have hS : I ⊧ᴵ ConsEntail.sortConstPat r.S := common _ (.tail _ (.head _))
  have named {T : String} (hs : I ⊧ᴵ ConsEntail.sortConstPat T) : SortNamed I T := by
    obtain ⟨σ,hσ,hsσ⟩ := ConsEntail.sortOf hD hs
    exact ⟨σ,hsσ,hσ⟩
  have hKN := named (show I ⊧ᴵ ConsEntail.sortConstPat r.K from common _ (.tail _ (.tail _ (.head _))))
  have hVN := named (show I ⊧ᴵ ConsEntail.sortConstPat r.V from common _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have har : I ⊧ᴵ elemArityPat r.S r.fields r.e := common _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have cd := collDistinct_typed_mp hD hc k.symbolDecls k.aliasNames (r.signature.ruling "kk:t34-collection-values")
    r.signature.toCollAt r.S r.K r.V rfl (named hS) hKN hVN hu he hcc fun n m =>
      hI _ (.inr (.inl (.inr (.inr (.inr (.inl (Spec.collDistinct_of_mem hr n m)))))))
  have hcd : CollDistinct I false r.S r.fields r.u r.e r.cc := by
    cases hm : r.map <;> simpa only [Row.signature, Row.fields, hm, Bool.false_eq_true, ↓reduceIte,
      Bool.cond_false, Bool.cond_true, decide_false, String.reduceEq] using cd
  exact ⟨hc, hS, har, hcd⟩

private theorem entailed {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) (hD : DefOK I) {r : Row} {kind : Kind}
    (hr : r.signature ∈ Spec.collAts k) (hu : k.aliasNames.contains r.u = false)
    (he : k.aliasNames.contains r.e = false) (hcc : k.aliasNames.contains r.cc = false)
    (bounds : kind.bounds k r = true)
    (h : ∀ φ ∈ r.common ++ kind.extra r, I ⊧ᴵ φ) : I ⊧ᴵ kind.pat r := by
  have common : ∀ φ ∈ r.common, I ⊧ᴵ φ := fun φ hφ => h φ (List.mem_append_left _ hφ)
  have extra : ∀ φ ∈ kind.extra r, I ⊧ᴵ φ := fun φ hφ => h φ (List.mem_append_right _ hφ)
  obtain ⟨hc,hS,har,hcd⟩ := common_facts hI hD hr hu he hcc common
  have laws (hb : hasBound k r.u r.S [] = true) (hp : ∀ φ ∈ r.structural, I ⊧ᴵ φ) :
      CollTerms.Laws I r.S r.fields r.u r.e r.cc :=
    CollTerms.laws_of_unit_bound hD hc hS har (fun hx hy fx fy => bound_unique hI hD hS hb .nil hx hy fx fy) hp
  have mapLaws (hm : r.map = true) (hb : hasBound k r.u r.S [] = true)
      (hbe : hasBound k r.e r.S [r.K,r.V] = true) (hp : ∀ φ ∈ r.structural ++ r.union, I ⊧ᴵ φ) :
      CollTerms.Laws I r.S [r.K,r.V] r.u r.e r.cc ∧
      CollAxSetMap.UnionLaws I r.S [r.K,r.V] r.u r.e r.cc (fun i j => i.head? = j.head?) := by
    have hl : ∀ φ ∈ r.structural, I ⊧ᴵ φ := fun φ hφ => hp _ (List.mem_append_left _ hφ)
    have hU : ∀ φ ∈ r.union, I ⊧ᴵ φ := fun φ hφ => hp _ (List.mem_append_right _ hφ)
    have L := laws hb hl
    simp only [Row.fields, hm, Bool.cond_true] at L
    exact ⟨L, CollAxSetMap.unionLaws_map_of_bound hD hc hS L (hU _ (.tail _ (.head _))) (hU _ (.head _))
      (hl _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      (fun ht fx fy => bound_unique hI hD hS hbe ht (L.elemS ht fx) (L.elemS ht fy) fx fy)
      (hU _ (.tail _ (.tail _ (.head _)))) (hU _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩
  cases kind with
  | elemNotUnit =>
    have hn {xs : List M} {x : M} (ht : All2 (fun K a => InS I K a) r.fields xs)
        (hu : I.evalSymb (.symbol r.u) x) (he : SymE I r.e xs x) : False :=
      elem_not_unit hD hc hS har (extra _ (.head _)) hcd ht hu he
    cases hm : r.map
    · simp only [Kind.pat, Row.fields, hm, Bool.cond_false] at hn ⊢
      exact elemNotUnit_one hD hn
    · simp only [Kind.pat, Row.fields, hm, Bool.cond_true] at hn ⊢
      exact elemNotUnit_two hD hn
  | unitSplit => exact CollTerms.unitSplit_of hD (laws bounds extra) hcd
  | mapElemAtom | mapDecomp =>
    simp only [Kind.bounds, Bool.and_eq_true] at bounds
    obtain ⟨⟨hm,hb⟩,he⟩ := bounds
    obtain ⟨L,U⟩ := mapLaws hm hb he extra
    simp only [Row.fields, hm, Bool.cond_true] at hcd
    first | exact CollAxSetMap.mapElemAtom_of hD L U hcd | exact CollAxSetMap.mapDecomp_of hD L U hcd

/-- A finite certificate at the chosen readings. Kept separate from production intake. -/
def cellCert (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (k : Kore.Definition) (it : Item) : Bool :=
  let G := kgroups (groups Rs Cs k)
  it.rule == "Coll-Axiom" && (Spec.collAts k).any fun c =>
    (rowOf c).any fun r =>
      decide (r.signature = c) && !k.aliasNames.contains r.u && !k.aliasNames.contains r.e &&
      !k.aliasNames.contains r.cc && [Kind.elemNotUnit, .unitSplit, .mapElemAtom, .mapDecomp].any fun kind =>
        decide (kind.pat r = it.pat) && kind.bounds k r && (r.common ++ kind.extra r).all (fun φ => certifyG G (kp φ))

theorem cellCert_sound {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading} {k : Kore.Definition} {it : Item}
    (h : cellCert Rs Cs k it = true) (Hs : List Spec.HookReadingId) : theory Rs Cs Hs k ⊧ it.pat := by
  intro M _ I hI
  simp only [cellCert, Bool.and_eq_true, List.any_eq_true, Option.any_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨_, c, hc, r, _, ⟨⟨⟨⟨rfl,hu⟩,he⟩,hcc⟩, kind, _, ⟨eq,hb⟩, hp⟩⟩ := h
  rw [← eq]
  apply entailed (fun φ hφ => hI φ (.inl hφ)) (defOK_of (sat_definedness hI)) hc hu he hcc hb
  intro φ hφ
  exact certify1_sound ((certifyG_kgroups _ φ) ▸ hp φ hφ) (sat_textSentences hI)

/-- The two cell Set items whose proofs read t207's selected nilpotence sentence. -/
inductive HookKind where
  | setElemAtom | setDecomp
  deriving DecidableEq

def HookKind.pat (r : Row) : HookKind → P
  | .setElemAtom => CollAxList.elemAtomPat r.K r.S r.u r.e r.cc
  | .setDecomp => CollAxSetMap.setDecompPat r.K r.S r.e r.cc

private def Row.setUnion (r : Row) : List P :=
  [unitRightPrem r.S r.u r.cc, CollAxSetMap.commPrem r.S r.cc, CollAxSetMap.setDisjointPrem r.S r.K r.e r.cc]

private def Row.nilpotentStated (r : Row) (k : Kore.Definition) : Bool :=
  (Spec.symDecls k).any fun d =>
    d.name == r.cc && decide (Spec.hookReach? k d = some .cellColl) &&
      (Spec.nilpotentAxiom? k d).any fun ax =>
        Rename.renEqB (Spec.readingItem k Spec.HookReadingId.cellCollHookCarries.key ax).pat
          (CollAxSetMap.nilpotentPrem r.S r.K r.e r.cc)

/-- This certificate is checked separately from the uniform collection certificate. -/
def hookCellCert (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (k : Kore.Definition) (it : Item) : Bool :=
  let G := kgroups (groups Rs Cs k)
  it.rule == "Coll-Axiom" && (Spec.collAts k).any fun c => (rowOf c).any fun r =>
    !r.map && decide (r.signature = c) && !k.aliasNames.contains r.u && !k.aliasNames.contains r.e &&
    !k.aliasNames.contains r.cc && [HookKind.setElemAtom, .setDecomp].any (fun kind => decide (kind.pat r = it.pat)) &&
    hasBound k r.u r.S [] && hasBound k r.e r.S [r.K] && r.nilpotentStated k &&
    (r.common ++ r.structural ++ r.setUnion).all (fun φ => certifyG G (kp φ))

theorem hookCellCert_sound {Rs Cs k it} (cert : hookCellCert Rs Cs k it = true) {Hs}
    (sel : Spec.HookReadingId.cellCollHookCarries ∈ Hs) : theory Rs Cs Hs k ⊧ it.pat := by
  intro M _ I hI
  simp only [hookCellCert, Bool.and_eq_true, List.any_eq_true, Option.any_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', List.all_eq_true] at cert
  obtain ⟨_, c, hc, r, _, ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm,rfl⟩,hu⟩,he⟩,hcc⟩,kind,_,eq⟩,ub⟩,eb⟩,hn⟩,hp⟩⟩ := cert
  have stated : ∀ φ ∈ r.common ++ r.structural ++ r.setUnion, I ⊧ᴵ φ :=
    fun φ hφ => certify1_sound ((certifyG_kgroups _ φ) ▸ hp φ hφ) (sat_textSentences hI)
  have spec : I ⊧ᴵP Spec.specFull k := fun φ hφ => hI φ (.inl hφ)
  have hD := defOK_of (sat_definedness hI)
  obtain ⟨ceil,sort,arity,distinct⟩ := common_facts spec hD hc hu he hcc
    (fun φ hφ => stated φ (List.mem_append_left _ (List.mem_append_left _ hφ)))
  have structural : ∀ φ ∈ r.structural, I ⊧ᴵ φ :=
    fun φ hφ => stated φ (List.mem_append_left _ (List.mem_append_right _ hφ))
  have us : ∀ φ ∈ r.setUnion, I ⊧ᴵ φ := fun φ hφ => stated φ (List.mem_append_right _ hφ)
  have L := CollTerms.laws_of_unit_bound hD ceil sort arity
    (fun hx hy fx fy => bound_unique spec hD sort ub .nil hx hy fx fy) structural
  change CollTerms.Laws I r.S r.fields r.u r.e r.cc at L
  simp only [Row.fields, hm, Bool.cond_false] at L distinct
  obtain ⟨d,hd,ok⟩ := List.any_eq_true.mp hn
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at ok
  obtain ⟨⟨_,reach⟩,ax,hax,ren⟩ := ok
  have nilp : I ⊧ᴵ CollAxSetMap.nilpotentPrem r.S r.K r.e r.cc :=
    (Rename.renEqB_sat ren).mp (hI _ (.inr (.inl (.inr ⟨_,sel,.inl (.inl ⟨_,hd,reach,.inr ⟨_,hax,rfl⟩⟩)⟩))))
  have U := CollAxSetMap.unionLaws_set_of_bound hD ceil sort L (us _ (.tail _ (.head _))) (us _ (.head _))
    (structural _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (fun ht fx fy => bound_unique spec hD sort eb ht (L.elemS ht fx) (L.elemS ht fy) fx fy)
    nilp (us _ (.tail _ (.tail _ (.head _))))
  rw [← eq]
  cases kind with
  | setElemAtom => exact CollAxSetMap.setElemAtom_of hD L U distinct
  | setDecomp => exact CollAxSetMap.setDecomp_of hD L U distinct

end KCore.CellCollectionCert
