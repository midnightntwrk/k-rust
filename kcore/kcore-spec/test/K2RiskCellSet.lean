import KcoreSpec.Kore.KoreTerm
import KcoreSpec.TieCheck
import KcoreSpec.Parse

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace KCore.CellSetRisk

open ML KoreAML TieCheck Faithful
open KoreAML.Cons (sortP)
open ConsEntail (sortConstPat arityPat)

kore_term fixture from "f2-examples/starinit.kompile.kore"

private abbrev Rs : List Spec.ReadingId := [.ctorNoConfusion, .functionalAttr, .ctorsForSort, .cellSetDedup]
private abbrev Cs : List Spec.ConvReading := [.appliedRuleBlocks]
private abbrev Hs : List Spec.HookReadingId := [.cellCollHookCarries]

/-- The cell Set's concatenation, element symbol, collection sort and key sort. -/
private abbrev cc := "Lbl'Unds'TCellSet'Unds'"
private abbrev elem := "LblTCellSetItem"
private abbrev S := "TCellSet"
private abbrev K := "TCell"

/- Check the independent checker components and a refusing item of each failing part. -/
#eval show IO Unit from do
  let k ← IO.ofExcept (Kore.parseDefinition (← IO.FS.readFile "f2-examples/starinit.kompile.kore"))
  let .ok d := Parse.parse k | throw (IO.userError "reader refused")
  let c := d.sem
  let G := kgroups (groups Rs Cs k)
  if tieCheck Rs Cs k c then throw (IO.userError "starinit accepted")
  unless (NoModelCheck.conflictScope? Rs Cs k).isNone && detachedB c (detSorts k) (detSyms k) &&
      closurePass Rs Cs k c do throw (IO.userError "unexpected conflict, detachment or closure failure")
  for (part, label) in [("cons", "cons-dist inj SortTCell SortKItem / inj SortTCellSet SortKItem"),
      ("colls", "no-junk TCellSet")] do
    unless (partsSound c).any (fun p => p.1 == part && p.2.any
        (fun it => it.label == label && !itemOK G (consIndex c) k c it)) do
      throw (IO.userError s!"missing refusal in {part} at {label}")

private def idem : P :=
  let x : P := .evar ⟨2⟩
  let r : P := .evar ⟨1⟩
  conjList [sortGuard ⟨1⟩, (⟨2⟩ : EVar) ∈∈ inhOf (sortP S)] ⇒
    (sEquals (sortP S) r (appList (CollEntail.symC cc) [x, x]) x ≡ inhOf r)

private abbrev nilpotent := CollAxSetMap.nilpotentPrem S K elem cc

private theorem dedup_mem : theory Rs Cs Hs fixture idem := by
  have h : (Spec.readings fixture .cellSetDedup).any (fun it => decide (it.pat = idem)) = true := by
    decide +kernel
  obtain ⟨it, hm, he⟩ := List.any_eq_true.mp h
  exact of_decide_eq_true he ▸ Or.inr (readingsFull_of_reading (by decide : Spec.ReadingId.cellSetDedup ∈ Spec.liveReadings Rs) hm)

private theorem carries_mem : theory Rs Cs Hs fixture nilpotent := by
  let H := Spec.HookReadingId.cellCollHookCarries
  have h : (Spec.symDecls fixture).any (fun d => d.name == cc &&
      decide (Spec.hookReach? fixture d = some .cellColl) &&
      (Spec.nilpotentAxiom? fixture d).any (fun ax =>
        decide ((Spec.readingItem fixture H.key ax).pat = nilpotent))) = true := by decide +kernel
  obtain ⟨d, hd, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at h
  obtain ⟨⟨_, hr⟩, ax, ha, he⟩ := h
  exact .inr (.inl (.inr ⟨H, by decide, .inl (.inl ⟨d, hd, hr, .inr ⟨ax, ha, he.symm⟩⟩)⟩))

private theorem stated {p : P} (h : ConstructorEquationConflict.stated fixture p = true) :
    theory Rs Cs Hs fixture p := by
  obtain ⟨it, hi, hp⟩ := List.any_eq_true.mp h
  exact of_decide_eq_true hp ▸ Or.inl (specFull_of_mem (List.mem_append_left _ hi))

private theorem sorted {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hD : DefOK I) {f : String} {As : List String}
    (h : I ⊧ᴵ arityPat S (.ctor ⟨f, As, S⟩)) {xs : List M} {x : M}
    (hs : All2 (fun A a => InS I A a) As xs) (hx : SymE I f xs x) : InS I S x := by
  apply (interp_included hD).mp (h val0 x) x
  obtain ⟨a, ha, happ⟩ := hx
  rw [interp_appList]
  refine ⟨a, ha, xs, ?_, happ⟩
  clear happ h
  induction hs with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

/-- At a realized singleton `x = elem(t)`, dedup gives `cc(x,x) ∋ x`.
Hook-carries forbids `cc(cc(elem(t),x), cc(elem(t),x))` from holding any element. -/
theorem noModel_of_singleton {M : Type} [Inhabited M] (I : Interpretation KoreAML.Sym M)
    {t x : M} (ht : InS I K t) (hel : SymE I elem [t] x) : ¬ (I ⊧ᴵP theory Rs Cs Hs fixture) := by
  intro hI
  have hD := defOK_of (sat_definedness hI)
  have hc := hI _ (stated (p := ceilDefItem.pat) (by decide +kernel))
  have hS := hI _ (stated (p := sortConstPat S) (by decide +kernel))
  have he := hI _ (stated (p := arityPat S (.ctor ⟨elem, [K], S⟩)) (by decide +kernel))
  have hcat := hI _ (stated (p := arityPat S (.ctor ⟨cc, [S, S], S⟩)) (by decide +kernel))
  have hx := sorted hD he (.cons ht .nil) hel
  obtain ⟨σ, hσ, hs⟩ := ConsEntail.sortOf hD hS
  have inh := (ConsEntail.inS_iff_inh hσ x).mp hx
  let ev := listVal [σ, x]
  have eqv := CollTerms.eqPrem_at hD hc hσ hs (hI _ dedup_mem) ev (by rfl)
    (by intro w hw m; obtain rfl := List.mem_singleton.mp hw; exact (interp_member hD).mpr ((inS_iff _).mpr hx))
    inh x inh
  have hxx : SymE I cc [x, x] x :=
    (interp_symList _ _ [x, x] (.cons (fun _ => Iff.rfl) (.cons (fun _ => Iff.rfl) .nil)) x).mp
      (eqv.mpr rfl)
  exact CollAxSetMap.nilpotent_of hD hc hS (sorted hD he)
    (fun a b => sorted hD hcat (.cons a (.cons b .nil))) (hI _ carries_mem)
    ht hel hel hx hx hxx hxx hxx

/-- The element symbol has `function` and `hook` only, and the fixture has no
standard written functionality axiom for it. Thus the usual functionality
argument for realizing the singleton is unavailable. `SetIdemColl.lean:34–42,151–158`
obtains its singleton from a ground value in a model of Γ. -/
theorem element_functionality :
    ((Spec.symDecls fixture).filter (fun d => d.name == elem)).map (fun d => attrNames d.attrs) =
      [["function", "hook"]] ∧
    (fixture.axiomDecls.any fun ad => (functionalAx? ad.ax).any (fun p => p.1 == elem)) = false := by
  decide +kernel

end KCore.CellSetRisk
