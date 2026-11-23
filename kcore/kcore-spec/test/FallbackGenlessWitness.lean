/-
  The 2d text of findings/work/creview-2026-11-23/n3-genless.md (ticket
  CORE2.fallback-genless-witness): `f2-examples/fbgenless.k`, `syntax S ::= "a" | c(Empty)` (`syntax
  Empty`, no production), `isC(S)` total with `isC(c(_)) => true` and `isC(_) => false [owise]`,
  `g(Int)` with the one equation `rule g(_) => 1 requires isC(H:S) [unboundVariables(H)]` (no
  `[owise]`), `h(Int)` with `rule h(N) => 7 requires g(N) ==Int 1` and `rule h(_) => 8 [owise]`, and
  `rule <k> go => h(0) </k>`. The text is `f2-examples/fbgenless.kompile.kore`. Run from the package
  root: `lake env lean -j1 test/FallbackGenlessWitness.lean`. Everything is at `HookParams.none`, the
  interpretation the parsed data carries (`cH_none`).

  - Evaluation: `isC` is `false` at every value of S (Empty has no value: `no_E`), so `g`'s clause
    fails at every argument (`clG_fails`); its rest is none, so `g(0)` has no result (`eval_g0`);
    `g(0) ==Int 1` is then undefined, `h`'s first clause fails at 0 (`h1_fails`) and `h(0)` is 8
    (`eval_h0`). `Step` takes `<k> go </k>` to `<k> 8 </k>` (`step_go`).
  - `ΓFallback` states `g(0) ≡ ⊥`, its function disjunct holding at 0 because every clause of `g`
    `Fails` there, a fact about the values of H. `g`'s equation in `ΓFns` quantifies over every
    element of S: read at an element s with `isC(s) = true` it makes `g(0)` the element of 1
    (`g0_at`). So no model of Γc has such an s, and `g`'s clause, whose `CondDecided` the account
    owes, is `Refuted` (`refuted`): the owed fact holds.
  - Hence `FnHyp` (`fnHyp`), consistency (`consistent`) and every hypothesis of `sound_at` at the
    step of `go`, which concludes that in every model of Γc `<k> go </k>` steps into the instances of
    the application, `<k> 8 </k>` alone (`sound_go`, `witness`).
  - Γc with G-nonempty (`JunkWitness.ΓNonempty`) has no model (`no_model_nonempty`): Empty's element
    j gives the element `c(j)` of S (Cons-Fun), at which `isC` is `true` (`isC_at`, `isC`'s first
    equation read at elements), so `g`'s conditions are satisfied, against `refuted`. The text has
    models, so Γc is not entailed by the text.

  In every model of the text (its sorted logic makes every carrier non-empty, kk:t192) Empty has an
  element y; `c(y)` is an element of S at which `isC` is `true` (`isC`'s first equation, over all
  elements); `g`'s equation then makes `g(0)` 1, `g(0) ==Int 1` is `true`, `h`'s first equation makes
  `h(0)` 7, and the premise of its `[owise]` equation is false. So `<k> 8 </k>` is no instance of the
  rule's right side in any model of the text, and the conclusion of `sound_go` is false there: the
  item `g(0) ≡ ⊥` of `ΓFallback` is a sentence every model of the text refutes.

  Once `ΓFallback`'s function disjunct is guarded at model level (cone:fallback-guarded), the
  expectation is that `g`'s clause is no longer `Refuted` (its `CondDecided` false), so `sound_at`
  claims nothing here; that theorem is to be added then.
-/
import KcoreSpec

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace KCore.FallbackGenlessWitness

open KCore ML Faithful Faithful.Model KoreAML

definition_of defn from "f2-examples/fbgenless.kompile.kore"

noncomputable abbrev c : Semantics := defn.sem
noncomputable abbrev cH (H : HookParams) : Semantics := c.withHooks H

/-- `g`, `h`, `isC`, `c`, `go`, the k cell; S and Empty. -/
def gS : Sym := 389
def hS : Sym := 390
def isCS : Sym := 391
def cS : Sym := 387
def goS : Sym := 388
def kC : Sym := 384

theorem names : c.symName gS = "Lblg" ∧ c.symName hS = "Lblh" ∧ c.symName isCS = "LblisC" ∧
    c.symName cS = "Lblc" ∧ c.symName goS = "Lblgo" ∧ c.symName kC = "Lbl'-LT-'k'-GT-'" ∧
    c.symName intEq = "Lbl'UndsEqlsEqls'Int'Unds'" ∧ c.sortName 32 = "S" ∧ c.sortName 33 = "Empty" := by
  decide +kernel

/-- The parsed data's interpretation is `HookParams.none`. -/
theorem cH_none : cH HookParams.none = c := rfl

/-! ## The clauses -/

/-- `g(X) => 1 requires isC(H)`, X:Int, H:S -/
def clG : Clause :=
  { vars := [Srt.int, 32], pats := [.var 0], req := some (.app isCS [.var 1]), rhs := .dv Srt.int (.int 1),
    ens := none }
def fG : Fn := { label := gS, args := [Srt.int], result := Srt.int, clauses := [clG] }
/-- `h(N) => 7 requires g(N) ==Int 1` -/
def h1 : Clause :=
  { vars := [Srt.int], pats := [.var 0], req := some (.app intEq [.app gS [.var 0], .dv Srt.int (.int 1)]),
    rhs := .dv Srt.int (.int 7), ens := none }
/-- `h(_) => 8 [owise]` -/
def hO : Clause := { vars := [Srt.int], pats := [.var 0], req := none, rhs := .dv Srt.int (.int 8), ens := none, prio := 200 }
def fH : Fn := { label := hS, args := [Srt.int], result := Srt.int, clauses := [h1, hO] }
/-- `isC(c(_)) => true` -/
def ic1 : Clause := { vars := [33], pats := [.app cS [.var 0]], req := none, rhs := .dv Srt.bool (.bool true), ens := none }
/-- `isC(_) => false [owise]` -/
def ic2 : Clause := { vars := [32], pats := [.var 0], req := none, rhs := .dv Srt.bool (.bool false), ens := none, prio := 200 }
def fIsC : Fn := { label := isCS, args := [32], result := Srt.bool, clauses := [ic1, ic2], total := true }

theorem text : c.fns = [fG, fH, fIsC] := by rfl
theorem lookupG : c.lookupFn gS = some fG := by rfl
theorem lookupH : c.lookupFn hS = some fH := by rfl
theorem lookupIsC : c.lookupFn isCS = some fIsC := by rfl

noncomputable abbrev cP : Semantics := EmptyInh.plus c 33

def i0 : GroundTerm := .dv Srt.int (.int 0)
def i1 : GroundTerm := .dv Srt.int (.int 1)
def i8 : GroundTerm := .dv Srt.int (.int 8)

theorem i0_sort : c.sortOf i0 = some Srt.int := sortOf_dv.mpr ⟨by decide +kernel, rfl⟩
theorem i1_sort : c.sortOf i1 = some Srt.int := sortOf_dv.mpr ⟨by decide +kernel, rfl⟩
theorem i8_sort : c.sortOf i8 = some Srt.int := sortOf_dv.mpr ⟨by decide +kernel, rfl⟩

/-! ## No value has sort Empty -/

theorem facts : c.ovls = [] ∧ c.params = [] ∧ c.ctorSigs.all (·.name != EmptyInh.eSym c) = true ∧ c.gens 33 = [] := by
  decide +kernel

theorem hooksNone : ∀ f vs, c.hooks.app f vs = none := fun _ _ => rfl

theorem empty : c.ctorSigs.all (·.result != 33) = true ∧ c.subsorts.all (fun p => p.2 != 33) = true ∧
    c.collOf 33 = none ∧ c.lib.carriers.all (·.1 != 33) = true ∧
    ((33 : Srt) != Srt.int && (33 : Srt) != Srt.bool && (33 : Srt) != Srt.kconfigVar && (33 : Srt) != Srt.string &&
      (33 : Srt) != Srt.bytes && (33 : Srt) != Srt.float && !c.lib.tokenSorts.contains 33 &&
      !c.lib.byteSorts.contains 33) = true := by
  decide +kernel

theorem fresh : ∀ k ∈ c.ctorSigs, k.name ≠ EmptyInh.eSym c := fun k hk => by
  simpa using List.all_eq_true.mp facts.2.2.1 k hk

theorem freshP : ∀ k ∈ c.params, k.sig.name ≠ EmptyInh.eSym c := fun k hk => by
  rw [facts.2.1] at hk; cases hk

theorem noRaw : ∀ k ∈ c.params, k.raw = false := fun k hk => by rw [facts.2.1] at hk; cases hk

theorem sortOf_e : cP.sortOf (EmptyInh.eVal c) = some 33 :=
  EmptyInh.sortOf_e facts.1 fresh freshP (EmptyInh.keepsRaw_of_none hooksNone)

theorem value_eq {v : GroundTerm} (h : cP.sortOf v = some 33) : v = EmptyInh.eVal c :=
  EmptyInh.value_E_eq empty.1 facts.1 noRaw empty.2.1 empty.2.2.1 empty.2.2.2.1 empty.2.2.2.2 h

theorem e_not_c : c.sortOf (EmptyInh.eVal c) = none := by decide +kernel

/-- **No value of c has sort Empty.** -/
theorem no_E (v : GroundTerm) : c.sortOf v ≠ some 33 := fun h => by
  have e := value_eq (EmptyInh.sortOf_plus h)
  subst e
  rw [e_not_c] at h; cases h

/-! ## Evaluation: `isC` is false at every value, `g(0)` has no result, `h(0)` is 8 -/

theorem ic1_fails (vs : List GroundTerm) : Fails c vs ic1 := .intro fun σ hσ _ => by
  obtain ⟨w, -, hw⟩ := hσ 0 (by decide) 33 rfl
  exact absurd hw (no_E w)

theorem isC_false {v : GroundTerm} (hv : c.sortOf v = some 32) : Eval c isCS [v] (some (bool false)) :=
  .clause (cl := ic2) (σ := [(0, v)]) lookupIsC (by simp [fIsC])
    (fun i s hs => by
      cases i with
      | zero => cases (show some (32 : Srt) = some s from hs); exact ⟨v, rfl, hv⟩
      | succ i => cases (show (none : Option Srt) = some s from hs))
    (.cons (.var rfl) .nil) (fun _ ht => by cases ht) .top
    (fun cl' hcl' _ hlt => by
      simp only [fIsC, List.mem_cons, List.not_mem_nil, or_false] at hcl'
      rcases hcl' with rfl | rfl
      · exact ic1_fails _
      · exact absurd hlt (by decide))
    rfl .dv (fun _ ht => by cases ht) .top

theorem call_isC {σ : Subst} {v : GroundTerm} (h1 : σ.lookup 1 = some v) (hv : c.sortOf v = some 32) :
    EvalTerm c σ (.app isCS [.var 1]) (some (bool false)) :=
  .call (vs := [v]) (by decide +kernel) (by decide +kernel) (.cons .var .nil) (by rw [h1]; rfl) (isC_false hv)
    (by decide +kernel)

/-- **`g`'s one clause fails at every argument**: H is a value of S, where `isC` is `false`. -/
theorem clG_fails (vs : List GroundTerm) : Fails c vs clG := .intro fun σ hσ _ => by
  obtain ⟨v, h1, hv⟩ := hσ 1 (by decide) 32 rfl
  exact .intro rfl (call_isC h1 hv) (by simp [bool])

theorem rest_g : c.fnRest fG [i0] = none := Semantics.fnRest_withHooks_none c fG [i0]

/-- **`g(0)` has no result**: its clause fails, and the rest at `HookParams.none` is none. -/
theorem eval_g0 : Eval c gS [i0] none := by
  have h := Eval.rest (c := c) (vs := [i0]) lookupG (fun cl hcl => by
    simp only [fG, List.mem_singleton] at hcl; subst hcl; exact clG_fails _)
  rwa [rest_g] at h

/-- `h`'s first clause fails at 0: `g(0) ==Int 1` is undefined. -/
theorem h1_fails : Fails c [i0] h1 := .intro fun σ _ hm => by
  have h0 : σ.lookup 0 = some i0 := by
    cases hm with
    | cons hp _ => cases hp with
      | var h => exact h
  refine .intro (t := .app intEq [.app gS [.var 0], .dv Srt.int (.int 1)]) (r := none) rfl ?_ (by simp)
  exact .hook (rs := [none, some i1]) (by decide +kernel) (by decide +kernel)
    (.cons (.call (vs := [i0]) (by decide +kernel) (by decide +kernel) (.cons .var .nil) (by rw [h0]; rfl)
      eval_g0 (by decide +kernel)) (.cons .dv .nil))
    (fun vs h => by simp [allSome] at h) (fun _ => rfl)

/-- **`h(0)` is 8**, by the `[owise]` clause. -/
theorem eval_h0 : Eval c hS [i0] (some i8) :=
  .clause (cl := hO) (σ := [(0, i0)]) lookupH (by simp [fH])
    (fun i s hs => by
      cases i with
      | zero => cases (show some Srt.int = some s from hs); exact ⟨i0, rfl, i0_sort⟩
      | succ i => cases (show (none : Option Srt) = some s from hs))
    (.cons (.var rfl) .nil) (fun _ ht => by cases ht) .top
    (fun cl' hcl' _ hlt => by
      simp only [fH, List.mem_cons, List.not_mem_nil, or_false] at hcl'
      rcases hcl' with rfl | rfl
      · exact h1_fails
      · exact absurd hlt (by decide))
    rfl .dv (fun _ ht => by cases ht) .top

/-! ## The step of `go` -/

/-- `<k> go ~> .K </k> V0 => <k> h(0) ~> .K </k> V0`, the text's rule, V0 the counter cell. -/
def rG : Rule :=
  { vars := [Srt.counter],
    lhs := .app topLabel [.app kC [.app kseq [.app goS [], .app dotk []]], .var 0], req := none,
    rhs := .app topLabel [.app kC [.app kseq [.inj Srt.int Srt.kitem (.app hS [.dv Srt.int (.int 0)]),
      .app dotk []]], .var 0],
    ens := none, prio := 50 }

theorem rules_eq : c.rules = [rG] := by rfl

def cfgG (t : GroundTerm) : GroundTerm :=
  .ctor topLabel [.ctor kC [.ctor kseq [t, .ctor dotk []]], .ctor counterLabel [.dv Srt.int (.int 0)]]

def u0 : GroundTerm := .ctor counterLabel [.dv Srt.int (.int 0)]
def xv : GroundTerm := cfgG (.ctor goS [])
def y8v : GroundTerm := cfgG (injNormal Srt.int Srt.kitem i8)

theorem cfg_sorts : c.sortOf xv = some topCellSort ∧ c.sortOf y8v = some topCellSort ∧
    c.sortOf u0 = some Srt.counter := by
  decide +kernel

/-- `<k> go </k>`. -/
def xG : Config c := ⟨xv, cfg_sorts.1⟩
/-- `<k> 8 </k>`. -/
def y8 : Config c := ⟨y8v, cfg_sorts.2.1⟩

def σG : Subst := [(0, u0)]

theorem syms_go : c.isCtor topLabel = true ∧ c.isCtor kC = true ∧ c.isCtor kseq = true ∧
    c.isCtor goS = true ∧ c.isCtor dotk = true ∧ c.isCtor hS = false ∧ isHook hS = false ∧
    c.isParam hS = false := by
  decide +kernel

/-- **The step of `go`**: the rule takes `<k> go </k>` to `<k> 8 </k>`, `h(0)` being 8. -/
theorem stepBy_go : StepBy c rG σG xG y8 where
  mem := by rw [rules_eq]; exact List.mem_singleton_self _
  hσ := fun i s hs => by
    match i, hs with
    | 0, hs => cases (show some Srt.counter = some s from hs); exact ⟨u0, rfl, cfg_sorts.2.2⟩
    | _ + 1, hs => cases (show (none : Option Srt) = some s from hs)
  hmatch := .ctor syms_go.1 (.cons (.ctor syms_go.2.1 (.cons (.ctor syms_go.2.2.1
    (.cons (.ctor syms_go.2.2.2.1 .nil) (.cons (.ctor syms_go.2.2.2.2.1 .nil) .nil))) .nil)) (.cons (.var rfl) .nil))
  hreq := fun _ h => nomatch h
  hpre := .top
  heval := .ctor syms_go.1 (.cons (.ctor syms_go.2.1 (.cons (.ctor syms_go.2.2.1
    (.cons (.inj (.call (vs := [i0]) syms_go.2.2.2.2.2.1 syms_go.2.2.2.2.2.2.1 (.cons .dv .nil) rfl eval_h0
      syms_go.2.2.2.2.2.2.2)) (.cons (.ctor syms_go.2.2.2.2.1 .nil) .nil))) .nil)) (.cons .var .nil))
  hens := fun _ h => nomatch h
  hpost := .top
  hprio := fun r' hr' hlt => by
    rw [rules_eq, List.mem_singleton] at hr'
    subst hr'
    exact absurd hlt (Nat.lt_irrefl _)

/-- **`Step` takes `<k> go </k>` to `<k> 8 </k>`.** -/
theorem step_go : Step c xG y8 := step_iff_by.mpr ⟨rG, σG, stepBy_go⟩

/-! ## `g`'s equation read at an element of S that no value denotes -/

theorem coreOK : c.coreOK = true := by decide_cheap

theorem fG_mem : fG ∈ c.allFns := List.mem_append_left _ (by rw [text]; simp)

/-- The key of the clause's variable H in its equation's table. -/
noncomputable def kH : VarKey := canonKey c clG.vars 1
/-- The key of the formal argument X0. -/
noncomputable def kX : VarKey := .evar ("X" ++ toString 0) (KoreAML.srt (c.sortName Srt.int))
noncomputable abbrev axG : Kore.Axiom := clauseAxiom c fG clG
noncomputable def tblG : VarTable := KoreAML.tableOf axG.sortVars axG.pattern

theorem free_keys : ∀ k ∈ KoreAML.freeOf [] axG.pattern, k = kX ∨ k = canonKey c clG.vars 0 ∨ k = kH := by
  decide +kernel

theorem keys_ne : kX ≠ kH ∧ canonKey c clG.vars 0 ≠ kH ∧ kX ≠ .sortVar "R" ∧ canonKey c clG.vars 0 ≠ .sortVar "R" ∧
    kH ≠ .sortVar "R" := by
  decide +kernel

theorem keys_mem : kH ∈ tblG ∧ kX ∈ tblG ∧ canonKey c clG.vars 0 ∈ tblG ∧ VarKey.sortVar "R" ∈ tblG := by
  decide +kernel

theorem key0_eq : canonKey c [Srt.int] 0 = canonKey c clG.vars 0 := by decide +kernel

theorem pats_eq : Term.koreList c (canonVars c clG.vars) clG.pats = Term.koreList c (canonVars c [Srt.int]) [.var 0] := by
  decide +kernel

open Classical in
/-- The valuation of the equation's keys: R the sort Int, H the element s, X0 and X the element a0. -/
noncomputable def valG {M : Type} (σr s a0 : M) (k : VarKey) : M :=
  if k = .sortVar "R" then σr else if k = kH then s else a0

section
variable {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}

/-- **`g(0)` is 1 in a model of Γ that has an element s of S at which `isC(s) = true`.** The
clause `g(X) => 1 requires isC(H)` read at X ↦ 0 and H ↦ s (the equation quantifies over every
element of S, not over values): its premise holds, so `g(0)` is the element of 1. -/
theorem g0_at (hI : I ⊧ᴵP Γ c) (s : M) (hs : InS I (c.sortName 32) s)
    (hreq : ∀ (e' : Valuation M) (σr m0 : M), e'.evalEvar (tblG.ev kH) = s →
      (∀ a, (KoreAML.trSort tblG KoreAML.R).interpret I e' a ↔ a = σr) → IsSort I σr → Inh I σr m0 →
      (KoreAML.tr ⟨tblG, []⟩ (reqPat KoreAML.R (some (Term.kore c (canonVars c clG.vars) (.app isCS [.var 1]))))).interpret
        I e' m0)
    (e0 : Valuation M) : (KoreAML.den (symApp c gS (GroundTerm.koreList c [i0]))).interpret I e0 (elemOf c I i1) := by
  have hD := defOK hI
  have hc := sat_sigItem hI (sig_ceilDef (c := c))
  obtain ⟨hsok, hsr, hnn, -, -, -, -, -, hno⟩ := hypSound_of_core coreOK
  haveI : OvlOK c := hno
  have htr := (sortCtx_of_all hsok hsr (OvlOK.ovlCase hno)).trans
  obtain ⟨σr, hσr1, hσr2⟩ := sortSing hI (hnn.2.2 fG fG_mem fG.result (List.mem_cons_self ..))
  obtain ⟨hHm, hXm, h0m, hRm⟩ := keys_mem
  obtain ⟨hXH, h0H, hXR, h0R, hHR⟩ := keys_ne
  let e' : Valuation M := valOf tblG (valG σr s (elemOf c I i0))
  have hRv : ∀ a, (KoreAML.trSort tblG KoreAML.R).interpret I e' a ↔ a = σr := fun a => by
    rw [trSort_R, KoreAML.interp_evar, valOf_ev hRm]
    simp [valG]
  have hHv : e'.evalEvar (tblG.ev kH) = s := by
    rw [valOf_ev hHm]; simp [valG, hHR]
  have hXv : e'.evalEvar (tblG.ev kX) = elemOf c I i0 := by
    rw [valOf_ev hXm]; simp [valG, hXR, hXH]
  have h0v : e'.evalEvar (tblG.ev (canonKey c clG.vars 0)) = elemOf c I i0 := by
    rw [valOf_ev h0m]; simp [valG, h0R, h0H]
  have hg : ∀ k ∈ (axG.sortVars.map KoreAML.sortVarKey ++ KoreAML.freeOf [] axG.pattern).eraseDups, ∀ m,
      (KoreAML.guardOf tblG k).interpret I e' m := by
    intro k hk m'
    rcases List.mem_append.mp (List.mem_eraseDups.mp hk) with hk | hk
    · obtain ⟨_, h1, rfl⟩ := List.mem_map.mp hk
      rw [mem_one h1]
      show (KoreAML.guardOf tblG (.sortVar "R")).interpret I e' m'
      rw [KoreAML.interp_guard_sortVar hD, valOf_ev hRm]
      simpa [valG] using hσr2
    · rcases free_keys k hk with rfl | rfl | rfl
      · show (KoreAML.guardOf tblG (.evar _ _)).interpret I e' m'
        rw [KoreAML.interp_guard_evar hD, trSort_srt]
        rw [show e'.evalEvar (tblG.ev (.evar ("X" ++ toString 0) (KoreAML.srt (c.sortName Srt.int)))) = elemOf c I i0
          from hXv]
        exact (elemOf_spec hI i0_sort e').2
      · have hk0 := canonKey_eq c (show 0 < clG.vars.length by decide)
        rw [hk0, KoreAML.interp_guard_evar hD, trSort_srt, ← hk0, h0v]
        exact (elemOf_spec hI i0_sort e').2
      · have hk1 := canonKey_eq c (show 1 < clG.vars.length by decide)
        rw [show kH = canonKey c clG.vars 1 from rfl, hk1, KoreAML.interp_guard_evar hD, trSort_srt, ← hk1,
          show canonKey c clG.vars 1 = kH from rfl, hHv]
        exact (inS_iff e').mpr hs
  have hmem := clause_item_mem fG_mem (cl := clG) (by simp [fG]) (by decide) rfl rfl
  have hax := sat_fns hI (Or.inl ⟨_, hmem, rfl⟩)
  have hi1 := elemOf_spec hI i1_sort e'
  have hm0 : Inh I σr (elemOf c I i1) := (KoreAML.interp_inhOf_of (S := KoreAML.sym _) hσr1).mp hi1.2
  have hP := (KoreAML.trAxiom_at hD hax e' hg (elemOf c I i1)).mpr (by
    show (KoreAML.inhOf (KoreAML.trSort tblG KoreAML.R)).interpret I e' (elemOf c I i1)
    rw [KoreAML.interp_inhOf_of hRv]; exact hm0)
  have hP' : (KoreAML.tr ⟨tblG, []⟩ (.implies KoreAML.R (clausePrem c fG clG) (clauseConcl c fG clG))).interpret
      I e' (elemOf c I i1) := hP
  rw [KoreAML.tr, KoreAML.interp_sImp] at hP'
  obtain ⟨-, himp⟩ := hP'
  have hprem : (KoreAML.tr ⟨tblG, []⟩ (clausePrem c fG clG)).interpret I e' (elemOf c I i1) := by
    unfold clausePrem premise
    rw [tr_and2, KoreAML.interp_sAnd]
    refine ⟨hreq e' σr _ hHv hRv hσr2 hm0, ?_⟩
    rw [pats_eq]
    refine argsConj_den hI hnn.1 htr (σ' := [(0, i0)]) (vars := [Srt.int]) (vs := canonVars c [Srt.int])
      (fun i s hs => ?_) (canonVars_length _ _) (fun i v hi hl m => ?_) hRv hσr2 hm0 (.cons (.var rfl) .nil) [Srt.int] 0
      (by decide +kernel) (by decide +kernel) (by decide) (fun k s w hk hw m => ?_)
    · match i, hs with
      | 0, hs => cases (show some Srt.int = some s from hs); exact ⟨i0, rfl, i0_sort⟩
      | _ + 1, hs => cases (show (none : Option Srt) = some s from hs)
    · rw [canonVars_length] at hi
      match i, hi, hl with
      | 0, _, hl =>
        cases (show some i0 = some v from hl)
        show m = e'.evalEvar (tblG.ev (canonKey c [Srt.int] 0)) ↔ _
        rw [key0_eq, h0v]
        exact ((elemOf_spec hI i0_sort e').1 m).symm
    · match k, hk, hw with
      | 0, hk, hw =>
        cases (show some Srt.int = some s from hk); cases (show some i0 = some w from hw)
        show m = e'.evalEvar (tblG.ev kX) ↔ _
        rw [hXv]
        exact ((elemOf_spec hI i0_sort e').1 m).symm
  have hconcl := himp hprem
  unfold clauseConcl at hconcl
  rw [KoreAML.tr, KoreAML.interp_sEquals hD hc (by rw [trSort_srt]; exact hσr1) hRv hσr2 hσr2] at hconcl
  obtain ⟨-, hall⟩ := hconcl
  have hright : (KoreAML.tr ⟨tblG, []⟩ (clauseRight c fG clG)).interpret I e' (elemOf c I i1) := by
    refine (right_iff hI hnn fG_mem (r := some i1) (fun v hv => by cases hv; exact i1_sort) (fun m => ?_)
      (fun t ht => by cases ht) _).mpr ((hi1.1 _).mpr rfl)
    show _ ↔ (den c i1).interpret I e' m
    unfold den KoreAML.den
    simp only [clG, Term.kore, i1, GroundTerm.kore, KoreAML.tr_dv]
    exact Iff.rfl
  have hge := (hall _ hm0).mpr hright
  unfold KoreAML.den
  rw [tr_symApp]
  rw [tr_symApp] at hge
  refine (call_congr (e0 := e0) (e' := e') (fG.args.map c.sortName) [i0] 0 _ _ rfl (fun k s w hk hw m => ?_)
    (fun m => symHead_congr (e := e0) (e' := e') _ m) _).mpr hge
  match k, hk, hw with
  | 0, hk, hw =>
    cases (show some (c.sortName Srt.int) = some s from hk); cases (show some i0 = some w from hw)
    rw [Nat.zero_add]
    show _ ↔ m = e'.evalEvar (tblG.ev kX)
    rw [hXv]
    exact (elemOf_spec hI i0_sort e0).1 m

end

/-! ## `g`'s clause is `Refuted` -/

theorem condK_eq : clG.condK c = KoreAML.existsAll (srtOf c Srt.bool) [((canonVars c clG.vars).getD 1 default).kore]
    (.and (srtOf c Srt.bool) [reqPat (srtOf c Srt.bool) (some (Term.kore c (canonVars c clG.vars) (.app isCS [.var 1])))]) := by
  decide +kernel

/-- **The owed `CondDecided` of `g`'s clause holds, by `Refuted`**: in every model of Γc, no element
H of S has `isC(H) = true`. Were there one, `g`'s equation at it would make `g(0)` the element of
1 (`g0_at`), while `ΓFallback`'s item for `g` at 0 (its clause fails at every value: `clG_fails`;
the rest at `HookParams.none` is none) states `g(0) ≡ ⊥`. -/
theorem refuted : clG.Refuted c := by
  intro M _ I hIc e m
  have hI : I ⊧ᴵP Γ c := fun φ hφ => hIc φ (Or.inl hφ)
  have hD := defOK hI
  obtain ⟨-, -, -, -, -, -, -, -, hno⟩ := hypSound_of_core coreOK
  haveI : OvlOK c := hno
  obtain ⟨σB, hσB1, hσB2⟩ := sortSing hI (bool_numbered (c := c))
  have hB : ∀ (tb : VarTable) (ev : Valuation M) (a : M), (KoreAML.trSort tb (srtOf c Srt.bool)).interpret I ev a ↔ a = σB :=
    fun tb ev a => by unfold srtOf; rw [trSort_srt]; exact hσB1 a
  rw [interpret_neg]
  intro hm
  unfold KoreAML.denB at hm
  rw [condK_eq] at hm
  generalize htbl : KoreAML.tableOf [] _ = tbl2 at hm
  obtain ⟨e2, -, hin, hbody⟩ := existsAll_elim hD [((canonVars c clG.vars).getD 1 default).kore] e m
    (by simp) (fun b hb => by rw [List.mem_singleton] at hb; subst hb; exact ⟨c.sortName 32, by decide +kernel⟩) hm
  let s := e2.evalEvar (tbl2.ev (KoreAML.evarKey ((canonVars c clG.vars).getD 1 default).kore))
  have hs : InS I (c.sortName 32) s := hin _ (List.mem_singleton_self _) _ (by decide +kernel)
  have hreq2 : (KoreAML.tr ⟨tbl2, []⟩ (reqPat (srtOf c Srt.bool)
      (some (Term.kore c (canonVars c clG.vars) (.app isCS [.var 1]))))).interpret I e2 m := by
    rw [KoreAML.tr] at hbody
    simpa [KoreAML.trAndList] using hbody
  have hg0 := g0_at hI s hs (fun e' σr m0 hH hRv hσr hm0 => by
    have h1 := (reqPat_congrCl hI (hB tbl2 e2) (hB tblG e') hσB2 (t := .app isCS [.var 1])
      (fun i hi => by
        have hi1 : i = 1 := by simpa [varOccs, varOccsList] using hi
        subst hi1
        exact hH.symm) m).mp hreq2
    exact reqPat_resortCl hI (hB tblG e') hσB2 hRv hσr hm0 h1) KoreAML.val0
  have hfb := sat_rest hI fG_mem (vs := [i0]) (sortsOf_cons.mpr ⟨_, _, i0_sort, sortsOf_nil, rfl⟩)
    (fun cl hcl => by simp only [fG, List.mem_singleton] at hcl; subst hcl; exact clG_fails _)
  rw [rest_g] at hfb
  have h := hfb KoreAML.val0 (elemOf c I i1)
  rw [KoreAML.interp_equal hD] at h
  have := (h (elemOf c I i1)).mp hg0
  simp at this

/-! ## `FnHyp` at `HookParams.none` -/

/-- The rank `isC`, `g`, `h` shows the functions terminate; only `g`'s clause is named, for match
independence; that clause owes its `CondDecided`, and needs a witness. -/
theorem named : c.heldObligations = [] ∧ c.rankObligations [isCS, gS, hS] ++ c.decObligationsL = [] ∧
    c.totalObligationsRP [isCS, gS, hS] [] = [] ∧ c.agreeObligationsI = [] ∧ c.matchObligationsL = [(gS, 0)] ∧
    c.owedRules = [] ∧ c.owedClauses = [(0, 0)] ∧ clG.needsWitness c = true := by
  decide_cheap

theorem matchG : MatchIndependent c clG := by
  have hx : clG.exs = [] := rfl
  refine (matchIndependent_iff_noExs hx).mpr fun vs σ σ' _ _ _ _ _ _ _ => .inl
    ⟨hx, hx, rfl, rfl, fun i hi => ?_, fun t ht => by cases ht⟩
  cases hi

theorem openLaws : OpenLaws c := openLaws_of_plain (by decide +kernel)

theorem obl : FnObligations c [isCS, gS, hS] [] := by
  obtain ⟨-, hterm, htot, hagr, hmat, howR, howC, -⟩ := named
  refine ⟨fun f hf => (by rw [hterm] at hf; cases hf), fun f hf => (by rw [htot] at hf; cases hf),
    fun f hf => (by rw [hagr] at hf; cases hf), fun p hp fn hfn cl hcl => ?_,
    ⟨openRules_of_owed (by rw [howR]; intro i hi; cases hi),
     openClauses_of_owed (by
      rw [howC]
      intro p hp fn hfn cl hcl
      rw [List.mem_singleton] at hp
      subst hp
      rw [text] at hfn
      cases hfn
      cases hcl
      exact .inr refuted)⟩, openLaws⟩
  rw [hmat, List.mem_singleton] at hp
  subst hp
  rw [lookupG] at hfn
  cases hfn
  cases hcl
  exact matchG

/-- **`FnHyp` holds at `HookParams.none`**, the clause's owed `CondDecided` by `Refuted`. -/
theorem fnHyp : FnHyp c :=
  fnHyp_of_fnObligationsN coreOK (by rw [named.1]; intro f hf; cases hf) ParamsTotal.nil obl

/-! ## The statements, all hypotheses met -/

/-- **Γc with the step's closure has a model** (`sound_hyp`'s first half, from `FnHyp`). -/
theorem consistent : Consistent c := (sound_hyp c coreOK fnHyp).1

/-- **`sound_at` at the step of `go`**, every hypothesis met: in every model of Γc, `<k> go </k>` has
a successor among the instances of the application, and those instances are `<k> 8 </k>` alone
(`famEx_closed`, the rule having no existential variable). -/
theorem sound_go : (Γc c ⊧ (den c xG.val ⇒ KoreAML.sNext (famEx c rG σG))) ∧
    (Γc c ⊧ (den c y8.val ⇒ famEx c rG σG)) ∧ (Γc c ⊧ (famEx c rG σG ≡ den c y8.val)) :=
  have hc := fnHyp.2.2.2.2.1.2
  ⟨(sound_at c coreOK xG y8 rG σG stepBy_go (fun r' hr' hlt _ _ => by
      rw [rules_eq, List.mem_singleton] at hr'; subst hr'; exact absurd hlt (Nat.lt_irrefl _)) hc).1,
   (sound_at c coreOK xG y8 rG σG stepBy_go (fun r' hr' hlt _ _ => by
      rw [rules_eq, List.mem_singleton] at hr'; subst hr'; exact absurd hlt (Nat.lt_irrefl _)) hc).2,
   famEx_closed c coreOK stepBy_go rfl hc⟩

/-- **The witness at `HookParams.none`**: `coreOK`; `FnHyp`, `g`'s owed `CondDecided` holding by
`Refuted`; Γc with the step's closure has a model; `Step` takes `<k> go </k>` to `<k> 8 </k>`; and
`sound_at` concludes, in every model of Γc, that `<k> go </k>` steps into the instances of the
application, which are `<k> 8 </k>` alone. -/
theorem witness : (cH HookParams.none).coreOK = true ∧ FnHyp (cH HookParams.none) ∧
    clG.Refuted (cH HookParams.none) ∧ Consistent (cH HookParams.none) ∧ Step c xG y8 ∧
    (Γc c ⊧ (den c xG.val ⇒ KoreAML.sNext (famEx c rG σG))) ∧ (Γc c ⊧ (famEx c rG σG ≡ den c y8.val)) :=
  ⟨coreOK, fnHyp, refuted, consistent, step_go, sound_go.1, sound_go.2.2⟩

/-! ## Γc with G-nonempty has no model

`isC(c(y)) = true` at an element y of Empty, by `isC`'s first equation read at elements; with
G-nonempty for Empty that makes `g`'s clause's conditions satisfied, against `refuted`. -/

/-- One-argument application of a plain symbol, read in a model. -/
theorem app1 {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (name : String) {tbl : VarTable}
    {e : Valuation M} (x : Kore.EVar) (a : M) :
    (KoreAML.tr ⟨tbl, []⟩ (.app ⟨⟨name⟩⟩ [] [.var (.evar x)])).interpret I e a ↔
      ∃ h, I.evalSymb (.symbol name) h ∧ I.evalApp h (e.evalEvar (tbl.ev (KoreAML.evarKey x))) a := by
  rw [KoreAML.tr_app0, trArgs_appList]
  simp only [List.map_cons, List.map_nil, KoreAML.appList]
  rw [KoreAML.interp_app]
  constructor
  · rintro ⟨h, b, hh, hb, hm⟩
    rw [KoreAML.tr, KoreAML.interp_evar] at hb
    subst hb
    exact ⟨h, hh, hm⟩
  · rintro ⟨h, hh, hm⟩
    exact ⟨h, _, hh, by rw [KoreAML.tr, KoreAML.interp_evar], hm⟩

/-- X0 of S, the formal argument of `isC`'s equations. -/
def xI : Kore.EVar := KoreAML.evar "X0" (KoreAML.srt "S")
noncomputable def yI : Kore.EVar := ((canonVars c ic1.vars).getD 0 default).kore
noncomputable def hI1 : Kore.EVar := ((canonVars c clG.vars).getD 1 default).kore

theorem fIsC_mem : fIsC ∈ c.allFns := List.mem_append_left _ (by rw [text]; simp)

noncomputable abbrev axI : Kore.Axiom := clauseAxiom c fIsC ic1
noncomputable def tblI : VarTable := KoreAML.tableOf axI.sortVars axI.pattern

theorem shapesI : clausePrem c fIsC ic1 = .and KoreAML.R [reqPat KoreAML.R none,
      .and KoreAML.R [.in (KoreAML.srt "S") KoreAML.R (.var (.evar xI)) (.app ⟨⟨"Lblc"⟩⟩ [] [.var (.evar yI)]), .top KoreAML.R]] ∧
    symApp c fIsC.label (KoreAML.vars (KoreAML.numbered "X" 0 (fIsC.args.map c.sortName))) =
      .app ⟨⟨"LblisC"⟩⟩ [] [.var (.evar xI)] ∧
    Term.kore c (canonVars c clG.vars) (.app isCS [.var 1]) = .app ⟨⟨"LblisC"⟩⟩ [] [.var (.evar hI1)] := by
  decide +kernel

theorem free_keysI : ∀ k ∈ KoreAML.freeOf [] axI.pattern, k = KoreAML.evarKey xI ∨ k = KoreAML.evarKey yI := by
  decide +kernel

theorem keysI : KoreAML.evarKey xI ≠ .sortVar "R" ∧ KoreAML.evarKey yI ≠ .sortVar "R" ∧
    KoreAML.evarKey yI ≠ KoreAML.evarKey xI ∧ KoreAML.evarKey xI ∈ tblI ∧ KoreAML.evarKey yI ∈ tblI ∧
    VarKey.sortVar "R" ∈ tblI ∧ KoreAML.evarKey xI = .evar "X0" (KoreAML.srt "S") ∧
    KoreAML.evarKey yI = .evar ("Var" ++ ("V" ++ toString 0)) (KoreAML.srt "Empty") ∧
    c.sortName 32 = "S" ∧ c.sortName 33 = "Empty" ∧ c.sortName Srt.bool = "Bool" := by
  decide +kernel

open Classical in
noncomputable def valI {M : Type} (σr z j : M) (k : VarKey) : M :=
  if k = .sortVar "R" then σr else if k = KoreAML.evarKey xI then z else j

section
variable {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}

/-- **`isC(z) = true` at the element z of S that `c` builds from an element j of Empty**:
`isC(c(_)) => true` read at X0 ↦ z, its variable ↦ j. -/
theorem isC_at (hI : I ⊧ᴵP Γ c) {σB : M} (hσB1 : ∀ a, I.evalSymb (.sort ("Sort" ++ c.sortName Srt.bool)) a ↔ a = σB)
    (hσB2 : IsSort I σB) (z j : M) (hz : InS I (c.sortName 32) z) (hj : InS I (c.sortName 33) j)
    (hcz : ∃ h, I.evalSymb (.symbol "Lblc") h ∧ I.evalApp h j z) (a : M) (ha : Inh I σB a) :
    (∃ h, I.evalSymb (.symbol "LblisC") h ∧ I.evalApp h z a) ↔ a = elemOf c I (bool true) := by
  have hD := defOK hI
  have hc := sat_sigItem hI (sig_ceilDef (c := c))
  obtain ⟨-, -, hnn, -, -, -, -, -, hno⟩ := hypSound_of_core coreOK
  haveI : OvlOK c := hno
  obtain ⟨σS, hσS1, hσS2⟩ := sortSing hI (s := 32) (by decide +kernel)
  obtain ⟨hXR, hYR, hYX, hXm, hYm, hRm, hXe, hYe, hnS, hnE, hnB⟩ := keysI
  rw [hnS] at hσS1 hz
  rw [hnE] at hj
  let e' : Valuation M := valOf tblI (valI σB z j)
  have hRv : ∀ b, (KoreAML.trSort tblI KoreAML.R).interpret I e' b ↔ b = σB := fun b => by
    rw [trSort_R, KoreAML.interp_evar, valOf_ev hRm]
    simp [valI]
  have hXv : e'.evalEvar (tblI.ev (KoreAML.evarKey xI)) = z := by
    rw [valOf_ev hXm]; simp [valI, hXR]
  have hYv : e'.evalEvar (tblI.ev (KoreAML.evarKey yI)) = j := by
    rw [valOf_ev hYm]; simp [valI, hYR, hYX]
  have hg : ∀ k ∈ (axI.sortVars.map KoreAML.sortVarKey ++ KoreAML.freeOf [] axI.pattern).eraseDups, ∀ m,
      (KoreAML.guardOf tblI k).interpret I e' m := by
    intro k hk m'
    rcases List.mem_append.mp (List.mem_eraseDups.mp hk) with hk | hk
    · obtain ⟨_, h1, rfl⟩ := List.mem_map.mp hk
      rw [mem_one h1]
      show (KoreAML.guardOf tblI (.sortVar "R")).interpret I e' m'
      rw [KoreAML.interp_guard_sortVar hD, valOf_ev hRm]
      simpa [valI] using hσB2
    · rcases free_keysI k hk with rfl | rfl
      · rw [hXe, KoreAML.interp_guard_evar hD, trSort_srt, ← hXe, hXv]
        exact (inS_iff e').mpr hz
      · rw [hYe, KoreAML.interp_guard_evar hD, trSort_srt, ← hYe, hYv]
        exact (inS_iff e').mpr hj
  have hmem := clause_item_mem fIsC_mem (cl := ic1) (by simp [fIsC]) (by decide) rfl rfl
  have hax := sat_fns hI (Or.inl ⟨_, hmem, rfl⟩)
  have hP := (KoreAML.trAxiom_at hD hax e' hg a).mpr (by
    show (KoreAML.inhOf (KoreAML.trSort tblI KoreAML.R)).interpret I e' a
    rw [KoreAML.interp_inhOf_of hRv]; exact ha)
  have hP' : (KoreAML.tr ⟨tblI, []⟩ (.implies KoreAML.R (clausePrem c fIsC ic1) (clauseConcl c fIsC ic1))).interpret
      I e' a := hP
  rw [KoreAML.tr, KoreAML.interp_sImp] at hP'
  obtain ⟨-, himp⟩ := hP'
  have hprem : (KoreAML.tr ⟨tblI, []⟩ (clausePrem c fIsC ic1)).interpret I e' a := by
    rw [shapesI.1, tr_and2, KoreAML.interp_sAnd]
    refine ⟨?_, ?_⟩
    · simp only [reqPat]
      rw [KoreAML.tr, KoreAML.interp_sTop hD isFree_R, KoreAML.interp_inhOf_of hRv]
      exact ha
    · rw [tr_and2, KoreAML.interp_sAnd]
      refine ⟨?_, ?_⟩
      · rw [KoreAML.tr]
        rw [KoreAML.interp_sIn hD hc (S := KoreAML.trSort tblI (KoreAML.srt "S")) (by rw [trSort_srt]; exact hσS1)
          hRv hσS2 hσB2 (fun b hb => ?_) a]
        · refine ⟨⟨z, ?_, ?_⟩, ha⟩
          · rw [KoreAML.tr, KoreAML.interp_evar, hXv]
          · rw [app1, hYv]; exact hcz
        · rw [KoreAML.tr, KoreAML.interp_evar, hXv] at hb
          rw [hb]
          exact (KoreAML.interp_inhOf_of (S := KoreAML.sym _) hσS1).mp ((inS_iff e').mpr hz)
      · rw [KoreAML.tr, KoreAML.interp_sTop hD isFree_R, KoreAML.interp_inhOf_of hRv]
        exact ha
  have hconcl := himp hprem
  unfold clauseConcl at hconcl
  rw [KoreAML.tr, KoreAML.interp_sEquals hD hc (by rw [trSort_srt]; exact hσB1) hRv hσB2 hσB2] at hconcl
  obtain ⟨-, hall⟩ := hconcl
  have hsT : c.sortOf (bool true) = some Srt.bool := by decide +kernel
  have hright : ∀ m, (KoreAML.tr ⟨tblI, []⟩ (clauseRight c fIsC ic1)).interpret I e' m ↔ m = elemOf c I (bool true) :=
    fun m => (right_iff hI hnn fIsC_mem (r := some (bool true)) (fun v hv => by cases hv; exact hsT) (fun m => ?_)
      (fun t ht => by cases ht) m).trans ((elemOf_spec hI hsT e').1 m)
  · have h := hall a ha
    rw [shapesI.2.1, app1, hXv] at h
    exact h.trans (hright a)
  · show _ ↔ (den c (bool true)).interpret I e' m
    unfold den KoreAML.den
    simp only [ic1, Term.kore, bool, GroundTerm.kore, KoreAML.tr_dv]
    exact Iff.rfl

end

/-- **Γc with G-nonempty (`ΓNonempty`, the item `sigItems` leaves out) has no model**, while the
text, whose logic makes every carrier non-empty, has models: Γc is not entailed by the text. In a
model, Empty holds an element j (G-nonempty), `c(j)` is an element z of S (Cons-Fun), `isC(z)` is
`true` (`isC_at`), so `g`'s clause's conditions are satisfied at H ↦ z, against `refuted`. -/
theorem no_model_nonempty : ∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M),
    ¬ (I ⊧ᴵP (Γc c ∪ Faithful.JunkWitness.ΓNonempty c)) := by
  intro M _ I hI'
  have hIc : I ⊧ᴵP Γc c := fun φ h => hI' φ (Or.inl h)
  have hI : I ⊧ᴵP Γ c := fun φ h => hIc φ (Or.inl h)
  have hD := defOK hI
  have hc := sat_sigItem hI (sig_ceilDef (c := c))
  obtain ⟨-, -, -, -, -, -, -, -, hno⟩ := hypSound_of_core coreOK
  haveI : OvlOK c := hno
  obtain ⟨σB, hσB1, hσB2⟩ := sortSing hI (bool_numbered (c := c))
  obtain ⟨σE, hσE1, hσE2⟩ := sortSing hI (s := 33) (by decide +kernel)
  obtain ⟨-, -, -, -, -, -, -, -, -, hnE, hnB⟩ := keysI
  -- an element of Empty, from G-nonempty
  obtain ⟨j, hj⟩ : ∃ j, Inh I σE j := by
    have hne := hI' _ (Or.inr ⟨33, by decide +kernel, rfl⟩) KoreAML.val0 default
    simp only [KoreAML.nonemptyItem, Faithful.sortDeclOf, KoreAML.guarded, List.map_nil,
      KoreAML.appList] at hne
    rw [KoreAML.interp_notEqual hD] at hne
    refine Classical.byContradiction fun hn => hne fun a => ?_
    rw [KoreAML.interp_inhOf_of (fun b => (show _ ↔ b = σE from hnE ▸ hσE1 b)), interpret_bottom]
    exact ⟨fun h => hn ⟨a, h⟩, False.elim⟩
  have hjS : InS I (c.sortName 33) j := (inS_iff KoreAML.val0).mp ((KoreAML.interp_inhOf_of (S := KoreAML.sym _) hσE1).mpr hj)
  -- the element `c(j)` of S
  obtain ⟨z, hz, hgs⟩ := gen_fun hI (N := 32) (by decide +kernel) (g := Gen.ctor ⟨cS, [33], 32⟩)
    (List.mem_filter.mpr ⟨List.mem_of_getElem? (i := 1) (show (c.gens 32)[1]? = some (Gen.ctor ⟨cS, [33], 32⟩) from rfl), rfl⟩)
    (by decide +kernel) (xs := [j]) rfl (fun i x s h1 h2 => by
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
        subst h1
        have : s = c.sortName 33 := by simpa [Gen.argSorts] using h2.symm
        subst this; exact hjS
      | succ i => simp at h1)
  have hcz : ∃ h, I.evalSymb (.symbol "Lblc") h ∧ I.evalApp h j z := by
    obtain ⟨h, hh, a', ha', rfl⟩ := (hgs z).mpr rfl
    refine ⟨h, ?_, ha'⟩
    have hn : c.symName cS = "Lblc" := names.2.2.2.1
    simp only [genHead, Gen.toK, toK, hn] at hh
    exact hh
  -- `g`'s clause's conditions at H ↦ z
  let tbl : VarTable := [KoreAML.evarKey hI1]
  let e : Valuation M := valOf tbl (fun _ => z)
  have hHe : e.evalEvar (tbl.ev (KoreAML.evarKey hI1)) = z := valOf_ev (List.mem_singleton_self _)
  have hB : ∀ (tb : VarTable) (ev : Valuation M) (a : M), (KoreAML.trSort tb (srtOf c Srt.bool)).interpret I ev a ↔ a = σB :=
    fun tb ev a => by unfold srtOf; rw [trSort_srt]; exact hσB1 a
  have hsT : c.sortOf (bool true) = some Srt.bool := by decide +kernel
  refine Clause.not_refuted_at hIc (cl := clG) (by decide +kernel) (tbl := tbl) (e := e) (fun i hi hcv => ?_)
    (fun t ht i hi => ?_) (S := srtOf c Srt.bool) (hB tbl e) hσB2 (m := elemOf c I (bool true)) (fun t ht => ?_)
    (fun h => absurd h (by decide)) refuted
  · have hcv1 : clG.condVars = [1] := by decide +kernel
    rw [hcv1, List.mem_singleton] at hcv
    subst hcv
    show InS I _ (e.evalEvar (tbl.ev (KoreAML.evarKey hI1)))
    rw [hHe]; exact hz
  · cases ht; simp [varOccs, varOccsList] at hi; subst hi; decide
  · cases ht
    simp only [reqPat]
    rw [shapesI.2.2, KoreAML.tr, KoreAML.interp_sEquals hD hc (by rw [trSort_srt, ← hnB]; exact hσB1) (hB tbl e) hσB2 hσB2]
    refine ⟨(KoreAML.interp_inhOf_of (S := KoreAML.sym _) hσB1).mp (elemOf_spec hI hsT e).2, fun a ha => ?_⟩
    rw [app1, hHe, isC_at hI hσB1 hσB2 z j hz hjS hcz a ha]
    have h := (elemOf_spec hI hsT e).1 a
    rw [← h]
    unfold den KoreAML.den bool
    rw [GroundTerm.kore, hnB, KoreAML.tr_dv, KoreAML.tr_dv]
    rfl

end KCore.FallbackGenlessWitness

/-- info: 'KCore.FallbackGenlessWitness.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.FallbackGenlessWitness.witness
/-- info: 'KCore.FallbackGenlessWitness.refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.FallbackGenlessWitness.refuted
/-- info: 'KCore.FallbackGenlessWitness.no_model_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.FallbackGenlessWitness.no_model_nonempty
