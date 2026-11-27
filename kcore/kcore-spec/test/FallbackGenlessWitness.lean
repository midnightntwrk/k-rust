/-
  The 2d text of findings/work/creview-2026-11-23/n3-genless.md (ticket
  CORE2.fallback-genless-witness), read after `ΓFallback`'s function disjunct was guarded at model
  level (CORE2.fallback-guard; regression test of CORE2.fallback-guard-c, `fixed`):
  `f2-examples/fbgenless.k`, `syntax S ::= "a" | c(Empty)` (`syntax Empty`, no production),
  `isC(S)` total with `isC(c(_)) => true` and `isC(_) => false [owise]`, `g(Int)` with the one
  equation `rule g(_) => 1 requires isC(H:S) [unboundVariables(H)]` (no `[owise]`), `h(Int)` with
  `rule h(N) => 7 requires g(N) ==Int 1` and `rule h(_) => 8 [owise]`, and `rule <k> go => h(0) </k>`.
  The text is `f2-examples/fbgenless.kompile.kore`. Run from the package root:
  `lake env lean -j1 test/FallbackGenlessWitness.lean`. Everything is at `HookParams.none`, the
  interpretation the parsed data carries (`cH_none`).

  - Evaluation: `isC` is `false` at every value of S (Empty has no value: `no_E`), so `g`'s clause
    fails at every argument (`clG_fails`); its rest is none, so `g(0)` has no result (`eval_g0`);
    `g(0) ==Int 1` is then undefined, `h`'s first clause fails at 0 (`h1_fails`) and `h(0)` is 8
    (`eval_h0`). `Step` takes `<k> go </k>` to `<k> 8 </k>` (`step_go`).
  - `cP := EmptyInh.plus c 33` adds an element e to Empty. There `c(e)` is a value of S at which
    `isC` is `true` (`isC_ce`), so `g`'s clause applies at every argument (`clG_appliesP`), `g(0)`
    is 1, `h(0)` is 7 (`eval_h0P`) and the rule takes `<k> go </k>` to `<k> 7 </k>` (`stepBy_goP`).
    Nothing is owed in `cP` and `FnHyp cP` holds (`fnHypP`), so its value model is a model of its
    theory with the step's closure (`modelP`).
  - That value model is a model of c's theory too (`modelC`): every premise of c's is one of `cP`'s
    or a guarded fallback item of `g` at an argument (`EmptyInh.premises_split`), whose negated
    exclusion is false there because `g`'s clause applies under H ↦ `c(e)`
    (`EmptyInh.fallbackItems_of_applies`). So Γc with the step's closure has a model (`consistent`).
  - `g`'s clause owes its `CondDecided`, which is false (`not_condDecided`): it is not `Witnessed`,
    `isC` being `false` at every value of S (`not_witnessed`), and not `Refuted`, since in that model
    the element of e gives the element `c(e)` of S at which `isC` is `true` (`isC_at`, `isC`'s first
    equation read at elements; `not_refuted`). Hence `FnHyp c` fails (`not_fnHyp`) and `sound_at`
    claims nothing at the step of `go`.
  - The regression test (`not_eight`): Γc does not entail that the instances of the application are
    `<k> 8 </k>`, the conclusion `sound_at` drew here while `ΓFallback` stated `g(0) ≡ ⊥` on
    value-level `Fails` alone. In the model above they are `<k> 7 </k>`, as in every model of the
    text (n3-genless.md section 2d: its sorted logic makes every carrier non-empty, kk:t192-sort-no-constructor, so Empty
    has an element y, `isC(c(y))` is `true`, `g(0)` is 1 and `h(0)` is 7). `fixed` bundles the
    step, the false `CondDecided`, the failing `FnHyp`, consistency and `not_eight`.

  Owed: that Γc with G-nonempty (`JunkWitness.ΓNonempty`) has a model, the post-fix form of the
  pre-fix `no_model_nonempty`. `ΓNonempty` speaks of every kernel sort (34 here), registry sorts
  included, and the value model of `cP` gives an element only to a sort some value of `cP` has. At
  this text IOError is a kernel sort at which no constructor, subsort, collection, carrier, literal,
  overloading symbol or parameter of c ends (checked by `decide` when this was written, not kept
  here), so by `EmptyInh.value_E_eq`'s argument no value of `cP` has it, and 12 or more kernel sorts
  are not `Semantics.valued` in `cP`. A model would need an element added to each valueless sort, as
  `EmptyInh.plus` adds one to Empty, with `FnHyp` re-proved there.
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

private def iteK : ParamSig := { sig := RegistryIte.signature 392 Srt.k, impl := some kIte }

theorem facts : c.ovls = [] ∧ c.params = [iteK] ∧ c.ctorSigs.all (·.name != EmptyInh.eSym c) = true ∧ c.gens 33 = [] := by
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

theorem freshP : ∀ k ∈ c.params, k.sig.name ≠ EmptyInh.eSym c := by decide +kernel

theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel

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

/-! ## The obligations of c -/

theorem coreOK : c.coreOK = true := by decide_cheap

/-- The rank `isC`, `g`, `h` shows the functions terminate; only `g`'s clause is named, for match
independence; that clause owes its `CondDecided`, and needs a witness. -/
theorem named : c.heldObligations = [] ∧ c.rankObligations [isCS, gS, hS] ++ c.decObligationsL = [] ∧
    c.totalObligationsRP [isCS, gS, hS] [] = [] ∧ c.agreeObligationsI = [] ∧ c.matchObligationsL = [(gS, 0)] ∧
    c.owedRules = [] ∧ c.owedClauses = [(0, 0)] ∧ clG.needsWitness c = true := by
  decide_cheap

/-! ## `cP`: Empty with an element e

`cP := EmptyInh.plus c 33` adds a constant e of sort Empty. There `c(e)` is a value of S at which
`isC` is `true`, so `g`'s clause applies at every argument, `g(0)` is 1, `h(0)` is 7 and the rule
takes `<k> go </k>` to `<k> 7 </k>`. -/

/-- `c(e)`. -/
noncomputable def ce : GroundTerm := .ctor cS [EmptyInh.eVal c]

theorem ce_sort : cP.sortOf ce = some 32 :=
  sortOf_ctor_intro ⟨⟨cS, [33], 32⟩, by decide +kernel, sortsOf_cons.mpr ⟨_, _, sortOf_e, sortsOf_nil, rfl⟩, rfl⟩

theorem lookupGP : cP.lookupFn gS = some fG := by rfl
theorem lookupHP : cP.lookupFn hS = some fH := by rfl
theorem lookupIsCP : cP.lookupFn isCS = some fIsC := by rfl

/-- **`isC(c(e))` is `true` in `cP`**, by `isC(c(_)) => true`. -/
theorem isC_ce : Eval cP isCS [ce] (some (bool true)) :=
  .clause (cl := ic1) (σ := [(0, EmptyInh.eVal c)]) lookupIsCP (by simp [fIsC])
    (fun i s hs => by
      cases i with
      | zero => cases (show some (33 : Srt) = some s from hs); exact ⟨_, rfl, sortOf_e⟩
      | succ i => cases (show (none : Option Srt) = some s from hs))
    (.cons (.ctor (by decide +kernel) (.cons (.var rfl) .nil)) .nil) (fun _ ht => by cases ht) .top
    (fun cl' hcl' _ hlt => by
      simp only [fIsC, List.mem_cons, List.not_mem_nil, or_false] at hcl'
      rcases hcl' with rfl | rfl
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide))
    rfl .dv (fun _ ht => by cases ht) .top

/-- X ↦ v, H ↦ `c(e)`. -/
noncomputable def σv (v : GroundTerm) : Subst := [(0, v), (1, ce)]

theorem reqP (v : GroundTerm) : EvalTerm cP (σv v) (.app isCS [.var 1]) (some (bool true)) :=
  .call (vs := [ce]) (by decide +kernel) (by decide +kernel) (.cons .var .nil) rfl isC_ce (by decide +kernel)

theorem wsP {v : GroundTerm} (hv : cP.sortOf v = some Srt.int) : cP.WellSorted clG.vars (σv v) := fun i s hs => by
  match i, hs with
  | 0, hs => cases (show some Srt.int = some s from hs); exact ⟨v, rfl, hv⟩
  | 1, hs => cases (show some (32 : Srt) = some s from hs); exact ⟨ce, rfl, ce_sort⟩
  | _ + 2, hs => cases (show (none : Option Srt) = some s from hs)

/-- **`g`'s clause applies in `cP` at every argument**, under X ↦ v and H ↦ `c(e)`. -/
theorem clG_appliesP {v : GroundTerm} (hv : cP.sortOf v = some Srt.int) :
    cP.WellSortedAt clG.vars clG.leftVars (σv v) ∧ PatVals cP (σv v) clG.pats [v] ∧
      (∀ t, clG.req = some t → EvalTerm cP (σv v) t (some (bool true))) ∧
      Holds cP clG.vars.length (σv v) clG.pre true :=
  ⟨fun i _ s hs => wsP hv i s hs, .cons (.var rfl) .nil, fun t ht => by cases ht; exact reqP v, .top⟩

/-- **`g(0)` is 1 in `cP`.** -/
theorem eval_g0P : Eval cP gS [i0] (some i1) :=
  .clause (cl := clG) (σ := σv i0) lookupGP (by simp [fG]) (wsP (EmptyInh.sortOf_plus i0_sort))
    (.cons (.var rfl) .nil) (fun t ht => by cases ht; exact reqP i0) .top
    (fun cl' hcl' _ hlt => by
      simp only [fG, List.mem_singleton] at hcl'; subst hcl'; exact absurd hlt (Nat.lt_irrefl _))
    rfl .dv (fun _ ht => by cases ht) .top

def i7 : GroundTerm := .dv Srt.int (.int 7)

/-- `g(0) ==Int 1` is `true` in `cP`. -/
theorem req_h1P : EvalTerm cP [(0, i0)] (.app intEq [.app gS [.var 0], .dv Srt.int (.int 1)]) (some (bool true)) :=
  .hook (rs := [some i1, some i1]) (by decide +kernel) (by decide +kernel)
    (.cons (.call (vs := [i0]) (by decide +kernel) (by decide +kernel) (.cons .var .nil) rfl eval_g0P
      (by decide +kernel)) (.cons .dv .nil))
    (fun vs h => by
      rw [show allSome [some i1, some i1] = some [i1, i1] from rfl, Option.some.injEq] at h
      subst h; decide +kernel)
    (fun h => by simp [allSome] at h)

/-- **`h(0)` is 7 in `cP`**, by `h`'s first clause. -/
theorem eval_h0P : Eval cP hS [i0] (some i7) :=
  .clause (cl := h1) (σ := [(0, i0)]) lookupHP (by simp [fH])
    (fun i s hs => by
      cases i with
      | zero => cases (show some Srt.int = some s from hs); exact ⟨i0, rfl, EmptyInh.sortOf_plus i0_sort⟩
      | succ i => cases (show (none : Option Srt) = some s from hs))
    (.cons (.var rfl) .nil) (fun t ht => by cases ht; exact req_h1P) .top
    (fun cl' hcl' _ hlt => by
      simp only [fH, List.mem_cons, List.not_mem_nil, or_false] at hcl'
      rcases hcl' with rfl | rfl
      · exact absurd hlt (Nat.lt_irrefl _)
      · exact absurd hlt (by decide))
    rfl .dv (fun _ ht => by cases ht) .top

def y7v : GroundTerm := cfgG (injNormal Srt.int Srt.kitem i7)

theorem y7_sort : c.sortOf y7v = some topCellSort := by decide +kernel

/-- `<k> 7 </k>`, in `cP`. -/
noncomputable def y7P : Config cP := ⟨y7v, EmptyInh.sortOf_plus y7_sort⟩

theorem syms_goP : cP.isCtor topLabel = true ∧ cP.isCtor kC = true ∧ cP.isCtor kseq = true ∧
    cP.isCtor goS = true ∧ cP.isCtor dotk = true ∧ cP.isCtor hS = false ∧ isHook hS = false ∧
    cP.isParam hS = false := by
  decide +kernel

/-- `<k> go </k>`, in `cP`. -/
noncomputable def xGP : Config cP := ⟨xv, EmptyInh.sortOf_plus cfg_sorts.1⟩

/-- **In `cP` the rule takes `<k> go </k>` to `<k> 7 </k>`**, `h(0)` being 7. -/
theorem stepBy_goP : StepBy cP rG σG xGP y7P where
  mem := by rw [show cP.rules = [rG] from rfl]; exact List.mem_singleton_self _
  hσ := fun i s hs => by
    match i, hs with
    | 0, hs => cases (show some Srt.counter = some s from hs); exact ⟨u0, rfl, EmptyInh.sortOf_plus cfg_sorts.2.2⟩
    | _ + 1, hs => cases (show (none : Option Srt) = some s from hs)
  hmatch := .ctor syms_goP.1 (.cons (.ctor syms_goP.2.1 (.cons (.ctor syms_goP.2.2.1
    (.cons (.ctor syms_goP.2.2.2.1 .nil) (.cons (.ctor syms_goP.2.2.2.2.1 .nil) .nil))) .nil)) (.cons (.var rfl) .nil))
  hreq := fun _ h => nomatch h
  hpre := .top
  heval := .ctor syms_goP.1 (.cons (.ctor syms_goP.2.1 (.cons (.ctor syms_goP.2.2.1
    (.cons (.inj (.call (vs := [i0]) syms_goP.2.2.2.2.2.1 syms_goP.2.2.2.2.2.2.1 (.cons .dv .nil) rfl eval_h0P
      syms_goP.2.2.2.2.2.2.2)) (.cons (.ctor syms_goP.2.2.2.2.1 .nil) .nil))) .nil)) (.cons .var .nil))
  hens := fun _ h => nomatch h
  hpost := .top
  hprio := fun r' hr' hlt => by
    rw [show cP.rules = [rG] from rfl, List.mem_singleton] at hr'
    subst hr'
    exact absurd hlt (Nat.lt_irrefl _)

/-! ## The value model of `cP` -/

/-- In `cP` nothing is owed: no rule or clause is owed (`owedRules`, `owedClauses` empty) and `g`'s
clause is named only for match independence. -/
theorem namedP : cP.coreOK = true ∧ cP.heldObligations = [] ∧
    cP.rankObligations [isCS, gS, hS] ++ cP.decObligationsL = [] ∧ cP.totalObligationsRP [isCS, gS, hS] [] = [] ∧
    cP.agreeObligationsI = [] ∧ cP.matchObligationsL = [(gS, 0)] ∧ cP.owedRules = [] ∧ cP.owedClauses = [] := by
  decide_cheap

theorem coreP : cP.coreOK = true := namedP.1

theorem matchG (d : Semantics) : MatchIndependent d clG := by
  have hx : clG.exs = [] := rfl
  refine (matchIndependent_iff_noExs hx).mpr fun vs σ σ' _ _ _ _ _ _ _ => .inl
    ⟨hx, hx, rfl, rfl, fun i hi => ?_, fun t ht => by cases ht⟩
  cases hi

theorem openLawsP : OpenLaws cP := by
  intro k hk hraw
  rcases List.mem_append.mp hk with h | h
  · rw [noRaw k h] at hraw
    cases hraw
  obtain rfl := List.mem_singleton.mp h
  exact ⟨fun h => by simp [EmptyInh.eParam] at h, fun h => by simp [EmptyInh.eParam] at h⟩

theorem openDecidedP : OpenDecided cP :=
  ⟨openRules_of_owed (by rw [namedP.2.2.2.2.2.2.1]; intro i hi; cases hi),
   openClauses_of_owed (by rw [namedP.2.2.2.2.2.2.2]; intro p hp; cases hp)⟩

theorem oblP : FnObligations cP [isCS, gS, hS] [] := by
  obtain ⟨-, -, hterm, htot, hagr, hmat, -, -⟩ := namedP
  refine ⟨fun f hf => (by rw [hterm] at hf; cases hf), fun f hf => (by rw [htot] at hf; cases hf),
    fun f hf => (by rw [hagr] at hf; cases hf), fun p hp fn hfn cl hcl => ?_, openDecidedP, openLawsP⟩
  rw [hmat, List.mem_singleton] at hp
  subst hp
  rw [lookupGP] at hfn
  cases hfn
  cases hcl
  exact matchG cP

/-- **`FnHyp` holds at `cP`.** -/
theorem fnHypP : FnHyp cP :=
  fnHyp_of_fnObligationsN coreP (by rw [namedP.2.1]; intro f hf; cases hf) ParamsTotal.nil oblP

/-- The value model of `cP` at its own step. -/
noncomputable abbrev J : Interpretation KoreAML.Sym Elem := stdI_T cP (StepV cP)

theorem hmP : HypModelCore cP :=
  hypModelCore_of_coreEx (Semantics.coreOK_iff_ex.mp coreP)
    (fnModel_of_fnHypCEx (Semantics.coreOK_iff_ex.mp coreP) fnHypP).1

/-- **The value model of `cP` is a model of `cP`'s theory with the step's closure.** -/
theorem modelP : J ⊧ᴵP (Γc cP ∪ Γstep cP) := by
  have h' := Semantics.coreOK_iff_ex.mp coreP
  have hf := fnModel_of_fnHypCEx h' fnHypP
  have hV := stdI_V_model_coreEx hmP hf.2 (hypModelCore_clsFactsCe hmP) (clausePreDecided_of_fnHypCEx h' fnHypP)
    (clausePostDecided_of_fnHypCEx h' fnHypP) fnHypP.2.2.2.2.2
  intro φ hφ
  rcases hφ with (hφ | hφ) | hφ
  · exact hV φ (Or.inl hφ)
  · obtain ⟨-, hlit, rfl⟩ := hφ
    exact boolClosed_modelClT hmP hlit
  · exact hV φ (Or.inr hφ)

/-! ## The value model of `cP` is a model of c's theory

Every premise of c's theory is one of `cP`'s or a guarded fallback item of c at values where every
clause of its function fails in c but not in `cP` (`EmptyInh.premises_split`). Only `g`'s clause
fails anywhere in c, and in `cP` it applies at every argument, so the item's negated exclusion is
false in the value model of `cP` and the item holds there (`EmptyInh.fallbackItems_of_applies`). -/

theorem confP : cP.readsConfined = true ∧ cP.litSort Srt.bool = true := by decide +kernel

theorem exclP : ExclFactsPre cP fG clG := by
  have hfn : fG ∈ cP.fns := by show fG ∈ [fG, fH, fIsC]; simp
  have hL : HeadsOK cP (cP.fns.map Fn.sig) := fun k hk => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hk
    exact ⟨g, List.mem_append_left _ hg, rfl⟩
  have hcl := hypModelCore_clsFactsCe hmP fG hfn clG (by simp [fG])
  exact (eqnFactsEx_of_sorted hmP (List.mem_append_left _ hfn) hL hcl.1 hcl.2.1).toExclFactsPre

/-- **c's guarded fallback items hold in the value model of `cP`** wherever every clause of their
function fails in c: there the function is `g` (`h`'s and `isC`'s `[owise]` clauses and the sort
predicates' clauses never fail), whose clause applies in `cP`. -/
theorem vac : ∀ fn ∈ c.allFns, ∀ vs, c.sortsOf vs = some fn.args → (∀ cl ∈ fn.clauses, Fails c vs cl) →
    ¬ (∀ cl ∈ fn.clauses, Fails cP vs cl) → ∀ it ∈ fallbackItems c fn vs, J ⊧ᴵ it.pat := by
  intro fn hfn vs hvs hf _
  rcases List.mem_append.mp hfn with hu | hs
  · rw [text] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · obtain ⟨v, rfl, hv⟩ := EmptyInh.sortsOf_single hvs
      rw [← EmptyInh.fallbackItems_plus (E := 33) (EmptyInh.fnRest_plus_of_none hooksNone fG [v])]
      exact EmptyInh.fallbackItems_of_applies hmP (List.mem_append_left _ (by show fG ∈ [fG, fH, fIsC]; simp))
        (EmptyInh.sortsOf_plus hvs)
        (fun cl hcl => by simp only [fG, List.mem_singleton] at hcl; subst hcl; exact exclP)
        ⟨clG, by simp [fG], σv v, clG_appliesP (EmptyInh.sortOf_plus hv)⟩
    · obtain ⟨v, rfl, hv⟩ := EmptyInh.sortsOf_single hvs
      exact absurd (hf hO (by simp [fH])) (EmptyInh.not_fails_var rfl rfl rfl rfl hv)
    · obtain ⟨v, rfl, hv⟩ := EmptyInh.sortsOf_single hvs
      exact absurd (hf ic2 (by simp [fIsC])) (EmptyInh.not_fails_var rfl rfl rfl rfl hv)
  · obtain ⟨cl, hcl, hnf⟩ := EmptyInh.sortPreds_noFail fn hs vs hvs
    exact absurd (hf cl hcl) hnf

/-- The registry conditional selects the same branch after adding a value to Empty. -/
private theorem paramVal_plus (k : ParamSig) (hk : k ∈ c.params) (vs : List GroundTerm)
    (hvs : c.sortsOf vs = some k.sig.args) : cP.paramVal k.sig.name vs = c.paramVal k.sig.name vs := by
  rw [facts.2.1, List.mem_singleton] at hk
  subst k
  obtain ⟨v, x, y, rfl, hv, hx, hy⟩ := sortsOf_three hvs
  obtain ⟨b, rfl⟩ := shape_bool (by decide +kernel : c.shapesOK = true) hv
  have hs : c.sortOf (if b then x else y) = some iteK.sig.result := by cases b <;> assumption
  exact (paramVal_ite (c := cP) (k := iteK) (f := iteK.sig.name) rfl rfl b (EmptyInh.sortOf_plus hs)).trans
    (paramVal_ite (c := c) (k := iteK) rfl rfl b hs).symm

/-- **The value model of `cP` is a model of c's theory with the step's closure.** -/
theorem modelC : J ⊧ᴵP (Γc c ∪ Γstep c) :=
  EmptyInh.model_of_plus_guarded
    (EmptyInh.premises_split facts.1 fresh facts.2.2.2 paramVal_plus
      (fun k _ vs _ _ _ => EmptyInh.fallback_plus_of_none hooksNone k.name vs)
      (fun fn _ vs _ _ => EmptyInh.fnRest_plus_of_none hooksNone fn vs) (fun _ => confP.1) (fun _ => confP.2))
    modelP vac

/-- **Γc with the step's closure has a model.** -/
theorem consistent : Consistent c := ⟨Elem, inferInstance, J, modelC⟩

/-! ## `g`'s clause: its `CondDecided` is false -/

/-- **`g`'s clause is not `Witnessed`**: at every value of S, `isC` is `false`. -/
theorem not_witnessed : ¬ clG.Witnessed c := by
  rintro ⟨σ, hσ, hreq, -, -⟩
  obtain ⟨v, h1, hv⟩ := hσ 1 (by decide +kernel) 32 rfl
  have := (hreq _ rfl).2 _ (call_isC h1 hv)
  simp [bool] at this

/-! ## `isC` at an element of S that `c` builds from an element of Empty -/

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

theorem shapesI : clausePrem c fIsC ic1 = .and KoreAML.R [reqPat c KoreAML.R none,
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

/-- **`g`'s clause is not `Refuted` where a model of Γc has an element j of Empty**: `c(j)` is an
element z of S (Cons-Fun), `isC(z)` is `true` (`isC_at`), so `g`'s clause's conditions are satisfied
at H ↦ z. -/
theorem not_refuted_of {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hIc : I ⊧ᴵP Γc c)
    {j : M} (hjS : InS I (c.sortName 33) j) : ¬ clG.Refuted c := by
  have hI : I ⊧ᴵP Γ c := fun φ h => hIc φ (Or.inl h)
  have hD := defOK hI
  have hc := sat_sigItem hI (sig_ceilDef (c := c))
  obtain ⟨-, -, -, -, -, -, -, -, hno⟩ := hypSound_of_core coreOK
  haveI : OvlOK c := hno
  obtain ⟨σB, hσB1, hσB2⟩ := sortSing hI (bool_numbered (c := c))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hnB⟩ := keysI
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
    (fun h => absurd h (by decide))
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


/-- **`g`'s clause is not `Refuted`**: the value model of `cP` is a model of Γc (`modelC`) in which
the element of e is an element of Empty. -/
theorem not_refuted : ¬ clG.Refuted c :=
  have hΓP : J ⊧ᴵP Γ cP := fun φ h => modelP φ (Or.inl (Or.inl h))
  not_refuted_of (fun φ h => modelC φ (Or.inl h)) (j := elemOf cP J (EmptyInh.eVal c))
    ((inS_iff KoreAML.val0).mp (elemOf_spec hΓP sortOf_e KoreAML.val0).2)

/-- **The owed `CondDecided` of `g`'s clause is false**: it is neither `Witnessed` nor `Refuted`. -/
theorem not_condDecided : ¬ clG.CondDecided c := fun h => h.elim not_witnessed not_refuted

/-- **`FnHyp` fails at c**: `g`'s clause needs a witness and its `CondDecided` is false. -/
theorem not_fnHyp : ¬ FnHyp c := fun h =>
  not_condDecided (h.2.2.2.2.1.2 fG (by rw [text]; simp) clG (by simp [fG]) named.2.2.2.2.2.2.2)

/-! ## The regression test: KCore no longer concludes `<k> 8 </k>` -/

/-- **Γc does not entail that the instances of the application are `<k> 8 </k>`**, the conclusion
`sound_at` drew here before `ΓFallback` was guarded. In the value model of `cP`, a model of Γc
(`modelC`), they are `<k> 7 </k>` (`famEx_closed` at `cP`'s step `stepBy_goP`), a value other than
`<k> 8 </k>` (`den_val`). -/
theorem not_eight : ¬ (Γc c ⊧ (famEx c rG σG ≡ den c y8.val)) := by
  intro h
  have hΓcP : J ⊧ᴵP Γc cP := fun φ hφ => modelP φ (Or.inl hφ)
  have hD := defOK (fun φ hφ => hΓcP φ (Or.inl hφ))
  have h8 := h (fun φ hφ => modelC φ (Or.inl hφ)) KoreAML.val0 default
  have h7 := famEx_closed cP coreP stepBy_goP rfl openDecidedP.2 hΓcP KoreAML.val0 default
  rw [show famEx cP rG σG = famEx c rG σG from rfl, show den cP y7P.val = den c y7v from EmptyInh.den_plus _] at h7
  rw [KoreAML.interp_equal hD] at h7 h8
  have s7 := AtT.den_val (T := StepV cP) hmP y7v (EmptyInh.sortOf_plus y7_sort) KoreAML.val0
  have s8 := AtT.den_val (T := StepV cP) hmP y8v (EmptyInh.sortOf_plus cfg_sorts.2.1) KoreAML.val0
  rw [EmptyInh.den_plus] at s7 s8
  have h78 := (s8 (.val y7v)).mp ((h8 _).mp ((h7 _).mpr ((s7 _).mpr rfl)))
  exact absurd (Elem.val.inj h78) (by decide +kernel)

/-- **The fix at fbgenless** (`test:fallback-genless-fixed`): `Step` still takes `<k> go </k>` to
`<k> 8 </k>`, but `g`'s owed `CondDecided` is false, so `FnHyp` fails and `sound_at` claims nothing
here; Γc with the step's closure has a model; and Γc does not entail the false conclusion that the
instances of the application are `<k> 8 </k>`. -/
theorem fixed : Step c xG y8 ∧ ¬ clG.CondDecided c ∧ ¬ FnHyp c ∧ Consistent c ∧
    ¬ (Γc c ⊧ (famEx c rG σG ≡ den c y8.val)) :=
  ⟨step_go, not_condDecided, not_fnHyp, consistent, not_eight⟩

end KCore.FallbackGenlessWitness

/-- info: 'KCore.FallbackGenlessWitness.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.FallbackGenlessWitness.fixed
