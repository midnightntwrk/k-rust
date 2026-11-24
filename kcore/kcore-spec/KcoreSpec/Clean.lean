/-
  KCore. Clean derivations: evaluations and steps that read nothing `ΓFallback` states.

  `ΓFallback` (Faithful.lean) states KCore's own value where the text is silent: a function's rest
  where every clause fails (`Eval.rest`), and the interpretation's value at a silent point of a
  hooked symbol (`EvalTerm.hook` through the second case of `Semantics.hookRes_cases`). A parameter
  symbol's value (`EvalTerm.param`) is the interpretation's too. A derivation that uses none of
  these three reads only what the text states, so its soundness is to follow from `ΓsndC`
  (TieCheck), the theory without `ΓFallback`.

  `Clean.Eval`, `Clean.Fails`, `Clean.ReqFails`, `Clean.EvalTerm`, `Clean.EvalTerms`,
  `Clean.Holds`, `Clean.InstFails` and `Clean.InstIs` are a mutual family on the indices of
  `Eval`'s family (Evaluation.lean). Each constructor is the one of the same name, with every
  premise of the family read as a `Clean` premise, the universally quantified ones (`Fails.intro`,
  `Eval.clauseEx`'s and `Eval.exNone`'s instances, the binders of `Holds`) included. There is no
  `rest` and no `param`, and `hook` asks that its value be `hook`'s off a silent point (the first
  case of `hookRes_cases`). `Clean.RuleReqFails`, `Clean.NotApplies` and `Clean.StepBy` are the
  step's: a Clean step reads no fallback in its own evaluations nor in the competitors it shows do
  not apply.

  Cleanness is a property of a judgment's derivation, so it is a separate family rather than a
  predicate on `Eval`'s proofs (which are all equal, `Eval` being a `Prop`). Each `Clean` judgment
  gives the judgment it mirrors (`Clean.Eval.toEval`, …, `Clean.StepBy.toStepBy`). A decision
  procedure is not given here.
-/
import KcoreSpec.Step

set_option autoImplicit false

namespace KCore

namespace Clean

mutual
  /-- `Clean.Eval c f vs r`: `Eval c f vs r` by a derivation that reads no rest, no silent point
  and no parameter symbol. `Eval.rest` has no counterpart. -/
  inductive Eval (c : Semantics) : Sym → List GroundTerm → Option GroundTerm → Prop where
    | clause {f : Sym} {fn : Fn} {vs : List GroundTerm} {cl : Clause}
        {σ : Subst} {r : Option GroundTerm}
        (hfn : c.lookupFn f = some fn)
        (hmem : cl ∈ fn.clauses)
        (hσ : c.WellSorted cl.vars σ)
        (hmatch : PatVals c σ cl.pats vs)
        (hreq : ∀ t, cl.req = some t → EvalTerm c σ t (some (bool true)))
        (hpre : Holds c cl.vars.length σ cl.pre true)
        (hprio : ∀ cl' ∈ fn.clauses, cl'.aside = false → cl'.prio < cl.prio → Fails c vs cl')
        (hex : cl.exs = [])
        (hrhs : EvalTerm c σ cl.rhs r)
        (hens : ∀ t, cl.ens = some t → EvalTerm c σ t (some (bool true)))
        (hpost : Holds c cl.vars.length σ cl.post true) : Eval c f vs r
    | ensFails {f : Sym} {fn : Fn} {vs : List GroundTerm} {cl : Clause}
        {σ : Subst} {t : Term} {w : Option GroundTerm}
        (hfn : c.lookupFn f = some fn)
        (hmem : cl ∈ fn.clauses)
        (hσ : c.WellSorted cl.vars σ)
        (hmatch : PatVals c σ cl.pats vs)
        (hreq : ∀ t, cl.req = some t → EvalTerm c σ t (some (bool true)))
        (hpre : Holds c cl.vars.length σ cl.pre true)
        (hprio : ∀ cl' ∈ fn.clauses, cl'.aside = false → cl'.prio < cl.prio → Fails c vs cl')
        (hex : cl.exs = [])
        (ht : cl.ens = some t) (he : EvalTerm c σ t w) (hw : w ≠ some (bool true)) :
        Eval c f vs none
    | clauseEx {f : Sym} {fn : Fn} {vs : List GroundTerm} {cl : Clause}
        {σ : Subst} {v : GroundTerm}
        (hfn : c.lookupFn f = some fn)
        (hmem : cl ∈ fn.clauses)
        (hσ : c.WellSorted cl.vars σ)
        (hmatch : PatVals c σ cl.pats vs)
        (hreq : ∀ t, cl.req = some t → EvalTerm c σ t (some (bool true)))
        (hpre : Holds c cl.vars.length σ cl.pre true)
        (hprio : ∀ cl' ∈ fn.clauses, cl'.aside = false → cl'.prio < cl.prio → Fails c vs cl')
        (hne : cl.exs ≠ [])
        (hrhs : EvalTerm c σ cl.rhs (some v))
        (hens : ∀ t, cl.ens = some t → EvalTerm c σ t (some (bool true)))
        (hpost : Holds c cl.vars.length σ cl.post true)
        (hall : ∀ σ', AgreeOff cl.exsFree σ σ' → c.WellSorted cl.vars σ' → InstIs c σ' cl (some v)) :
        Eval c f vs (some v)
    | exNone {f : Sym} {fn : Fn} {vs : List GroundTerm} {cl : Clause} {σ : Subst}
        (hfn : c.lookupFn f = some fn)
        (hmem : cl ∈ fn.clauses)
        (hne : cl.exs ≠ [])
        (hσ : c.WellSortedAt cl.vars cl.univ σ)
        (hmatch : PatVals c σ cl.pats vs)
        (hreq : ∀ t, cl.req = some t → EvalTerm c σ t (some (bool true)))
        (hpre : Holds c cl.vars.length σ cl.pre true)
        (hprio : ∀ cl' ∈ fn.clauses, cl'.aside = false → cl'.prio < cl.prio → Fails c vs cl')
        (hsome : ∃ σ', AgreeOff cl.exsFree σ σ' ∧ c.WellSorted cl.vars σ')
        (hall : ∀ σ', AgreeOff cl.exsFree σ σ' → c.WellSorted cl.vars σ' → InstIs c σ' cl none) :
        Eval c f vs none
  /-- `Clean.Fails c vs cl`: `Fails c vs cl`, each match's failing condition by a clean
  derivation. -/
  inductive Fails (c : Semantics) : List GroundTerm → Clause → Prop where
    | intro {vs : List GroundTerm} {cl : Clause}
        (h : ∀ σ, c.WellSortedAt cl.vars cl.leftVars σ → PatVals c σ cl.pats vs → ReqFails c σ cl) :
        Fails c vs cl
  /-- `Clean.ReqFails c σ cl`: `ReqFails c σ cl`, its `requires` or its predicate by a clean
  derivation. -/
  inductive ReqFails (c : Semantics) : Subst → Clause → Prop where
    | intro {σ : Subst} {cl : Clause} {t : Term} {r : Option GroundTerm}
        (ht : cl.req = some t) (he : EvalTerm c σ t r) (hr : r ≠ some (bool true)) :
        ReqFails c σ cl
    | pre {σ : Subst} {cl : Clause} (h : Holds c cl.vars.length σ cl.pre false) : ReqFails c σ cl
  /-- `Clean.EvalTerm c σ t r`: `EvalTerm c σ t r` by a derivation that reads no rest, no silent
  point and no parameter symbol. `EvalTerm.param` has no counterpart, and `hook` reads `hook`'s
  value off a silent point (`hookRes_cases`' first case). -/
  inductive EvalTerm (c : Semantics) : Subst → Term → Option GroundTerm → Prop where
    | var {σ : Subst} {i : Nat} : EvalTerm c σ (.var i) (σ.lookup i)
    | dv {σ : Subst} {s : Srt} {lit : Lit} : EvalTerm c σ (.dv s lit) (some (.dv s lit))
    | inj {σ : Subst} {a b : Srt} {t : Term} {r : Option GroundTerm} (h : EvalTerm c σ t r) :
        EvalTerm c σ (.inj a b t) (r.map (injNormal a b))
    | ctor {σ : Subst} {f : Sym} {ts : List Term} {rs : List (Option GroundTerm)}
        (h : c.isCtor f = true) (hts : EvalTerms c σ ts rs) :
        EvalTerm c σ (.app f ts) ((allSome rs).map (.ctor f))
    | hook {σ : Subst} {f : Sym} {ts : List Term} {rs : List (Option GroundTerm)}
        {r : Option GroundTerm}
        (h : c.isCtor f = false) (hhk : isHook f = true) (hts : EvalTerms c σ ts rs)
        (hh : ∀ vs, allSome rs = some vs → hook f vs = some r ∧ (r = none → silent f vs = false))
        (hund : allSome rs = none → r = none) : EvalTerm c σ (.app f ts) r
    | call {σ : Subst} {f : Sym} {ts : List Term} {rs : List (Option GroundTerm)}
        {vs : List GroundTerm} {r : Option GroundTerm}
        (h : c.isCtor f = false) (hh : isHook f = false) (hts : EvalTerms c σ ts rs)
        (hvs : allSome rs = some vs) (hf : Eval c f vs r) (hp : c.isParam f = false) :
        EvalTerm c σ (.app f ts) r
    | callUndef {σ : Subst} {f : Sym} {ts : List Term} {rs : List (Option GroundTerm)}
        (h : c.isCtor f = false) (hh : isHook f = false) (hts : EvalTerms c σ ts rs)
        (hvs : allSome rs = none) (hp : c.isParam f = false) : EvalTerm c σ (.app f ts) none
    | ovl {σ : Subst} {f : Sym} {ts : List Term} {rs : List (Option GroundTerm)}
        (h : c.isCtor f = false) (ho : c.isOvl f = true) (hts : EvalTerms c σ ts rs)
        (hnf : ∀ vs, allSome rs = some vs → c.fnCover f vs = none) :
        EvalTerm c σ (.app f ts) ((allSome rs).map (c.norm f))
    | ovlFn {σ : Subst} {f : Sym} {ts : List Term} {rs : List (Option GroundTerm)}
        {vs : List GroundTerm} {o : OvlSig} {kg : CtorSig} {r : Option GroundTerm}
        (h : c.isCtor f = false) (ho : c.isOvl f = true) (hts : EvalTerms c σ ts rs)
        (hvs : allSome rs = some vs) (hlo : c.lookupOvl f = some o) (hcov : c.fnCover f vs = some kg)
        (hf : Eval c kg.name (stripAll kg.args o.sig.args vs) r) :
        EvalTerm c σ (.app f ts) (r.map (lift kg.result o.sig.result))
  /-- `Clean.EvalTerms c σ ts rs`: `EvalTerms c σ ts rs`, each term by a clean derivation. -/
  inductive EvalTerms (c : Semantics) : Subst → List Term → List (Option GroundTerm) → Prop where
    | nil {σ : Subst} : EvalTerms c σ [] []
    | cons {σ : Subst} {t : Term} {ts : List Term} {r : Option GroundTerm}
        {rs : List (Option GroundTerm)}
        (h : EvalTerm c σ t r) (hs : EvalTerms c σ ts rs) : EvalTerms c σ (t :: ts) (r :: rs)
  /-- `Clean.Holds c n σ p b`: `Holds c n σ p b`, its terms and its binders' bodies by clean
  derivations. -/
  inductive Holds (c : Semantics) : Nat → Subst → Cond → Bool → Prop where
    | top {n σ} : Holds c n σ .top true
    | bot {n σ} : Holds c n σ .bot false
    | not {n σ p b} (h : Holds c n σ p b) : Holds c n σ (.not p) (!b)
    | and {n σ p q b b'} (h : Holds c n σ p b) (h' : Holds c n σ q b') : Holds c n σ (.and p q) (b && b')
    | or {n σ p q b b'} (h : Holds c n σ p b) (h' : Holds c n σ q b') : Holds c n σ (.or p q) (b || b')
    | implies {n σ p q b b'} (h : Holds c n σ p b) (h' : Holds c n σ q b') :
        Holds c n σ (.implies p q) (!b || b')
    | ceil {n σ s t r} (h : EvalTerm c σ t r) : Holds c n σ (.ceil s t) r.isSome
    | equals {n σ s t u r r'} (h : EvalTerm c σ t r) (h' : EvalTerm c σ u r') :
        Holds c n σ (.equals s t u) (sameResult r r')
    | mem {n σ s t u r r'} (h : EvalTerm c σ t r) (h' : EvalTerm c σ u r') :
        Holds c n σ (.mem s t u) (r.isSome && sameResult r r')
    | exNone {n σ ys s p t body} (h : EvalTerm c σ t none) : Holds c n σ (.exMatch ys s p t body) false
    | exSome {n σ ys s p t body v b} (g : Subst → Bool) (h : EvalTerm c σ t (some v))
        (hb : ∀ σ', Extends c n ys σ σ' → PatVal c σ' p v → Holds c (n + ys.length) σ' body (g σ'))
        (hr : b = true ↔ ∃ σ', Extends c n ys σ σ' ∧ PatVal c σ' p v ∧ g σ' = true) :
        Holds c n σ (.exMatch ys s p t body) b
    | ex {n σ s body b} (g : Subst → Bool)
        (hb : ∀ σ', Extends c n [s] σ σ' → Holds c (n + 1) σ' body (g σ'))
        (hr : b = true ↔ ∃ σ', Extends c n [s] σ σ' ∧ g σ' = true) : Holds c n σ (.ex s body) b
    | all {n σ s body b} (g : Subst → Bool)
        (hb : ∀ σ', Extends c n [s] σ σ' → Holds c (n + 1) σ' body (g σ'))
        (hr : b = true ↔ ∀ σ', Extends c n [s] σ σ' → g σ' = true) : Holds c n σ (.all s body) b
  /-- `Clean.InstFails c σ cl`: `InstFails c σ cl`, its failing part by a clean derivation. -/
  inductive InstFails (c : Semantics) : Subst → Clause → Prop where
    | ens {σ : Subst} {cl : Clause} {t : Term} {w : Option GroundTerm}
        (ht : cl.ens = some t) (he : EvalTerm c σ t w) (hw : w ≠ some (bool true)) : InstFails c σ cl
    | post {σ : Subst} {cl : Clause} (h : Holds c cl.vars.length σ cl.post false) : InstFails c σ cl
    | rhs {σ : Subst} {cl : Clause} (h : EvalTerm c σ cl.rhs none) : InstFails c σ cl
  /-- `Clean.InstIs c σ cl r`: `InstIs c σ cl r`, the instance by clean derivations. -/
  inductive InstIs (c : Semantics) : Subst → Clause → Option GroundTerm → Prop where
    | fails {σ : Subst} {cl : Clause} {r : Option GroundTerm} {b : Bool}
        (hp : Holds c cl.vars.length σ cl.post b) (h : InstFails c σ cl) : InstIs c σ cl r
    | gives {σ : Subst} {cl : Clause} {v : GroundTerm} (hrhs : EvalTerm c σ cl.rhs (some v))
        (hens : ∀ t, cl.ens = some t → EvalTerm c σ t (some (bool true)))
        (hpost : Holds c cl.vars.length σ cl.post true) : InstIs c σ cl (some v)
end

/-- A value of `hook` off a silent point is `hookRes`'s (the first case of `hookRes_cases`). -/
theorem hookRes_of_clean {c : Semantics} {f : Sym} {vs : List GroundTerm} {r : Option GroundTerm}
    (h : hook f vs = some r ∧ (r = none → silent f vs = false)) : c.hookRes f vs = some r := by
  cases r with
  | some v => exact Semantics.hookRes_of_value h.1
  | none => rw [Semantics.hookRes_of_not_silent (h.2 rfl)]; exact h.1

mutual
  /-- A clean evaluation is an evaluation. -/
  theorem Eval.toEval {c : Semantics} : ∀ {f : Sym} {vs : List GroundTerm} {r : Option GroundTerm},
      Eval c f vs r → KCore.Eval c f vs r
    | _, _, _, .clause hfn hmem hσ hmatch hreq hpre hprio hex hrhs hens hpost =>
      .clause hfn hmem hσ hmatch (fun t ht => (hreq t ht).toEvalTerm) hpre.toHolds
        (fun cl' h1 h2 h3 => (hprio cl' h1 h2 h3).toFails) hex hrhs.toEvalTerm
        (fun t ht => (hens t ht).toEvalTerm) hpost.toHolds
    | _, _, _, .ensFails hfn hmem hσ hmatch hreq hpre hprio hex ht he hw =>
      .ensFails hfn hmem hσ hmatch (fun t ht => (hreq t ht).toEvalTerm) hpre.toHolds
        (fun cl' h1 h2 h3 => (hprio cl' h1 h2 h3).toFails) hex ht he.toEvalTerm hw
    | _, _, _, .clauseEx hfn hmem hσ hmatch hreq hpre hprio hne hrhs hens hpost hall =>
      .clauseEx hfn hmem hσ hmatch (fun t ht => (hreq t ht).toEvalTerm) hpre.toHolds
        (fun cl' h1 h2 h3 => (hprio cl' h1 h2 h3).toFails) hne hrhs.toEvalTerm
        (fun t ht => (hens t ht).toEvalTerm) hpost.toHolds (fun σ' h1 h2 => (hall σ' h1 h2).toInstIs)
    | _, _, _, .exNone hfn hmem hne hσ hmatch hreq hpre hprio hsome hall =>
      .exNone hfn hmem hne hσ hmatch (fun t ht => (hreq t ht).toEvalTerm) hpre.toHolds
        (fun cl' h1 h2 h3 => (hprio cl' h1 h2 h3).toFails) hsome
        (fun σ' h1 h2 => (hall σ' h1 h2).toInstIs)
  termination_by structural _ _ _ h => h
  theorem Fails.toFails {c : Semantics} : ∀ {vs : List GroundTerm} {cl : Clause},
      Fails c vs cl → KCore.Fails c vs cl
    | _, _, .intro h => .intro fun σ h1 h2 => (h σ h1 h2).toReqFails
  termination_by structural _ _ h => h
  theorem ReqFails.toReqFails {c : Semantics} : ∀ {σ : Subst} {cl : Clause},
      ReqFails c σ cl → KCore.ReqFails c σ cl
    | _, _, .intro ht he hr => .intro ht he.toEvalTerm hr
    | _, _, .pre h => .pre h.toHolds
  termination_by structural _ _ h => h
  theorem EvalTerm.toEvalTerm {c : Semantics} : ∀ {σ : Subst} {t : Term} {r : Option GroundTerm},
      EvalTerm c σ t r → KCore.EvalTerm c σ t r
    | _, _, _, .var => .var
    | _, _, _, .dv => .dv
    | _, _, _, .inj h => .inj h.toEvalTerm
    | _, _, _, .ctor h hts => .ctor h hts.toEvalTerms
    | _, _, _, .hook h hhk hts hh hund =>
      .hook h hhk hts.toEvalTerms (fun vs hvs => hookRes_of_clean (hh vs hvs)) hund
    | _, _, _, .call h hh hts hvs hf hp => .call h hh hts.toEvalTerms hvs hf.toEval hp
    | _, _, _, .callUndef h hh hts hvs hp => .callUndef h hh hts.toEvalTerms hvs hp
    | _, _, _, .ovl h ho hts hnf => .ovl h ho hts.toEvalTerms hnf
    | _, _, _, .ovlFn h ho hts hvs hlo hcov hf => .ovlFn h ho hts.toEvalTerms hvs hlo hcov hf.toEval
  termination_by structural _ _ _ h => h
  theorem EvalTerms.toEvalTerms {c : Semantics} : ∀ {σ : Subst} {ts : List Term}
      {rs : List (Option GroundTerm)}, EvalTerms c σ ts rs → KCore.EvalTerms c σ ts rs
    | _, _, _, .nil => .nil
    | _, _, _, .cons h hs => .cons h.toEvalTerm hs.toEvalTerms
  termination_by structural _ _ _ h => h
  theorem Holds.toHolds {c : Semantics} : ∀ {n : Nat} {σ : Subst} {p : Cond} {b : Bool},
      Holds c n σ p b → KCore.Holds c n σ p b
    | _, _, _, _, .top => .top
    | _, _, _, _, .bot => .bot
    | _, _, _, _, .not h => .not h.toHolds
    | _, _, _, _, .and h h' => .and h.toHolds h'.toHolds
    | _, _, _, _, .or h h' => .or h.toHolds h'.toHolds
    | _, _, _, _, .implies h h' => .implies h.toHolds h'.toHolds
    | _, _, _, _, .ceil h => .ceil h.toEvalTerm
    | _, _, _, _, .equals h h' => .equals h.toEvalTerm h'.toEvalTerm
    | _, _, _, _, .mem h h' => .mem h.toEvalTerm h'.toEvalTerm
    | _, _, _, _, .exNone h => .exNone h.toEvalTerm
    | _, _, _, _, .exSome g h hb hr => .exSome g h.toEvalTerm (fun σ' h1 h2 => (hb σ' h1 h2).toHolds) hr
    | _, _, _, _, .ex g hb hr => .ex g (fun σ' h1 => (hb σ' h1).toHolds) hr
    | _, _, _, _, .all g hb hr => .all g (fun σ' h1 => (hb σ' h1).toHolds) hr
  termination_by structural _ _ _ _ h => h
  theorem InstFails.toInstFails {c : Semantics} : ∀ {σ : Subst} {cl : Clause},
      InstFails c σ cl → KCore.InstFails c σ cl
    | _, _, .ens ht he hw => .ens ht he.toEvalTerm hw
    | _, _, .post h => .post h.toHolds
    | _, _, .rhs h => .rhs h.toEvalTerm
  termination_by structural _ _ h => h
  theorem InstIs.toInstIs {c : Semantics} : ∀ {σ : Subst} {cl : Clause} {r : Option GroundTerm},
      InstIs c σ cl r → KCore.InstIs c σ cl r
    | _, _, _, .fails hp h => .fails hp.toHolds h.toInstFails
    | _, _, _, .gives hrhs hens hpost =>
      .gives hrhs.toEvalTerm (fun t ht => (hens t ht).toEvalTerm) hpost.toHolds
  termination_by structural _ _ _ h => h
end

/-- `Clean.RuleReqFails c σ r`: `RuleReqFails c σ r` by a clean derivation. -/
inductive RuleReqFails (c : Semantics) (σ : Subst) (r : Rule) : Prop where
  | intro {t : Term} {v : Option GroundTerm} (ht : r.req = some t) (he : EvalTerm c σ t v)
      (hv : v ≠ some (bool true)) : RuleReqFails c σ r
  | pre (h : Holds c r.vars.length σ r.pre false) : RuleReqFails c σ r

theorem RuleReqFails.toRuleReqFails {c : Semantics} {σ : Subst} {r : Rule} :
    RuleReqFails c σ r → KCore.RuleReqFails c σ r
  | .intro ht he hv => .intro ht he.toEvalTerm hv
  | .pre h => .pre h.toHolds

/-- `Clean.NotApplies c r x`: `NotApplies c r x`, each match's failing condition by a clean
derivation. -/
def NotApplies (c : Semantics) (r : Rule) (x : GroundTerm) : Prop :=
  ∀ σ, c.WellSortedAt r.vars r.leftVars σ → PatVal c σ r.lhs x → RuleReqFails c σ r

theorem NotApplies.toNotApplies {c : Semantics} {r : Rule} {x : GroundTerm} (h : NotApplies c r x) :
    KCore.NotApplies c r x :=
  fun σ h1 h2 => (h σ h1 h2).toRuleReqFails

/-- **A clean step** by the rule r under σ: `StepBy`'s premises, each evaluation and condition by a
clean derivation, and each competitor's not applying (`NotApplies`, under the priority guard) by
clean derivations. -/
structure StepBy (c : Semantics) (r : Rule) (σ : Subst) (x y : Config c) : Prop where
  mem : r ∈ c.rules
  hσ : c.WellSorted r.vars σ
  hmatch : PatVal c σ r.lhs x.val
  hreq : ∀ t, r.req = some t → EvalTerm c σ t (some (bool true))
  hpre : Holds c r.vars.length σ r.pre true
  heval : EvalTerm c σ r.rhs (some y.val)
  hens : ∀ t, r.ens = some t → EvalTerm c σ t (some (bool true))
  hpost : Holds c r.vars.length σ r.post true
  hprio : ∀ r' ∈ c.rules, r'.prio < r.prio → NotApplies c r' x.val

/-- A clean step is a step. -/
theorem StepBy.toStepBy {c : Semantics} {r : Rule} {σ : Subst} {x y : Config c} (h : StepBy c r σ x y) :
    KCore.StepBy c r σ x y :=
  ⟨h.mem, h.hσ, h.hmatch, fun t ht => (h.hreq t ht).toEvalTerm, h.hpre.toHolds, h.heval.toEvalTerm,
    fun t ht => (h.hens t ht).toEvalTerm, h.hpost.toHolds,
    fun r' hr' hlt => (h.hprio r' hr' hlt).toNotApplies⟩

end Clean

end KCore
