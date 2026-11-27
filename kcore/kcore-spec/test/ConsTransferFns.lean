/-
  The extension of a model of the theory without the detached names satisfies the functions'
  premises, and with them the rules', the step's closure, the domains', the fallbacks' and the
  closure axiom of Bool, where they name nothing of `D` (KcoreSpec/ConsTransferFns.lean): the
  statements exist as stated and depend on no axiom but `propext`, `Classical.choice` and
  `Quot.sound`. Run from the package root: `lake env lean test/ConsTransferFns.lean`.
-/
import KcoreSpec.ConsTransferFns

open KCore KCore.Cons ML Faithful

example {c : Semantics} {D : KoreAML.Sym → Prop} {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hD : ∀ σ, D σ → plainSym σ) (hI : I ⊧ᴵP Γown c D)
    (hne : ∃ τ, KoreAML.IsSort I τ ∧ ∃ m, KoreAML.Inh I τ m)
    (hsig : ∀ fn ∈ c.allFns, ∀ s ∈ fn.result :: fn.args, s < nRegSorts + c.sortNames.length)
    (hvars : ∀ fn ∈ c.allFns, ∀ cl ∈ fn.clauses, ∀ s ∈ cl.vars, s < nRegSorts + c.sortNames.length)
    (hok : ∀ fn ∈ c.allFns, ∀ cl ∈ fn.clauses, c.condOK cl.vars cl.pre = true)
    (hb : ∀ fn ∈ c.allFns, ∀ cl ∈ fn.clauses, cl.pre.BindersIn (· < nRegSorts + c.sortNames.length))
    (hA : LemmaAAt c D I)
    {φ : KoreAML.P} (hφ : ΓFns c φ) (hn : ∀ σ ∈ psyms φ, ¬ D σ) : extModel c D I ⊧ᴵ φ :=
  sat_own_fns hD (TieCheck.ownSound_of_own hI) hne hsig hvars hok hb hA hφ hn

/-- The guarded fallback equations and the silent points' values, under `sat_own_fns`' hypotheses. -/
example {c : Semantics} {D : KoreAML.Sym → Prop} {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hD : ∀ σ, D σ → plainSym σ) (hI : I ⊧ᴵP Γown c D)
    (hne : ∃ τ, KoreAML.IsSort I τ ∧ ∃ m, KoreAML.Inh I τ m)
    (hsig : ∀ fn ∈ c.allFns, ∀ s ∈ fn.result :: fn.args, s < nRegSorts + c.sortNames.length)
    (hvars : ∀ fn ∈ c.allFns, ∀ cl ∈ fn.clauses, ∀ s ∈ cl.vars, s < nRegSorts + c.sortNames.length)
    (hok : ∀ fn ∈ c.allFns, ∀ cl ∈ fn.clauses, c.condOK cl.vars cl.pre = true)
    (hb : ∀ fn ∈ c.allFns, ∀ cl ∈ fn.clauses, cl.pre.BindersIn (· < nRegSorts + c.sortNames.length))
    (hA : LemmaAAt c D I)
    {φ : KoreAML.P} (hφ : ΓFallback c φ) (hn : ∀ σ ∈ psyms φ, ¬ D σ) : extModel c D I ⊧ᴵ φ :=
  sat_own_fallback hD hI hne hsig hvars hok hb hA hφ hn

example {c : Semantics} {D : KoreAML.Sym → Prop} {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hD : ∀ σ, D σ → plainSym σ) (hI : I ⊧ᴵP Γown c D)
    (hne : ∃ τ, KoreAML.IsSort I τ ∧ ∃ m, KoreAML.Inh I τ m)
    (hsig : ∀ fn ∈ c.allFns, ∀ s ∈ fn.result :: fn.args, s < nRegSorts + c.sortNames.length)
    (hvars : ∀ fn ∈ c.allFns, ∀ cl ∈ fn.clauses, ∀ s ∈ cl.vars, s < nRegSorts + c.sortNames.length)
    (hok : ∀ fn ∈ c.allFns, ∀ cl ∈ fn.clauses, c.condOK cl.vars cl.pre = true)
    (hb : ∀ fn ∈ c.allFns, ∀ cl ∈ fn.clauses, cl.pre.BindersIn (· < nRegSorts + c.sortNames.length))
    (hA : LemmaAAt c D I)
    {φ : KoreAML.P}
    (hφ : ΓFns c φ ∨ ΓRules c φ ∨ Γstep c φ ∨ ΓDomains c φ ∨ ΓFallback c φ ∨ Γcl c φ)
    (hn : ∀ σ ∈ psyms φ, ¬ D σ) : extModel c D I ⊧ᴵ φ :=
  sat_own_fns_rules hD hI hne hsig hvars hok hb hA hφ hn

/-- A competitor's exclusion binds its variables under the equation's own names: the pattern of a
clause's equation is of the class whatever the clauses before it are, and whether or not the clause
binds variables by `\exists` on its right side. -/
example {c : Semantics} {S : String → Prop} (hB : S ("Sort" ++ c.sortName Srt.bool)) {f : Fn} {cl : Clause}
    (ha : ∀ s ∈ f.result :: f.args, S ("Sort" ++ c.sortName s))
    (hv : ∀ cl' ∈ f.clauses, ∀ s ∈ cl'.vars, S ("Sort" ++ c.sortName s))
    (hpre : ∀ cl' ∈ f.clauses, cl'.pre = .top) (hcl : cl ∈ f.clauses) :
    ∃ P, prioEquation c f cl = .axiom { sortVars := [KoreAML.Rv], pattern := P, attributes := [] } ∧
      RFrag S P ∧ KoreAML.sortOf [] P = some KoreAML.R :=
  rfrag_prioEquation_fn hB ha hv hpre hcl

/-- info: 'KCore.Cons.sat_own_fns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sat_own_fns

/-- info: 'KCore.Cons.sat_own_fallback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sat_own_fallback

/-- info: 'KCore.Cons.sat_own_fns_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sat_own_fns_rules
