import KcoreSpec.ClosureMatch

open KCore KCore.Faithful KCore.TieCheck ML

section
variable {k : Kore.Definition} {c : Semantics} {p : ParamSig} {φ : KoreAML.P}

-- A raw or non-raw parameter with no implementation supplies its own graph through H.
example (H : HookParams) (lookup : c.lookupParam p.sig.name = some p) (hi : p.impl = none)
    (hg : parameterGraphs (c.withHooks H) [p] φ) (ho : ∀ σ ∈ psyms φ, ¬ detNames k c σ) :
    freeParameterGraphs k (c.withHooks H) φ := by
  obtain ⟨q, vs, hq, ha, he⟩ := hg
  obtain rfl := List.mem_singleton.mp hq
  have read : (c.withHooks H).lookupParam q.sig.name = some q := lookup
  exact ⟨⟨q, vs, List.mem_filter.mpr ⟨lookupParam_mem read, by simp [isFreeParameter, read, hi]⟩,
    ha, he⟩, ho⟩

-- Even if H supplies a result at a silent point of the implementation, its graph stays due.
example (H : HookParams) {g : KCore.Sym} (hp : p ∈ c.params)
    (hi : p.impl = some g) (hg : parameterGraphs (c.withHooks H) [p] φ) :
    p ∉ freeParameters (c.withHooks H) ∧ nonFreeDomains (c.withHooks H) φ := by
  obtain ⟨q, vs, hq, ha, rfl⟩ := hg
  obtain rfl := List.mem_singleton.mp hq
  have fixed : isFreeParameter (c.withHooks H) q = false := by simp [isFreeParameter, hi]
  refine ⟨fun h => Bool.noConfusion (fixed.symm.trans (List.mem_filter.mp h).2), ?_⟩
  refine ⟨.inr (.inl ⟨q, vs, List.mem_filter.mpr ⟨hp, by simp [fixed]⟩, ha, rfl⟩), ?_⟩
  rintro ⟨_, _, he⟩
  cases he

end
