import KcoreSpec.Rename
import KcoreSpec.FaithfulTr
import KcoreSpec.SpecConv
import KcoreSpec.RegistryOwn
import KcoreSpec.TieInstArity
import KcoreSpec.EquationBinders

/-! Entailment between the restricted t12 equation and a clause with an explicit
competitor exclusion. All comparisons below are over translated AML patterns. -/
namespace KCore.OwiseEntail

open ML KoreAML TieAlpha Rename

/-- Compare atoms under a relation on element variables. Binders shadow the relation
on both sides, including where a clause reuses an outer variable name in its exclusion. -/
def same (rel : EVar → EVar → Bool) : P → P → Bool
  | .evar x, .evar y => rel x y
  | .svar x, .svar y => x == y
  | .symbol x, .symbol y => x == y
  | .bottom, .bottom => true
  | .application a b, .application c d
  | .implication a b, .implication c d => same rel a c && same rel b d
  | .existential x a, .existential y b =>
    same (fun u v => if u == x || v == y then u == x && v == y else rel u v) a b
  | _, _ => false

private theorem same_interp {M : Type} {I : Interpretation KoreAML.Sym M}
    {rel : EVar → EVar → Bool} {a b : P} {e f : Valuation M}
    (h : same rel a b = true) (he : ∀ x y, rel x y = true → e.evalEvar x = f.evalEvar y)
    (hs : e.evalSvar = f.evalSvar) (m : M) : a.interpret I e m ↔ b.interpret I f m := by
  unfold same at h
  split at h
  · simp only [Pattern.interpret, he _ _ h]
  · simp only [beq_iff_eq] at h
    subst_vars
    simp only [Pattern.interpret, hs]
  · simp only [beq_iff_eq] at h
    subst_vars
    rfl
  · rfl
  · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    simp only [Pattern.interpret]
    exact exists_congr fun u => exists_congr fun v =>
      and_congr (same_interp ha he hs u) (and_congr (same_interp hb he hs v) Iff.rfl)
  · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact imp_congr (same_interp ha he hs m) (same_interp hb he hs m)
  · rename_i x a y b
    apply exists_congr
    intro w
    apply same_interp h (e := ⟨Function.update e.evalEvar x w, e.evalSvar⟩)
      (f := ⟨Function.update f.evalEvar y w, f.evalSvar⟩) _ hs
    intro u v huv
    split at huv
    · simp only [Bool.and_eq_true, beq_iff_eq] at huv
      obtain ⟨rfl, rfl⟩ := huv
      exact (Function.update_same u w e.evalEvar).trans (Function.update_same v w f.evalEvar).symm
    · rename_i hn
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hn
      simpa [Function.update_noteq hn.1, Function.update_noteq hn.2] using he u v huv
  · cases h
termination_by sizeOf a

/-- A prefix of sorted existentials, retaining each binder's membership guard. -/
structure Spine where
  vars : List EVar
  guards : List P
  body : P

/-- Pull a membership through inner binders only when those variables are fresh in it. -/
def peel : Nat → P → Spine
  | n+1, p@(.existential x q) =>
    match conjParts q with
    | some (g, b) =>
      let inner := peel n b
      if inner.vars.all (fun y => !g.isFreeEvar y) then
        ⟨x :: inner.vars, g :: inner.guards, inner.body⟩
      else ⟨[], [], p⟩
    | none => ⟨[], [], p⟩
  | _, p => ⟨[], [], p⟩

private def Outside {M : Type} (xs : List EVar) (e f : Valuation M) :=
  (∀ x, x ∉ xs → e.evalEvar x = f.evalEvar x) ∧ e.evalSvar = f.evalSvar

private theorem unaffected {M : Type} {I : Interpretation KoreAML.Sym M} {g : P}
    {xs : List EVar} {e f : Valuation M} (ho : Outside xs e f)
    (hg : xs.all (fun y => !g.isFreeEvar y) = true) (m : M) :
    g.interpret I e m ↔ g.interpret I f m :=
  only_free_var_relevant _ _ _ _ (fun x hx => ho.1 x fun h =>
    by simpa [hx] using List.all_eq_true.mp hg x h)
    (fun _ _ => congrFun ho.2 _) m

/-- Within a sorted existential prefix, all memberships and the body hold at one
valuation differing from the outer valuation only on the bound variables. -/
private def Holds {M : Type} (I : Interpretation KoreAML.Sym M) (s : Spine)
    (e : Valuation M) (m : M) : Prop :=
  ∃ f, Outside s.vars e f ∧ (∀ g ∈ s.guards, g.interpret I f m) ∧ s.body.interpret I f m

private theorem holds_nil {M : Type} {I : Interpretation KoreAML.Sym M} {e : Valuation M}
    {p : P} {m : M} : Holds I ⟨[], [], p⟩ e m ↔ p.interpret I e m := by
  constructor
  · rintro ⟨f, ho, _, hp⟩
    have he : e.evalEvar = f.evalEvar := funext fun x => ho.1 x (by simp)
    have hs := ho.2
    exact (only_free_var_relevant _ _ _ _ (fun x _ => congrFun he x) (fun x _ => congrFun hs x) m).mpr hp
  · intro h
    exact ⟨e, ⟨fun _ _ => rfl, rfl⟩, by simp, h⟩

private theorem holds_cons {M : Type} {I : Interpretation KoreAML.Sym M} {e : Valuation M}
    {s : Spine} {x : EVar} {g : P} {m : M} (hg : s.vars.all (fun y => !g.isFreeEvar y) = true) :
    Holds I ⟨x :: s.vars, g :: s.guards, s.body⟩ e m ↔
      ∃ w, let e' : Valuation M := ⟨Function.update e.evalEvar x w, e.evalSvar⟩
           g.interpret I e' m ∧ Holds I s e' m := by
  constructor
  · rintro ⟨f, ho, hgs, hb⟩
    let e' : Valuation M := ⟨Function.update e.evalEvar x (f.evalEvar x), e.evalSvar⟩
    have h' : Outside s.vars e' f := by
      refine ⟨fun y hy => ?_, ho.2⟩
      by_cases h : y = x
      · subst y; simp [e']
      · exact (Function.update_noteq h ..).trans (ho.1 y (by simp [h, hy]))
    exact ⟨_, (unaffected h' hg m).mpr (hgs g (.head _)),
      f, h', fun a ha => hgs a (.tail _ ha), hb⟩
  · rintro ⟨w, h, f, ho, hgs, hb⟩
    refine ⟨f, ⟨fun y hy => ?_, ho.2⟩, ?_, hb⟩
    · simp only [List.mem_cons, not_or] at hy
      exact (Function.update_noteq hy.1 ..).symm.trans (ho.1 y hy.2)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (unaffected ho hg m).mp h
      · exact hgs a ha

private theorem peel_interp {M : Type} {I : Interpretation KoreAML.Sym M} {e : Valuation M}
    (m : M) : ∀ n (p : P), Holds I (peel n p) e m ↔ p.interpret I e m
  | 0, p => holds_nil
  | n+1, .existential x q => by
    simp only [peel]
    split
    · rename_i g b hq
      split
      · rename_i hg
        rw [holds_cons hg, conjParts_eq hq]
        apply exists_congr
        intro w
        rw [interpret_conj]
        exact and_congr_right fun _ => peel_interp m n b
      · exact holds_nil
    · exact holds_nil
  | _+1, .evar _ | _+1, .svar _ | _+1, .bottom | _+1, .symbol _
  | _+1, .implication _ _ | _+1, .application _ _ | _+1, .mu _ _ => holds_nil


/-- Extra conjuncts (including top) may be discarded. To reorder the remaining
conjuncts, check each target operand independently in the source. -/
private def covers (rel : EVar → EVar → Bool) (src dst : List P) : Bool :=
  dst.all fun b => src.any fun a => same rel a b

private theorem covers_interp {M : Type} {I : Interpretation KoreAML.Sym M}
    {rel : EVar → EVar → Bool} {src dst : List P} {e f : Valuation M} {m : M}
    (h : covers rel src dst = true) (he : ∀ x y, rel x y = true → e.evalEvar x = f.evalEvar y)
    (hs : e.evalSvar = f.evalSvar) (ha : ∀ a ∈ src, a.interpret I e m) :
    ∀ b ∈ dst, b.interpret I f m := by
  intro b hb
  obtain ⟨a, ham, hab⟩ := List.any_eq_true.mp (List.all_eq_true.mp h b hb)
  exact (same_interp hab he hs m).mp (ha a ham)

/-- Pair an exclusion's bound variables by their occurrences in its predicate and arguments.
The map only proposes witnesses. The checker verifies every use and every sort membership. -/
private def bindings (src dst : P) : List (EVar × EVar) :=
  (freeOcc [] dst).zip (freeOcc [] src)

private def branchAtoms (b : Spine) : List P := b.guards ++ conjOps acFuel b.body

/-- A bound variable equated with an argument may be replaced by that argument, also
when other sorted existentials separate the binder and the argument membership. -/
private def aliases (s : Spine) (x : EVar) := OnePoint.forcedBy x acFuel s.body

private theorem aliases_interp {M : Type} {I : Interpretation KoreAML.Sym M} {s : Spine}
    {e : Valuation M} {m : M} {x z : EVar} (hz : z ∈ aliases s x) (hb : s.body.interpret I e m) :
    e.evalEvar z = e.evalEvar x := OnePoint.forcedBy_interp _ _ _ _ hz hb

/-- Under the opened prefixes, a target binder takes its proposed source witness.
An unbound target variable keeps its outer meaning. -/
private def baseVar (ee : List (EVar × EVar)) (s t : Spine) (bs : List (EVar × EVar))
    (x y : EVar) : Bool :=
  if y ∈ t.vars then x == (bs.lookup y).getD y else decide (x ∉ s.vars) && varOK ee x y

private def checkBindings (ee : List (EVar × EVar)) (s t : Spine) (bs : List (EVar × EVar)) : Bool :=
  let base := baseVar ee s t bs
  let eqs := s.vars.map fun x => (x, aliases s x)
  covers (fun x y => base x y || ((eqs.lookup x).getD []).any (base · y))
    (branchAtoms s) (branchAtoms t)

private theorem lookup_alias {s : Spine} {x z : EVar}
    (h : z ∈ (((s.vars.map fun u => (u, aliases s u)).lookup x).getD [])) : z ∈ aliases s x := by
  generalize s.vars = vs at h
  induction vs with
  | nil => simp at h
  | cons u us ih =>
    by_cases he : u = x
    · subst u; simpa using h
    · have hxu : (x == u) = false := beq_eq_false_iff_ne.mpr (Ne.symm he)
      apply ih; simpa [List.lookup, hxu] using h

private theorem checkBindings_interp {M : Type} {I : Interpretation KoreAML.Sym M}
    {s t : Spine} {ee bs : List (EVar × EVar)} {e f : Valuation M} {m : M}
    (hc : checkBindings ee s t bs = true) (he : Agree ee e.evalEvar f.evalEvar)
    (hs : e.evalSvar = f.evalSvar) : Holds I s e m → Holds I t f m := by
  rintro ⟨v, hvs, hguards, hbody⟩
  let w : Valuation M := ⟨fun y => if y ∈ t.vars then v.evalEvar ((bs.lookup y).getD y)
                                    else f.evalEvar y, f.evalSvar⟩
  have hb : ∀ x y, baseVar ee s t bs x y = true → v.evalEvar x = w.evalEvar y := by
    intro x y h
    by_cases hy : y ∈ t.vars
    · simpa [baseVar, w, hy] using congrArg v.evalEvar (show x = (bs.lookup y).getD y by
        simpa [baseVar, hy] using h)
    · simp only [baseVar, hy, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      exact (hvs.1 x h.1).symm.trans (by simpa [w, hy] using he x y h.2)
  have ha : ∀ a ∈ branchAtoms s, a.interpret I v m := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hguards a ha
    · exact (conjOps_interp m _ _).mp hbody a ha
  have ht := covers_interp (I := I) (f := w) hc (fun x y h => by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact hb x y h
    · obtain ⟨z, hz, hzy⟩ := List.any_eq_true.mp h
      exact (aliases_interp (lookup_alias hz) hbody).symm.trans (hb z y hzy))
    (hvs.2.symm.trans hs) ha
  exact ⟨w, ⟨fun y hy => by simp [w, hy], rfl⟩,
    fun g hg => ht g (List.mem_append_left _ hg),
    (conjOps_interp m _ _).mpr fun a ha => ht a (List.mem_append_right _ ha)⟩

/-- Match one competitor application to one exclusion operand. The application body
puts the renamed premise before the additional argument memberships. -/
def branchLe (ee : List (EVar × EVar)) (a b : P) : Bool :=
  let s := peel acFuel a
  let t := peel acFuel b
  let primary := ((conjParts s.body).map Prod.fst).getD s.body
  checkBindings ee s t (bindings primary t.body) ||
    checkBindings ee s t (bindings s.body t.body)

theorem branchLe_interp {M : Type} {I : Interpretation KoreAML.Sym M}
    {ee : List (EVar × EVar)} {a b : P} {e f : Valuation M} {m : M}
    (h : branchLe ee a b = true) (he : Agree ee e.evalEvar f.evalEvar)
    (hs : e.evalSvar = f.evalSvar) (ha : a.interpret I e m) : b.interpret I f m := by
  apply (peel_interp m acFuel b).mp
  have h' := (peel_interp m acFuel a).mpr ha
  rcases Bool.or_eq_true_iff.mp h with h | h <;> exact checkBindings_interp h he hs h'


/-- A single occurrence in a positive application or conjunction context. Fixed sides
are compared under the branch's correspondence of free variables. -/
private inductive Path where
  | hole (operand : P)
  | appLeft (inside : Path) (srcSide dstSide : P)
  | appRight (srcSide dstSide : P) (inside : Path)
  | andRight (srcSide dstSide : P) (inside : Path)

private def Path.source : Path → P
  | .hole p => p
  | .appLeft c s _ => c.source ⬝ s
  | .appRight s _ c => s ⬝ c.source
  | .andRight s _ c => sAnd s c.source

private def Path.target (y : EVar) : Path → P
  | .hole _ => .evar y
  | .appLeft c _ t => c.target y ⬝ t
  | .appRight _ t c => t ⬝ c.target y
  | .andRight _ t c => sAnd t (c.target y)

private def Path.operand : Path → P
  | .hole p => p
  | .appLeft c .. | .appRight _ _ c | .andRight _ _ c => c.operand

private def Path.valid (rel : EVar → EVar → Bool) : Path → Bool
  | .hole _ => true
  | .appLeft c s t | .appRight s t c | .andRight s t c => same rel s t && c.valid rel

private def pathTo (y : EVar) : Nat → P → P → Option Path
  | 0, _, _ => none
  | n+1, p, t => do
    if t == .evar y then return .hole p
    match p, t with
    | .application f a, .application g b =>
      if g.isFreeEvar y then return .appLeft (← pathTo y n f g) a b
      else return .appRight f g (← pathTo y n a b)
    | _, _ =>
      let (a, b) ← conjParts p
      let (u, v) ← conjParts t
      return .andRight a u (← pathTo y n b v)

/-- Extract the element at the hole and use it for the target binder. -/
private theorem Path.extract {M : Type} {I : Interpretation KoreAML.Sym M}
    {e f : Valuation M} {rel : EVar → EVar → Bool} (y : EVar) (c : Path)
    (hc : c.valid rel = true)
    (he : ∀ u x, rel u x = true → ∀ w, e.evalEvar u = Function.update f.evalEvar y w x)
    (hs : e.evalSvar = f.evalSvar) {m : M} (h : c.source.interpret I e m) :
    ∃ w, c.operand.interpret I e w ∧ (c.target y).interpret I (EquationBinders.bindVal f y w) m := by
  induction c generalizing m with
  | hole p => exact ⟨m, h, by simp [target]⟩
  | appLeft c s t ih =>
    obtain ⟨side, rest⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨u,v,hu,hv,happ⟩ := interp_app.mp h
    obtain ⟨w,hw,hit⟩ := ih rest hu
    exact ⟨w, hw, interp_app.mpr ⟨u,v,hit,(same_interp (f := EquationBinders.bindVal f y w) side (fun a b h => he a b h w) hs v).mp hv,happ⟩⟩
  | appRight s t c ih =>
    obtain ⟨side, rest⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨u,v,hu,hv,happ⟩ := interp_app.mp h
    obtain ⟨w,hw,hit⟩ := ih rest hv
    exact ⟨w, hw, interp_app.mpr ⟨u,v,(same_interp (f := EquationBinders.bindVal f y w) side (fun a b h => he a b h w) hs u).mp hu,hit,happ⟩⟩
  | andRight s t c ih =>
    obtain ⟨side, rest⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨w,hw,hit⟩ := ih rest (interp_sAnd.mp h).2
    exact ⟨w, hw, interp_sAnd.mpr ⟨(same_interp (f := EquationBinders.bindVal f y w) side (fun a b h => he a b h w) hs m).mp (interp_sAnd.mp h).1,hit⟩⟩

/-- Replacing guarded variables in an application by their carriers enlarges it. -/
private def upper (gs : List P) : P → Option P
  | .symbol f => some (.symbol f)
  | .evar x => gs.findSome? fun g => do
    let (y, s) ← Print.asMember? g
    guard (g == (x ∈∈ s) && x == y)
    return s
  | .application f a => return (← upper gs f) ⬝ (← upper gs a)
  | _ => none

private theorem upper_sound {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I)
    {gs : List P} {e : Valuation M} {m : M} (hg : ∀ g ∈ gs, g.interpret I e m) :
    ∀ {p q : P}, upper gs p = some q → ∀ u, p.interpret I e u → q.interpret I e u := by
  intro p
  induction p with
  | symbol f => rintro q h u hu; cases h; exact hu
  | evar x =>
    intro q h u hu
    obtain ⟨g, hmem, valid⟩ := List.exists_of_findSome?_eq_some h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, pure, Pure.pure] at valid
    obtain ⟨⟨_, s⟩, _, check⟩ := valid
    split at check
    · rename_i chk
      obtain ⟨_, _, hq⟩ := check
      obtain rfl : s = q := Option.some.inj hq
      obtain ⟨rfl, _⟩ := (by simpa only [Bool.and_eq_true, beq_iff_eq] using chk)
      exact (interp_evar.mp hu) ▸ (interp_member hD).mp (hg _ hmem)
    · simp at check
  | application f a ihf iha =>
    intro q h u hu
    simp only [upper, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨f', hf, a', ha, rfl⟩ := h
    obtain ⟨v,w,hf',ha',op⟩ := interp_app.mp hu
    exact interp_app.mpr ⟨v,w,ihf hf _ hf',iha ha _ ha',op⟩
  | _ => intros; contradiction

private def rangeCheck (k : Kore.Definition) (gs : List P) (operand sort : P) :=
  (upper gs operand).any fun u => k.symbolDecls.any fun d => (arityItem d).pat == (u ⊆⊆ inhOf sort)

private theorem rangeCheck_sound {k : Kore.Definition} {M : Type} {I : Interpretation KoreAML.Sym M}
    (hD : DefOK I) (hI : I ⊧ᴵP Spec.specFull k) {gs : List P} {operand sort : P}
    (h : rangeCheck k gs operand sort = true) {e : Valuation M} {m : M}
    (hg : ∀ g ∈ gs, g.interpret I e m) {w : M} (hw : operand.interpret I e w) :
    (inhOf sort).interpret I e w := by
  obtain ⟨u,hu,d,hd,eq⟩ := (by simpa only [rangeCheck, Option.any_eq_true, List.any_eq_true, beq_iff_eq] using h)
  have ax := hI _ (.inl (.inl ⟨_, List.mem_append_left _ (List.mem_append_left _ (arity_mem_sig hd)), rfl⟩))
  rw [eq] at ax
  exact (interp_included hD).mp (ax e m) w (upper_sound hD hg hu w hw)

private def projected (k : Kore.Definition) (ee : List (EVar × EVar)) (s t : Spine) : Bool := Id.run do
  let [y] := t.vars | return false
  let [g] := t.guards | return false
  let some (_, .application (.symbol .inh) (.symbol (.sort name))) := Print.asMember? g | return false
  let S := sym (.sort name)
  let rel := fun x z => z != y &&
    ((decide (x ∉ s.vars) && varOK ee x z) ||
      (aliases s x).any (fun u => decide (u ∉ s.vars) && varOK ee u z))
  let src := branchAtoms s
  let dst := conjOps acFuel t.body
  return g == (y ∈∈ inhOf S) && src.any fun a => dst.any fun b =>
    (pathTo y acFuel a b).any fun c => c.source == a && c.target y == b && c.valid rel &&
      rangeCheck k s.guards c.operand S && covers rel src (dst.filter (· != b))

private theorem projected_sound {k : Kore.Definition} {ee : List (EVar × EVar)} {s t : Spine}
    {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I) (hI : I ⊧ᴵP Spec.specFull k)
    (h : projected k ee s t = true) {e f : Valuation M} {m : M}
    (he : Agree ee e.evalEvar f.evalEvar) (hs : e.evalSvar = f.evalSvar)
    (src : Holds I s e m) : Holds I t f m := by
  unfold projected at h
  dsimp only [Id.run, pure, Pure.pure] at h
  split at h <;> try contradiction
  rename_i y vars
  split at h <;> try contradiction
  rename_i g gs
  split at h <;> try contradiction
  rename_i name _
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, Option.any_eq_true] at h
  obtain ⟨rfl,a,ha,b,hb,c,_,⟨⟨⟨ca,cb⟩,valid⟩,bound⟩,others⟩ := h
  obtain ⟨v, outside, guards, body⟩ := src
  have atoms (p) (hp : p ∈ branchAtoms s) : p.interpret I v m :=
    (List.mem_append.mp hp).elim (guards _) ((conjOps_interp m _ _).mp body _)
  let rel := fun x z => z != y &&
    ((decide (x ∉ s.vars) && varOK ee x z) ||
      (aliases s x).any (fun u => decide (u ∉ s.vars) && varOK ee u z))
  have agree (x z) (h : rel x z = true) (w : M) : v.evalEvar x = Function.update f.evalEvar y w z := by
    simp only [rel, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, bne_iff_ne] at h
    rw [Function.update_noteq h.1]
    rcases h.2 with ⟨out,hxz⟩ | ⟨u,hu,out,huz⟩
    · exact (outside.1 x out).symm.trans (he x z hxz)
    · exact (aliases_interp hu body).symm.trans ((outside.1 u out).symm.trans (he u z huz))
  have hv := outside.2.symm.trans hs
  obtain ⟨w, hw, hit⟩ := c.extract y valid agree hv (ca ▸ atoms a ha)
  let f' := EquationBinders.bindVal f y w
  have inSort := rangeCheck_sound hD hI bound guards hw
  refine ⟨f', ⟨fun z hz => (Function.update_noteq (by simpa [vars] using hz) w f.evalEvar).symm, rfl⟩, ?_, ?_⟩
  · intro p hp
    obtain rfl := List.mem_singleton.mp (gs ▸ hp)
    apply (interp_member hD).mpr
    rw [show f'.evalEvar y = w from Function.update_same ..]
    exact inSort
  · apply (conjOps_interp m _ _).mpr
    intro p hp
    by_cases eq : p = b
    · exact eq ▸ cb ▸ hit
    · exact covers_interp (f := f') others (fun x z h => agree x z h w) hv atoms p
        (List.mem_filter.mpr ⟨hp, bne_iff_ne.mpr eq⟩)

private def instanceLe (k : Kore.Definition) (ee : List (EVar × EVar)) (a b : P) :=
  branchLe ee a b || projected k ee (peel acFuel a) (peel acFuel b)

private theorem instanceLe_interp {k : Kore.Definition} {ee : List (EVar × EVar)} {a b : P}
    {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I) (hI : I ⊧ᴵP Spec.specFull k)
    (h : instanceLe k ee a b = true) {e f : Valuation M} {m : M}
    (he : Agree ee e.evalEvar f.evalEvar) (hs : e.evalSvar = f.evalSvar)
    (ha : a.interpret I e m) : b.interpret I f m := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact branchLe_interp h he hs ha
  · exact (peel_interp m acFuel b).mp (projected_sound hD hI h he hs ((peel_interp m acFuel a).mpr ha))

/-- A translated equation with a negated disjunction in its premise. In the
specification the restriction follows the written premise. In Γ it comes first. -/
structure GuardedEq where
  memberships : P
  sort : P
  premise : P
  applications : P
  conclusion : P

def GuardedEq.pat (q : GuardedEq) (source : Bool) : P :=
  let neg := sNot q.sort q.applications
  let prem := if source then sAnd q.premise neg else sAnd neg q.premise
  q.memberships ⇒ (sImp q.sort prem q.conclusion ≡ inhOf q.sort)

/-- Read the two conjuncts, checking the full translation including all sort guards. -/
private def readEq? (source : Bool) (p : P) : Option GuardedEq := do
  let .implication ws eq := p | none
  let (imp, .application (.symbol .inh) sort) ← eqParts eq | none
  let (_, np, rhs) ← orParts imp
  let (prem, _) ← notParts np
  let (a,b) ← conjParts prem
  let (app, _) ← notParts (if source then b else a)
  return ⟨ws, sort, (if source then a else b), app, rhs⟩

def equation? (source : Bool) (p : P) : Option GuardedEq :=
  (readEq? source p).filter (fun q => q.pat source == p)

private theorem equation?_pat {side : Bool} {p : P} {q : GuardedEq}
    (h : equation? side p = some q) : q.pat side = p := by
  exact beq_iff_eq.mp (Option.filter_eq_some_iff.mp h).2

/-- A candidate correspondence obtained from the conclusion and the clause's own
premise. Exclusion binders may shadow free variables of that premise. -/
private def signatureVars (q : GuardedEq) (p : P) : List EVar :=
  (freeOcc [] q.conclusion ++ freeOcc [] p ++ freeOcc [] q.memberships).eraseDups

private def ownPrem (p : P) : P :=
  match conjParts p with
  | some (a,b) => if sortedNot a then b else p
  | none => p

private def clauseEnv (s t : GuardedEq) :=
  (signatureVars s (ownPrem s.premise)).zip (signatureVars t t.premise)

/-- The combined restriction has one chain for written exclusions and another for
priority competitors. Each operand of either chain can supply a witness. -/
private def exclusions (combined : Bool) (sort p : P) :=
  let xs := orChain (inhOf sort) acFuel p
  if combined then xs.flatMap (orChain (inhOf sort) acFuel) else xs

private theorem exclusion_witness {M : Type} {I : Interpretation KoreAML.Sym M} {e : Valuation M}
    {sort p : P} {m : M} (hp : p.interpret I e m) (hi : (inhOf sort).interpret I e m) :
    ∀ combined, ∃ a ∈ exclusions combined sort p, a.interpret I e m := by
  obtain ⟨⟨q, hq, hv⟩, _⟩ := (orChain_interp _ m acFuel _).mp ⟨hp, hi⟩
  intro combined
  cases combined with
  | false => exact ⟨q, hq, hv⟩
  | true =>
    obtain ⟨⟨a, ha, hw⟩, _⟩ := (orChain_interp _ m acFuel _).mp ⟨hv, hi⟩
    exact ⟨a, List.mem_flatMap.mpr ⟨q,hq,ha⟩, hw⟩

/-- Compare the two inclusions in the antecedent and retain the equation conclusion.
Every operand of the theory's competitor disjunction needs a witness in Γ's exclusion. -/
private def equationLeWith (combined : Bool) (branch : List (EVar × EVar) → P → P → Bool) (s t : GuardedEq) : Bool :=
  let ee := clauseEnv s t
  let back := sw ee
  renEq acFuel ee [] s.conclusion t.conclusion &&
    renEq acFuel ee [] (inhOf s.sort) (inhOf t.sort) &&
    renLe acFuel back [] t.memberships s.memberships &&
    (renLe acFuel back [] t.premise s.premise ||
      renLe acFuel back [] (sAnd (sNot t.sort t.applications) t.premise) s.premise) &&
    (exclusions combined s.sort s.applications).all fun a =>
      (orChain (inhOf t.sort) acFuel t.applications).any fun b => branch ee a b

/-- Γ's guarded equation follows from the restricted theory sentence when each
competitor application lies in Γ's exclusion. -/
private theorem equationLeWith_sound {combined : Bool} {branch : List (EVar × EVar) → P → P → Bool}
    {s t : GuardedEq} (h : equationLeWith combined branch s t = true)
    {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I)
    (hb : ∀ {ee a b} {e f : Valuation M} {m}, branch ee a b = true → Agree ee e.evalEvar f.evalEvar →
      e.evalSvar = f.evalSvar → a.interpret I e m → b.interpret I f m)
    (hS : I ⊧ᴵ s.pat true) : I ⊧ᴵ t.pat false := by
  simp only [equationLeWith, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hc, hi⟩, hw⟩, hp⟩, happs⟩ := h
  intro f m
  let ee := clauseEnv s t
  let e : Valuation M := ⟨lft ee f.evalEvar, f.evalSvar⟩
  have he : Agree ee e.evalEvar f.evalEvar := lft_agree ee _
  have hs : Agree [] e.evalSvar f.evalSvar := agree_nil _
  have hback : Agree [] f.evalSvar e.evalSvar := agree_nil _
  simp only [GuardedEq.pat, Bool.false_eq_true, ↓reduceIte, interpret_impl, interp_equal hD, interp_sImp, interp_sAnd, interp_sNot]
  intro hws v
  have hws' := renLe_interp _ hw (agree_sw he) hback _ hws
  have hS' := hS e m
  simp only [GuardedEq.pat, ↓reduceIte, interpret_impl, interp_equal hD, interp_sImp, interp_sAnd, interp_sNot] at hS'
  constructor
  · exact And.left
  · intro ht
    refine ⟨ht, fun ⟨⟨hno, _⟩, hbase⟩ => ?_⟩
    have hi' := (renEq_interp _ hi he hs v).mpr ht
    have hbase' : s.premise.interpret I e v := by
      rcases hp with hp | hp
      · exact renLe_interp _ hp (agree_sw he) hback _ hbase
      · exact renLe_interp _ hp (agree_sw he) hback _
          (interp_sAnd.mpr ⟨interp_sNot.mpr ⟨hno, ht⟩, hbase⟩)
    apply (renEq_interp _ hc he hs v).mp
    apply ((hS' hws' v).mpr hi').2
    refine ⟨hbase', ⟨fun happ => ?_, hi'⟩⟩
    obtain ⟨a, ha, hav⟩ := exclusion_witness happ hi' combined
    obtain ⟨b, hb', hab⟩ := happs a ha
    exact hno ((orChain_interp _ v acFuel _).mpr
      ⟨⟨b, hb', hb hab he rfl hav⟩, ht⟩).1


/-- Compare exclusions using witnesses that are variables of the competitor. -/
def equationLe := equationLeWith false branchLe

theorem equationLe_sound {s t : GuardedEq} (h : equationLe s t = true)
    {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I)
    (hS : I ⊧ᴵ s.pat true) : I ⊧ᴵ t.pat false :=
  equationLeWith_sound h hD (fun h => branchLe_interp h) hS

/-- The written owise exclusion and the priority restriction both exclude applications. -/
private def combined? (s : GuardedEq) : Option GuardedEq := do
  let (neg, own) ← conjParts s.premise
  let (apps, _) ← notParts neg
  guard (s.premise == sAnd (sNot s.sort apps) own)
  return {s with premise := own, applications := sOr s.sort apps s.applications}

private theorem combined_sat {s q : GuardedEq} (hq : combined? s = some q)
    {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I) (h : I ⊧ᴵ s.pat true) : I ⊧ᴵ q.pat true := by
  simp only [combined?, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at hq
  obtain ⟨⟨_, own⟩, _, ⟨apps, _⟩, _, chk⟩ := hq
  split at chk <;> simp at chk
  rename_i hp
  cases chk
  have prem := beq_iff_eq.mp hp
  intro e m hg
  apply (interp_equal hD).mpr
  intro v
  have src := (interp_equal hD).mp (h e m hg) v
  simp only [interp_sImp, interp_sAnd, interp_sNot, interp_sOr, GuardedEq.pat, ↓reduceIte, prem] at *
  refine ⟨And.left, fun hv => ⟨hv, ?_⟩⟩
  rintro ⟨hown, neg, _⟩
  exact (src.mpr hv).2 ⟨⟨⟨fun ha => neg ⟨hv, Or.inl ha⟩, hv⟩, hown⟩, fun ha => neg ⟨hv, Or.inr ha⟩, hv⟩

private def instanceEquation (k : Kore.Definition) (s t : GuardedEq) : Bool :=
  equationLe s t || (combined? s).any fun q => equationLeWith true (instanceLe k) q t

private theorem instanceEquation_sound {k : Kore.Definition} {s t : GuardedEq} (h : instanceEquation k s t = true)
    {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I) (hI : I ⊧ᴵP Spec.specFull k)
    (hS : I ⊧ᴵ s.pat true) : I ⊧ᴵ t.pat false := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact equationLe_sound h hD hS
  · obtain ⟨q, hq, hc⟩ := (by simpa only [Option.any_eq_true] using h)
    exact equationLeWith_sound hc hD (fun hp => instanceLe_interp hD hI hp) (combined_sat hq hD hS)

/-- The clause's own matching assignment witnesses a disjunct of its exclusion. Each
binder guard must already hold at the outer valuation. Such a clause has no applicable tuple. -/
private def excludesOwn (q : GuardedEq) : Bool :=
  (orChain (inhOf q.sort) acFuel q.applications).any fun disj =>
    let s := peel acFuel disj
    s.body == q.premise && s.guards.all fun g => (conjChain acFuel q.memberships).contains g &&
      (Print.asMember? g).any fun (x, sort) => g == (x ∈∈ sort)

private theorem excludesOwn_sound {q : GuardedEq} (h : excludesOwn q = true)
    {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I) : I ⊧ᴵ q.pat false := by
  simp only [excludesOwn, List.any_eq_true, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
    Option.any_eq_true, List.contains_iff_mem] at h
  obtain ⟨disj, hd, body, guards⟩ := h
  intro e m hg
  apply (interp_equal hD).mpr
  intro v
  rw [interp_sImp]
  refine ⟨And.left, fun hv => ⟨hv, fun hp => False.elim ?_⟩⟩
  obtain ⟨hn, own⟩ := interp_sAnd.mp hp
  apply (interp_sNot.mp hn).1
  apply ((orChain_interp (I := I) (e := e) _ v acFuel _).mpr ⟨⟨disj, hd, ?_⟩, hv⟩).1
  apply (peel_interp v acFuel disj).mp
  refine ⟨e, ⟨fun _ _ => rfl, rfl⟩, ?_, body ▸ own⟩
  intro g hit
  obtain ⟨mem, ⟨x, s⟩, _, eq⟩ := guards g hit
  rw [eq] at mem ⊢
  exact (interp_member hD).mpr ((interp_member hD).mp ((conjChain_interp m _ _).mp hg _ mem))

/-- Certifies only the generated clause's vacuous implication. It supplies no witness
for a written owise equation that the specification leaves open. -/
def vacuousEquation (it : Item) : Bool :=
  it.rule == "T-axiom" && (equation? false it.pat).any excludesOwn

theorem vacuousEquation_sound {it : Item} (h : vacuousEquation it = true)
    {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I) : I ⊧ᴵ it.pat := by
  obtain ⟨_, q, hq, blocked⟩ := (by simpa only [vacuousEquation, Bool.and_eq_true, Option.any_eq_true] using h)
  rw [← equation?_pat hq]
  exact excludesOwn_sound blocked hD

private def sourceItem (k : Kore.Definition) (i : Nat) (ax : Kore.Axiom) : Item :=
  Spec.axiomItem k ⟨i, "kk:t12-eq-priority-owise", ax⟩

/-- Search the settled, restricted equations whose function occurs in Γ's conclusion. -/
private def restrictedEquation (k : Kore.Definition) (it : Item) : Bool :=
  it.rule == "T-axiom" && (equation? false it.pat).any fun t =>
    let names := psymsAcc t.conclusion []
    let es := Spec.eqns k
    es.any fun r => names.contains (.symbol r.fn.ident.name) &&
      ((Spec.eqState es r).toOption.any (!·.isEmpty)) && Spec.eqSettled es r &&
      (Spec.eqAxiom? es r).any fun ax =>
        (equation? true (sourceItem k r.ad.index ax).pat).any (instanceEquation k · t)

/-- A generated exclusion either blocks the clause on its own or covers every
competitor of a settled equation in the convention. -/
def owiseEntailed (k : Kore.Definition) (it : Item) := vacuousEquation it || restrictedEquation k it

/-- An impossible premise suffices by definedness. Otherwise the checker transports
the settled equation using the declaration arities and its two exclusions. -/
theorem owiseEntailed_sound {k : Kore.Definition} {it : Item} (h : owiseEntailed k it = true)
    {M : Type} {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP Spec.specFull k) : I ⊧ᴵ it.pat := by
  have hD : DefOK I := defOK_of fun x => hI _ (.inl (.inr ⟨x, rfl⟩))
  rcases Bool.or_eq_true_iff.mp h with vacuous | h
  · exact vacuousEquation_sound vacuous hD
  simp only [restrictedEquation, Bool.and_eq_true, Option.any_eq_true, List.any_eq_true] at h
  obtain ⟨_, t, ht, r, hr, ⟨⟨_, _⟩, hsettled⟩, ax, hax, s, hs, hm⟩ := h
  have hmem : (r.ad.index, ax) ∈ Spec.eqSpec k := by
    apply List.mem_filterMap.mpr
    exact ⟨r, hr, by simp [hsettled, hax]⟩
  have hc : sourceItem k r.ad.index ax ∈ Spec.convSentences k := by
    unfold Spec.convSentences
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨_, hmem, rfl⟩))))))
  rw [← equation?_pat ht]
  apply instanceEquation_sound hm hD hI
  rw [equation?_pat hs]
  exact hI _ (.inl (.inl ⟨_, List.mem_append_right _ hc, rfl⟩))

end KCore.OwiseEntail
