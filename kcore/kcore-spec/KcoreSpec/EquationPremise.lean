import KcoreSpec.EquationPremiseLaws
import KcoreSpec.Rename

namespace KCore.OwiseEntail
open ML KoreAML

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

theorem same_interp {M : Type} {I : Interpretation KoreAML.Sym M}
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

end KCore.OwiseEntail

namespace KCore.EquationPremise
open ML KoreAML TieAlpha Rename

abbrev named (s : String) : P := sym (.sort s)
abbrev resultVar : EVar := ⟨1⟩
abbrev R : P := .evar resultVar

/-- Predicate operands used in the two directions of a guarded equation.
An opaque atom retains its entire AML translation. The argument sort is shared
by the variable memberships and the binders of this certificate. -/
inductive Guard where
  | top
  | atom (p : P)
  | member (x y : EVar)
  | both (p q : Guard)
  | either (p q : Guard)
  | neg (p : Guard)
  | ex (g : EVar) (p : Guard)
  | matched (x g : EVar) (p : Guard)

def Guard.pat (S : P) : Guard → P
  | .top => sTop R
  | .atom p => p
  | .member x y => sIn S R (.evar x) (.evar y)
  | .both p q => sAnd (p.pat S) (q.pat S)
  | .either p q => sOr R (p.pat S) (q.pat S)
  | .neg p => sNot R (p.pat S)
  | .ex g p => sExists g S (p.pat S)
  | .matched x g p => sExists g S (sAnd (p.pat S) (sAnd (sIn S R (.evar x) (.evar g)) (sTop R)))

/-- Propose a guard decomposition. The caller checks its reconstruction. -/
def read (S : P) : Nat → P → Guard
  | 0, p => .atom p
  | n+1, p => Id.run do
    if p == sTop R then return .top
    if (Print.asSEquals? p).isSome then return .atom p
    if let some (a, b, .evar x, .evar y) := Print.asSIn? p then
      if a == S && b == R then return .member x y
    if let some (s,a,b) := Print.asSOr? p then
      if s == R then return .either (read S n a) (read S n b)
    if let some (s,a) := Print.asSNot? p then
      if s == R then return .neg (read S n a)
    if let some (g,s,b) := Print.asSExists? p then
      if s == S && g != resultVar then
        if let some (a, tail) := conjParts b then
          if let some (mem, t) := conjParts tail then
            if let some (_, _, .evar x, .evar y) := Print.asSIn? mem then
              if y == g && x != g && t == sTop R then return .matched x g (read S n a)
        return .ex g (read S n b)
    if let some (a,b) := conjParts p then return .both (read S n a) (read S n b)
    return .atom p

/-- Pairs of variables equated by a positive membership conjunct. -/
def Guard.edges : Guard → List (EVar × EVar)
  | .both p q => p.edges ++ q.edges
  | .member x y => [(x,y)]
  | _ => []

private def grow (xs : List EVar) (edge : EVar × EVar) : List EVar :=
  let (x,y) := edge
  if xs.contains x then xs.insert y else if xs.contains y then xs.insert x else xs

private def closeEdges (es : List (EVar × EVar)) : Nat → List EVar → List EVar
  | 0, xs => xs
  | n+1, xs =>
    let ys := es.foldl grow xs
    if ys.length == xs.length then xs else closeEdges es n ys

/-- Close the known argument variables under the guard's positive equalities. A
growing pass reaches another endpoint, so at most one pass per edge is needed. -/
def Guard.known (p : Guard) (xs : List EVar) :=
  closeEdges p.edges p.edges.length xs

abbrev AtArg {M : Type} (e : Valuation M) (a : M) (xs : List EVar) :=
  ∀ x ∈ xs, e.evalEvar x = a

private theorem Guard.edges_sound {M : Type} {I : Interpretation Sym M} {e : Valuation M}
    {S : P} {m : M} (g : Guard) (h : (g.pat S).interpret I e m) :
    ∀ edge ∈ g.edges, e.evalEvar edge.1 = e.evalEvar edge.2 := by
  induction g with
  | both p q ih jh =>
    intro edge hit
    rcases List.mem_append.mp hit with hit | hit
    · exact ih (interp_sAnd.mp h).1 _ hit
    · exact jh (interp_sAnd.mp h).2 _ hit
  | member x y =>
    intro edge hit
    cases List.mem_singleton.mp hit
    obtain ⟨_, w, _, hw, _⟩ := interp_app.mp h
    obtain ⟨hx,hy⟩ := interp_sAnd.mp hw
    exact (interp_evar.mp hx).symm.trans (interp_evar.mp hy)
  | _ => simp [edges]

theorem Guard.known_sound {M : Type} {I : Interpretation Sym M} {e : Valuation M}
    {a m : M} {S : P} (g : Guard) {xs : List EVar} (h : (g.pat S).interpret I e m)
    (hx : AtArg e a xs) : AtArg e a (g.known xs) := by
  have pass (es : List (EVar × EVar)) (he : ∀ edge ∈ es, e.evalEvar edge.1 = e.evalEvar edge.2)
      (ys : List EVar) (hy : AtArg e a ys) : AtArg e a (es.foldl grow ys) := by
    induction es generalizing ys with
    | nil => exact hy
    | cons edge es ih =>
      obtain ⟨x,y⟩ := edge
      apply ih (fun z hz => he z (.tail _ hz))
      have hxy := he (x,y) (.head _)
      simp only [grow]
      split
      · rename_i hit
        intro z hz
        rcases (by simpa using hz : z = y ∨ z ∈ ys) with rfl | hz
        · exact hxy.symm.trans (hy x (List.contains_iff_mem.mp hit))
        · exact hy z hz
      · split
        · rename_i hit
          intro z hz
          rcases (by simpa using hz : z = x ∨ z ∈ ys) with rfl | hz
          · exact hxy.trans (hy y (List.contains_iff_mem.mp hit))
          · exact hy z hz
        · exact hy
  unfold known
  generalize g.edges.length = n
  induction n generalizing xs with
  | zero => exact hx
  | succ n ih =>
    simp only [closeEdges]
    split
    · exact hx
    · exact ih (pass _ (g.edges_sound h) xs hx)

/-- Compare an atom at its bound variables with a predicate at the clause argument.
The result-sort variable retains its own value. -/
def atProbe (xs : List EVar) (p probe : P) : Bool :=
  OwiseEntail.same (fun x y => (x == resultVar && y == resultVar) ||
    (xs.contains x && y != resultVar)) p probe

/-- Decide one polarity of a guard at a point in its predicate sort. A positive existential
gets the argument as witness. To rule one out, its binder first has an unknown value.
Positive membership conjuncts can subsequently determine that value. -/
def Guard.proves (probe : P) (value want : Bool) (xs : List EVar) : Guard → Bool
  | .top => want
  | .atom p => want == value && atProbe xs p probe
  | .member x y => want && xs.contains x && xs.contains y
  | .both p q =>
    if want then p.proves probe value true xs && q.proves probe value true xs
    else
      let ys := (Guard.both p q).known xs
      p.proves probe value false ys || q.proves probe value false ys
  | .either p q =>
    if want then p.proves probe value true xs || q.proves probe value true xs
    else p.proves probe value false xs && q.proves probe value false xs
  | .neg p => p.proves probe value (!want) xs
  | .ex g p =>
    let ys := xs.filter (· != g)
    g != resultVar && p.proves probe value want (if want then g :: ys else ys)
  | .matched x g p =>
    g != resultVar && x != g && xs.contains x &&
      p.proves probe value want (g :: xs.filter (· != g))

/-- Instantiate every element variable other than the predicate sort at one argument. -/
def uniform {M : Type} (r a : M) (e : Valuation M) : Valuation M :=
  ⟨fun x => if x = resultVar then r else a, e.evalSvar⟩

def Says (b : Bool) (p : Prop) : Prop := if b then p else ¬p

private abbrev bindAt {M : Type} (e : Valuation M) (g : EVar) (w : M) : Valuation M :=
  ⟨Function.update e.evalEvar g w, e.evalSvar⟩

theorem atProbe_interp {M : Type} {I : Interpretation Sym M} {e : Valuation M}
    {xs : List EVar} {a r : M} {p probe : P} (h : atProbe xs p probe = true)
    (he : AtArg e a xs) (hr : e.evalEvar resultVar = r) (v : M) :
    p.interpret I e v ↔ probe.interpret I (uniform r a e) v := by
  apply OwiseEntail.same_interp (e := e) (f := uniform r a e) h _ rfl v
  intro x y hxy
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
    bne_iff_ne] at hxy
  rcases hxy with ⟨rfl,rfl⟩ | ⟨hx,hy⟩
  · simpa [uniform] using hr
  · simpa [uniform, hy] using he x hx

private theorem atBind {M : Type} {e : Valuation M} {xs : List EVar} {a : M}
    (h : AtArg e a xs) (g : EVar) (w : M) :
    AtArg (bindAt e g w) a (xs.filter (· != g)) := by
  intro x hx
  obtain ⟨hit,hne⟩ := List.mem_filter.mp hx
  exact (Function.update_noteq (bne_iff_ne.mp hne) ..).trans (h x hit)

private theorem atWitness {M : Type} {e : Valuation M} {xs : List EVar} {a : M}
    (h : AtArg e a xs) (g : EVar) :
    AtArg (bindAt e g a) a (g :: xs.filter (· != g)) :=
  List.forall_mem_cons.mpr ⟨Function.update_same .., atBind h g a⟩

section
variable {M : Type} [Inhabited M] {I : Interpretation Sym M}
variable {s : String} {r σ a v : M} (hD : DefOK I) (hc : I ⊧ᴵ ceilDefItem.pat)
    (hS : ∀ w, I.evalSymb (.sort s) w ↔ w = σ) (hs : IsSort I σ)
    (hr : IsSort I r) (ha : Inh I σ a) (hv : Inh I r v)
include hD hc hS hs hr ha hv

/-- The usual written disjunct binds a single matched variable and ends its memberships
with sorted top. At a point of the result carrier the trailing top can be removed before
applying the written-exclusion witness law. -/
private theorem matchedAt {x g : EVar} {p : P} {e : Valuation M} (hx : e.evalEvar x = a)
    (hR : e.evalEvar resultVar = r) (hg : g ≠ resultVar) (hxg : x ≠ g) :
    (sExists g (named s) (sAnd p (sAnd (sIn (named s) R (.evar x) (.evar g)) (sTop R)))).interpret I e v ↔
      p.interpret I (bindAt e g a) v := by
  have hR' : ∀ w, R.interpret I e w ↔ w = r := fun w => by simp only [interp_evar, hR]
  have hw := exclusionVariableWitness (Q := p) hD hc hxg (S := named s) (R := R) rfl
    (by simpa [R, Pattern.isFreeEvar, beq_iff_eq] using hg)
    hS hR' hs hr (hx ▸ ha) v
  rw [hx, and_iff_left hv] at hw
  refine Iff.trans ?_ hw
  rw [interp_sExists, interp_sExists]
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  have ht : (sTop R).interpret I (bindAt e g w) v := by
    apply (interp_sTop hD (by decide) v).mpr
    apply (interp_inhOf_of (σ := r) ?_).mpr hv
    intro u
    simp only [interp_evar, Function.update_noteq (Ne.symm hg), hR]
  simp only [interp_sAnd, show (sTop R).interpret I (bindAt e g w) v ↔ True from iff_true_intro ht, and_true]

/-- A checked polarity holds at every result point with the specified argument and
predicate value, including under arbitrary witnesses in a negated competitor. -/
theorem Guard.proves_sound (p : Guard) {probe : P} {value want : Bool}
    {e : Valuation M} {xs : List EVar} (he : AtArg e a xs) (hR : e.evalEvar resultVar = r)
    (hint : Says value (probe.interpret I (uniform r a e) v))
    (h : p.proves probe value want xs = true) : Says want ((p.pat (named s)).interpret I e v) := by
  have sortAt {f : Valuation M} (hf : f.evalEvar resultVar = r) :
      ∀ w, R.interpret I f w ↔ w = r := fun _ => by simp only [interp_evar, hf]
  have inside {f : Valuation M} (hf : f.evalEvar resultVar = r) :=
    (interp_inhOf_of (sortAt hf)).mpr hv
  induction p generalizing e want xs with
  | top =>
    cases want
    · cases h
    · exact (interp_sTop hD (by decide) v).mpr (inside hR)
  | atom p =>
    obtain ⟨hh,hn⟩ := Bool.and_eq_true_iff.mp h
    cases beq_iff_eq.mp hh
    have hi := atProbe_interp hn he hR (I := I) v
    cases value <;> simpa only [Says, pat, hi] using hint
  | member x y =>
    obtain ⟨⟨b,hx⟩,hy⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
    subst want
    have ex := he x (List.contains_iff_mem.mp hx)
    have ey := he y (List.contains_iff_mem.mp hy)
    exact (interp_sIn_evar_svin (S := named s) hD hc hS (sortAt hR) hs hr (ex ▸ ha) v).mpr ⟨ex.trans ey.symm,hv⟩
  | both p q ih jh =>
    cases want with
    | true =>
      obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp h
      exact interp_sAnd.mpr ⟨ih he hR hint hp, jh he hR hint hq⟩
    | false =>
      intro hab
      have hy := (both p q).known_sound hab he
      obtain ⟨hp,hq⟩ := interp_sAnd.mp hab
      rcases Bool.or_eq_true_iff.mp h with hn | hn
      · exact ih hy hR hint hn hp
      · exact jh hy hR hint hn hq
  | either p q ih jh =>
    cases want with
    | true =>
      apply interp_sOr.mpr ⟨inside hR, ?_⟩
      rcases Bool.or_eq_true_iff.mp h with hn | hn
      · exact Or.inl (ih he hR hint hn)
      · exact Or.inr (jh he hR hint hn)
    | false =>
      obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp h
      exact fun hab => (interp_sOr.mp hab).2.elim (ih he hR hint hp) (jh he hR hint hq)
  | neg p ih =>
    cases want with
    | true => exact interp_sNot.mpr ⟨ih he hR hint h,inside hR⟩
    | false => exact fun hn => (interp_sNot.mp hn).1 (ih he hR hint h)
  | ex g p ih =>
    obtain ⟨hg,hp⟩ := Bool.and_eq_true_iff.mp h
    have hgr := Ne.symm (bne_iff_ne.mp hg)
    have evalR (w : M) : (bindAt e g w).evalEvar resultVar = r := (Function.update_noteq hgr ..).trans hR
    have recAt (w : M) {ys : List EVar} (hy : AtArg (bindAt e g w) a ys)
        (ok : p.proves probe value want ys = true) :=
      ih hy (evalR w) hint ok
    cases want with
    | true =>
      apply interp_sExists.mpr
      exact ⟨a, (interp_member hD).mpr (by simpa using (interp_inhOf_of (S := named s) (I := I) (e := bindAt e g a) hS).mpr ha),
        recAt a (atWitness he g) hp⟩
    | false =>
      intro hall
      obtain ⟨w,_,hw⟩ := interp_sExists.mp hall
      exact recAt w (atBind he g w) hp hw
  | matched x g p ih =>
    simp only [proves, Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at h
    obtain ⟨⟨⟨hg,hxg⟩,hx⟩,hp⟩ := h
    have hx' := he x hx
    have eq := matchedAt hD hc hS hs hr ha hv (p := p.pat (named s)) hx' hR hg hxg
    have hgr := Ne.symm hg
    have recAt := ih (atWitness he g) ((Function.update_noteq hgr ..).trans hR) hint hp
    cases want <;> simpa only [Says, pat, eq] using recAt

end
end KCore.EquationPremise
