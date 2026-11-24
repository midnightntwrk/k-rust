/-
  The constructor items of Γ (`KoreAML.Cons.funItem`, `injItem`, `distItem`, `cohItem`) entailed
  by the images of a text's sentences, generically over texts (lane L12b, fix (b)).

  A text states a generator's functionality, injectivity and distinctness in KORE's sorted forms,
  and their images under the translation (`trAxiom`) differ from Γ's items in form:
  - **Fun.** `R ∈ ⟦Sort⟧ ∧ x̄ ∈ ⟦s̄⟧ → (∃Val:N. Val =[N,R] g x̄) = ⟦R⟧` against
    `x̄ ∈ ⟦s̄⟧ → ∃y:N. g x̄ = y`;
  - **Inj.** `x̄, ȳ ∈ ⟦s̄⟧ → (g x̄ ∧ g ȳ →[N] g(x̄ ∧ ȳ)) = ⟦N⟧` against `g x̄ = g ȳ → x̄ = ȳ`;
  - **Dist.** `x̄ ∈ ⟦s̄⟧, ȳ ∈ ⟦s̄'⟧ → ¬[N](g x̄ ∧ g' ȳ) = ⟦N⟧` against `¬(g x̄ = g' ȳ)`;
  - **Coh.** `R ∈ ⟦Sort⟧ ∧ x ∈ ⟦A⟧ → (inj{B,C}(inj{A,B} x) =[C,R] inj{A,C} x) = ⟦R⟧` against
    `x ∈ ⟦A⟧ → inj{B,C}(inj{A,B} x) = inj{A,C} x`.

  The image entails the item only together with other sentences of the theory, named here as
  patterns: G-ceil-def (`ceilDefItem`), G-sort of the sorts read (`sortConstPat`), the generator's
  arity (`arityPat`: its declaration's, or the parametric arity of `inj`), and for a generator
  without arguments G-nonempty of its sort (`nonemptyPat`): the image says that `g` has one value
  *at every inhabited sort R*, and says nothing where no sort is inhabited. Inj and Dist read the
  Fun item of the generator (the first one for Dist), whose premises they add.

  Each premise pattern is written in AML with the indices `trAxiom` gives the variables of the
  text's sentence (sort variables first, then the free variables in order of occurrence), so that
  family 1 (`certify1`, a renaming check) certifies it from the text's image. The tests at the end
  check that on each form the rulings give (`Spec.oneValueAx`, `Spec.functionalAxiom`,
  `Spec.noConfusionSelf`, `Spec.noConfusionPair`, `Spec.injectiveAx`, `Spec.injApartAx`,
  `Spec.ctorApartAx`, `Spec.triangleAx`) and on the signature's items.
-/
import KcoreSpec.FaithfulNeg
import KcoreSpec.SpecConv
import KcoreSpec.Rename

set_option autoImplicit false

namespace KCore
namespace ConsEntail

open ML Faithful
open KoreAML (DefOK Inh IsSort)
open KoreAML.Cons (sortP genPat memGuards)

/-! ## The premise patterns -/

/-- G-sort of the sort named `s` (`Sort` ++ `s`, no parameters). -/
def sortConstPat (s : String) : KoreAML.P := (KoreAML.sortConstantItem ⟨"Sort" ++ s, [], false⟩).pat

/-- G-nonempty of the sort named `s`. -/
def nonemptyPat (s : String) : KoreAML.P := (KoreAML.nonemptyItem ⟨"Sort" ++ s, [], false⟩).pat

/-- The parametric arity of `inj{From, To}(From) : To`: `inj α β ⊤_α ⊆ ⊤_β` for sorts `α`, `β`. -/
def injArityPat : KoreAML.P :=
  KoreAML.guarded [KoreAML.sortGuard ⟨1⟩, KoreAML.sortGuard ⟨2⟩]
    (KoreAML.appList (KoreAML.appList (KoreAML.sym (.symbol "inj")) [.evar ⟨1⟩, .evar ⟨2⟩])
      [KoreAML.inhOf (.evar ⟨1⟩)] ⊆⊆ KoreAML.inhOf (.evar ⟨2⟩))

/-- The arity of the generator `g` of `N`: a constructor's declaration `c(s̄) : N`, or the
parametric arity of `inj`. -/
def arityPat (N : String) : KoreAML.Gen → KoreAML.P
  | .ctor c => KoreAML.appList (KoreAML.sym (.symbol c.name)) (c.args.map fun s => KoreAML.inhOf (sortP s)) ⊆⊆
      KoreAML.inhOf (sortP N)
  | .inj _ => injArityPat

/-- The image of the one-value sentence of `g`:
`axiom{R} \exists{R}(Val:N, \equals{N,R}(Val:N, g(K̄)))`, R at 1, Val at 2, `K̄` from 3. -/
def funPrem (N : String) (g : KoreAML.Gen) : KoreAML.P :=
  let x := KoreAML.Cons.xs 2 g.argSorts.length
  KoreAML.conjList (KoreAML.sortGuard ⟨1⟩ :: memGuards x g.argSorts) ⇒
    (KoreAML.sExists ⟨2⟩ (sortP N) (KoreAML.sEquals (sortP N) (.evar ⟨1⟩) (.evar ⟨2⟩) (genPat N g (x.map .evar))) ≡
      KoreAML.inhOf (.evar ⟨1⟩))

/-- The image of the no-confusion sentence of `g`:
`axiom{} \implies{N}(\and{N}(g(X̄), g(Ȳ)), g(\and(X₁,Y₁), …))`, `X̄` from 1, `Ȳ` after. -/
def injPrem (N : String) (g : KoreAML.Gen) : KoreAML.P :=
  let n := g.argSorts.length
  let x := KoreAML.Cons.xs 0 n
  let y := KoreAML.Cons.xs n n
  KoreAML.conjList (memGuards x g.argSorts ++ memGuards y g.argSorts) ⇒
    (KoreAML.sImp (sortP N) (KoreAML.sAnd (genPat N g (x.map .evar)) (genPat N g (y.map .evar)))
        (genPat N g ((x.zip y).map fun p => KoreAML.sAnd (.evar p.1) (.evar p.2))) ≡
      KoreAML.inhOf (sortP N))

/-- The image of the no-confusion sentence of `g` and `g'`: `axiom{} \not{N}(\and{N}(g(X̄), g'(Ȳ)))`. -/
def distPrem (N : String) (g g' : KoreAML.Gen) : KoreAML.P :=
  let n := g.argSorts.length
  let x := KoreAML.Cons.xs 0 n
  let y := KoreAML.Cons.xs n g'.argSorts.length
  KoreAML.conjList (memGuards x g.argSorts ++ memGuards y g'.argSorts) ⇒
    (KoreAML.sNot (sortP N) (KoreAML.sAnd (genPat N g (x.map .evar)) (genPat N g' (y.map .evar))) ≡
      KoreAML.inhOf (sortP N))

/-- `inj{s,t}(φ)`. -/
def injAp (s t : String) (φ : KoreAML.P) : KoreAML.P :=
  KoreAML.appList (KoreAML.sym (.symbol "inj")) [sortP s, sortP t, φ]

/-- The image of the triangle at `A < B < C`:
`axiom{R} \equals{C,R}(inj{B,C}(inj{A,B}(X:A)), inj{A,C}(X:A))`, R at 1, X at 2. -/
def cohPrem (A B C : String) : KoreAML.P :=
  KoreAML.conjList [KoreAML.sortGuard ⟨1⟩, (⟨2⟩ : EVar) ∈∈ KoreAML.inhOf (sortP A)] ⇒
    (KoreAML.sEquals (sortP C) (.evar ⟨1⟩) (injAp B C (injAp A B (.evar ⟨2⟩))) (injAp A C (.evar ⟨2⟩)) ≡
      KoreAML.inhOf (.evar ⟨1⟩))

/-- What the Fun item of `g` reads besides the one-value image: G-ceil-def, G-sort of `N`, the
arity, and an inhabited sort to read the image at: the first argument's sort (G-sort of it), or
for a generator without arguments `N` itself (G-nonempty). -/
def funPremises (N : String) (g : KoreAML.Gen) : List KoreAML.P :=
  [KoreAML.ceilDefItem.pat, sortConstPat N, arityPat N g, funPrem N g] ++
  (match g with
    | .inj A => [sortConstPat A]
    | .ctor _ => []) ++
  (match g.argSorts with
    | [] => [nonemptyPat N]
    | s :: _ => [sortConstPat s])

def injPremises (N : String) (g : KoreAML.Gen) : List KoreAML.P := funPremises N g ++ [injPrem N g]

/-- Dist reads the no-confusion image in either order, and the Fun item of `g` only. -/
def distPremises (N : String) (g g' : KoreAML.Gen) (swap : Bool) : List KoreAML.P :=
  funPremises N g ++ [if swap then distPrem N g' g else distPrem N g g']

def cohPremises (A B C : String) : List KoreAML.P :=
  [KoreAML.ceilDefItem.pat, sortConstPat A, sortConstPat B, sortConstPat C, injArityPat, cohPrem A B C]

/-! ## Shape tests: each premise is the image of the ruled sentence up to renaming -/

section Tests

private def ks (n : String) : Kore.KSort := .ctor ⟨⟨"Sort" ++ n⟩⟩ []
private def img (ax : Kore.Axiom) : KoreAML.P := (KoreAML.trAxiom [] [] ⟨0, "t", ax⟩).pat
private def dC : Spec.SymDecl := ⟨"c", [], [ks "A", ks "B"], ks "N", false, []⟩
private def dD : Spec.SymDecl := ⟨"d", [], [ks "B"], ks "N", false, []⟩
private def d0 : Spec.SymDecl := ⟨"z", [], [], ks "N", false, []⟩
private def gC : KoreAML.Gen := .ctor ⟨"c", ["A", "B"], "N"⟩
private def gD : KoreAML.Gen := .ctor ⟨"d", ["B"], "N"⟩
private def g0 : KoreAML.Gen := .ctor ⟨"z", [], "N"⟩

example : Rename.renEqB (img (Spec.oneValueAx dC)) (funPrem "N" gC) = true := by decide
example : Rename.renEqB (img (Spec.oneValueAx d0)) (funPrem "N" g0) = true := by decide
example : Rename.renEqB (img (Spec.functionalAxiom dC)) (funPrem "N" gC) = true := by decide
/-- The written `[subsort]` one-value sentence of an injection (`KoreAML.subsortAx`). -/
example : (match KoreAML.subsortAx "A" "N" with
      | .axiom ax => Rename.renEqB (img ax) (funPrem "N" (.inj "A"))
      | _ => false) = true := by decide
example : Rename.renEqB (img (Spec.noConfusionSelf dC)) (injPrem "N" gC) = true := by decide
example : Rename.renEqB (img (Spec.noConfusionPair dC dD)) (distPrem "N" gC gD) = true := by decide
example : Rename.renEqB (img (Spec.injectiveAx "inj" (ks "A") (ks "N"))) (injPrem "N" (.inj "A")) = true := by
  decide
example : Rename.renEqB (img (Spec.injApartAx "inj" (ks "A") (ks "B") (ks "N")))
    (distPrem "N" (.inj "A") (.inj "B")) = true := by decide
example : Rename.renEqB (img (Spec.ctorApartAx "inj" dC (ks "B") (ks "N"))) (distPrem "N" gC (.inj "B")) = true := by
  decide
example : Rename.renEqB (img (Spec.triangleAx "inj" (ks "A") (ks "B") (ks "C"))) (cohPrem "A" "B" "C") = true := by
  decide
example : Rename.renEqB (KoreAML.arityItem ⟨"inj", [⟨⟨⟨"From"⟩⟩⟩, ⟨⟨⟨"To"⟩⟩⟩],
    [.var ⟨⟨⟨"From"⟩⟩⟩], .var ⟨⟨⟨"To"⟩⟩⟩, false, []⟩).pat injArityPat = true := by decide
example : Rename.renEqB (KoreAML.arityItem ⟨"c", [], [ks "A", ks "B"], ks "N", false, []⟩).pat (arityPat "N" gC) = true := by
  decide

end Tests

/-! ## The entailments -/

section Entail
variable {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}

omit [Inhabited M] in
/-- A guarded pattern holds where its body holds under its guards. -/
theorem guarded_intro {e : Valuation M} {ws : List KoreAML.P} {φ : KoreAML.P} {m : M}
    (h : (∀ w ∈ ws, w.interpret I e m) → φ.interpret I e m) : (KoreAML.guarded ws φ).interpret I e m := by
  cases ws with
  | nil => exact h (fun w hw => absurd hw List.not_mem_nil)
  | cons w ws =>
    show (KoreAML.conjList (w :: ws) ⇒ φ).interpret I e m
    rw [interpret_impl]
    exact fun hc => h (conjList_mem hc)

/-- Membership guards that hold put their variables' values in their sorts. -/
theorem memGuards_inS (hD : DefOK I) {e : Valuation M} {m : M} : ∀ (vs : List EVar) (ss : List String),
    (∀ w ∈ memGuards vs ss, w.interpret I e m) →
    ∀ (i : Nat) v s, vs[i]? = some v → ss[i]? = some s → InS I s (e.evalEvar v)
  | [], _, _, _, _, _, hv, _ => by simp at hv
  | _ :: _, [], _, _, _, _, _, hs => by simp at hs
  | v :: vs, s :: ss, h, 0, v', s', hv, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv hs
    subst hv; subst hs
    have := h _ (List.mem_map.mpr ⟨(v, s), List.mem_cons_self .., rfl⟩)
    rw [KoreAML.interp_member hD, inS_iff] at this
    exact this
  | v :: vs, s :: ss, h, i + 1, v', s', hv, hs => by
    simp only [List.getElem?_cons_succ] at hv hs
    exact memGuards_inS hD vs ss (fun w hw => h w (by
      simp only [KoreAML.Cons.memGuards, List.zip_cons_cons, List.map_cons, List.mem_cons]
      exact .inr hw)) i v' s' hv hs

theorem inS_of_map {e : Valuation M} {vs : List EVar} {xs : List M} {ss : List String}
    (hx : vs.map e.evalEvar = xs) (hxs : ∀ (i : Nat) x s, xs[i]? = some x → ss[i]? = some s → InS I s x) :
    ∀ (i : Nat) v s, vs[i]? = some v → ss[i]? = some s → InS I s (e.evalEvar v) := by
  intro i v s hv hs
  refine hxs i _ s ?_ hs
  rw [← hx, List.getElem?_map, hv]; rfl

theorem map_inS {e : Valuation M} {vs : List EVar} {ss : List String}
    (h : ∀ (i : Nat) v s, vs[i]? = some v → ss[i]? = some s → InS I s (e.evalEvar v)) :
    ∀ (i : Nat) x s, (vs.map e.evalEvar)[i]? = some x → ss[i]? = some s → InS I s x := by
  intro i x s hx hs
  rw [List.getElem?_map] at hx
  cases hv : vs[i]? with
  | none => rw [hv] at hx; cases hx
  | some v => rw [hv] at hx; cases hx; exact h i v s hv hs

/-- G-sort of `s`: `sortP s` denotes one sort. -/
theorem sortOf (hD : DefOK I) {s : String} (h : I ⊧ᴵ sortConstPat s) :
    ∃ σ, (∀ (e : Valuation M) a, (sortP s).interpret I e a ↔ a = σ) ∧ IsSort I σ := by
  obtain ⟨σ, hσ, hs⟩ := KoreAML.sortConst_of hD h
  exact ⟨σ, fun _ a => hσ a, hs⟩

theorem inS_iff_inh {s : String} {σ : M} (hσ : ∀ (e : Valuation M) a, (sortP s).interpret I e a ↔ a = σ)
    (a : M) : InS I s a ↔ Inh I σ a := KoreAML.interp_inhOf_of (hσ _)

theorem all2_inS : ∀ (ss : List String) (xs : List M), xs.length = ss.length →
    (∀ (i : Nat) x s, xs[i]? = some x → ss[i]? = some s → InS I s x) →
    All2 (fun (φ : KoreAML.P) b => φ.interpret I KoreAML.val0 b) (ss.map fun s => KoreAML.inhOf (sortP s)) xs
  | [], [], _, _ => .nil
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | s :: ss, x :: xs, hl, h => .cons (h 0 x s rfl rfl) (all2_inS ss xs (by simpa using hl)
      (fun i x' s' h1 h2 => h (i + 1) x' s' (by simpa using h1) (by simpa using h2)))

theorem listVal_one (L : List M) (a : M) : (listVal (a :: L)).evalEvar ⟨1⟩ = a := by simp [listVal]
theorem listVal_two (L : List M) (a b : M) : (listVal (a :: b :: L)).evalEvar ⟨2⟩ = b := by simp [listVal]

/-- The parametric arity of `inj`, at an element of `A`. -/
theorem injArity_at (hD : DefOK I) (h : I ⊧ᴵ injArityPat) {A B : String} (hA : I ⊧ᴵ sortConstPat A)
    (hB : I ⊧ᴵ sortConstPat B) {x m : M} (hx : InS I A x) (hm : GS I B (.inj A) [x] m) : InS I B m := by
  obtain ⟨σA, hσA, hsA⟩ := sortOf hD hA
  obtain ⟨σB, hσB, hsB⟩ := sortOf hD hB
  obtain ⟨e, he⟩ : ∃ e : Valuation M, e = listVal [σA, σB] := ⟨_, rfl⟩
  have h1e : ∀ a, (Pattern.evar ⟨1⟩ : KoreAML.P).interpret I e a ↔ a = σA := fun a => by
    rw [KoreAML.interp_evar, he]; simp [listVal]
  have h2e : ∀ a, (Pattern.evar ⟨2⟩ : KoreAML.P).interpret I e a ↔ a = σB := fun a => by
    rw [KoreAML.interp_evar, he]; simp [listVal]
  have h1 := h e m
  unfold injArityPat at h1
  have h2 := KoreAML.interp_guarded h1 (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · unfold KoreAML.sortGuard; rw [KoreAML.interp_member hD, KoreAML.interp_sortsDomain]
      rw [show e.evalEvar ⟨1⟩ = σA from (h1e _).mp rfl]; exact hsA
    · unfold KoreAML.sortGuard; rw [KoreAML.interp_member hD, KoreAML.interp_sortsDomain]
      rw [show e.evalEvar ⟨2⟩ = σB from (h2e _).mp rfl]; exact hsB)
  rw [KoreAML.interp_included hD] at h2
  have h3 := h2 m (by
    rw [interp_appList]
    obtain ⟨a, ha, hm⟩ := hm
    refine ⟨a, ?_, [x], .cons ?_ .nil, hm⟩
    · have e1 := interp_appList_sing (I := I) (e := e) (KoreAML.sym (.symbol "inj")) [.evar ⟨1⟩, .evar ⟨2⟩]
        [σA, σB] (.cons h1e (.cons h2e .nil)) a
      have e2 := interp_appList_sing (I := I) (e := KoreAML.val0) (KoreAML.sym (.symbol "inj"))
        [sortP A, sortP B] [σA, σB] (.cons (hσA _) (.cons (hσB _) .nil)) a
      dsimp only [genHead] at ha
      exact e1.mpr (e2.mp ha)
    · rw [KoreAML.interp_inhOf_of h1e]
      exact (inS_iff_inh hσA x).mp hx)
  rw [KoreAML.interp_inhOf_of h2e] at h3
  exact (inS_iff_inh hσB m).mpr h3

/-- The arity of a generator, at elements of its argument sorts. -/
theorem arity_at (hD : DefOK I) {N : String} {g : KoreAML.Gen} (hN : I ⊧ᴵ sortConstPat N)
    (hA : ∀ A, g = .inj A → I ⊧ᴵ sortConstPat A) (h : I ⊧ᴵ arityPat N g)
    {xs : List M} (hl : xs.length = g.argSorts.length)
    (hxs : ∀ (i : Nat) x s, xs[i]? = some x → g.argSorts[i]? = some s → InS I s x)
    {m : M} (hm : GS I N g xs m) : InS I N m := by
  cases g with
  | ctor c =>
    have h1 := h KoreAML.val0 m
    unfold arityPat at h1
    rw [KoreAML.interp_included hD] at h1
    refine h1 m ?_
    rw [interp_appList]
    obtain ⟨a, ha, hm⟩ := hm
    exact ⟨a, ha, xs, all2_inS c.args xs hl hxs, hm⟩
  | inj A =>
    match xs, hl with
    | [x], _ => exact injArity_at hD h (hA A rfl) hN (hxs 0 x A rfl rfl) hm

/-- **Fun from the one-value image**, read at an inhabited sort `σR`. -/
theorem fun_of_prem (hD : DefOK I) (hc : I ⊧ᴵ KoreAML.ceilDefItem.pat) {N : String} {g : KoreAML.Gen}
    (hN : I ⊧ᴵ sortConstPat N)
    (har : ∀ xs : List M, xs.length = g.argSorts.length →
      (∀ (i : Nat) x s, xs[i]? = some x → g.argSorts[i]? = some s → InS I s x) →
      ∀ m, GS I N g xs m → InS I N m)
    (hp : I ⊧ᴵ funPrem N g) {xs : List M} (hl : xs.length = g.argSorts.length)
    (hxs : ∀ (i : Nat) x s, xs[i]? = some x → g.argSorts[i]? = some s → InS I s x)
    {σR r : M} (hσR : IsSort I σR) (hr : Inh I σR r) :
    ∃ y, InS I N y ∧ ∀ m, GS I N g xs m ↔ m = y := by
  obtain ⟨σN, hσN, hsN⟩ := sortOf hD hN
  obtain ⟨L, hL⟩ : ∃ L : List M, L = σR :: default :: xs := ⟨_, rfl⟩
  have hx : (KoreAML.Cons.xs 2 g.argSorts.length).map (listVal L).evalEvar = xs := by
    rw [listVal_xs L 2 _ (by simp only [hL, List.length_cons, hl]; omega)]; simp [hL, ← hl]
  have h1 := hp (listVal L) r
  unfold funPrem at h1
  dsimp only at h1
  rw [interpret_impl] at h1
  have h2 := h1 (by
    apply KoreAML.interp_conjList
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · unfold KoreAML.sortGuard; rw [KoreAML.interp_member hD, KoreAML.interp_sortsDomain, hL, listVal_one]
      exact hσR
    · exact memGuards_hold hD _ _ (by rw [xs_length]) (inS_of_map hx hxs) w hw r)
  rw [KoreAML.interp_equal hD] at h2
  have h3 := (h2 r).mpr (by
    rw [KoreAML.interp_inhOf_of (σ := σR) (fun a => by rw [KoreAML.interp_evar, hL, listVal_one])]
    exact hr)
  rw [KoreAML.interp_sExists] at h3
  obtain ⟨y, hy1, hy2⟩ := h3
  rw [KoreAML.interp_member hD] at hy1
  simp only [Function.update_same] at hy1
  replace hy1 : InS I N y := (inS_iff _).mp hy1
  rw [KoreAML.interp_sEquals hD hc (σ := σN) (σ' := σR) (hσN _)
    (fun a => by rw [KoreAML.interp_evar]; simp [Function.update, listVal, hL]) hsN hσR] at hy2
  refine ⟨y, hy1, fun m => ?_⟩
  have hb := hy2.2
  constructor
  · intro hm
    have hin : Inh I σN m := (inS_iff_inh hσN m).mp (har xs hl hxs m hm)
    have := (hb m hin)
    rw [KoreAML.interp_evar, interp_genPat_vars] at this
    simp only [Function.update_same] at this
    rw [map_update_xs 2 _ _ _ _ (fun i hi he => by simp only [EVar.mk.injEq] at he; omega), hx] at this
    exact this.mpr hm
  · rintro rfl
    have := (hb m ((inS_iff_inh hσN m).mp hy1))
    rw [KoreAML.interp_evar, interp_genPat_vars] at this
    simp only [Function.update_same] at this
    rw [map_update_xs 2 _ _ _ _ (fun i hi he => by simp only [EVar.mk.injEq] at he; omega), hx] at this
    exact this.mp trivial

/-- Cons-Fun from its semantic content (the converse of `fun_at`). -/
theorem funItem_of (hD : DefOK I) {N : String} {g : KoreAML.Gen}
    (h : ∀ xs : List M, xs.length = g.argSorts.length →
      (∀ (i : Nat) x s, xs[i]? = some x → g.argSorts[i]? = some s → InS I s x) →
      ∃ y, InS I N y ∧ ∀ m, GS I N g xs m ↔ m = y) : I ⊧ᴵ (KoreAML.Cons.funItem N g).pat := by
  intro e m
  unfold KoreAML.Cons.funItem
  dsimp only
  apply guarded_intro
  intro hg
  obtain ⟨y, hy, hgs⟩ := h ((KoreAML.Cons.xs 0 g.argSorts.length).map e.evalEvar) (by simp [xs_length])
    (map_inS (memGuards_inS hD _ _ hg))
  rw [KoreAML.interp_sExists]
  refine ⟨y, ?_, ?_⟩
  · rw [KoreAML.interp_member hD]; simp only [Function.update_same]; rw [inS_iff]; exact hy
  · rw [KoreAML.interp_equal hD]
    intro a
    rw [interp_genPat_vars, KoreAML.interp_evar]
    simp only [Function.update_same]
    rw [map_update_xs 0 _ _ _ _ (fun i hi he => by simp only [EVar.mk.injEq] at he; omega)]
    exact hgs a

/-- **Cons-Fun entailed** by the one-value image, G-ceil-def, G-sort, the arity and an inhabited
sort (`funPremises`). -/
theorem funItem_entailed (hD : DefOK I) {N : String} {g : KoreAML.Gen}
    (h : ∀ φ ∈ funPremises N g, I ⊧ᴵ φ) : I ⊧ᴵ (KoreAML.Cons.funItem N g).pat := by
  have h4 : ∀ φ ∈ [KoreAML.ceilDefItem.pat, sortConstPat N, arityPat N g, funPrem N g], I ⊧ᴵ φ :=
    fun φ hφ => h φ (by unfold funPremises; exact List.mem_append_left _ (List.mem_append_left _ hφ))
  have hc : I ⊧ᴵ KoreAML.ceilDefItem.pat := h4 _ (.head _)
  have hN : I ⊧ᴵ sortConstPat N := h4 _ (.tail _ (.head _))
  have har : I ⊧ᴵ arityPat N g := h4 _ (.tail _ (.tail _ (.head _)))
  have hp : I ⊧ᴵ funPrem N g := h4 _ (.tail _ (.tail _ (.tail _ (.head _))))
  have hA : ∀ A, g = .inj A → I ⊧ᴵ sortConstPat A := fun A hg => h _ (by
    subst hg; unfold funPremises; exact List.mem_append_left _ (List.mem_append_right _ (.head _)))
  refine funItem_of hD fun xs hl hxs => ?_
  have hR : ∃ σ r, IsSort I σ ∧ Inh I σ r := by
    cases hs : g.argSorts with
    | nil =>
      have hne : I ⊧ᴵ nonemptyPat N := h _ (by unfold funPremises; rw [hs]; exact List.mem_append_right _ (.head _))
      obtain ⟨r, hr⟩ := KoreAML.nonempty_of hD hne (e := KoreAML.val0)
      obtain ⟨σ, hσ, hsσ⟩ := sortOf hD hN
      exact ⟨σ, r, hsσ, (inS_iff_inh hσ r).mp hr⟩
    | cons s ss =>
      have hS : I ⊧ᴵ sortConstPat s := h _ (by unfold funPremises; rw [hs]; exact List.mem_append_right _ (.head _))
      obtain ⟨σ, hσ, hsσ⟩ := sortOf hD hS
      rw [hs] at hl hxs
      match xs, hl with
      | x :: _, _ => exact ⟨σ, x, hsσ, (inS_iff_inh hσ x).mp (hxs 0 x s rfl rfl)⟩
  obtain ⟨σ, r, hσ, hr⟩ := hR
  exact fun_of_prem hD hc hN (fun xs hl hxs m hm => arity_at hD hN hA har hl hxs hm) hp hl hxs hσ hr

theorem zip_map_eq {α β : Type} {f : α → β} : ∀ {x y : List α} {a b : α}, (a, b) ∈ x.zip y →
    x.map f = y.map f → f a = f b
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | a' :: x, b' :: y, a, b, h, he => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, List.map_cons, List.cons.injEq] at h he
    rcases h with ⟨rfl, rfl⟩ | h
    · exact he.1
    · exact zip_map_eq h he.2

omit [Inhabited M] in
/-- Arguments `x₁ ∧ y₁, …` that denote elements denote `x̄`, which is `ȳ`. -/
theorem all2_sAnd {e : Valuation M} : ∀ {ix iy : List EVar} {bs : List M}, ix.length = iy.length →
    All2 (fun (φ : KoreAML.P) b => φ.interpret I e b)
      ((ix.zip iy).map fun p => KoreAML.sAnd (.evar p.1) (.evar p.2)) bs →
    ix.map e.evalEvar = bs ∧ iy.map e.evalEvar = bs
  | [], [], _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | x :: ix, y :: iy, bs, hl, h => by
    simp only [List.zip_cons_cons, List.map_cons] at h
    cases h with
    | cons hb hr =>
      rw [KoreAML.interp_sAnd, KoreAML.interp_evar, KoreAML.interp_evar] at hb
      obtain ⟨h1, h2⟩ := all2_sAnd (by simpa using hl) hr
      exact ⟨by simp only [List.map_cons, h1, hb.1], by simp only [List.map_cons, h2, hb.2]⟩

/-- Cons-Inj from its semantic content (the converse of `inj_at`). -/
theorem injItem_of (hD : DefOK I) {N : String} {g : KoreAML.Gen}
    (h : ∀ xs ys : List M, xs.length = g.argSorts.length → ys.length = g.argSorts.length →
      (∀ (i : Nat) x s, xs[i]? = some x → g.argSorts[i]? = some s → InS I s x) →
      (∀ (i : Nat) x s, ys[i]? = some x → g.argSorts[i]? = some s → InS I s x) →
      (∀ m, GS I N g xs m ↔ GS I N g ys m) → xs = ys) : I ⊧ᴵ (KoreAML.Cons.injItem N g).pat := by
  intro e m
  unfold KoreAML.Cons.injItem
  dsimp only
  apply guarded_intro
  intro hg
  rw [interpret_impl]
  intro heq
  rw [KoreAML.interp_equal hD] at heq
  simp only [interp_genPat_vars] at heq
  have hxy := h _ _ (by simp [xs_length]) (by simp [xs_length])
    (map_inS (memGuards_inS hD _ _ fun w hw => hg w (List.mem_append_left _ hw)))
    (map_inS (memGuards_inS hD _ _ fun w hw => hg w (List.mem_append_right _ hw))) heq
  apply KoreAML.interp_conjList
  intro w hw
  obtain ⟨⟨a, b⟩, hp, rfl⟩ := List.mem_map.mp hw
  dsimp only
  rw [KoreAML.interp_equal hD]
  intro c
  rw [KoreAML.interp_evar, KoreAML.interp_evar, zip_map_eq hp hxy]

/-- **Cons-Inj entailed** by the no-confusion image of `g` and the Fun premises of `g`
(`injPremises`): an element both applications build is the one element `g x̄` builds, and the
image puts it in `g(x̄ ∧ ȳ)`, which is empty unless `x̄ = ȳ`. -/
theorem injItem_entailed (hD : DefOK I) {N : String} {g : KoreAML.Gen}
    (h : ∀ φ ∈ injPremises N g, I ⊧ᴵ φ) : I ⊧ᴵ (KoreAML.Cons.injItem N g).pat := by
  have hfun := funItem_entailed hD (fun φ hφ => h φ (List.mem_append_left _ hφ))
  have hp : I ⊧ᴵ injPrem N g := h _ (List.mem_append_right _ (.head _))
  refine injItem_of hD fun xs ys hl hl' hxs hys hgs => ?_
  obtain ⟨y, hy, hy1⟩ := fun_at hD hfun hl hxs
  have hsplit := listVal_split xs ys _ _ hl hl'
  have h1 := hp (listVal (xs ++ ys)) y
  unfold injPrem at h1
  dsimp only at h1
  rw [interpret_impl] at h1
  have h2 := h1 (KoreAML.interp_conjList fun w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · exact memGuards_hold hD _ _ (by rw [xs_length]) (inS_of_map hsplit.1 hxs) w hw y
    · exact memGuards_hold hD _ _ (by rw [xs_length]) (inS_of_map hsplit.2 hys) w hw y)
  rw [KoreAML.interp_equal hD] at h2
  have h3 := (h2 y).mpr ((inS_iff _).mpr hy)
  rw [KoreAML.interp_sImp, KoreAML.interp_sAnd, interp_genPat_vars, interp_genPat_vars, hsplit.1,
    hsplit.2] at h3
  have h4 := h3.2 ⟨(hy1 y).mpr rfl, (hgs y).mp ((hy1 y).mpr rfl)⟩
  rw [genPat_eq, interp_appList] at h4
  obtain ⟨_, _, bs, hbs, _⟩ := h4
  obtain ⟨e1, e2⟩ := all2_sAnd (by rw [xs_length, xs_length]) hbs
  rw [hsplit.1] at e1
  rw [hsplit.2] at e2
  exact e1.trans e2.symm

/-- Cons-Dist from its semantic content (the converse of `dist_at`). -/
theorem distItem_of (hD : DefOK I) {N : String} {g g' : KoreAML.Gen}
    (h : ∀ xs ys : List M, xs.length = g.argSorts.length → ys.length = g'.argSorts.length →
      (∀ (i : Nat) x s, xs[i]? = some x → g.argSorts[i]? = some s → InS I s x) →
      (∀ (i : Nat) x s, ys[i]? = some x → g'.argSorts[i]? = some s → InS I s x) →
      ¬ ∀ m, GS I N g xs m ↔ GS I N g' ys m) : I ⊧ᴵ (KoreAML.Cons.distItem N g g').pat := by
  intro e m
  unfold KoreAML.Cons.distItem
  dsimp only
  apply guarded_intro
  intro hg
  rw [KoreAML.interp_notEqual hD]
  simp only [interp_genPat_vars]
  exact h _ _ (by simp [xs_length]) (by simp [xs_length])
    (map_inS (memGuards_inS hD _ _ fun w hw => hg w (List.mem_append_left _ hw)))
    (map_inS (memGuards_inS hD _ _ fun w hw => hg w (List.mem_append_right _ hw)))

/-- The no-confusion image of `g` and `g'`, read at an element `y` of `N`: the two applications
do not both build `y`. -/
theorem dist_of_prem (hD : DefOK I) {N : String} {g g' : KoreAML.Gen} (hp : I ⊧ᴵ distPrem N g g')
    {xs ys : List M} (hl : xs.length = g.argSorts.length) (hl' : ys.length = g'.argSorts.length)
    (hxs : ∀ (i : Nat) x s, xs[i]? = some x → g.argSorts[i]? = some s → InS I s x)
    (hys : ∀ (i : Nat) x s, ys[i]? = some x → g'.argSorts[i]? = some s → InS I s x)
    {y : M} (hy : InS I N y) : ¬ (GS I N g xs y ∧ GS I N g' ys y) := by
  have hsplit := listVal_split xs ys _ _ hl hl'
  have h1 := hp (listVal (xs ++ ys)) y
  unfold distPrem at h1
  dsimp only at h1
  rw [interpret_impl] at h1
  have h2 := h1 (KoreAML.interp_conjList fun w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · exact memGuards_hold hD _ _ (by rw [xs_length]) (inS_of_map hsplit.1 hxs) w hw y
    · exact memGuards_hold hD _ _ (by rw [xs_length]) (inS_of_map hsplit.2 hys) w hw y)
  rw [KoreAML.interp_equal hD] at h2
  have h3 := (h2 y).mpr ((inS_iff _).mpr hy)
  rw [KoreAML.interp_sNot, KoreAML.interp_sAnd, interp_genPat_vars, interp_genPat_vars, hsplit.1,
    hsplit.2] at h3
  exact h3.1

/-- **Cons-Dist entailed** by the no-confusion image of the pair, in either order, and the Fun
premises of the first generator (`distPremises`): the element `g x̄` builds is not one `g' ȳ`
builds, so the two applications differ. -/
theorem distItem_entailed (hD : DefOK I) {N : String} {g g' : KoreAML.Gen} {swap : Bool}
    (h : ∀ φ ∈ distPremises N g g' swap, I ⊧ᴵ φ) : I ⊧ᴵ (KoreAML.Cons.distItem N g g').pat := by
  have hfun := funItem_entailed hD (fun φ hφ => h φ (List.mem_append_left _ hφ))
  have hp := h _ (List.mem_append_right _ (.head _))
  refine distItem_of hD fun xs ys hl hl' hxs hys => ?_
  obtain ⟨y, hy, hy1⟩ := fun_at hD hfun hl hxs
  have hx : GS I N g xs y := (hy1 y).mpr rfl
  cases swap with
  | false =>
    have hp : I ⊧ᴵ distPrem N g g' := hp
    exact fun hall => dist_of_prem hD hp hl hl' hxs hys hy ⟨hx, (hall y).mp hx⟩
  | true =>
    have hp : I ⊧ᴵ distPrem N g' g := hp
    exact fun hall => dist_of_prem hD hp hl' hl hys hxs hy ⟨(hall y).mp hx, hx⟩

theorem interp_injAp {e : Valuation M} (s t : String) (φ : KoreAML.P) (m : M) :
    (injAp s t φ).interpret I e m ↔ ∃ x, φ.interpret I e x ∧ GS I t (.inj s) [x] m :=
  interp_injApp s t φ m

/-- **Cons-Coh entailed** by the triangle's image, G-ceil-def, G-sort of the three sorts and the
parametric arity of `inj` (`cohPremises`): the image read at `R = A` makes the two sides agree in
`C`, and the arity puts both sides in `C`. -/
theorem cohItem_entailed (hD : DefOK I) {A B C : String} (h : ∀ φ ∈ cohPremises A B C, I ⊧ᴵ φ) :
    I ⊧ᴵ (KoreAML.Cons.cohItem A B C).pat := by
  have hc : I ⊧ᴵ KoreAML.ceilDefItem.pat := h _ (.head _)
  have hA : I ⊧ᴵ sortConstPat A := h _ (.tail _ (.head _))
  have hB : I ⊧ᴵ sortConstPat B := h _ (.tail _ (.tail _ (.head _)))
  have hC : I ⊧ᴵ sortConstPat C := h _ (.tail _ (.tail _ (.tail _ (.head _))))
  have hia : I ⊧ᴵ injArityPat := h _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have hp : I ⊧ᴵ cohPrem A B C := h _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  obtain ⟨σA, hσA, hsA⟩ := sortOf hD hA
  obtain ⟨σC, hσC, hsC⟩ := sortOf hD hC
  intro e m
  unfold KoreAML.Cons.cohItem
  dsimp only
  apply guarded_intro
  intro hg
  have hx : InS I A (e.evalEvar ⟨1⟩) := by
    have := hg _ (.head _)
    rw [KoreAML.interp_member hD, inS_iff] at this
    exact this
  have hL : ∀ (e' : Valuation M) (v : EVar) b, e'.evalEvar v = e.evalEvar ⟨1⟩ →
      ((injAp B C (injAp A B (.evar v))).interpret I e' b ↔
        ∃ x', GS I B (.inj A) [e.evalEvar ⟨1⟩] x' ∧ GS I C (.inj B) [x'] b) := by
    intro e' v b hv
    simp only [interp_injAp, KoreAML.interp_evar, hv, exists_eq_left]
  have hR : ∀ (e' : Valuation M) (v : EVar) b, e'.evalEvar v = e.evalEvar ⟨1⟩ →
      ((injAp A C (.evar v)).interpret I e' b ↔ GS I C (.inj A) [e.evalEvar ⟨1⟩] b) := by
    intro e' v b hv
    simp only [interp_injAp, KoreAML.interp_evar, hv, exists_eq_left]
  obtain ⟨e', he'⟩ : ∃ e' : Valuation M, e' = listVal [σA, e.evalEvar ⟨1⟩] := ⟨_, rfl⟩
  have h1 := hp e' (e.evalEvar ⟨1⟩)
  unfold cohPrem at h1
  rw [interpret_impl] at h1
  have h2 := h1 (KoreAML.interp_conjList fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · unfold KoreAML.sortGuard
      rw [KoreAML.interp_member hD, KoreAML.interp_sortsDomain, he', listVal_one]; exact hsA
    · rw [KoreAML.interp_member hD]; exact (inS_iff _).mpr (by rw [he', listVal_two]; exact hx))
  rw [KoreAML.interp_equal hD] at h2
  have h3 := (h2 (e.evalEvar ⟨1⟩)).mpr (by
    rw [KoreAML.interp_inhOf_of (σ := σA) (fun a => by rw [KoreAML.interp_evar, he', listVal_one])]
    exact (inS_iff_inh hσA _).mp hx)
  rw [KoreAML.interp_sEquals hD hc (σ := σC) (σ' := σA) (hσC _)
    (fun a => by rw [KoreAML.interp_evar, he', listVal_one]) hsC hsA] at h3
  have hv : e'.evalEvar ⟨2⟩ = e.evalEvar ⟨1⟩ := by rw [he', listVal_two]
  rw [KoreAML.interp_equal hD]
  intro b
  refine (hL e ⟨1⟩ b rfl).trans (Iff.trans ?_ (hR e ⟨1⟩ b rfl).symm)
  by_cases hb : Inh I σC b
  · exact (hL e' ⟨2⟩ b hv).symm.trans ((h3.2 b hb).trans (hR e' ⟨2⟩ b hv))
  · constructor
    · rintro ⟨x', h1, h2⟩
      exact absurd ((inS_iff_inh hσC b).mp (injArity_at hD hia hB hC (injArity_at hD hia hA hB hx h1) h2)) hb
    · intro h1
      exact absurd ((inS_iff_inh hσC b).mp (injArity_at hD hia hA hC hx h1)) hb

end Entail

end ConsEntail
end KCore
