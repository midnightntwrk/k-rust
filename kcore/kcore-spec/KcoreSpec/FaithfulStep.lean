/-
  KCore. Step soundness for the first stage, continued: evaluation (L3) and a rule's step (L4).
  The axioms of `Γ` are read at valuations built from a variable table: each variable of the axiom
  gets the element of its value.
-/
import KcoreSpec.FaithfulStage1
import KcoreSpec.OvlLawsFn
import Std.Data.String.ToNat

set_option autoImplicit false

namespace KCore

namespace Faithful

open ML
open KoreAML (DefOK Inh IsSort Closed KGround VarKey VarTable)

/-! ## Valuations from a variable table -/

/-- The valuation that gives the variable at each index of `tbl` the element `val` gives its key. -/
def valOf {M : Type} [Inhabited M] (tbl : VarTable) (val : VarKey → M) : Valuation M :=
  ⟨fun x => match tbl[x.val - 1]? with
    | some k => val k
    | none => default, fun _ _ => False⟩

theorem valOf_ev {M : Type} [Inhabited M] {tbl : VarTable} {val : VarKey → M} {k : VarKey} (h : k ∈ tbl) :
    (valOf tbl val).evalEvar (tbl.ev k) = val k := by
  have hlt := List.idxOf_lt_length_of_mem h
  simp only [valOf, VarTable.ev, VarTable.index, Nat.add_sub_cancel]
  rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]

theorem ev_ne_top {tbl : VarTable} {k : VarKey} : tbl.ev k ≠ KoreAML.topVar := by
  simp [VarTable.ev, VarTable.index, KoreAML.topVar]

/-! ## Canonical names are apart -/

theorem toString_inj {i j : Nat} (h : toString i = toString j) : i = j := Nat.repr_injective h

theorem append_cancel {a b c : String} (h : a ++ b = a ++ c) : b = c := by
  rw [← String.toList_inj, String.toList_append, String.toList_append] at h
  exact String.toList_inj.mp (List.append_cancel_left h)

theorem varName_inj {i j : Nat} (h : "Var" ++ ("V" ++ toString i) = "Var" ++ ("V" ++ toString j)) : i = j :=
  toString_inj (append_cancel (append_cancel h))

theorem xName_inj {i j : Nat} (h : "X" ++ toString i = "X" ++ toString j) : i = j :=
  toString_inj (append_cancel h)

theorem x_ne_var {a b : String} : "X" ++ a ≠ "Var" ++ b := by
  intro h
  have := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at this
  simp at this

/-- The index of the canonical variable a name is, among the first `n`. -/
def varIdx (n : Nat) (name : String) : Option Nat :=
  (List.range n).find? fun i => name == "Var" ++ ("V" ++ toString i)

theorem varIdx_eq {n i : Nat} (h : i < n) : varIdx n ("Var" ++ ("V" ++ toString i)) = some i := by
  unfold varIdx
  rw [List.find?_eq_some_iff_append]
  refine ⟨by simp, (List.range i), (List.range' (i + 1) (n - i - 1)), ?_, ?_⟩
  · rw [List.range_eq_range', List.range_eq_range']
    have : n = i + (1 + (n - i - 1)) := by omega
    conv => lhs; rw [this]
    rw [← List.range'_append, ← List.range'_append]
    simp
  · intro j hj
    have hji : j < i := List.mem_range.mp hj
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    intro he
    exact absurd (varName_inj he) (by omega)

/-- The index of the formal argument a name is, among the first `n`. -/
def xIdx (n : Nat) (name : String) : Option Nat :=
  (List.range n).find? fun i => name == "X" ++ toString i

theorem xIdx_eq {n i : Nat} (h : i < n) : xIdx n ("X" ++ toString i) = some i := by
  unfold xIdx
  rw [List.find?_eq_some_iff_append]
  refine ⟨by simp, (List.range i), (List.range' (i + 1) (n - i - 1)), ?_, ?_⟩
  · rw [List.range_eq_range', List.range_eq_range']
    have : n = i + (1 + (n - i - 1)) := by omega
    conv => lhs; rw [this]
    rw [← List.range'_append, ← List.range'_append]
    simp
  · intro j hj
    have hji : j < i := List.mem_range.mp hj
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    intro he
    exact absurd (xName_inj he) (by omega)

theorem xIdx_var {n : Nat} {b : String} : xIdx n ("Var" ++ b) = none := by
  unfold xIdx
  rw [List.find?_eq_none]
  intro j _ h
  exact x_ne_var (beq_iff_eq.mp h).symm

/-! ## Canonical variables -/

theorem varList_getD : ∀ (ss ns : List String) (i : Nat), i < ss.length → i < ns.length →
    (KoreAML.varList ss ns).getD i default = ⟨ns.getD i default, ss.getD i default⟩
  | [], _, _, h, _ => absurd h (by simp)
  | s :: ss, n :: ns, 0, _, _ => by simp [KoreAML.varList, KoreAML.withPres]
  | s :: ss, n :: ns, i + 1, h1, h2 => by
    have := varList_getD ss ns i (by simpa using h1) (by simpa using h2)
    simpa [KoreAML.varList, KoreAML.withPres] using this
  | _ :: _, [], _, _, h => absurd h (by simp)

theorem varList_length : ∀ (ss ns : List String), (KoreAML.varList ss ns).length = ss.length
  | [], _ => rfl
  | _ :: ss, ns => by
    have := varList_length ss ns.tail
    simp only [KoreAML.varList, KoreAML.withPres, List.map_cons, List.length_cons] at this ⊢
    rw [this]

theorem canonVars_length (c : Semantics) (vars : List Srt) : (canonVars c vars).length = vars.length := by
  simp [canonVars, varList_length]

theorem canonVars_getD (c : Semantics) {vars : List Srt} {i : Nat} (h : i < vars.length) :
    (canonVars c vars).getD i default = ⟨"V" ++ toString i, c.sortName (vars.getD i 0)⟩ := by
  unfold canonVars
  rw [varList_getD _ _ i (by simpa using h) (by simpa [canonNames] using h)]
  simp [canonNames, List.getD_eq_getElem?_getD, List.getElem?_map, h]

/-- The key of the canonical variable `i` of sorts `vars`. -/
def canonKey (c : Semantics) (vars : List Srt) (i : Nat) : VarKey :=
  KoreAML.evarKey ((canonVars c vars).getD i default).kore

theorem canonKey_eq (c : Semantics) {vars : List Srt} {i : Nat} (h : i < vars.length) :
    canonKey c vars i = .evar ("Var" ++ ("V" ++ toString i)) (KoreAML.srt (c.sortName (vars.getD i 0))) := by
  unfold canonKey
  rw [canonVars_getD c h]
  rfl

/-! ## The variables of a translated term -/

theorem symApp_cases (c : Semantics) (f : Sym) (ps : List Kore.Pattern) :
    ∃ h ss, symApp c f ps = .app h ss ps ∧ ∀ s ∈ ss, ∃ C, s = .ctor C [] := by
  obtain ⟨h, xs, -, hw⟩ := symApp_head c f
  refine ⟨_, _, hw ps, fun s hs => ?_⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hs
  exact ⟨_, rfl⟩

mutual
  theorem freeOf_kore (c : Semantics) (vs : List KoreAML.Var) : ∀ (t : Term) {bound : List VarKey} {k : VarKey},
      k ∈ KoreAML.freeOf bound (Term.kore c vs t) → ∃ i ∈ varOccs t, k = KoreAML.evarKey (vs.getD i default).kore
    | .var i, bound, k, h => by
      rw [Term.kore] at h; unfold KoreAML.varAt at h; rw [KoreAML.freeOf] at h
      split at h
      · cases h
      · exact ⟨i, by simp [varOccs], mem_one h⟩
    | .app f ts, bound, k, h => by
      rw [kore_app] at h
      obtain ⟨hd, ss, he, _⟩ := symApp_cases c f (Term.koreList c vs ts)
      rw [he, KoreAML.freeOf] at h
      obtain ⟨i, hi, rfl⟩ := freeOf_koreList c vs ts h
      exact ⟨i, by rw [varOccs]; exact hi, rfl⟩
    | .inj a b t, bound, k, h => by
      rw [Term.kore] at h; unfold KoreAML.injP at h; rw [KoreAML.freeOf, KoreAML.freeOfList, KoreAML.freeOfList] at h
      simp only [List.append_nil] at h
      obtain ⟨i, hi, rfl⟩ := freeOf_kore c vs t h
      exact ⟨i, by rw [varOccs]; exact hi, rfl⟩
    | .as t j, bound, k, h => by
      rw [Term.kore] at h
      rw [KoreAML.freeOf, KoreAML.freeOfList, KoreAML.freeOfList, KoreAML.freeOfList] at h
      simp only [List.append_nil, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨i, hi, rfl⟩ := freeOf_kore c vs t h
        exact ⟨i, by rw [varOccs]; exact List.mem_append_left _ hi, rfl⟩
      · unfold KoreAML.varAt at h; rw [KoreAML.freeOf] at h
        split at h
        · cases h
        · exact ⟨j, by rw [varOccs]; exact List.mem_append_right _ (List.mem_singleton_self _), mem_one h⟩
    | .dv s lit, bound, k, h => by
      rw [Term.kore, KoreAML.freeOf] at h; cases h
  theorem freeOf_koreList (c : Semantics) (vs : List KoreAML.Var) : ∀ (ts : List Term) {bound : List VarKey} {k : VarKey},
      k ∈ KoreAML.freeOfList bound (Term.koreList c vs ts) → ∃ i ∈ varOccsList ts, k = KoreAML.evarKey (vs.getD i default).kore
    | [], bound, k, h => by rw [Term.koreList, KoreAML.freeOfList] at h; cases h
    | t :: ts, bound, k, h => by
      rw [Term.koreList, KoreAML.freeOfList] at h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨i, hi, rfl⟩ := freeOf_kore c vs t h
        exact ⟨i, by rw [varOccsList]; exact List.mem_append_left _ hi, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := freeOf_koreList c vs ts h
        exact ⟨i, by rw [varOccsList]; exact List.mem_append_right _ hi, rfl⟩
end

mutual
  theorem varsOf_kore (c : Semantics) (vs : List KoreAML.Var) : ∀ (t : Term) {i : Nat}, i ∈ varOccs t →
      KoreAML.evarKey (vs.getD i default).kore ∈ KoreAML.varsOf (Term.kore c vs t)
    | .var j, i, h => by
      rw [varOccs] at h
      rw [mem_one h, Term.kore]; unfold KoreAML.varAt; rw [KoreAML.varsOf]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    | .app f ts, i, h => by
      rw [varOccs] at h
      rw [kore_app]
      obtain ⟨hd, ss, he, _⟩ := symApp_cases c f (Term.koreList c vs ts)
      rw [he, KoreAML.varsOf]
      exact List.mem_append_right _ (varsOf_koreList c vs ts h)
    | .inj a b t, i, h => by
      rw [varOccs] at h
      rw [Term.kore]; unfold KoreAML.injP; rw [KoreAML.varsOf, KoreAML.varsOfList, KoreAML.varsOfList]
      exact List.mem_append_right _ (List.mem_append_left _ (varsOf_kore c vs t h))
    | .as t j, i, h => by
      rw [varOccs] at h
      rw [Term.kore, KoreAML.varsOf, KoreAML.varsOfList, KoreAML.varsOfList, KoreAML.varsOfList]
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_right _ (List.mem_append_left _ (varsOf_kore c vs t h))
      · rw [mem_one h]
        unfold KoreAML.varAt; rw [KoreAML.varsOf]
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_singleton_self _))))
    | .dv s lit, i, h => by rw [varOccs] at h; cases h
  theorem varsOf_koreList (c : Semantics) (vs : List KoreAML.Var) : ∀ (ts : List Term) {i : Nat}, i ∈ varOccsList ts →
      KoreAML.evarKey (vs.getD i default).kore ∈ KoreAML.varsOfList (Term.koreList c vs ts)
    | [], i, h => by rw [varOccsList] at h; cases h
    | t :: ts, i, h => by
      rw [varOccsList] at h
      rw [Term.koreList, KoreAML.varsOfList]
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (varsOf_kore c vs t h)
      · exact List.mem_append_right _ (varsOf_koreList c vs ts h)
end

mutual
  theorem varOccs_lt {x : TermCtx} {vars : List Srt} : ∀ (t : Term) {s : Srt}, sortOfTerm x vars t = some s →
      ∀ i ∈ varOccs t, i < vars.length
    | .var j, s, h, i, hi => by
      rw [varOccs] at hi; rw [mem_one hi]
      exact (List.getElem?_eq_some_iff.mp (sortOfTerm_var.mp h)).1
    | .app f ts, s, h, i, hi => by
      rw [varOccs] at hi
      obtain ⟨k, _, hk, _⟩ := sortOfTerm_app.mp h
      exact varOccsList_lt ts hk i hi
    | .inj a b t, s, h, i, hi => by
      rw [varOccs] at hi
      obtain ⟨_, h', _⟩ := sortOfTerm_inj.mp h
      exact varOccs_lt t h' i hi
    | .as t j, s, h, i, hi => by
      rw [varOccs] at hi
      obtain ⟨hv, h'⟩ := Exec.sortOfTerm_as h
      rcases List.mem_append.mp hi with hi | hi
      · exact varOccs_lt t h' i hi
      · rw [mem_one hi]; exact (List.getElem?_eq_some_iff.mp hv).1
    | .dv s' lit, s, h, i, hi => by rw [varOccs] at hi; cases hi
  theorem varOccsList_lt {x : TermCtx} {vars : List Srt} : ∀ (ts : List Term) {ss : List Srt},
      sortsOfTerms x vars ts = some ss → ∀ i ∈ varOccsList ts, i < vars.length
    | [], ss, h, i, hi => by rw [varOccsList] at hi; cases hi
    | t :: ts, ss, h, i, hi => by
      rw [varOccsList] at hi
      obtain ⟨s, ss', h1, h2, _⟩ := sortsOfTerms_cons.mp h
      rcases List.mem_append.mp hi with hi | hi
      · exact varOccs_lt t h1 i hi
      · exact varOccsList_lt ts h2 i hi
end

/-! ## The first stage -/

/-- `f` may be called in the first stage: if it is a function of the definition, its clauses have
no competitor (no clause of a smaller priority, `lowerClauses`) and it has a defined result at every
argument list of its sorts. -/
def Callable (c : Semantics) (f : Sym) : Prop :=
  ∀ fn, c.lookupFn f = some fn → (∀ cl ∈ fn.clauses, lowerClauses fn cl = []) ∧
    ∀ vs, c.sortsOf vs = some fn.args → ∃ v, Eval c f vs (some v)

/-- `P` holds of every function an application of `f` may call: of `f`, and of each function among
the symbols `f` overloads where `f` is an overloading symbol (at arguments such a function covers,
the application has that function's value, `EvalTerm.ovlFn`). -/
def CallsAll (c : Semantics) (P : Sym → Prop) (f : Sym) : Prop :=
  P f ∧ ∀ o, c.lookupOvl f = some o → ∀ kg ∈ c.ovlOver o, c.ovlByFn kg = true → P kg.name

/-- **The first stage's restrictions.** No rule has a rule of a smaller priority to compete
with; every rule's left-hand side and every clause's patterns are plain (constructors,
injections, aliases, variables and domain values: no map or collection pattern symbol); and every
symbol a rule's or a clause's right-hand side, `requires` or `ensures` applies is `Callable`, and
so is each function among the symbols it overloads (`CallsAll`): every function it reaches is total
and has ordinary clauses only. -/
def Stage1 (c : Semantics) : Prop :=
  (∀ r ∈ c.rules, ∀ r' ∈ c.rules, ¬ r'.prio < r.prio) ∧
  (∀ r ∈ c.rules, plainPat c r.lhs = true ∧
    ∀ f ∈ Term.heads r.rhs ++ (r.req.map Term.heads).getD [] ++ (r.ens.map Term.heads).getD [],
      CallsAll c (Callable c) f) ∧
  (∀ fn ∈ c.allFns, ∀ cl ∈ fn.clauses, plainPats c cl.pats = true ∧
    ∀ f ∈ Term.heads cl.rhs ++ (cl.req.map Term.heads).getD [] ++ (cl.ens.map Term.heads).getD [],
      CallsAll c (Callable c) f)

section
variable {c : Semantics} {M : Type} {I : Interpretation KoreAML.Sym M}

/-- The set a result denotes: its value's element, or nothing where it is undefined. -/
def Res (c : Semantics) (I : Interpretation KoreAML.Sym M) (e : Valuation M) : Option GroundTerm → M → Prop
  | some v, m => (den c v).interpret I e m
  | none, _ => False

theorem Res_closed (r : Option GroundTerm) (e e' : Valuation M) (m : M) : Res c I e r m ↔ Res c I e' r m := by
  cases r with
  | none => exact Iff.rfl
  | some v => exact (den_closed c v).interp e e' m

/-- The element a value denotes. -/
noncomputable def elemOf [Inhabited M] (c : Semantics) (I : Interpretation KoreAML.Sym M) (v : GroundTerm) : M :=
  Classical.epsilon fun a => ∀ m, (den c v).interpret I ⟨fun _ => default, fun _ _ => False⟩ m ↔ m = a

theorem elemOf_spec [Inhabited M] {T : Premises KoreAML.Sym} [SndIn c T] (hI : I ⊧ᴵP T) {v : GroundTerm}
    {s : Srt} (h : c.sortOf v = some s) (e : Valuation M) :
    (∀ m, (den c v).interpret I e m ↔ m = elemOf c I v) ∧
      (KoreAML.inhOf (sortP (c.sortName s))).interpret I e (elemOf c I v) := by
  obtain ⟨a, ha, has⟩ := den_single hI h ⟨fun _ => default, fun _ _ => False⟩
  have hs := Classical.epsilon_spec (p := fun a => ∀ m, (den c v).interpret I ⟨fun _ => default, fun _ _ => False⟩ m ↔ m = a) ⟨a, ha⟩
  have heq : elemOf c I v = a := ((ha _).mp ((hs _).mpr rfl))
  refine ⟨fun m => ?_, ?_⟩
  · rw [(den_closed c v).interp e ⟨fun _ => default, fun _ _ => False⟩ m, heq]; exact ha m
  · rw [heq]; exact (((Closed.sym _).app (Closed.sym _)).interp _ _ a).mp has

/-- **The model-level guard at `ws`**: in I, the exclusion of every clause of `fn` is empty at a
valuation that gives each formal argument `Xⱼ` the element of `wsⱼ` and `R` a sort, for any table
holding the keys `ExclEmptyCl` asks. What a reading of `Eval.rest` in a model supplies (`rest_den`),
and what the guarded fallback equation's premise needs beside the arguments (`fallbackEquation`, Faithful.lean). -/
def RestGuard [Inhabited M] (c : Semantics) (I : Interpretation KoreAML.Sym M) (fn : Fn) (ws : List GroundTerm) : Prop :=
  ∀ cl ∈ fn.clauses, ∀ {tbl : VarTable},
    (∀ i < cl.vars.length, i ∈ cl.leftVars → canonKey c cl.vars i ∈ tbl) →
    (cl.pre.isTop = false →
      ∀ k ∈ KoreAML.varsOf (Cond.kore c (canonVars c cl.vars) KoreAML.R cl.pre), k ∈ tbl) →
    (∀ (j : Nat) s, fn.args[j]? = some s → VarKey.evar ("X" ++ toString j) (KoreAML.srt (c.sortName s)) ∈ tbl) →
    VarKey.sortVar "R" ∈ tbl →
    ∀ {e : Valuation M}, (∀ (j : Nat) w s, ws[j]? = some w → fn.args[j]? = some s →
      e.evalEvar (tbl.ev (.evar ("X" ++ toString j) (KoreAML.srt (c.sortName s)))) = elemOf c I w) →
    ∀ {σR : M}, e.evalEvar (tbl.ev (.sortVar "R")) = σR → IsSort I σR →
    ∀ m, ¬ (KoreAML.tr ⟨tbl, []⟩ (exclusion c fn cl (canonClausePres cl))).interpret I e m

/-- A function without clauses is guarded everywhere. -/
theorem restGuard_nil [Inhabited M] {fn : Fn} {ws : List GroundTerm} (h : fn.clauses = []) : RestGuard c I fn ws :=
  fun cl hcl => by rw [h] at hcl; cases hcl

/-- **The guard wherever a function reaches its rest**: at every function of c and values of its
argument sorts where every clause fails (`Eval.rest`), `RestGuard`. What the first stage's
evaluation lemmas (`eval_den`) take of the model. -/
def RestGuards [Inhabited M] (c : Semantics) (I : Interpretation KoreAML.Sym M) : Prop :=
  ∀ fn ∈ c.allFns, ∀ ws, c.sortsOf ws = some fn.args → (∀ cl ∈ fn.clauses, Fails c ws cl) → RestGuard c I fn ws

/-- The head `h` applied to the sorts `SortX` of `xs`, left-nested: the translation of the head of an
application of `h` at the sort arguments `xs` (`tr_instApp`). -/
def instHeadP (h : String) (xs : List String) : KoreAML.P :=
  xs.foldl (fun a x => a ⬝ KoreAML.sym (.sort ("Sort" ++ x))) (KoreAML.sym (.symbol h))

/-- The head `symApp` applies, as the translation writes it: the head and the sorts the decoder
reads from the symbol's name (`instDecode?`, `instHeadP`), or the name at no sort. -/
def symHead (c : Semantics) (f : Sym) : KoreAML.P :=
  match instDecode? (c.symName f) with
  | some (h, xs) => instHeadP h xs
  | none => KoreAML.sym (.symbol (c.symName f))

theorem instHeadP_nil (h : String) : instHeadP h [] = KoreAML.sym (.symbol h) := rfl

/-- `instHeadP h xs` is the head `h` applied to the sorts of `xs`, one after the other. -/
theorem instHeadP_appList_irs (h : String) (xs : List String) :
    instHeadP h xs = KoreAML.appList (KoreAML.sym (.symbol h)) (xs.map sortP) := by
  unfold instHeadP
  suffices ∀ (a : KoreAML.P), xs.foldl (fun a x => a ⬝ KoreAML.sym (.sort ("Sort" ++ x))) a =
      KoreAML.appList a (xs.map sortP) from this _
  induction xs with
  | nil => intro a; rfl
  | cons x xs ih => intro a; exact ih _

theorem instHeadP_closed (h : String) (xs : List String) : Closed (instHeadP h xs) := by
  unfold instHeadP
  suffices ∀ (a : KoreAML.P), Closed a →
      Closed (xs.foldl (fun a x => a ⬝ KoreAML.sym (.sort ("Sort" ++ x))) a) from this _ (Closed.sym _)
  induction xs with
  | nil => intro a ha; exact ha
  | cons x xs ih => intro a ha; exact ih _ (ha.app (Closed.sym _))

/-- The sort arguments `xs.map srt` translated onto a head are `instHeadP`'s fold. -/
theorem trSortApp_srts_iha (t : VarTable) : ∀ (acc : KoreAML.P) (xs : List String),
    KoreAML.trSortApp t acc (xs.map KoreAML.srt) =
      xs.foldl (fun a x => a ⬝ KoreAML.sym (.sort ("Sort" ++ x))) acc
  | acc, [] => by simp [KoreAML.trSortApp]
  | acc, x :: xs => by
    rw [List.map_cons, KoreAML.trSortApp, KoreAML.srt, KoreAML.trSort_const, List.foldl_cons]
    exact trSortApp_srts_iha t _ xs

/-- The translation of an application of `h` at the sorts `xs`: its arguments applied to `instHeadP h xs`. -/
theorem tr_instApp {t : VarTable} (h : String) (xs : List String) (ps : List Kore.Pattern) :
    KoreAML.tr ⟨t, []⟩ (.app ⟨⟨h⟩⟩ (xs.map KoreAML.srt) ps) = KoreAML.trArgs ⟨t, []⟩ (instHeadP h xs) ps := by
  rw [KoreAML.tr]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [trSortApp_srts_iha]; rfl

/-- `symHead` is the head `symApp` writes, at its sorts. -/
theorem symHead_of_symApp {f : Sym} {h : String} {xs : List String}
    (hw : ∀ ps, symApp c f ps = .app ⟨⟨h⟩⟩ (xs.map KoreAML.srt) ps) : symHead c f = instHeadP h xs := by
  unfold symHead
  cases hX : instDecode? (c.symName f) with
  | some p =>
    obtain ⟨h', xs'⟩ := p
    obtain ⟨rfl, rfl⟩ := symApp_writes_eq_iha hw (h' := h') (xs' := xs') (fun ps => symApp_inst hX)
    rfl
  | none =>
    obtain ⟨rfl, rfl⟩ := symApp_writes_eq_iha hw (h' := c.symName f) (xs' := [])
      (fun ps => symApp_noInst hX)
    rfl

/-- A symbol `symApp` writes at its name, at no sort, has its name as head. -/
theorem symHead_plain_irs {f : Sym} (hw : ∀ ps, symApp c f ps = .app ⟨⟨c.symName f⟩⟩ [] ps) :
    symHead c f = KoreAML.sym (.symbol (c.symName f)) :=
  symHead_of_symApp (xs := []) hw

/-- A symbol whose name the decoder reads as no instance has its name as head. -/
theorem symHead_noInst {f : Sym} (h : instDecode? (c.symName f) = none) :
    symHead c f = KoreAML.sym (.symbol (c.symName f)) := by
  unfold symHead; rw [h]

theorem symHead_closed (f : Sym) : Closed (symHead c f) := by
  obtain ⟨h, xs, -, hw⟩ := symApp_head c f
  rw [symHead_of_symApp hw]; exact instHeadP_closed h xs

theorem tr_symApp {t : VarTable} (f : Sym) (ps : List Kore.Pattern) :
    KoreAML.tr ⟨t, []⟩ (symApp c f ps) = KoreAML.trArgs ⟨t, []⟩ (symHead c f) ps := by
  obtain ⟨h, xs, -, hw⟩ := symApp_head c f
  rw [hw, symHead_of_symApp hw, tr_instApp]

/-- The arity item of `k` is the inclusion at the head `symApp` writes for `k.name`, at its sorts. -/
theorem symArityItem_of_symApp {k : CtorSig} {h : String} {xs : List String}
    (hw : ∀ ps, symApp c k.name ps = .app ⟨⟨h⟩⟩ (xs.map KoreAML.srt) ps) :
    (symArityItem c k).pat = (KoreAML.appList (instHeadP h xs)
        (k.args.map fun s => KoreAML.inhOf (sortP (c.sortName s))) ⊆⊆
      KoreAML.inhOf (sortP (c.sortName k.result))) := by
  unfold symArityItem
  cases hX : instDecode? (c.symName k.name) with
  | some p =>
    obtain ⟨h', xs'⟩ := p
    obtain ⟨rfl, rfl⟩ := symApp_writes_eq_iha hw (h' := h') (xs' := xs') (fun ps => symApp_inst hX)
    rfl
  | none =>
    obtain ⟨rfl, rfl⟩ := symApp_writes_eq_iha hw (h' := c.symName k.name) (xs' := [])
      (fun ps => symApp_noInst hX)
    simp only [KoreAML.arityItem, KoreAML.guarded, List.map_nil, KoreAML.appList, List.map_map]
    simp [Function.comp_def, srtOf, KoreAML.srt, KoreAML.trSort_const, sortP, instHeadP]

/-- The arity item of a symbol `symApp` writes at its name, at no sort. -/
theorem symArityItem_plain_irs {k : CtorSig}
    (hw : ∀ ps, symApp c k.name ps = .app ⟨⟨c.symName k.name⟩⟩ [] ps) :
    (symArityItem c k).pat = (KoreAML.appList (KoreAML.sym (.symbol (c.symName k.name)))
        (k.args.map fun s => KoreAML.inhOf (sortP (c.sortName s))) ⊆⊆
      KoreAML.inhOf (sortP (c.sortName k.result))) :=
  symArityItem_of_symApp (xs := []) hw

theorem trArgs_empty {ctx : KoreAML.Ctx} {acc : KoreAML.P} {e : Valuation M} (h : ∀ m, ¬ acc.interpret I e m) :
    ∀ (ps : List Kore.Pattern) m, ¬ (KoreAML.trArgs ctx acc ps).interpret I e m
  | [] => by rw [KoreAML.trArgs_nil]; exact h
  | p :: ps => by
    rw [KoreAML.trArgs_cons]
    exact trArgs_empty (fun m hm => by
      obtain ⟨a, _, ha, _, _⟩ := KoreAML.interp_app.mp hm
      exact h a ha) ps

theorem sig_sortConst {s : Srt} (hs : s < nRegSorts + c.sortNames.length) :
    KoreAML.sortConstantItem (sortDeclOf c s) ∈ sigItems c := by
  unfold sigItems
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  exact List.mem_append_right _ (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩)

theorem sig_arity {k : CtorSig} (hk : k ∈ kernelSyms c) : symArityItem c k ∈ sigItems c := by
  unfold sigItems
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  exact List.mem_map.mpr ⟨k, hk, rfl⟩

theorem sig_ceilDef : KoreAML.ceilDefItem ∈ sigItems c := by
  unfold sigItems
  exact List.mem_append_right _ (by simp)

/-- A numbered sort denotes one sort. -/
theorem sortSing [Inhabited M] {T : Premises KoreAML.Sym} [SndIn c T] (hI : I ⊧ᴵP T) {s : Srt} (hs : s < nRegSorts + c.sortNames.length) :
    ∃ σ, (∀ a, I.evalSymb (.sort ("Sort" ++ c.sortName s)) a ↔ a = σ) ∧ IsSort I σ :=
  KoreAML.sortConst_of (defOK hI) (sat_sigItem hI (sig_sortConst hs))

theorem call_congr {tbl : VarTable} {e0 e' : Valuation M} :
    ∀ (ss : List String) (ws : List GroundTerm) (j : Nat) (acc acc' : KoreAML.P), ws.length = ss.length →
      (∀ k s w, ss[k]? = some s → ws[k]? = some w → ∀ m, (den c w).interpret I e0 m ↔
        m = e'.evalEvar (tbl.ev (.evar ("X" ++ toString (j + k)) (KoreAML.srt s)))) →
      (∀ m, acc.interpret I e0 m ↔ acc'.interpret I e' m) →
      ∀ m, (KoreAML.trArgs ⟨[], []⟩ acc (GroundTerm.koreList c ws)).interpret I e0 m ↔
        (KoreAML.trArgs ⟨tbl, []⟩ acc' (KoreAML.vars (KoreAML.numbered "X" j ss))).interpret I e' m
  | [], [], _, _, _, _, _, hacc, m => by
    rw [GroundTerm.koreList]
    simp only [KoreAML.numbered, KoreAML.vars, List.map_nil, KoreAML.trArgs_nil]
    exact hacc m
  | s :: ss, w :: ws, j, acc, acc', hl, hk, hacc, m => by
    rw [GroundTerm.koreList]
    simp only [KoreAML.numbered, KoreAML.vars, List.map_cons, Function.comp, KoreAML.trArgs_cons]
    refine call_congr ss ws (j + 1) _ _ (by simpa using hl) (fun k s' w' h1 h2 m => ?_)
      (KoreAML.interp_app_congr hacc (fun m => ?_)) m
    · have := hk (k + 1) s' w' (by simpa using h1) (by simpa using h2) m
      rw [this, show j + (k + 1) = j + 1 + k by omega]
    · have := hk 0 s w rfl rfl m
      rw [Nat.add_zero] at this
      show (den c w).interpret I e0 m ↔ _
      rw [this, KoreAML.tr]; exact Iff.rfl
  | [], _ :: _, _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _, _ => by simp at hl

theorem call_arity {tbl : VarTable} {e' : Valuation M} :
    ∀ (ss : List String) (j : Nat) (acc acc' : KoreAML.P) (m : M),
      (KoreAML.trArgs ⟨tbl, []⟩ acc (KoreAML.vars (KoreAML.numbered "X" j ss))).interpret I e' m →
      (∀ k s, ss[k]? = some s → (KoreAML.inhOf (KoreAML.Cons.sortP s)).interpret I e'
        (e'.evalEvar (tbl.ev (.evar ("X" ++ toString (j + k)) (KoreAML.srt s))))) →
      (∀ m, acc.interpret I e' m → acc'.interpret I e' m) →
      (KoreAML.appList acc' (ss.map fun s => KoreAML.inhOf (KoreAML.trSort [] (KoreAML.srt s)))).interpret I e' m
  | [], _, _, _, m, h, _, hacc => by
    simp only [KoreAML.numbered, KoreAML.vars, List.map_nil, KoreAML.trArgs_nil] at h
    exact hacc m h
  | s :: ss, j, acc, acc', m, h, hk, hacc => by
    simp only [KoreAML.numbered, KoreAML.vars, List.map_cons, Function.comp, KoreAML.trArgs_cons] at h
    simp only [List.map_cons, KoreAML.appList]
    refine call_arity ss (j + 1) _ _ m h (fun k s' h1 => ?_) (fun m hm => ?_)
    · have := hk (k + 1) s' (by simpa using h1)
      rwa [show j + (k + 1) = j + 1 + k by omega] at this
    · obtain ⟨a, b, ha, hb, happ⟩ := KoreAML.interp_app.mp hm
      rw [KoreAML.tr] at hb
      have hb' : b = e'.evalEvar (tbl.ev (.evar ("X" ++ toString j) (KoreAML.srt s))) := hb
      have := hk 0 s rfl
      rw [Nat.add_zero, ← hb'] at this
      exact KoreAML.interp_app.mpr ⟨a, b, hacc a ha, by unfold KoreAML.srt; rw [KoreAML.trSort_const]; exact this, happ⟩

/-! ## Symbols looked up in a right-hand side's context -/

theorem rhs_lookup_ctor {L : List CtorSig} {f : Sym} {k k0 : CtorSig} (h0 : lookupSig c.ctorSigs f = some k0)
    (h : lookupSig (c.rhsCtx L).heads f = some k) : k = k0 := by
  simp only [Semantics.rhsCtx, List.append_assoc] at h
  rw [lookupSig_append_of_some h0] at h
  exact (Option.some.inj h).symm

theorem rhs_lookup_hook {L : List CtorSig} {f : Sym} {k : CtorSig} (hc : c.isCtor f = false) (hh : isHook f = true)
    (h : lookupSig (c.rhsCtx L).heads f = some k) : k ∈ hookSigs ∧ k.name = f := by
  have hnc : lookupSig c.ctorSigs f = none :=
    Option.not_isSome_iff_eq_none.mp (by simpa [Semantics.isCtor] using hc)
  obtain ⟨k₀, hk₀⟩ := lookupSig_hookSigs_of_isHook hh
  simp only [Semantics.rhsCtx, List.append_assoc] at h
  rw [lookupSig_append_of_none hnc, lookupSig_append_of_some hk₀] at h
  cases h
  exact lookupSig_spec hk₀

theorem rhs_lookup_param {L : List CtorSig} {f : Sym} {k : CtorSig} (hc : c.isCtor f = false) (hh : isHook f = false)
    (hp : c.isParam f = true) (h : lookupSig (c.rhsCtx L).heads f = some k) :
    ∃ kp ∈ c.params, kp.sig = k ∧ kp.sig.name = f := by
  have hnc : lookupSig c.ctorSigs f = none :=
    Option.not_isSome_iff_eq_none.mp (by simpa [Semantics.isCtor] using hc)
  obtain ⟨kp, hkp⟩ := Option.isSome_iff_exists.mp (by simpa [Semantics.isParam] using hp)
  simp only [Semantics.rhsCtx, List.append_assoc] at h
  rw [lookupSig_append_of_none hnc, lookupSig_append_of_none (lookupSig_hookSigs_of_not_isHook hh),
    lookupSig_append_of_some (l' := c.sortPreds.map Fn.sig ++ (L ++ c.ovlSigs)) (k := kp.sig)
      (by rw [c.lookupSig_params, hkp]; rfl)] at h
  cases h
  rw [Semantics.lookupParam_eq] at hkp
  exact ⟨kp, List.mem_of_find?_eq_some hkp, rfl, by simpa using List.find?_some hkp⟩

theorem rhs_lookup_call (hc0 : SortCtx c) {L : List CtorSig} (hL : HeadsOK c L) {f : Sym} {k : CtorSig}
    (hc : c.isCtor f = false) (hh : isHook f = false) (hp : c.isParam f = false) (hfn0 : c.lookupFn f ≠ none)
    (h : lookupSig (c.rhsCtx L).heads f = some k) :
    ∃ fn ∈ c.allFns, fn.sig = k ∧ c.lookupFn f = some fn := by
  have hnc : lookupSig c.ctorSigs f = none :=
    Option.not_isSome_iff_eq_none.mp (by simpa [Semantics.isCtor] using hc)
  simp only [Semantics.rhsCtx, List.append_assoc] at h
  rw [lookupSig_append_of_none hnc, lookupSig_append_of_none (lookupSig_hookSigs_of_not_isHook hh),
    lookupSig_append_of_none (c.lookupSig_params_of_not hp)] at h
  obtain ⟨fn0, hfn0'⟩ := Option.ne_none_iff_exists'.mp hfn0
  obtain ⟨hkL, hkn⟩ := lookupSig_spec (rhs_lookup_fn hc0 hfn0' h)
  obtain ⟨fn, hfn, rfl⟩ := headsOK_preds hL k hkL
  refine ⟨fn, hfn, rfl, ?_⟩
  rw [← hkn, Semantics.lookupFn_eq]; exact find?_label hc0.nodupFns hfn

theorem trSort_R {tbl : VarTable} : KoreAML.trSort tbl KoreAML.R = .evar (tbl.ev (.sortVar "R")) := rfl

theorem trSort_srt {tbl : VarTable} (n : String) : KoreAML.trSort tbl (KoreAML.srt n) = KoreAML.sym (.sort ("Sort" ++ n)) := by
  unfold KoreAML.srt; rw [KoreAML.trSort_const]

/-- The head `symApp` applies denotes the same under every valuation. -/
theorem symHead_congr {e e' : Valuation M} (f : Sym) (m : M) :
    (symHead c f).interpret I e m ↔ (symHead c f).interpret I e' m :=
  (symHead_closed f).interp e e' m

/-- **A symbol's arity at the head `symApp` applies**: the head applied to elements of the argument
sorts gives elements of the result sort only (`symArityItem`, whichever head the symbol's name
gives it). -/
theorem symArity_at [Inhabited M] {T : Premises KoreAML.Sym} [SndIn c T] (hI : I ⊧ᴵP T) {k : CtorSig} (hk : k ∈ kernelSyms c) (e : Valuation M)
    (a : M)
    (ha : (KoreAML.appList (symHead c k.name)
      ((k.args.map c.sortName).map fun s => KoreAML.inhOf (KoreAML.trSort [] (KoreAML.srt s)))).interpret I e a) :
    (KoreAML.inhOf (KoreAML.sym (.sort ("Sort" ++ c.sortName k.result)))).interpret I e a := by
  have hit := sat_sigItem hI (sig_arity hk)
  obtain ⟨h, xs, -, hw⟩ := symApp_head c k.name
  rw [symArityItem_of_symApp hw] at hit
  rw [symHead_of_symApp hw] at ha
  simp only [List.map_map, Function.comp_def, trSort_srt] at ha
  exact (KoreAML.interp_included (defOK hI)).mp (hit e default) a ha

/-- The free variables of an application `symApp` writes are its arguments'. -/
theorem freeOf_symApp (b : List VarKey) (f : Sym) (ps : List Kore.Pattern) :
    KoreAML.freeOf b (symApp c f ps) = KoreAML.freeOfList b ps := by
  obtain ⟨h, xs, -, hw⟩ := symApp_head c f
  rw [hw, KoreAML.freeOf]

/-- A function that covers an overloading symbol at some arguments is written at its name, at no
sort (`NamesNumbered`: it is one of the symbols an overloading symbol overloads). -/
theorem namesNumbered_cover (hnn : NamesNumbered c) {f : Sym} {o : OvlSig} {ws : List GroundTerm} {kg : CtorSig}
    (hlo : c.lookupOvl f = some o) (hcov : c.fnCover f ws = some kg) :
    ∀ ps, symApp c kg.name ps = .app ⟨⟨c.symName kg.name⟩⟩ [] ps := by
  obtain ⟨o', ho', hkg, -, -⟩ := OvlLaws.fnCover_some_parts hcov
  rw [hlo] at ho'; cases ho'
  obtain ⟨-, i, hi, he, -⟩ := OvlLaws.lookupOvl_spec hlo
  exact namesNumbered_over_writes_irs hnn (he ▸ List.getElem_mem hi) (OvlLaws.mem_ovlOver hkg)

theorem isFree_R {tbl : VarTable} : (KoreAML.trSort tbl KoreAML.R).isFreeEvar KoreAML.topVar = false := by
  rw [trSort_R]
  simp only [Pattern.isFreeEvar]
  have := (ev_ne_top (tbl := tbl) (k := .sortVar "R")).symm
  simp [this]

theorem tr_and2 {ctx : KoreAML.Ctx} (S : Kore.KSort) (p q : Kore.Pattern) :
    KoreAML.tr ctx (.and S [p, q]) = KoreAML.sAnd (KoreAML.tr ctx p) (KoreAML.tr ctx q) := by
  rw [KoreAML.tr]; simp only [KoreAML.trAndList]

theorem tr_and3 {ctx : KoreAML.Ctx} (S : Kore.KSort) (p q r : Kore.Pattern) :
    KoreAML.tr ctx (.and S [p, q, r]) =
      KoreAML.sAnd (KoreAML.tr ctx p) (KoreAML.sAnd (KoreAML.tr ctx q) (KoreAML.tr ctx r)) := by
  rw [KoreAML.tr]; simp only [KoreAML.trAndList]

theorem tr_and4 {ctx : KoreAML.Ctx} (S : Kore.KSort) (p q r t : Kore.Pattern) :
    KoreAML.tr ctx (.and S [p, q, r, t]) = KoreAML.sAnd (KoreAML.tr ctx p)
      (KoreAML.sAnd (KoreAML.tr ctx q) (KoreAML.sAnd (KoreAML.tr ctx r) (KoreAML.tr ctx t))) := by
  rw [KoreAML.tr]; simp only [KoreAML.trAndList]

section
variable [Inhabited M] (hI : I ⊧ᴵP Γ c) [OvlOK c] (hnm : NamesPlain c)
  (htr : ∀ a b d, (a, b) ∈ c.subsorts → (b, d) ∈ c.subsorts → (a, d) ∈ c.subsorts)
  {σ' : Subst} {vars : List Srt} {vs : List KoreAML.Var} {tbl : VarTable} {e' : Valuation M}
  (hσ' : c.WellSorted vars σ') (hvs : vs.length = vars.length) (hag : Agrees c I tbl vs σ' e')
  {σres m0 : M} (hR : ∀ a, (KoreAML.trSort tbl KoreAML.R).interpret I e' a ↔ a = σres)
  (hσres : IsSort I σres) (hm0 : Inh I σres m0)
include hI hnm htr hσ' hvs hag hR hσres hm0

/-- The argument part of a clause's premise, `⋀ⱼ Xⱼ ∈ pⱼ`, holds at a valuation that gives each
`Xⱼ` the element of the argument the pattern `pⱼ` denotes. -/
theorem argsConj_den : ∀ {ps : List Term} {ws : List GroundTerm}, PatVals c σ' ps ws → ∀ (ss : List Srt) (j : Nat),
    plainPats c ps = true → sortsOfTerms c.patCtxAll vars ps = some ss →
    (∀ s ∈ ss, s < nRegSorts + c.sortNames.length) →
    (∀ k s w, ss[k]? = some s → ws[k]? = some w → ∀ m,
      m = e'.evalEvar (tbl.ev (.evar ("X" ++ toString (j + k)) (KoreAML.srt (c.sortName s)))) ↔ (den c w).interpret I e' m) →
    (KoreAML.tr ⟨tbl, []⟩ (KoreAML.argsConj j ((ss.map c.sortName).zip (Term.koreList c vs ps)))).interpret I e' m0
  | _, _, .nil, ss, j, _, ht, _, _ => by
    rw [sortsOfTerms_nil.mp ht, Term.koreList]
    simp only [List.map_nil, List.zip_nil_left, KoreAML.argsConj]
    rw [KoreAML.tr, KoreAML.interp_sTop (defOK hI) isFree_R, KoreAML.interp_inhOf_of hR]
    exact hm0
  | _, _, .cons (p := p) (ps := ps) (v := w) (vs := ws) h hs, ss, j, hp, ht, hnum, hX => by
    obtain ⟨s, ss', h1, h2, rfl⟩ := sortsOfTerms_cons.mp ht
    rw [plainPats] at hp
    simp only [Bool.and_eq_true] at hp
    have hD := defOK hI
    have hc := sat_sigItem hI (sig_ceilDef (c := c))
    have hl2 := patVal_den hI hnm htr hσ' hvs hag h hp.1 h1
    obtain ⟨σs, hσs1, hσs2⟩ := sortSing hI (hnum s (List.mem_cons_self ..))
    rw [Term.koreList]
    simp only [List.map_cons, List.zip_cons_cons, KoreAML.argsConj]
    rw [tr_and2, KoreAML.interp_sAnd]
    have hX0 := hX 0 s w rfl rfl
    simp only [Nat.add_zero] at hX0
    have hwx := (hX0 _).mp rfl
    obtain ⟨x, hx, hxs⟩ := den_single hI hl2.1 e'
    have hex : e'.evalEvar (tbl.ev (.evar ("X" ++ toString j) (KoreAML.srt (c.sortName s)))) = x := (hx _).mp hwx
    refine ⟨?_, argsConj_den hs ss' (j + 1) hp.2 h2 (fun s' hs' => hnum s' (List.mem_cons_of_mem _ hs'))
      (fun k s' w' hk1 hk2 m => ?_)⟩
    · rw [KoreAML.tr]
      rw [KoreAML.interp_sIn hD hc (S := KoreAML.trSort tbl (KoreAML.srt (c.sortName s))) (by rw [trSort_srt]; exact hσs1)
        hR hσs2 hσres (fun a ha => ?_) m0]
      · refine ⟨⟨x, ?_, ?_⟩, hm0⟩
        · unfold KoreAML.ev; rw [KoreAML.tr]; exact hex.symm
        · exact (hl2.2 x).mpr ((hx x).mpr rfl)
      · unfold KoreAML.ev at ha; rw [KoreAML.tr] at ha
        have ha' : a = x := by rw [← hex]; exact ha
        rw [ha']
        exact (KoreAML.interp_inhOf_of (S := KoreAML.sym _) hσs1).mp hxs
    · have := hX (k + 1) s' w' (by simpa using hk1) (by simpa using hk2) m
      rwa [show j + (k + 1) = j + 1 + k by omega] at this

end

/-! ## The variables of an equation's pattern -/

theorem mem_freeOfList {b : List VarKey} {p : Kore.Pattern} :
    ∀ {ps : List Kore.Pattern} {k : VarKey}, p ∈ ps → k ∈ KoreAML.freeOf b p → k ∈ KoreAML.freeOfList b ps
  | [], _, h, _ => absurd h List.not_mem_nil
  | q :: qs, k, h, hk => by
    rw [KoreAML.freeOfList]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_append_left _ hk
    · exact List.mem_append_right _ (mem_freeOfList h hk)

theorem mem_varsOfList {p : Kore.Pattern} :
    ∀ {ps : List Kore.Pattern} {k : VarKey}, p ∈ ps → k ∈ KoreAML.varsOf p → k ∈ KoreAML.varsOfList ps
  | [], _, h, _ => absurd h List.not_mem_nil
  | q :: qs, k, h, hk => by
    rw [KoreAML.varsOfList]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_append_left _ hk
    · exact List.mem_append_right _ (mem_varsOfList h hk)

theorem freeOf_argsConj : ∀ (l : List (String × Kore.Pattern)) (j : Nat) {b : List VarKey} {k : VarKey},
    k ∈ KoreAML.freeOf b (KoreAML.argsConj j l) →
      (∃ n s p, l[n]? = some (s, p) ∧ k = .evar ("X" ++ toString (j + n)) (KoreAML.srt s)) ∨
        ∃ q ∈ l, k ∈ KoreAML.freeOf b q.2
  | [], j, b, k, h => by
    simp only [KoreAML.argsConj] at h; rw [KoreAML.freeOf] at h; cases h
  | (s, p) :: l, j, b, k, h => by
    simp only [KoreAML.argsConj] at h
    rw [KoreAML.freeOf, KoreAML.freeOfList, KoreAML.freeOfList, KoreAML.freeOfList, KoreAML.freeOf] at h
    simp only [List.append_nil, List.mem_append] at h
    rcases h with (h | h) | h
    · unfold KoreAML.ev at h; rw [KoreAML.freeOf] at h
      split at h
      · cases h
      · exact Or.inl ⟨0, s, p, rfl, by rw [mem_one h, Nat.add_zero]; rfl⟩
    · exact Or.inr ⟨(s, p), List.mem_cons_self .., h⟩
    · rcases freeOf_argsConj l (j + 1) h with ⟨n, s', p', hn, rfl⟩ | ⟨q, hq, hk⟩
      · exact Or.inl ⟨n + 1, s', p', by simpa using hn, by rw [show j + (n + 1) = j + 1 + n by omega]⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hk⟩

theorem varsOf_argsConj_X : ∀ (l : List (String × Kore.Pattern)) (j n : Nat) (s : String) (p : Kore.Pattern),
    l[n]? = some (s, p) → VarKey.evar ("X" ++ toString (j + n)) (KoreAML.srt s) ∈ KoreAML.varsOf (KoreAML.argsConj j l)
  | [], _, _, _, _, h => by simp at h
  | (s', p') :: l, j, 0, s, p, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [KoreAML.argsConj]
    rw [KoreAML.varsOf, KoreAML.varsOfList, KoreAML.varsOf]
    unfold KoreAML.ev; rw [KoreAML.varsOf]
    refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
    rw [Nat.add_zero]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  | (s', p') :: l, j, n + 1, s, p, h => by
    simp only [List.getElem?_cons_succ] at h
    have := varsOf_argsConj_X l (j + 1) n s p h
    simp only [KoreAML.argsConj]
    rw [KoreAML.varsOf, KoreAML.varsOfList, KoreAML.varsOfList]
    rw [show j + (n + 1) = j + 1 + n by omega]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ this))

theorem varsOf_argsConj_pat : ∀ (l : List (String × Kore.Pattern)) (j : Nat) {q : String × Kore.Pattern} {k : VarKey},
    q ∈ l → k ∈ KoreAML.varsOf q.2 → k ∈ KoreAML.varsOf (KoreAML.argsConj j l)
  | [], _, _, _, h, _ => absurd h List.not_mem_nil
  | (s, p) :: l, j, q, k, h, hk => by
    simp only [KoreAML.argsConj]
    rw [KoreAML.varsOf, KoreAML.varsOfList, KoreAML.varsOfList]
    rcases List.mem_cons.mp h with rfl | h
    · rw [KoreAML.varsOf]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hk))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (varsOf_argsConj_pat l (j + 1) h hk)))

theorem freeOf_callX : ∀ (ss : List String) (j : Nat) {b : List VarKey} {k : VarKey},
    k ∈ KoreAML.freeOfList b (KoreAML.vars (KoreAML.numbered "X" j ss)) →
      ∃ n s, ss[n]? = some s ∧ k = .evar ("X" ++ toString (j + n)) (KoreAML.srt s)
  | [], j, b, k, h => by
    simp only [KoreAML.numbered, KoreAML.vars, List.map_nil] at h; rw [KoreAML.freeOfList] at h; cases h
  | s :: ss, j, b, k, h => by
    simp only [KoreAML.numbered, KoreAML.vars, List.map_cons, Function.comp] at h
    rw [KoreAML.freeOfList, KoreAML.freeOf] at h
    rcases List.mem_append.mp h with h | h
    · split at h
      · cases h
      · exact ⟨0, s, rfl, by rw [mem_one h, Nat.add_zero]; rfl⟩
    · obtain ⟨n, s', hn, rfl⟩ := freeOf_callX ss (j + 1) h
      exact ⟨n + 1, s', by simpa using hn, by rw [show j + (n + 1) = j + 1 + n by omega]⟩

theorem varsOfList_mem : ∀ {ps : List Kore.Pattern} {k : VarKey}, k ∈ KoreAML.varsOfList ps → ∃ p ∈ ps, k ∈ KoreAML.varsOf p
  | [], _, h => by rw [KoreAML.varsOfList] at h; cases h
  | p :: ps, k, h => by
    rw [KoreAML.varsOfList] at h
    rcases List.mem_append.mp h with h | h
    · exact ⟨p, List.mem_cons_self .., h⟩
    · obtain ⟨q, hq, hk⟩ := varsOfList_mem h
      exact ⟨q, List.mem_cons_of_mem _ hq, hk⟩

theorem koreList_length (vs : List KoreAML.Var) : ∀ ts : List Term, (Term.koreList c vs ts).length = ts.length
  | [] => by rw [Term.koreList]; rfl
  | t :: ts => by rw [Term.koreList, List.length_cons, List.length_cons, koreList_length vs ts]

theorem sortName_bool (h : "Bool" ∉ c.sortNames) : c.sortName Srt.bool = "Bool" := by
  unfold Semantics.sortName; simp only [show Srt.bool < nRegSorts from by decide, ↓reduceIte]
  change registrySpelling c.sortNames "Bool" = "Bool"
  simp [registrySpelling, h]

theorem bool_numbered : Srt.bool < nRegSorts + c.sortNames.length :=
  Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _)

/-- The text spelling Bool always names a numbered sort. A declaration can own that spelling. -/
theorem numbered_named_bool : ∃ s, s < nRegSorts + c.sortNames.length ∧ c.sortName s = "Bool" := by
  by_cases h : "Bool" ∈ c.sortNames
  · have hi := List.idxOf_lt_length_of_mem h
    refine ⟨nRegSorts + c.sortNames.idxOf "Bool", Nat.add_lt_add_left hi _, ?_⟩
    simp only [Semantics.sortName, Nat.not_lt.mpr (Nat.le_add_right _ _), ↓reduceIte,
      Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some, List.getElem_idxOf hi]
  · exact ⟨Srt.bool, bool_numbered, sortName_bool h⟩

/-- A literal translated at the text spelling Bool witnesses the registry's spelling. -/
theorem bool_name_of_den_false
    (h : den c (bool false) = KoreAML.sym (.dv "false") ⬝ KoreAML.sym (.sort "SortBool")) :
    c.sortName Srt.bool = "Bool" := by
  change KoreAML.sym (.dv "false") ⬝ KoreAML.sym (.sort ("Sort" ++ c.sortName Srt.bool)) =
    KoreAML.sym (.dv "false") ⬝ KoreAML.sym (.sort ("Sort" ++ "Bool")) at h
  apply append_cancel (a := "Sort")
  simpa [KoreAML.sym] using h

/-- The premise of a clause's equation. -/
def clausePrem (c : Semantics) (fn : Fn) (cl : Clause) : Kore.Pattern :=
  premise c (fn.args.map c.sortName) (cl.req.map (Term.kore c (canonVars c cl.vars)))
    (Term.koreList c (canonVars c cl.vars) cl.pats)

/-- The right side of a clause's equation: `rhs ∧ ens`, `ens` being `⌈E = true⌉` for an `ensures`
E and `⊤` without one. -/
def clauseRight (c : Semantics) (fn : Fn) (cl : Clause) : Kore.Pattern :=
  .and (srtOf c fn.result) [Term.kore c (canonVars c cl.vars) cl.rhs,
    reqPat c (srtOf c fn.result) (cl.ens.map (Term.kore c (canonVars c cl.vars)))]

/-- The conclusion of a clause's equation: `f(X̄) = rhs ∧ ens`. -/
def clauseConcl (c : Semantics) (fn : Fn) (cl : Clause) : Kore.Pattern :=
  .equals (KoreAML.srt (c.sortName fn.result)) KoreAML.R
    (symApp c fn.label (KoreAML.vars (KoreAML.numbered "X" 0 (fn.args.map c.sortName))))
    (clauseRight c fn cl)

/-- The axiom of a clause's equation, as `clauseEquation` writes it. -/
def clauseAxiom (c : Semantics) (fn : Fn) (cl : Clause) : Kore.Axiom :=
  { sortVars := [KoreAML.Rv], pattern := .implies KoreAML.R (clausePrem c fn cl) (clauseConcl c fn cl), attributes := [] }

theorem clause_item_mem {fn : Fn} (hfn : fn ∈ c.allFns) {cl : Clause} (hcl : cl ∈ fn.clauses)
    (hlow : lowerClauses fn cl = []) (hpre : cl.pre = .top) (hexs : cl.exs = []) :
    KoreAML.trAxiom [] [] ⟨0, "kernel", clauseAxiom c fn cl⟩ ∈ fnItems c := by
  unfold fnItems
  refine List.mem_flatMap.mpr ⟨fn, hfn, ?_⟩
  unfold kernelItems
  refine List.mem_filterMap.mpr ⟨clauseEquation c fn cl, ?_, by rw [clauseEquation_top hpre hexs]; rfl⟩
  unfold fnEquationsK
  exact List.mem_map.mpr ⟨cl, hcl, by simp [prioEquation, hlow]⟩

theorem fn_sig_mem {fn : Fn} (hfn : fn ∈ c.allFns) : fn.sig ∈ kernelSyms c := by
  unfold kernelSyms
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨fn, hfn, rfl⟩))))

theorem sortsOf_length : ∀ {ws : List GroundTerm} {ss : List Srt}, c.sortsOf ws = some ss → ws.length = ss.length
  | [], ss, h => by rw [sortsOf_nil] at h; cases h; rfl
  | w :: ws, ss, h => by
    obtain ⟨s, ss', _, h2, rfl⟩ := sortsOf_cons.mp h
    simp [sortsOf_length h2]

theorem sortsOfTerms_length {x : TermCtx} {vars : List Srt} :
    ∀ {ts : List Term} {ss : List Srt}, sortsOfTerms x vars ts = some ss → ts.length = ss.length
  | [], ss, h => by rw [sortsOfTerms_nil.mp h]; rfl
  | t :: ts, ss, h => by
    obtain ⟨s, ss', _, h2, rfl⟩ := sortsOfTerms_cons.mp h
    simp [sortsOfTerms_length h2]

/-- The value the valuation of a clause's equation gives a key: the sort `σr` to the sort
variable `R`, the argument's element to `Xⱼ`, the value's element to the clause's variable `i`. -/
noncomputable def clauseVal [Inhabited M] (c : Semantics) (I : Interpretation KoreAML.Sym M) (σr : M)
    (nargs nvars : Nat) (ws : List GroundTerm) (σ' : Subst) : VarKey → M
  | .sortVar _ => σr
  | .evar n _ => match xIdx nargs n with
    | some j => elemOf c I (ws.getD j default)
    | none => match varIdx nvars n with
      | some i => match σ'.lookup i with
        | some v => elemOf c I v
        | none => default
      | none => default
  | .svar _ _ => default

/-- A free variable of a clause equation's conclusion side `rhs ∧ ens` is one of the
right-hand side's or the `ensures`'. -/
theorem freeOf_clauseConclRight {fn : Fn} {cl : Clause} {k : VarKey}
    (hk : k ∈ KoreAML.freeOf [] (clauseRight c fn cl)) :
    ∃ i, (i ∈ varOccs cl.rhs ∨ ∃ t, cl.ens = some t ∧ i ∈ varOccs t) ∧
      k = KoreAML.evarKey ((canonVars c cl.vars).getD i default).kore := by
  unfold clauseRight at hk
  rw [KoreAML.freeOf, KoreAML.freeOfList, KoreAML.freeOfList, KoreAML.freeOfList] at hk
  simp only [List.append_nil, List.mem_append] at hk
  rcases hk with hk | hk
  · obtain ⟨i, hi, rfl⟩ := freeOf_kore c _ cl.rhs hk
    exact ⟨i, .inl hi, rfl⟩
  · cases hq : cl.ens with
    | none =>
      rw [hq] at hk; simp only [Option.map_none, reqPat] at hk; rw [KoreAML.freeOf] at hk; cases hk
    | some t =>
      rw [hq] at hk; simp only [Option.map_some, reqPat] at hk
      rw [KoreAML.freeOf] at hk
      rcases List.mem_append.mp hk with hk | hk
      · obtain ⟨i, hi, rfl⟩ := freeOf_kore c _ t hk
        exact ⟨i, .inr ⟨t, rfl, hi⟩, rfl⟩
      · rw [KoreAML.freeOf] at hk; cases hk

/-- **A clause's equation, read in a model.** At arguments of `f`'s sorts that the clause's
patterns match under a well-sorted σ', where its `requires` holds, `f` applied to the arguments'
elements is what the right-hand side denotes under σ'. The results for the `requires` and the
right-hand side are taken as hypotheses (`ihreq`, `ihrhs`), at every valuation that agrees with σ'. -/
theorem clause_eq [Inhabited M] (hI : I ⊧ᴵP Γ c) [OvlOK c] (hnn : NamesNumbered c)
    (htr : ∀ a b d, (a, b) ∈ c.subsorts → (b, d) ∈ c.subsorts → (a, d) ∈ c.subsorts)
    {f : Sym} {fn : Fn} (hfn : c.lookupFn f = some fn) {cl : Clause} (hcl : cl ∈ fn.clauses)
    (hlow : lowerClauses fn cl = []) (hpre : cl.pre = .top) (hexs : cl.exs = [])
    {ws : List GroundTerm} (hws : c.sortsOf ws = some fn.args)
    {σ' : Subst} (hσ' : c.WellSorted cl.vars σ') (hmatch : PatVals c σ' cl.pats ws)
    (hplain : plainPats c cl.pats = true) (hpats : sortsOfTerms c.patCtxAll cl.vars cl.pats = some fn.args)
    (hbinds : ∀ i < cl.vars.length, i ∈ varOccsList cl.pats)
    (hreqv : ∀ t, cl.req = some t → ∀ i ∈ varOccs t, i < cl.vars.length)
    (hrhsv : ∀ i ∈ varOccs cl.rhs, i < cl.vars.length)
    (hensv : ∀ t, cl.ens = some t → ∀ i ∈ varOccs t, i < cl.vars.length)
    {r : Option GroundTerm} (hr : ∀ v, r = some v → c.sortOf v = some fn.result)
    (ihreq : ∀ (tbl : VarTable) (e : Valuation M), Agrees c I tbl (canonVars c cl.vars) σ' e →
      ∀ t, cl.req = some t → ∀ m, (KoreAML.tr ⟨tbl, []⟩ (Term.kore c (canonVars c cl.vars) t)).interpret I e m ↔
        (den c (bool true)).interpret I e m)
    (ihrhs : ∀ (tbl : VarTable) (e : Valuation M), Agrees c I tbl (canonVars c cl.vars) σ' e →
      ∀ m, (KoreAML.tr ⟨tbl, []⟩ (clauseRight c fn cl)).interpret I e m ↔ Res c I e r m)
    (e0 : Valuation M) (m : M) :
    (KoreAML.den (symApp c f (GroundTerm.koreList c ws))).interpret I e0 m ↔ Res c I e0 r m := by
  obtain ⟨hfnm, hlab⟩ := lookupFn_spec hfn
  subst hlab
  have hD := defOK hI
  have hc := sat_sigItem hI (sig_ceilDef (c := c))
  have hnum := hnn.2.2 fn hfnm
  obtain ⟨σr, hσr1, hσr2⟩ := sortSing hI (hnum fn.result (List.mem_cons_self ..))
  obtain ⟨σB, hσB1, hσB2⟩ := sortSing hI (bool_numbered (c := c))
  have hlen : ws.length = fn.args.length := sortsOf_length hws
  have hplen : (Term.koreList c (canonVars c cl.vars) cl.pats).length = (fn.args.map c.sortName).length := by
    rw [koreList_length, List.length_map]; exact sortsOfTerms_length hpats
  let vs := canonVars c cl.vars
  let l := (fn.args.map c.sortName).zip (Term.koreList c vs cl.pats)
  let tbl : VarTable := KoreAML.tableOf (clauseAxiom c fn cl).sortVars (clauseAxiom c fn cl).pattern
  let e' : Valuation M := valOf tbl (clauseVal c I σr fn.args.length cl.vars.length ws σ')
  have hvarsP : ∀ k, k ∈ KoreAML.varsOf (KoreAML.argsConj 0 l) → k ∈ tbl := fun k hk => by
    refine List.mem_eraseDups.mpr (List.mem_append_right _ ?_)
    unfold clauseAxiom; dsimp only
    rw [KoreAML.varsOf]; unfold clausePrem premise
    rw [KoreAML.varsOf, KoreAML.varsOfList, KoreAML.varsOfList, KoreAML.varsOfList]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ hk))))
  have hRmem : VarKey.sortVar "R" ∈ tbl :=
    List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨KoreAML.Rv, List.mem_singleton_self _, rfl⟩))
  have hXmem : ∀ j s, (fn.args.map c.sortName)[j]? = some s →
      VarKey.evar ("X" ++ toString j) (KoreAML.srt s) ∈ tbl := fun j s hj => by
    have hjl : j < (Term.koreList c vs cl.pats).length := by
      rw [hplen]; exact (List.getElem?_eq_some_iff.mp hj).1
    have hl : l[j]? = some (s, (Term.koreList c vs cl.pats)[j]) :=
      List.getElem?_zip_eq_some.mpr ⟨hj, List.getElem?_eq_getElem hjl⟩
    have := varsOf_argsConj_X l 0 j s _ hl
    rw [Nat.zero_add] at this
    exact hvarsP _ this
  have hVmem : ∀ i, i < cl.vars.length → canonKey c cl.vars i ∈ tbl := fun i hi => by
    have h1 := varsOf_koreList c vs cl.pats (hbinds i hi)
    obtain ⟨p', hp', hk⟩ := varsOfList_mem h1
    have hp'' : p' ∈ l.map Prod.snd := by
      rw [List.map_snd_zip (Nat.le_of_eq hplen)]; exact hp'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp''
    exact hvarsP _ (varsOf_argsConj_pat l 0 hq hk)
  have hRv : ∀ a, (KoreAML.trSort tbl KoreAML.R).interpret I e' a ↔ a = σr := fun a => by
    rw [trSort_R, KoreAML.interp_evar, valOf_ev hRmem]; rfl
  have hXv : ∀ j s w, (fn.args.map c.sortName)[j]? = some s → ws[j]? = some w →
      e'.evalEvar (tbl.ev (.evar ("X" ++ toString j) (KoreAML.srt s))) = elemOf c I w := fun j s w hj hw => by
    have hjn : j < fn.args.length := by simpa using (List.getElem?_eq_some_iff.mp hj).1
    rw [valOf_ev (hXmem j s hj)]
    simp only [clauseVal]
    rw [xIdx_eq hjn]
    dsimp only
    rw [List.getD_eq_getElem?_getD, hw]; rfl
  have hVv : ∀ i, i < cl.vars.length → e'.evalEvar (tbl.ev (canonKey c cl.vars i)) =
      (match σ'.lookup i with | some v => elemOf c I v | none => default) := fun i hi => by
    rw [valOf_ev (hVmem i hi), canonKey_eq c hi]
    simp only [clauseVal]
    rw [xIdx_var, varIdx_eq hi]
  have hvsort : ∀ i, i < cl.vars.length → ∃ v, σ'.lookup i = some v ∧ c.sortOf v = some (cl.vars.getD i 0) :=
    fun i hi => hσ' i _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl)
  have hag : Agrees c I tbl vs σ' e' := fun i v hi hl m => by
    rw [canonVars_length] at hi
    show m = e'.evalEvar (tbl.ev (canonKey c cl.vars i)) ↔ _
    rw [hVv i hi, hl]
    obtain ⟨w, hw, hsw⟩ := hvsort i hi
    rw [hl] at hw; cases hw
    exact ((elemOf_spec hI hsw e').1 m).symm
  have hargsort : ∀ j s w, (fn.args.map c.sortName)[j]? = some s → ws[j]? = some w →
      ∃ a, s = c.sortName a ∧ c.sortOf w = some a := fun j s w hj hw => by
    rw [List.getElem?_map] at hj
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨w', hw', hsw'⟩ := sortsOf_get hws ha
    rw [hw] at hw'; cases hw'
    exact ⟨a, rfl, hsw'⟩
  have hfree : ∀ k, k ∈ KoreAML.freeOf [] (clauseAxiom c fn cl).pattern →
      (∃ j s, (fn.args.map c.sortName)[j]? = some s ∧ k = .evar ("X" ++ toString j) (KoreAML.srt s)) ∨
        ∃ i, i < cl.vars.length ∧ k = canonKey c cl.vars i := fun k hk => by
    unfold clauseAxiom at hk; dsimp only at hk
    rw [KoreAML.freeOf] at hk
    rcases List.mem_append.mp hk with hk | hk
    · unfold clausePrem premise at hk
      rw [KoreAML.freeOf, KoreAML.freeOfList, KoreAML.freeOfList, KoreAML.freeOfList] at hk
      simp only [List.append_nil, List.mem_append] at hk
      rcases hk with hk | hk
      · cases hq : cl.req with
        | none =>
          rw [hq] at hk; simp only [Option.map_none, reqPat] at hk; rw [KoreAML.freeOf] at hk; cases hk
        | some t =>
          rw [hq] at hk; simp only [Option.map_some, reqPat] at hk
          rw [KoreAML.freeOf] at hk
          rcases List.mem_append.mp hk with hk | hk
          · obtain ⟨i, hi, rfl⟩ := freeOf_kore c vs t hk
            exact Or.inr ⟨i, hreqv t hq i hi, rfl⟩
          · rw [KoreAML.freeOf] at hk; cases hk
      · rcases freeOf_argsConj l 0 hk with ⟨n, s, p, hn, rfl⟩ | ⟨q, hq, hk⟩
        · exact Or.inl ⟨n, s, (List.getElem?_zip_eq_some.mp hn).1, by rw [Nat.zero_add]⟩
        · have hq2 := (List.of_mem_zip (a := q.1) (b := q.2) hq).2
          obtain ⟨i, hi, rfl⟩ := freeOf_koreList c vs cl.pats (mem_freeOfList hq2 hk)
          exact Or.inr ⟨i, varOccsList_lt cl.pats hpats i hi, rfl⟩
    · unfold clauseConcl at hk
      rw [KoreAML.freeOf] at hk
      rcases List.mem_append.mp hk with hk | hk
      · rw [freeOf_symApp] at hk
        obtain ⟨n, s, hn, rfl⟩ := freeOf_callX _ 0 hk
        exact Or.inl ⟨n, s, hn, by rw [Nat.zero_add]⟩
      · obtain ⟨i, hi, rfl⟩ := freeOf_clauseConclRight hk
        exact Or.inr ⟨i, hi.elim (hrhsv i) fun ⟨t, ht, hi⟩ => hensv t ht i hi, rfl⟩
  have hg : ∀ k ∈ ((clauseAxiom c fn cl).sortVars.map KoreAML.sortVarKey ++
      KoreAML.freeOf [] (clauseAxiom c fn cl).pattern).eraseDups, ∀ m,
      (KoreAML.guardOf tbl k).interpret I e' m := by
    intro k hk m'
    rcases List.mem_append.mp (List.mem_eraseDups.mp hk) with hk | hk
    · obtain ⟨_, h1, rfl⟩ := List.mem_map.mp hk
      rw [mem_one h1]
      show (KoreAML.guardOf tbl (.sortVar "R")).interpret I e' m'
      rw [KoreAML.interp_guard_sortVar hD, valOf_ev hRmem]
      exact hσr2
    · rcases hfree k hk with ⟨j, s, hj, rfl⟩ | ⟨i, hi, rfl⟩
      · rw [KoreAML.interp_guard_evar hD, trSort_srt]
        obtain ⟨w, hw, -⟩ : ∃ w, ws[j]? = some w ∧ True := by
          have hjn : j < ws.length := by rw [hlen]; simpa using (List.getElem?_eq_some_iff.mp hj).1
          exact ⟨_, List.getElem?_eq_getElem hjn, trivial⟩
        obtain ⟨a, rfl, hsw⟩ := hargsort j s w hj hw
        rw [hXv j _ w hj hw]
        exact (elemOf_spec hI hsw e').2
      · obtain ⟨w, hw, hsw⟩ := hvsort i hi
        have hk := canonKey_eq c hi
        rw [hk, KoreAML.interp_guard_evar hD, trSort_srt, ← hk, hVv i hi, hw]
        exact (elemOf_spec hI hsw e').2
  have hall' : ∀ a, Inh I σr a →
      ((KoreAML.tr ⟨tbl, []⟩ (symApp c fn.label
        (KoreAML.vars (KoreAML.numbered "X" 0 (fn.args.map c.sortName))))).interpret I e' a ↔
        (KoreAML.tr ⟨tbl, []⟩ (clauseRight c fn cl)).interpret I e' a) := fun m0 hm0 => by
    have hax := sat_fns hI (Or.inl ⟨_, clause_item_mem hfnm hcl hlow hpre hexs, rfl⟩)
    have hP := (KoreAML.trAxiom_at hD hax e' hg m0).mpr (by
      show (KoreAML.inhOf (KoreAML.trSort tbl KoreAML.R)).interpret I e' m0
      rw [KoreAML.interp_inhOf_of hRv]; exact hm0)
    have hP' : (KoreAML.tr ⟨tbl, []⟩ (.implies KoreAML.R (clausePrem c fn cl) (clauseConcl c fn cl))).interpret I e' m0 := hP
    rw [KoreAML.tr, KoreAML.interp_sImp] at hP'
    obtain ⟨-, himp⟩ := hP'
    have hprem := himp (by
      unfold clausePrem premise
      rw [tr_and2, KoreAML.interp_sAnd]
      refine ⟨?_, argsConj_den hI hnn.1 htr hσ' (canonVars_length c cl.vars) hag hRv hσr2 hm0 hmatch fn.args 0
        hplain hpats (fun s hs => hnum s (List.mem_cons_of_mem _ hs)) ?_⟩
      · cases hq : cl.req with
        | none =>
          simp only [Option.map_none, reqPat]
          rw [KoreAML.tr, KoreAML.interp_sTop hD isFree_R, KoreAML.interp_inhOf_of hRv]
          exact hm0
        | some t =>
          simp only [Option.map_some, reqPat]
          rw [KoreAML.tr, KoreAML.interp_sEquals hD hc (by rw [trSort_srt]; exact hσB1) hRv hσB2 hσr2]
          refine ⟨hm0, fun a _ => ?_⟩
          rw [ihreq tbl e' hag t hq a, KoreAML.tr_dv]
          unfold den KoreAML.den bool
          rw [GroundTerm.kore, KoreAML.tr_dv]
          exact Iff.rfl
      · intro k s w hk hw m'
        rw [Nat.zero_add]
        obtain ⟨w', hw', hsw⟩ := sortsOf_get hws hk
        rw [hw] at hw'; cases hw'
        rw [hXv k (c.sortName s) w (by rw [List.getElem?_map, hk]; rfl) hw]
        exact ((elemOf_spec hI hsw e').1 m').symm)
    unfold clauseConcl at hprem
    rw [KoreAML.tr, KoreAML.interp_sEquals hD hc (by rw [trSort_srt]; exact hσr1) hRv hσr2 hσr2] at hprem
    obtain ⟨-, hall⟩ := hprem
    exact hall m0 hm0
  have hcall : ∀ m, (KoreAML.den (symApp c fn.label (GroundTerm.koreList c ws))).interpret I e0 m ↔
      (KoreAML.tr ⟨tbl, []⟩ (symApp c fn.label
        (KoreAML.vars (KoreAML.numbered "X" 0 (fn.args.map c.sortName))))).interpret I e' m := by
    intro m
    unfold KoreAML.den
    rw [tr_symApp, tr_symApp]
    refine call_congr (e0 := e0) (e' := e') (fn.args.map c.sortName) ws 0 _ _ (by rw [List.length_map]; exact hlen)
      (fun k s w hk hw m => ?_) (fun m => symHead_congr (e := e0) (e' := e') _ m) m
    rw [Nat.zero_add, hXv k s w hk hw]
    obtain ⟨a, -, hsw⟩ := hargsort k s w hk hw
    exact (elemOf_spec hI hsw e0).1 m
  have harity : ∀ a, (KoreAML.tr ⟨tbl, []⟩ (symApp c fn.label
      (KoreAML.vars (KoreAML.numbered "X" 0 (fn.args.map c.sortName))))).interpret I e' a → Inh I σr a := by
    intro a ha
    refine (KoreAML.interp_inhOf_of (S := KoreAML.sym _) hσr1).mp (symArity_at hI (fn_sig_mem hfnm) e' a ?_)
    rw [tr_symApp] at ha
    have := call_arity (fn.args.map c.sortName) 0 _ (symHead c fn.label) a ha
      (fun k s hk => ?_) (fun _ h => h)
    · exact this
    · rw [Nat.zero_add]
      obtain ⟨w, hw, -⟩ : ∃ w, ws[k]? = some w ∧ True := by
        have hjn : k < ws.length := by rw [hlen]; simpa using (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨_, List.getElem?_eq_getElem hjn, trivial⟩
      obtain ⟨b, rfl, hsw⟩ := hargsort k s w hk hw
      rw [hXv k _ w hk hw]
      exact (elemOf_spec hI hsw e').2
  constructor
  · intro hm
    have h1 := (hcall m).mp hm
    have h2 := (hall' m (harity m h1)).mp h1
    exact (Res_closed r e' e0 m).mp ((ihrhs tbl e' hag m).mp h2)
  · intro hm
    have hm' := (Res_closed r e0 e' m).mp hm
    have hin : Inh I σr m := by
      cases r with
      | none => exact hm.elim
      | some v =>
        have hsv := hr v rfl
        have hs := elemOf_spec hI hsv e'
        rw [(hs.1 m).mp hm']
        exact (KoreAML.interp_inhOf_of (S := KoreAML.sym _) hσr1).mp hs.2
    exact (hcall m).mpr ((hall' m hin).mpr ((ihrhs tbl e' hag m).mpr hm'))

section
variable [Inhabited M] {T : Premises KoreAML.Sym} [hS : SndIn c T] (hI : I ⊧ᴵP T) [OvlOK c] (hnn : NamesNumbered c)
include hS hI hnn

/-- **A clause's right side `rhs ∧ ens`, read in a model**, where its `ensures` denotes `true` (or
it has none): what the right-hand side denotes, a value of the result sort or nothing. -/
theorem right_iff {fn : Fn} (hfnm : fn ∈ c.allFns) {cl : Clause} {tbl : VarTable} {e : Valuation M}
    {r : Option GroundTerm} (hr : ∀ v, r = some v → c.sortOf v = some fn.result)
    (ihrhs : ∀ m, (KoreAML.tr ⟨tbl, []⟩ (Term.kore c (canonVars c cl.vars) cl.rhs)).interpret I e m ↔
      Res c I e r m)
    (ihens : ∀ t, cl.ens = some t → ∀ m, (KoreAML.tr ⟨tbl, []⟩ (Term.kore c (canonVars c cl.vars) t)).interpret I e m ↔
      (den c (bool true)).interpret I e m) :
    ∀ m, (KoreAML.tr ⟨tbl, []⟩ (clauseRight c fn cl)).interpret I e m ↔ Res c I e r m := by
  have hD := defOK hI
  have hc := sat_sigItem hI (sig_ceilDef (c := c))
  obtain ⟨σr, hσr1, hσr2⟩ := sortSing hI (hnn.2.2 fn hfnm fn.result (List.mem_cons_self ..))
  obtain ⟨σB, hσB1, hσB2⟩ := sortSing hI (bool_numbered (c := c))
  have hS : ∀ b, (KoreAML.trSort tbl (srtOf c fn.result)).interpret I e b ↔ b = σr := by
    unfold srtOf; rw [trSort_srt]; exact hσr1
  intro m
  unfold clauseRight
  rw [tr_and2, KoreAML.interp_sAnd, ihrhs m]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have hin : Inh I σr m := by
    cases r with
    | none => exact h.elim
    | some v =>
      have hs := elemOf_spec hI (hr v rfl) e
      rw [(hs.1 m).mp h]
      exact (KoreAML.interp_inhOf_of (S := KoreAML.sym _) hσr1).mp hs.2
  cases hq : cl.ens with
  | none =>
    simp only [Option.map_none, reqPat]
    rw [KoreAML.tr, KoreAML.interp_sTop hD (by unfold srtOf; rw [trSort_srt]; rfl), KoreAML.interp_inhOf_of hS]
    exact hin
  | some t =>
    simp only [Option.map_some, reqPat]
    rw [KoreAML.tr, KoreAML.interp_sEquals hD hc (by rw [trSort_srt]; exact hσB1) hS hσB2 hσr2]
    refine ⟨hin, fun b _ => ?_⟩
    rw [ihens t hq b, KoreAML.tr_dv]
    show (den c (bool true)).interpret I e b ↔ _
    unfold den KoreAML.den bool
    rw [GroundTerm.kore, KoreAML.tr_dv]
    exact Iff.rfl

end

/-! ## Disjunctions of exclusions -/

theorem anyOf_eq : ∀ comps : List Kore.Pattern, KoreAML.anyOf comps = anyOfC KoreAML.R comps
  | [] => rfl
  | e :: es => by rw [KoreAML.anyOf, anyOfC, anyOf_eq es]

theorem mem_freeOf_anyOfC {S : Kore.KSort} {bound : List VarKey} {k : VarKey} : ∀ {comps : List Kore.Pattern},
    k ∈ KoreAML.freeOf bound (anyOfC S comps) → ∃ φ ∈ comps, k ∈ KoreAML.freeOf bound φ
  | [], h => by rw [anyOfC, KoreAML.freeOf] at h; cases h
  | φ :: comps, h => by
    rw [anyOfC, KoreAML.freeOf, KoreAML.freeOfList, KoreAML.freeOfList, KoreAML.freeOfList] at h
    simp only [List.append_nil, List.mem_append] at h
    rcases h with h | h
    · exact ⟨φ, List.mem_cons_self .., h⟩
    · obtain ⟨ψ, hψ, h⟩ := mem_freeOf_anyOfC h
      exact ⟨ψ, List.mem_cons_of_mem _ hψ, h⟩

theorem mem_varsOf_anyOfC {S : Kore.KSort} {k : VarKey} {φ : Kore.Pattern} : ∀ {comps : List Kore.Pattern},
    φ ∈ comps → k ∈ KoreAML.varsOf φ → k ∈ KoreAML.varsOf (anyOfC S comps)
  | [], h, _ => absurd h List.not_mem_nil
  | ψ :: comps, h, hk => by
    rw [anyOfC, KoreAML.varsOf, KoreAML.varsOfList, KoreAML.varsOfList]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_append_right _ (List.mem_append_left _ hk)
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (mem_varsOf_anyOfC h hk)))


/-- A disjunction whose disjuncts are all empty at an element is empty there. -/
theorem anyOfC_empty (hD : DefOK I) {tbl : VarTable} {S : Kore.KSort} (hS : (KoreAML.trSort tbl S).isFreeEvar KoreAML.topVar = false)
    {e : Valuation M} {m : M} : ∀ comps : List Kore.Pattern,
    (∀ φ ∈ comps, ¬ (KoreAML.tr ⟨tbl, []⟩ φ).interpret I e m) → ¬ (KoreAML.tr ⟨tbl, []⟩ (anyOfC S comps)).interpret I e m
  | [], _, h => by
    rw [anyOfC, KoreAML.tr] at h
    unfold KoreAML.sBot at h
    rw [KoreAML.interp_sNot, KoreAML.interp_sTop hD hS] at h
    exact h.1 h.2
  | φ :: comps, hall, h => by
    rw [anyOfC, KoreAML.tr] at h
    simp only [KoreAML.trOrList] at h
    rw [KoreAML.interp_sOr] at h
    rcases h.2 with h | h
    · exact hall φ (List.mem_cons_self ..) h
    · exact anyOfC_empty hD hS comps (fun ψ hψ => hall ψ (List.mem_cons_of_mem _ hψ)) h


/-! ## The guarded fallback equation of a function, read in a model -/

/-! The guarded fallback equation (`fallbackEquation`, `restRhs`, `fallbackItems`) is defined in
Faithful.lean beside `ΓFallback`, which states it. -/

/-- A fallback equation has one item. -/
theorem fallbackItems_eq (c : Semantics) (fn : Fn) (vs : List GroundTerm) :
    fallbackItems c fn vs = [KoreAML.trAxiom [] [] ⟨0, "kernel",
      { sortVars := [KoreAML.Rv],
        pattern := .implies KoreAML.R
          (.and KoreAML.R [.not KoreAML.R
              (KoreAML.anyOf (fn.clauses.map fun cl => exclusion c fn cl (canonClausePres cl))),
            premise c (fn.args.map c.sortName) none (GroundTerm.koreList c vs)])
          (.equals (KoreAML.srt (c.sortName fn.result)) KoreAML.R
            (symApp c fn.label (KoreAML.vars (KoreAML.numbered "X" 0 (fn.args.map c.sortName))))
            (.and (KoreAML.srt (c.sortName fn.result)) [restRhs c fn vs, reqPat c (srtOf c fn.result) none])),
        attributes := [] }⟩] := rfl

/-- **The exclusions of `fn` are scoped**, a syntactic fact of each clause's exclusion: its free
variables are formal arguments `Xⱼ` only; the keys of the clause's variables it binds (`leftVars`)
are variables of it; and so are a predicate's, where the clause has one. The guarded fallback
equation is an axiom over its free variables, read at a valuation whose free variables are guarded
by elements of their sorts; `Γ` allows a sort without elements, so the equation is read only where
its free variables are the formal arguments, which the values give elements. The guard
(`RestGuard`) is stated over any table holding the bound and predicate keys, which the equation's
table holds where they are variables of the exclusion. -/
def ExclScoped (c : Semantics) (fn : Fn) : Prop :=
  ∀ cl ∈ fn.clauses,
    (∀ k ∈ KoreAML.freeOf [] (exclusion c fn cl (canonClausePres cl)),
      ∃ (j : Nat) (s : String), (fn.args.map c.sortName)[j]? = some s ∧ k = .evar ("X" ++ toString j) (KoreAML.srt s)) ∧
    (∀ i < cl.vars.length, i ∈ cl.leftVars →
      canonKey c cl.vars i ∈ KoreAML.varsOf (exclusion c fn cl (canonClausePres cl))) ∧
    (cl.pre.isTop = false → ∀ k ∈ KoreAML.varsOf (Cond.kore c (canonVars c cl.vars) KoreAML.R cl.pre),
      k ∈ KoreAML.varsOf (exclusion c fn cl (canonClausePres cl)))

/-- A function without clauses is scoped. -/
theorem exclScoped_nil {fn : Fn} (h : fn.clauses = []) : ExclScoped c fn :=
  fun cl hcl => by rw [h] at hcl; cases hcl

/-- **Scoped wherever a function reaches its rest**: what the first stage's evaluation lemmas
(`eval_den`) take beside `RestGuards`, at every function of c and values of its argument sorts
where every clause fails. -/
def ExclScopeds (c : Semantics) : Prop :=
  ∀ fn ∈ c.allFns, ∀ ws, c.sortsOf ws = some fn.args → (∀ cl ∈ fn.clauses, Fails c ws cl) → ExclScoped c fn

/-! ### A ground KORE pattern -/

theorem trSortApp_consts (t t' : VarTable) : ∀ (acc : KoreAML.P) (ss : List Kore.KSort),
    (∀ s ∈ ss, ∃ C, s = .ctor C []) → KoreAML.trSortApp t acc ss = KoreAML.trSortApp t' acc ss
  | _, [], _ => rfl
  | acc, s :: ss, h => by
    obtain ⟨C, rfl⟩ := h s (List.mem_cons_self ..)
    rw [KoreAML.trSortApp, KoreAML.trSortApp, KoreAML.trSort_const, KoreAML.trSort_const]
    exact trSortApp_consts t t' _ ss fun s hs => h s (List.mem_cons_of_mem _ hs)

theorem trArgs_tables {t t' : VarTable} {al : List String} : ∀ (acc : KoreAML.P) (ps : List Kore.Pattern),
    (∀ p ∈ ps, KoreAML.tr ⟨t, al⟩ p = KoreAML.tr ⟨t', al⟩ p) →
    KoreAML.trArgs ⟨t, al⟩ acc ps = KoreAML.trArgs ⟨t', al⟩ acc ps
  | _, [], _ => rfl
  | acc, p :: ps, h => by
    rw [KoreAML.trArgs, KoreAML.trArgs, h p (List.mem_cons_self ..)]
    exact trArgs_tables _ ps fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- A ground KORE pattern's translation does not read the variable table. -/
theorem kground_tr {p : Kore.Pattern} (h : KGround p) (t t' : VarTable) (al : List String) :
    KoreAML.tr ⟨t, al⟩ p = KoreAML.tr ⟨t', al⟩ p := by
  induction h with
  | @app hh _ _ hs _ ih =>
    rw [KoreAML.tr, KoreAML.tr]
    by_cases ha : al.contains hh.ident.name = true
    · simp only [ha, ite_true]
    · simp only [ha, Bool.false_eq_true, ite_false]
      rw [trSortApp_consts t t' _ _ hs]
      exact trArgs_tables _ _ ih
  | dv => rw [KoreAML.tr, KoreAML.tr, KoreAML.trSort_const, KoreAML.trSort_const]

theorem not_mem_freeOfList {b : List VarKey} {k : VarKey} : ∀ {ps : List Kore.Pattern},
    (∀ p ∈ ps, k ∉ KoreAML.freeOf b p) → k ∉ KoreAML.freeOfList b ps
  | [], _ => by rw [KoreAML.freeOfList]; exact List.not_mem_nil
  | q :: qs, h => by
    rw [KoreAML.freeOfList]
    intro hk
    rcases List.mem_append.mp hk with hk | hk
    · exact h q (List.mem_cons_self ..) hk
    · exact not_mem_freeOfList (fun p hp => h p (List.mem_cons_of_mem _ hp)) hk

/-- A ground KORE pattern has no free variable. -/
theorem kground_freeOf {p : Kore.Pattern} (h : KGround p) (b : List VarKey) {k : VarKey} :
    k ∉ KoreAML.freeOf b p := by
  induction h with
  | app _ _ ih => rw [KoreAML.freeOf]; exact not_mem_freeOfList ih
  | dv => rw [KoreAML.freeOf]; exact List.not_mem_nil

theorem groundKoreList_getElem? (c : Semantics) : ∀ (vs : List GroundTerm) (j : Nat),
    (GroundTerm.koreList c vs)[j]? = vs[j]?.map (GroundTerm.kore c)
  | [], _ => by rw [GroundTerm.koreList]; rfl
  | v :: vs, 0 => by rw [GroundTerm.koreList]; rfl
  | v :: vs, j + 1 => by
    rw [GroundTerm.koreList, List.getElem?_cons_succ, List.getElem?_cons_succ]
    exact groundKoreList_getElem? c vs j

/-- The argument part of the guarded fallback equation's premise, `⋀ⱼ Xⱼ ∈ vⱼ` at values `vⱼ`,
holds at a valuation that gives each `Xⱼ` the element of `vⱼ`. -/
theorem argsConj_ground [Inhabited M] {T : Premises KoreAML.Sym} [SndIn c T] (hI : I ⊧ᴵP T) {tbl : VarTable} {e' : Valuation M}
    {σres m0 : M} (hR : ∀ a, (KoreAML.trSort tbl KoreAML.R).interpret I e' a ↔ a = σres)
    (hσres : IsSort I σres) (hm0 : Inh I σres m0) :
    ∀ {ws : List GroundTerm} (ss : List Srt) (j : Nat), c.sortsOf ws = some ss →
    (∀ s ∈ ss, s < nRegSorts + c.sortNames.length) →
    (∀ k s w, ss[k]? = some s → ws[k]? = some w →
      e'.evalEvar (tbl.ev (.evar ("X" ++ toString (j + k)) (KoreAML.srt (c.sortName s)))) = elemOf c I w) →
    (KoreAML.tr ⟨tbl, []⟩ (KoreAML.argsConj j ((ss.map c.sortName).zip (GroundTerm.koreList c ws)))).interpret I e' m0
  | [], ss, j, hws, _, _ => by
    rw [sortsOf_nil] at hws; cases hws
    rw [GroundTerm.koreList]
    simp only [List.map_nil, List.zip_nil_left, KoreAML.argsConj]
    rw [KoreAML.tr, KoreAML.interp_sTop (defOK hI) isFree_R, KoreAML.interp_inhOf_of hR]
    exact hm0
  | w :: ws, ss, j, hws, hnum, hX => by
    obtain ⟨s, ss', hsw, hws', rfl⟩ := sortsOf_cons.mp hws
    have hD := defOK hI
    have hc := sat_sigItem hI (sig_ceilDef (c := c))
    obtain ⟨σs, hσs1, hσs2⟩ := sortSing hI (hnum s (List.mem_cons_self ..))
    have hs := elemOf_spec hI hsw e'
    rw [GroundTerm.koreList]
    simp only [List.map_cons, List.zip_cons_cons, KoreAML.argsConj]
    rw [tr_and2, KoreAML.interp_sAnd]
    have hex : e'.evalEvar (tbl.ev (.evar ("X" ++ toString j) (KoreAML.srt (c.sortName s)))) = elemOf c I w := by
      have := hX 0 s w rfl rfl
      rwa [Nat.add_zero] at this
    refine ⟨?_, argsConj_ground hI hR hσres hm0 ss' (j + 1) hws' (fun s' hs' => hnum s' (List.mem_cons_of_mem _ hs'))
      (fun k s' w' hk1 hk2 => ?_)⟩
    · rw [KoreAML.tr]
      rw [KoreAML.interp_sIn hD hc (S := KoreAML.trSort tbl (KoreAML.srt (c.sortName s))) (by rw [trSort_srt]; exact hσs1)
        hR hσs2 hσres (fun a ha => ?_) m0]
      · refine ⟨⟨elemOf c I w, ?_, ?_⟩, hm0⟩
        · unfold KoreAML.ev; rw [KoreAML.tr]; exact hex.symm
        · rw [kground_tr (kore_ground c w) tbl [] []]
          exact (hs.1 _).mpr rfl
      · unfold KoreAML.ev at ha; rw [KoreAML.tr] at ha
        have ha' : a = elemOf c I w := by rw [← hex]; exact ha
        rw [ha']
        exact (KoreAML.interp_inhOf_of (S := KoreAML.sym _) hσs1).mp hs.2
    · have := hX (k + 1) s' w' (by simpa using hk1) (by simpa using hk2)
      rwa [show j + (k + 1) = j + 1 + k by omega] at this

/-- **A function's guarded fallback equation, read in a model.** Where I satisfies the fallback
equation of `fn` at the values `vs` of its argument sorts (`fallbackItems`), its exclusions are
scoped (`ExclScoped`) and in I no clause applies at `vs` (`RestGuard`), `fn` applied to the
values' elements is what its rest (`fnRest`) denotes. The equation is read at the valuation that
gives each `Xⱼ` the element of `vⱼ`: there `X̄ ∈ v̄` holds, and every exclusion is empty by the guard,
so its premise holds and its conclusion `f(X̄) = rest` is the application at the values. -/
theorem fallback_den [Inhabited M] {T : Premises KoreAML.Sym} [SndIn c T] (hI : I ⊧ᴵP T) (hnn : NamesNumbered c) {fn : Fn}
    (hfnm : fn ∈ c.allFns) {vs : List GroundTerm} (hvs : c.sortsOf vs = some fn.args)
    (hax : ∀ it ∈ fallbackItems c fn vs, I ⊧ᴵ it.pat) (hxs : ExclScoped c fn) (hguard : RestGuard c I fn vs)
    (e0 : Valuation M) (m : M) :
    (KoreAML.den (symApp c fn.label (GroundTerm.koreList c vs))).interpret I e0 m ↔ Res c I e0 (c.fnRest fn vs) m := by
  have hD := defOK hI
  have hc := sat_sigItem hI (sig_ceilDef (c := c))
  have hnum := hnn.2.2 fn hfnm
  obtain ⟨σr, hσr1, hσr2⟩ := sortSing hI (hnum fn.result (List.mem_cons_self ..))
  have hlen : vs.length = fn.args.length := sortsOf_length hvs
  let comps := fn.clauses.map fun cl => exclusion c fn cl (canonClausePres cl)
  let l := (fn.args.map c.sortName).zip (GroundTerm.koreList c vs)
  let prem : Kore.Pattern := .and KoreAML.R [.not KoreAML.R (KoreAML.anyOf comps),
    premise c (fn.args.map c.sortName) none (GroundTerm.koreList c vs)]
  let lhs := symApp c fn.label (KoreAML.vars (KoreAML.numbered "X" 0 (fn.args.map c.sortName)))
  let rhs : Kore.Pattern :=
    .and (KoreAML.srt (c.sortName fn.result)) [restRhs c fn vs, reqPat c (srtOf c fn.result) none]
  let ax : Kore.Axiom :=
    { sortVars := [KoreAML.Rv],
      pattern := .implies KoreAML.R prem (.equals (KoreAML.srt (c.sortName fn.result)) KoreAML.R lhs rhs),
      attributes := [] }
  have hax' : I ⊧ᴵ (KoreAML.trAxiom [] [] ⟨0, "kernel", ax⟩).pat :=
    hax _ (by rw [fallbackItems_eq]; exact List.mem_singleton_self _)
  let tbl : VarTable := KoreAML.tableOf ax.sortVars ax.pattern
  let e' : Valuation M := valOf tbl (clauseVal c I σr fn.args.length 0 vs [])
  have hvarsP : ∀ k, k ∈ KoreAML.varsOf prem → k ∈ tbl := fun k hk => by
    refine List.mem_eraseDups.mpr (List.mem_append_right _ ?_)
    show k ∈ KoreAML.varsOf (.implies KoreAML.R prem (.equals (KoreAML.srt (c.sortName fn.result)) KoreAML.R lhs rhs))
    rw [KoreAML.varsOf]
    exact List.mem_append_left _ (List.mem_append_right _ hk)
  have hN : ∀ k, k ∈ KoreAML.varsOf (anyOfC KoreAML.R comps) → k ∈ KoreAML.varsOf prem := fun k hk => by
    show k ∈ KoreAML.varsOf (Kore.Pattern.and KoreAML.R [.not KoreAML.R (KoreAML.anyOf comps), premise c (fn.args.map c.sortName) none (GroundTerm.koreList c vs)])
    rw [KoreAML.varsOf, KoreAML.varsOfList, KoreAML.varsOfList, KoreAML.varsOf, anyOf_eq]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hk))
  have hA : ∀ k, k ∈ KoreAML.varsOf (KoreAML.argsConj 0 l) → k ∈ KoreAML.varsOf prem := fun k hk => by
    show k ∈ KoreAML.varsOf (Kore.Pattern.and KoreAML.R [.not KoreAML.R (KoreAML.anyOf comps), premise c (fn.args.map c.sortName) none (GroundTerm.koreList c vs)])
    simp only [premise, KoreAML.varsOf, KoreAML.varsOfList, List.mem_append]
    exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hk)))))
  have hRmem : VarKey.sortVar "R" ∈ tbl :=
    List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨KoreAML.Rv, List.mem_singleton_self _, rfl⟩))
  have hl : ∀ j s, (fn.args.map c.sortName)[j]? = some s → ∃ w : GroundTerm, vs[j]? = some w ∧ l[j]? = some (s, w.kore c) :=
    fun j s hj => by
      have hjn : j < vs.length := by rw [hlen]; simpa using (List.getElem?_eq_some_iff.mp hj).1
      refine ⟨_, List.getElem?_eq_getElem hjn, ?_⟩
      show ((fn.args.map c.sortName).zip (GroundTerm.koreList c vs))[j]? = _
      rw [List.getElem?_zip_eq_some]
      exact ⟨hj, by rw [groundKoreList_getElem?, List.getElem?_eq_getElem hjn]; rfl⟩
  have hXmem : ∀ j s, (fn.args.map c.sortName)[j]? = some s →
      VarKey.evar ("X" ++ toString j) (KoreAML.srt s) ∈ tbl := fun j s hj => by
    obtain ⟨w, -, hlj⟩ := hl j s hj
    have := varsOf_argsConj_X l 0 j s _ hlj
    rw [Nat.zero_add] at this
    exact hvarsP _ (hA _ this)
  have hR' : e'.evalEvar (tbl.ev (.sortVar "R")) = σr := by rw [valOf_ev hRmem]; rfl
  have hRv : ∀ a, (KoreAML.trSort tbl KoreAML.R).interpret I e' a ↔ a = σr := fun a => by
    rw [trSort_R, KoreAML.interp_evar, hR']
  have hXv : ∀ j s w, (fn.args.map c.sortName)[j]? = some s → vs[j]? = some w →
      e'.evalEvar (tbl.ev (.evar ("X" ++ toString j) (KoreAML.srt s))) = elemOf c I w := fun j s w hj hw => by
    have hjn : j < fn.args.length := by simpa using (List.getElem?_eq_some_iff.mp hj).1
    rw [valOf_ev (hXmem j s hj)]
    simp only [clauseVal]
    rw [xIdx_eq hjn]
    dsimp only
    rw [List.getD_eq_getElem?_getD, hw]; rfl
  have hargsort : ∀ j s w, (fn.args.map c.sortName)[j]? = some s → vs[j]? = some w →
      ∃ a, s = c.sortName a ∧ c.sortOf w = some a := fun j s w hj hw => by
    rw [List.getElem?_map] at hj
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨w', hw', hsw'⟩ := sortsOf_get hvs ha
    rw [hw] at hw'; cases hw'
    exact ⟨a, rfl, hsw'⟩
  -- in I no exclusion holds at e', by the guard
  have hexcl : ∀ cl ∈ fn.clauses, ∀ m',
      ¬ (KoreAML.tr ⟨tbl, []⟩ (exclusion c fn cl (canonClausePres cl))).interpret I e' m' := by
    intro cl hcl
    have hφ : exclusion c fn cl (canonClausePres cl) ∈ comps := List.mem_map_of_mem hcl
    have hin : ∀ k, k ∈ KoreAML.varsOf (exclusion c fn cl (canonClausePres cl)) → k ∈ tbl :=
      fun k hk => hvarsP _ (hN _ (mem_varsOf_anyOfC hφ hk))
    obtain ⟨-, hlv, hpv⟩ := hxs cl hcl
    exact hguard cl hcl (fun i hi hil => hin _ (hlv i hi hil)) (fun hpt k hk => hin _ (hpv hpt k hk))
      (fun j s hj => hXmem j _ (by rw [List.getElem?_map, hj]; rfl)) hRmem
      (fun j w s hw hs => hXv j _ w (by rw [List.getElem?_map, hs]; rfl) hw) hR' hσr2
  -- the free variables of the equation are formal arguments
  have hfree : ∀ k, k ∈ KoreAML.freeOf [] ax.pattern →
      ∃ j s, (fn.args.map c.sortName)[j]? = some s ∧ k = .evar ("X" ++ toString j) (KoreAML.srt s) := fun k hk => by
    change k ∈ KoreAML.freeOf [] (.implies KoreAML.R prem (.equals (KoreAML.srt (c.sortName fn.result)) KoreAML.R lhs rhs)) at hk
    rw [KoreAML.freeOf] at hk
    rcases List.mem_append.mp hk with hk | hk
    · change k ∈ KoreAML.freeOf [] (Kore.Pattern.and KoreAML.R [.not KoreAML.R (KoreAML.anyOf comps), premise c (fn.args.map c.sortName) none (GroundTerm.koreList c vs)]) at hk
      unfold premise at hk
      rw [KoreAML.freeOf, KoreAML.freeOfList, KoreAML.freeOfList, KoreAML.freeOfList, KoreAML.freeOf,
        KoreAML.freeOf, KoreAML.freeOfList, KoreAML.freeOfList, KoreAML.freeOfList] at hk
      simp only [List.append_nil, List.mem_append] at hk
      rcases hk with hk | hk | hk
      · rw [anyOf_eq] at hk
        obtain ⟨φ, hφ, hk⟩ := mem_freeOf_anyOfC hk
        obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hφ
        exact (hxs cl hcl).1 k hk
      · simp only [reqPat] at hk; rw [KoreAML.freeOf] at hk; cases hk
      · rcases freeOf_argsConj l 0 hk with ⟨n, s, p, hn, rfl⟩ | ⟨q, hq, hk⟩
        · exact ⟨n, s, (List.getElem?_zip_eq_some.mp hn).1, by rw [Nat.zero_add]⟩
        · have hq2 := (List.of_mem_zip (a := q.1) (b := q.2) hq).2
          exact absurd hk (kground_freeOf (koreList_ground c vs _ hq2) [])
    · rw [KoreAML.freeOf] at hk
      rcases List.mem_append.mp hk with hk | hk
      · rw [freeOf_symApp] at hk
        obtain ⟨n, s, hn, rfl⟩ := freeOf_callX _ 0 hk
        exact ⟨n, s, hn, by rw [Nat.zero_add]⟩
      · change k ∈ KoreAML.freeOf [] (.and _ [restRhs c fn vs, reqPat c (srtOf c fn.result) none]) at hk
        rw [KoreAML.freeOf, KoreAML.freeOfList, KoreAML.freeOfList, KoreAML.freeOfList] at hk
        simp only [List.append_nil, List.mem_append] at hk
        rcases hk with hk | hk
        · unfold restRhs at hk
          cases hr : c.fnRest fn vs with
          | some v => rw [hr] at hk; exact absurd hk (kground_freeOf (kore_ground c v) [])
          | none => rw [hr] at hk; rw [KoreAML.freeOf] at hk; cases hk
        · simp only [reqPat] at hk; rw [KoreAML.freeOf] at hk; cases hk
  have hg : ∀ k ∈ (ax.sortVars.map KoreAML.sortVarKey ++ KoreAML.freeOf [] ax.pattern).eraseDups, ∀ m',
      (KoreAML.guardOf tbl k).interpret I e' m' := by
    intro k hk m'
    rcases List.mem_append.mp (List.mem_eraseDups.mp hk) with hk | hk
    · obtain ⟨_, h1, rfl⟩ := List.mem_map.mp hk
      rw [mem_one h1]
      show (KoreAML.guardOf tbl (.sortVar "R")).interpret I e' m'
      rw [KoreAML.interp_guard_sortVar hD, hR']
      exact hσr2
    · obtain ⟨j, s, hj, rfl⟩ := hfree k hk
      rw [KoreAML.interp_guard_evar hD, trSort_srt]
      obtain ⟨w, hw⟩ : ∃ w, vs[j]? = some w := by
        have hjn : j < vs.length := by rw [hlen]; simpa using (List.getElem?_eq_some_iff.mp hj).1
        exact ⟨_, List.getElem?_eq_getElem hjn⟩
      obtain ⟨a, rfl, hsw⟩ := hargsort j s w hj hw
      rw [hXv j _ w hj hw]
      exact (elemOf_spec hI hsw e').2
  -- the premise holds at e'
  have hprem : ∀ m0, Inh I σr m0 → (KoreAML.tr ⟨tbl, []⟩ prem).interpret I e' m0 := fun m0 hm0 => by
    show (KoreAML.tr ⟨tbl, []⟩ (Kore.Pattern.and KoreAML.R [.not KoreAML.R (KoreAML.anyOf comps), premise c (fn.args.map c.sortName) none (GroundTerm.koreList c vs)])).interpret I e' m0
    rw [tr_and2, KoreAML.interp_sAnd]
    refine ⟨?_, ?_⟩
    · rw [KoreAML.tr, KoreAML.interp_sNot]
      refine ⟨?_, (KoreAML.interp_inhOf_of hRv).mpr hm0⟩
      rw [anyOf_eq]
      exact anyOfC_empty hD isFree_R comps fun φ hφ => by
        obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hφ
        exact hexcl cl hcl m0
    · unfold premise
      rw [tr_and2, KoreAML.interp_sAnd]
      refine ⟨?_, argsConj_ground hI hRv hσr2 hm0 fn.args 0 hvs (fun s hs => hnum s (List.mem_cons_of_mem _ hs))
        fun k s w hk hw => ?_⟩
      · simp only [reqPat]
        rw [KoreAML.tr, KoreAML.interp_sTop hD isFree_R, KoreAML.interp_inhOf_of hRv]
        exact hm0
      · rw [Nat.zero_add]
        exact hXv k _ w (by rw [List.getElem?_map, hk]; rfl) hw
  -- the right side is the rest
  have hS : ∀ b, (KoreAML.trSort tbl (srtOf c fn.result)).interpret I e' b ↔ b = σr := by
    unfold srtOf; rw [trSort_srt]; exact hσr1
  have hrhs : ∀ a, (KoreAML.tr ⟨tbl, []⟩ rhs).interpret I e' a ↔ Res c I e' (c.fnRest fn vs) a := fun a => by
    have hres : (KoreAML.tr ⟨tbl, []⟩ (restRhs c fn vs)).interpret I e' a ↔ Res c I e' (c.fnRest fn vs) a := by
      unfold restRhs
      cases hr : c.fnRest fn vs with
      | some v =>
        show (KoreAML.tr ⟨tbl, []⟩ (v.kore c)).interpret I e' a ↔ (den c v).interpret I e' a
        rw [kground_tr (kore_ground c v) tbl [] []]
        exact Iff.rfl
      | none =>
        show (KoreAML.tr ⟨tbl, []⟩ (.bottom (srtOf c fn.result))).interpret I e' a ↔ False
        rw [iff_false, KoreAML.tr]
        unfold KoreAML.sBot
        rw [KoreAML.interp_sNot, KoreAML.interp_sTop hD (by unfold srtOf; rw [trSort_srt]; rfl)]
        exact fun h => h.1 h.2
    show (KoreAML.tr ⟨tbl, []⟩ (.and (KoreAML.srt (c.sortName fn.result))
      [restRhs c fn vs, reqPat c (srtOf c fn.result) none])).interpret I e' a ↔ _
    rw [tr_and2, KoreAML.interp_sAnd, hres]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have hin : Inh I σr a := by
      cases hr : c.fnRest fn vs with
      | none => rw [hr] at h; exact h.elim
      | some v =>
        rw [hr] at h
        have hs := elemOf_spec hI (Semantics.fnRest_sorted hr) e'
        rw [(hs.1 a).mp h]
        exact (KoreAML.interp_inhOf_of (S := KoreAML.sym _) hσr1).mp hs.2
    simp only [reqPat]
    rw [KoreAML.tr, KoreAML.interp_sTop hD (by unfold srtOf; rw [trSort_srt]; rfl), KoreAML.interp_inhOf_of hS]
    exact hin
  -- the equation's conclusion at e'
  have hall' : ∀ a, Inh I σr a →
      ((KoreAML.tr ⟨tbl, []⟩ lhs).interpret I e' a ↔ (KoreAML.tr ⟨tbl, []⟩ rhs).interpret I e' a) := fun m0 hm0 => by
    have hP := (KoreAML.trAxiom_at hD hax' e' hg m0).mpr (by
      show (KoreAML.inhOf (KoreAML.trSort tbl KoreAML.R)).interpret I e' m0
      rw [KoreAML.interp_inhOf_of hRv]; exact hm0)
    have hP' : (KoreAML.tr ⟨tbl, []⟩ (.implies KoreAML.R prem
        (.equals (KoreAML.srt (c.sortName fn.result)) KoreAML.R lhs rhs))).interpret I e' m0 := hP
    rw [KoreAML.tr, KoreAML.interp_sImp] at hP'
    obtain ⟨-, himp⟩ := hP'
    have hcon := himp (hprem m0 hm0)
    rw [KoreAML.tr, KoreAML.interp_sEquals hD hc (by rw [trSort_srt]; exact hσr1) hRv hσr2 hσr2] at hcon
    obtain ⟨-, hall⟩ := hcon
    exact hall m0 hm0
  have hcall : ∀ m, (KoreAML.den (symApp c fn.label (GroundTerm.koreList c vs))).interpret I e0 m ↔
      (KoreAML.tr ⟨tbl, []⟩ lhs).interpret I e' m := by
    intro m
    unfold KoreAML.den
    rw [tr_symApp, tr_symApp]
    refine call_congr (e0 := e0) (e' := e') (fn.args.map c.sortName) vs 0 _ _ (by rw [List.length_map]; exact hlen)
      (fun k s w hk hw m => ?_) (fun m => symHead_congr (e := e0) (e' := e') _ m) m
    rw [Nat.zero_add, hXv k s w hk hw]
    obtain ⟨a, -, hsw⟩ := hargsort k s w hk hw
    exact (elemOf_spec hI hsw e0).1 m
  have harity : ∀ a, (KoreAML.tr ⟨tbl, []⟩ lhs).interpret I e' a → Inh I σr a := by
    intro a ha
    refine (KoreAML.interp_inhOf_of (S := KoreAML.sym _) hσr1).mp (symArity_at hI (fn_sig_mem hfnm) e' a ?_)
    rw [tr_symApp] at ha
    have := call_arity (fn.args.map c.sortName) 0 _ (symHead c fn.label) a ha
      (fun k s hk => ?_) (fun _ h => h)
    · exact this
    · rw [Nat.zero_add]
      obtain ⟨w, hw⟩ : ∃ w, vs[k]? = some w := by
        have hjn : k < vs.length := by rw [hlen]; simpa using (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨_, List.getElem?_eq_getElem hjn⟩
      obtain ⟨b, rfl, hsw⟩ := hargsort k s w hk hw
      rw [hXv k _ w hk hw]
      exact (elemOf_spec hI hsw e').2
  constructor
  · intro hm
    have h1 := (hcall m).mp hm
    have h2 := (hall' m (harity m h1)).mp h1
    exact (Res_closed _ e' e0 m).mp ((hrhs m).mp h2)
  · intro hm
    have hm' := (Res_closed _ e0 e' m).mp hm
    have hin : Inh I σr m := by
      cases hr : c.fnRest fn vs with
      | none => rw [hr] at hm; exact hm.elim
      | some v =>
        rw [hr] at hm'
        have hs := elemOf_spec hI (Semantics.fnRest_sorted hr) e'
        rw [(hs.1 m).mp hm']
        exact (KoreAML.interp_inhOf_of (S := KoreAML.sym _) hσr1).mp hs.2
    exact (hcall m).mpr ((hall' m hin).mpr ((hrhs m).mpr hm'))

/-- **A function's rest, in a model.** At values of a function's argument sorts where every clause
fails, and where in the model no clause applies (`RestGuard`) and the clauses' exclusions are scoped
(`ExclScoped`), its application denotes what its rest (`fnRest`) denotes: `ΓFallback` states the
guarded fallback equation there (`sat_rest`), which `fallback_den` reads. -/
theorem rest_den [Inhabited M] (hI : I ⊧ᴵP Γ c) [OvlOK c] (hnn : NamesNumbered c) {fn : Fn} {vs : List GroundTerm}
    (hfn : fn ∈ c.allFns) (hvs : c.sortsOf vs = some fn.args) (hnone : ∀ cl ∈ fn.clauses, Fails c vs cl)
    (hxs : ExclScoped c fn) (hguard : RestGuard c I fn vs) (e : Valuation M) (m : M) :
    (KoreAML.den (symApp c fn.label (GroundTerm.koreList c vs))).interpret I e m ↔ Res c I e (c.fnRest fn vs) m :=
  fallback_den hI hnn hfn hvs (sat_rest hI hfn hvs hnone) hxs hguard e m


/-- What `sortedOK` says of a clause of a function of the semantics (the user's or a sort
predicate's): its patterns have the argument sorts, each of its variables occurs in it (its
patterns, its conditions, its right-hand side, its `ensures` or its right side's predicate), its
`requires` is a Bool, its right-hand side has the result sort and its `ensures` is a Bool, over
some functions' signatures `L`. -/
theorem clause_ctxOccE (hok : c.sortedOK = true) {fn : Fn} (hfn : fn ∈ c.allFns) {cl : Clause} (hcl : cl ∈ fn.clauses) :
    sortsOfTerms c.patCtxAll cl.vars cl.pats = some fn.args ∧
      (∀ i < cl.vars.length, i ∈ varOccsList cl.pats ++ cl.condVars ++ varOccs cl.rhs ++
        (cl.ens.map varOccs).getD [] ++ varOccsCond cl.vars.length cl.post) ∧
      ∃ L, HeadsOK c L ∧ (∀ t, cl.req = some t → sortOfTerm (c.rhsCtx L) cl.vars t = some Srt.bool) ∧
        sortOfTerm (c.rhsCtx L) cl.vars cl.rhs = some fn.result ∧
        (∀ t, cl.ens = some t → sortOfTerm (c.rhsCtx L) cl.vars t = some Srt.bool) := by
  rcases List.mem_append.mp hfn with hu | hp
  · replace hok := Semantics.sortedOK_sorted hok
    simp only [Bool.and_eq_true, List.all_eq_true] at hok
    have h2 := hok.1.2 fn hu cl hcl
    simp only [Semantics.clauseSorted, Bool.and_eq_true, beq_iff_eq] at h2
    replace h2 := h2.1
    obtain ⟨⟨⟨⟨⟨hpats, hb⟩, hreq⟩, hrhs⟩, hens⟩, -⟩ := h2
    refine ⟨sortsOfTerms_all_of_nf hpats, fun i hi => ?_, c.fns.map Fn.sig, fun k hk => ?_, fun t ht => ?_, hrhs, fun t ht => ?_⟩
    · simp only [binds, List.all_eq_true, List.mem_range, List.contains_iff_mem] at hb
      exact hb i hi
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hk
      exact ⟨g, List.mem_append_left _ hg, rfl⟩
    · rw [ht] at hreq
      simpa [reqOK] using hreq
    · rw [ht] at hens
      simpa [reqOK] using hens
  · obtain ⟨hpats, -, hb, hreq, hrhs, hens⟩ := sortPreds_ctx hp cl hcl
    refine ⟨sortsOfTerms_heads c.patCtx (c.collPatSigs ++ c.ovlSigs) cl.vars cl.pats hpats, fun i hi => ?_, [],
      fun k hk => absurd hk List.not_mem_nil, fun t ht => ?_, hrhs, fun t ht => ?_⟩
    · simp only [binds, List.all_eq_true, List.mem_range, List.contains_iff_mem] at hb
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (hb i hi))))
    · rw [ht] at hreq
      simpa [reqOK] using hreq
    · rw [ht] at hens
      simpa [reqOK] using hens

/-- `clause_ctxOccE` where every clause's patterns bind every variable (`hbc`): its patterns have
the argument sorts and bind every variable, its `requires` is a Bool, its right-hand side has the
result sort and its `ensures` is a Bool, over some functions' signatures `L`. -/
theorem clause_ctxE (hok : c.sortedOK = true)
    (hbc : ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, binds cl.vars.length (varOccsList cl.pats) = true)
    {fn : Fn} (hfn : fn ∈ c.allFns) {cl : Clause} (hcl : cl ∈ fn.clauses) :
    sortsOfTerms c.patCtxAll cl.vars cl.pats = some fn.args ∧ (∀ i < cl.vars.length, i ∈ varOccsList cl.pats) ∧
      ∃ L, HeadsOK c L ∧ (∀ t, cl.req = some t → sortOfTerm (c.rhsCtx L) cl.vars t = some Srt.bool) ∧
        sortOfTerm (c.rhsCtx L) cl.vars cl.rhs = some fn.result ∧
        (∀ t, cl.ens = some t → sortOfTerm (c.rhsCtx L) cl.vars t = some Srt.bool) := by
  obtain ⟨h1, -, L, h3, h4, h5, h6⟩ := clause_ctxOccE hok hfn hcl
  refine ⟨h1, fun i hi => ?_, L, h3, h4, h5, h6⟩
  rcases List.mem_append.mp hfn with hu | hp
  · simp only [binds, List.all_eq_true, List.mem_range, List.contains_iff_mem] at hbc
    exact hbc fn hu cl hcl i hi
  · obtain ⟨-, -, hb, -⟩ := sortPreds_ctx hp cl hcl
    simp only [binds, List.all_eq_true, List.mem_range, List.contains_iff_mem] at hb
    exact hb i hi

/-- A clause of a function of a semantics whose clauses' predicates are `\top` (`clausesPreTop`)
has the premise predicate `\top`: the user's by the check, the generated sort predicates' by their
text. -/
theorem clause_preTop (hpreTop : c.clausesPreTop = true) (_hok : c.sortedOK = true) {fn : Fn} (hfn : fn ∈ c.allFns) {cl : Clause}
    (hcl : cl ∈ fn.clauses) : cl.pre = .top :=
  Semantics.allFns_preTop hpreTop fn hfn cl hcl

/-- A clause of a function of a semantics `sortedOK` accepts, whose clauses' patterns bind every
variable, has no existential variable: the user's because an existential variable is outside the
left side (`clauseExOK`), the generated sort predicates' by their text. -/
theorem clause_exsNil (hok : c.sortedOK = true)
    (hbc : ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, binds cl.vars.length (varOccsList cl.pats) = true)
    {fn : Fn} (hfn : fn ∈ c.allFns) {cl : Clause} (hcl : cl ∈ fn.clauses) : cl.exs = [] := by
  rcases List.mem_append.mp hfn with hu | hp
  · exact Semantics.exs_nil_of_patBinds (Semantics.sortedOK_clauseEx hok hu hcl).1 (hbc fn hu cl hcl)
  · exact Semantics.sortPreds_exs hp cl hcl

/-- `clause_ctxE` without the `ensures`. -/
theorem clause_ctx (hok : c.sortedOK = true)
    (hbc : ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, binds cl.vars.length (varOccsList cl.pats) = true)
    {fn : Fn} (hfn : fn ∈ c.allFns) {cl : Clause} (hcl : cl ∈ fn.clauses) :
    sortsOfTerms c.patCtxAll cl.vars cl.pats = some fn.args ∧ (∀ i < cl.vars.length, i ∈ varOccsList cl.pats) ∧
      ∃ L, HeadsOK c L ∧ (∀ t, cl.req = some t → sortOfTerm (c.rhsCtx L) cl.vars t = some Srt.bool) ∧
        sortOfTerm (c.rhsCtx L) cl.vars cl.rhs = some fn.result :=
  let ⟨h1, h2, L, h3, h4, h5, _⟩ := clause_ctxE hok hbc hfn hcl
  ⟨h1, h2, L, h3, h4, h5⟩

/-- A semantics `okM` accepts has clauses whose patterns bind every variable (`clauseOK`). -/
theorem _root_.KCore.Semantics.okM_clauseBinds {c : Semantics} (h : c.okM = true) :
    ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, binds cl.vars.length (varOccsList cl.pats) = true := by
  intro fn hfn cl hcl
  simp only [Semantics.okM, Bool.and_eq_true] at h
  have hf := h.1.1.2
  simp only [Semantics.fnsOK, Semantics.fnOK, List.all_eq_true] at hf
  have h2 := hf fn hfn cl hcl
  simp only [Semantics.clauseOK, Bool.and_eq_true] at h2
  exact h2.1.1.1.2

/-- A semantics `ok` accepts has clauses whose patterns bind every variable (`clauseOK`). -/
theorem _root_.KCore.Semantics.ok_clauseBinds {c : Semantics} (h : c.ok = true) :
    ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, binds cl.vars.length (varOccsList cl.pats) = true :=
  Semantics.okM_clauseBinds (Semantics.okM_of_ok h)

/-- The sort predicates' right-hand sides are domain values. -/
theorem sortPreds_rhs {fn : Fn} (hfn : fn ∈ c.sortPreds) : ∀ cl ∈ fn.clauses, ∃ s lit, cl.rhs = .dv s lit := by
  simp only [Semantics.sortPreds, List.cons_append, List.nil_append, List.mem_cons,
    List.mem_filterMap, Option.map_eq_some_iff] at hfn
  rcases hfn with rfl | rfl | ⟨X, _, _, _, rfl⟩ <;> intro cl hcl <;>
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hcl
  · subst hcl; exact ⟨_, _, rfl⟩
  · rcases hcl with rfl | rfl <;> exact ⟨_, _, rfl⟩
  · rcases hcl with rfl | rfl <;> exact ⟨_, _, rfl⟩

/-- Every function's clauses are match independent: `Hyp` says so of the user's, and a sort
predicate's right-hand side has no variable. -/
theorem MatchIndependentAll_of (hy : HypCore c) : MatchIndependentAll c := by
  intro f fn hfn cl hcl
  obtain ⟨hmem, -⟩ := lookupFn_spec hfn
  rcases List.mem_append.mp hmem with hu | hp
  · exact hy.2.2.2.2.2.1 fn hu cl hcl
  · refine ⟨fun vs σ σ' _ _ _ _ _ _ _ => ?_, fun hne => absurd (Semantics.sortPreds_exs hp cl hcl) hne⟩
    refine Or.inl ⟨Semantics.sortPreds_exs hp cl hcl, Semantics.sortPreds_exs hp cl hcl, rfl, rfl,
      fun i hi => absurd hi ?_, fun t ht => ?_⟩
    · obtain ⟨s', lit, hr⟩ := sortPreds_rhs hp cl hcl
      rw [hr, varOccs]
      exact List.not_mem_nil
    · rw [sortPreds_ens hp cl hcl] at ht; cases ht

/-- The clauses of one priority are coherent: `Hyp` says each user function's equations agree and
its clauses are match independent; a sort predicate's two clauses are of different priorities. -/
theorem CoherentAll_of (hy : HypCore c) : CoherentAll c :=
  coherentAll_of_parts (MatchIndependentAll_of hy) fun f fn hfn => by
    obtain ⟨hmem, -⟩ := lookupFn_spec hfn
    rcases List.mem_append.mp hmem with hu | hp
    · exact hy.2.2.2.2.1 fn hu
    · exact sortPreds_agree hp

/-- **Every function has at most one result where its equations agree and its clauses are match
independent**: the user's functions by the
hypotheses, a sort predicate's because its right-hand sides have no variable and its clauses
agree. Nothing else of the semantics is read. -/
theorem fnDet_of_agree {c : Semantics} (h3 : ∀ fn ∈ c.fns, ClausesAgree c fn)
    (h4 : ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, MatchIndependent c cl) : FnDet c :=
  fnDet_of_coherent (coherentAll_of_parts (fun f fn hfn cl hcl => by
      obtain ⟨hmem, -⟩ := lookupFn_spec hfn
      rcases List.mem_append.mp hmem with hu | hp
      · exact h4 fn hu cl hcl
      · refine ⟨fun vs σ σ' _ _ _ _ _ _ _ => ?_, fun hne => absurd (Semantics.sortPreds_exs hp cl hcl) hne⟩
        refine Or.inl ⟨Semantics.sortPreds_exs hp cl hcl, Semantics.sortPreds_exs hp cl hcl, rfl, rfl,
          fun i hi => absurd hi ?_, fun t ht => ?_⟩
        · obtain ⟨s', lit, hr⟩ := sortPreds_rhs hp cl hcl
          rw [hr, varOccs]
          exact List.not_mem_nil
        · rw [sortPreds_ens hp cl hcl] at ht; cases ht)
    fun f fn hfn => by
      obtain ⟨hmem, -⟩ := lookupFn_spec hfn
      rcases List.mem_append.mp hmem with hu | hp
      · exact h3 fn hu
      · exact sortPreds_agree hp)

/-- **Where every function has at most one result, a clause is `Witnessed` exactly where some
values satisfy its conditions**: the second half of `Witnessed`'s `requires` conjunct (no result
but `true`) is then the functionality of `EvalTerm`, and its last conjunct (the predicate has no
truth value but `true`) that of `Holds`. -/
theorem _root_.KCore.Clause.witnessedDet_iff_of_fnDet {c : Semantics} (hd : FnDet c) (cl : Clause) :
    cl.Witnessed c ↔
      ∃ σ, c.WellSortedAt cl.vars cl.condVars σ ∧
        (∀ t, cl.req = some t → EvalTerm c σ t (some (bool true))) ∧ Holds c cl.vars.length σ cl.pre true :=
  ⟨fun ⟨σ, h1, h2, h3, _⟩ => ⟨σ, h1, fun t ht => (h2 t ht).1, h3⟩,
   fun ⟨σ, h1, h2, h3⟩ =>
    ⟨σ, h1, fun t ht => ⟨h2 t ht, fun _ hr => EvalTerm.functional_of_fnDet hd hr (h2 t ht)⟩, h3,
      fun _ hb => Holds.functional_of_fnDet hd hb h3⟩⟩

theorem heads_app {f : Sym} {ts : List Term} {P : Sym → Prop} (h : ∀ g ∈ Term.heads (.app f ts), P g) :
    P f ∧ ∀ g ∈ Term.headsList ts, P g := by
  rw [Term.heads] at h
  exact ⟨h f (List.mem_cons_self ..), fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

theorem kore_app_plain (hnm : NamesPlain c) {vs : List KoreAML.Var} {f : Sym} {k0 : CtorSig}
    (h0 : lookupSig c.ctorSigs f = some k0) (ts : List Term) {t : VarTable} :
    KoreAML.tr ⟨t, []⟩ (Term.kore c vs (.app f ts)) =
      KoreAML.trArgs ⟨t, []⟩ (KoreAML.sym (.symbol (c.symName f))) (Term.koreList c vs ts) := by
  rw [kore_app, ctor_writes_irs hnm h0, KoreAML.tr_app0]

theorem injApp_empty {e : Valuation M} {A B : String} {φ : KoreAML.P} (h : ∀ m, ¬ φ.interpret I e m) (m : M) :
    ¬ (KoreAML.appList (KoreAML.sym (.symbol "inj")) [KoreAML.Cons.sortP A, KoreAML.Cons.sortP B, φ]).interpret I e m := by
  simp only [KoreAML.appList]
  intro hm
  obtain ⟨_, b, _, hb, _⟩ := KoreAML.interp_app.mp hm
  exact h b hb

/-- In the model `I`, an overloading symbol applied to the elements of values of its argument sorts
is: where no function overload covers them, the element of their normal form (`norm`); where the
function overload `kg` covers them, what `kg`'s application to the elements of the stripped
arguments is, lifted to the symbol's result sort (nothing where that application denotes nothing).
Every model of `Γ` has it (`normDen_of`, FaithfulNeg.lean). -/
def NormDen [Inhabited M] (c : Semantics) (I : Interpretation KoreAML.Sym M) : Prop :=
  (∀ {f : Sym} {o : OvlSig} {ws : List GroundTerm}, c.lookupOvl f = some o → c.sortsOf ws = some o.sig.args →
    c.fnCover f ws = none → ∀ (e : Valuation M) m, (KoreAML.den (symApp c f (GroundTerm.koreList c ws))).interpret I e m ↔
      (den c (c.norm f ws)).interpret I e m) ∧
  ∀ {f : Sym} {o : OvlSig} {ws : List GroundTerm} {kg : CtorSig} {r : Option GroundTerm},
    c.lookupOvl f = some o → c.sortsOf ws = some o.sig.args → c.fnCover f ws = some kg →
    (∀ ps, symApp c kg.name ps = .app ⟨⟨c.symName kg.name⟩⟩ [] ps) → (∀ v, r = some v → c.sortOf v = some kg.result) →
    ∀ (e : Valuation M),
      (∀ m, (KoreAML.den (symApp c kg.name (GroundTerm.koreList c (stripAll kg.args o.sig.args ws)))).interpret I e m ↔
        Res c I e r m) →
      ∀ m, (KoreAML.den (symApp c f (GroundTerm.koreList c ws))).interpret I e m ↔
        Res c I e (r.map (lift kg.result o.sig.result)) m

section
variable [Inhabited M] (hI : I ⊧ᴵP Γ c) [OvlOK c] (hnn : NamesNumbered c) (hsc : SortCtx c) (hst : Stage1 c)
  (hok : c.sortedOK = true) (hbc : ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, binds cl.vars.length (varOccsList cl.pats) = true) (hmi : CoherentAll c) (hnd : NormDen c I)
  (hrg : RestGuards c I) (hxs : ExclScopeds c)
include hI hnn hsc hst hok hbc hmi hnd hrg hxs

mutual
  /-- **L3, functions.** A function of the semantics that is callable in the first stage, at
  arguments of its sorts, applied to their elements, is what its result denotes. -/
  theorem eval_den (hpreTop : c.clausesPreTop = true) : ∀ {f : Sym} {ws : List GroundTerm} {r : Option GroundTerm}, Eval c f ws r →
      ∀ {fn : Fn}, c.lookupFn f = some fn → c.sortsOf ws = some fn.args → Callable c f →
      ∀ (e : Valuation M) m, (KoreAML.den (symApp c f (GroundTerm.koreList c ws))).interpret I e m ↔ Res c I e r m
    | _, _, _, .clause (fn := fn') (cl := cl) (σ := σ') hfn' hcl hσ' hmatch hreq _ _ _ hrhs hens _, fn, hfn, hws, hcall, e, m => by
      rw [hfn] at hfn'; cases hfn'
      obtain ⟨hlows, -⟩ := hcall fn' hfn
      have hol := hlows cl hcl
      have hmem := (lookupFn_spec hfn).1
      obtain ⟨hpats, hbinds, L, hL, hreqs, hrhss, henss⟩ := clause_ctxE hok hbc hmem hcl
      obtain ⟨hplain, hcalls⟩ := hst.2.2 fn' hmem cl hcl
      have hr : ∀ v, _ = some v → c.sortOf v = some fn'.result := fun v hv => EvalTerm.sorted hsc hrhs hL hσ' hrhss hv
      exact clause_eq hI hnn hsc.trans hfn hcl hol (clause_preTop (hpreTop := hpreTop) hok hmem hcl) (clause_exsNil hok hbc hmem hcl) hws hσ' hmatch hplain hpats hbinds
        (fun t ht => varOccs_lt t (hreqs t ht)) (varOccs_lt _ hrhss) (fun t ht => varOccs_lt t (henss t ht)) hr
        (fun tbl e' hag t ht m' => evalTerm_den (hpreTop := hpreTop) (hreq t ht) hL hσ' (canonVars_length c cl.vars) hag (hreqs t ht)
          (fun g hg => hcalls g (List.mem_append_left _ (List.mem_append_right _ (by rw [ht]; exact hg)))) m')
        (fun tbl e' hag => right_iff hI hnn hmem hr
          (fun m' => evalTerm_den (hpreTop := hpreTop) hrhs hL hσ' (canonVars_length c cl.vars) hag hrhss
            (fun g hg => hcalls g (List.mem_append_left _ (List.mem_append_left _ hg))) m')
          (fun t ht m' => evalTerm_den (hpreTop := hpreTop) (hens t ht) hL hσ' (canonVars_length c cl.vars) hag (henss t ht)
            (fun g hg => hcalls g (List.mem_append_right _ (by rw [ht]; exact hg))) m'))
        e m
    | _, _, _, .rest (fn := fn') hfn' hnone, fn, hfn, hws, _, e, m => by
      rw [hfn] at hfn'; cases hfn'
      obtain ⟨hmem, hlab⟩ := lookupFn_spec hfn
      have h := rest_den hI hnn hmem hws hnone (hxs _ hmem _ hws hnone) (hrg _ hmem _ hws hnone) e m
      rwa [hlab] at h
    | _, _, _, h@(.ensFails ..), fn, hfn, hws, hcall, e, m => by
      -- a callable function has a value at every argument list of its sorts, so none is its result
      obtain ⟨v, hv⟩ := (hcall fn hfn).2 _ hws
      exact absurd (Eval.functional hmi h hv) (by simp)
    | _, _, _, .clauseEx (fn := fn') hfn' hcl _ _ _ _ _ hne _ _ _ _, fn, hfn, _, _, _, _ => by
      rw [hfn] at hfn'; cases hfn'
      exact absurd (clause_exsNil hok hbc (lookupFn_spec hfn).1 hcl) hne
    | _, _, _, .exNone (fn := fn') hfn' hcl hne _ _ _ _ _ _ _, fn, hfn, _, _, _, _ => by
      rw [hfn] at hfn'; cases hfn'
      exact absurd (clause_exsNil hok hbc (lookupFn_spec hfn).1 hcl) hne
  termination_by structural _ _ _ h => h
  /-- **L3, terms.** A well-sorted right-hand side or `requires` whose symbols are callable in the
  first stage, at a valuation that agrees with a well-sorted σ, translates to what its result
  under σ denotes: the value's element, or nothing where it is undefined. -/
  theorem evalTerm_den (hpreTop : c.clausesPreTop = true) : ∀ {σ : Subst} {t : Term} {r : Option GroundTerm}, EvalTerm c σ t r →
      ∀ {L : List CtorSig} {vars : List Srt} {vs : List KoreAML.Var} {tbl : VarTable} {e : Valuation M} {s : Srt},
      HeadsOK c L → c.WellSorted vars σ → vs.length = vars.length → Agrees c I tbl vs σ e →
      sortOfTerm (c.rhsCtx L) vars t = some s → (∀ f ∈ Term.heads t, CallsAll c (Callable c) f) →
      ∀ m, (KoreAML.tr ⟨tbl, []⟩ (Term.kore c vs t)).interpret I e m ↔ Res c I e r m
    | _, _, _, .var (i := i), L, vars, vs, tbl, e, s, hL, hσ, hvs, hag, ht, _, m => by
      have hi := sortOfTerm_var.mp ht
      have hlt : i < vs.length := by rw [hvs]; exact (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨v, hv, -⟩ := hσ i s hi
      rw [hv, tr_var]
      exact hag i v hlt hv m
    | _, _, _, .dv (s := s') (lit := lit), _, _, vs, tbl, e, _, _, _, _, _, _, _, m => by
      show _ ↔ (den c (.dv s' lit)).interpret I e m
      rw [Term.kore]; unfold den KoreAML.den; rw [GroundTerm.kore]; unfold srtOf
      rw [KoreAML.tr_dv, KoreAML.tr_dv]
    | _, _, _, .inj (a := a) (b := b) (t := t) (r := r) h', L, vars, vs, tbl, e, s, hL, hσ, hvs, hag, ht, hcall, m => by
      obtain ⟨hab, ht', -⟩ := sortOfTerm_inj.mp ht
      rw [Term.heads] at hcall
      have ih := evalTerm_den (hpreTop := hpreTop) h' hL hσ hvs hag ht' hcall
      rw [Term.kore, KoreAML.tr_injP]
      cases r with
      | none =>
        simp only [Option.map_none, Res, iff_false]
        exact injApp_empty (fun m h => ((ih m).mp h)) m
      | some w =>
        have hw := EvalTerm.sorted hsc h' hL hσ ht' rfl
        simp only [Option.map_some, Res, CellCollection.inject_nil]
        rcases injNormal_cases a b w with ⟨a', a'', w', rfl, hn⟩ | hn
        · rw [hn]
          obtain ⟨h1, -, h3, rfl⟩ := sortOf_inj.mp hw
          obtain ⟨x, hx, hxs⟩ := den_single hI h3 e
          rw [injApp_congr ih m]
          show (KoreAML.appList _ [_, _, den c (.inj a' a w')]).interpret I e m ↔ _
          rw [den_inj, den_inj]
          exact coh_at hI h1 hab hx hxs m
        · rw [hn, den_inj]
          exact injApp_congr ih m
    | _, _, _, .ctor (f := f) (ts := ts) (rs := rs) hk hts, L, vars, vs, tbl, e, s, hL, hσ, hvs, hag, ht, hcall, m => by
      obtain ⟨k, hk', hargs, -⟩ := sortOfTerm_app.mp ht
      obtain ⟨k0, hk0⟩ := Option.isSome_iff_exists.mp hk
      obtain ⟨-, hcalls⟩ := heads_app hcall
      have ih := evalTerms_den (hpreTop := hpreTop) hts hL hσ hvs hag hargs hcalls
      rw [kore_app_plain hnn.1 hk0]
      cases hall : allSome rs with
      | none =>
        simp only [Option.map_none, Res, iff_false]
        exact ih.2 hall _ m
      | some ws =>
        simp only [Option.map_some, Res]
        rw [den_ctor]
        exact ih.1 ws hall _ _ (fun _ => Iff.rfl) m
    | _, _, _, .hook (f := f) (rs := rs) (r := r) hk hhk hts hh hund, L, vars, vs, tbl, e, s, hL, hσ, hvs, hag, ht, hcall, m => by
      obtain ⟨k, hk', hargs, -⟩ := sortOfTerm_app.mp ht
      obtain ⟨hks, hkn⟩ := rhs_lookup_hook hk hhk hk'
      obtain ⟨-, hcalls⟩ := heads_app hcall
      have ih := evalTerms_den (hpreTop := hpreTop) hts hL hσ hvs hag hargs hcalls
      rw [kore_app, tr_symApp]
      cases hall : allSome rs with
      | none =>
        rw [hund hall]
        simp only [Res, iff_false]
        exact ih.2 hall _ m
      | some ws =>
        have hv := hh ws hall
        have hws := EvalTerms.sorted hsc hts hL hσ hargs hall
        have hax := sat_hookRes hI hks hws (by rw [hkn]; exact hv)
        have hgr := (KoreAML.interp_equal (defOK hI)).mp (hax e default) m
        rw [hkn] at hgr
        unfold KoreAML.den at hgr
        rw [tr_symApp] at hgr
        rw [ih.1 ws hall _ _ (fun _ => Iff.rfl) m, hgr]
        cases r with
        | none => simp [Res, Pattern.interpret]
        | some v => rfl
    | _, _, _, .param (f := f) (rs := rs) (r := r) hk hhk hp hts hr, L, vars, vs, tbl, e, s, hL, hσ, hvs, hag, ht, hcall, m => by
      obtain ⟨k, hk', hargs, -⟩ := sortOfTerm_app.mp ht
      obtain ⟨kp, hkp, rfl, hkn⟩ := rhs_lookup_param hk hhk hp hk'
      obtain ⟨-, hcalls⟩ := heads_app hcall
      have ih := evalTerms_den (hpreTop := hpreTop) hts hL hσ hvs hag hargs hcalls
      rw [kore_app, tr_symApp]
      cases hall : allSome rs with
      | none =>
        rw [hr, hall]
        simp only [Option.bind_none, Res, iff_false]
        exact ih.2 hall _ m
      | some ws =>
        have hws := EvalTerms.sorted hsc hts hL hσ hargs hall
        have hax := sat_dom hI (Or.inr (Or.inl ⟨kp, ws, hkp, hws, rfl⟩))
        have hgr := (KoreAML.interp_equal (defOK hI)).mp (hax e default) m
        rw [hkn] at hgr
        unfold KoreAML.den at hgr
        rw [tr_symApp] at hgr
        rw [ih.1 ws hall _ _ (fun _ => Iff.rfl) m, hgr, hr, hall]
        simp only [Option.bind_some, CellCollection.valueSort_nil]
        cases c.paramVal f ws with
        | none => simp [Res, Pattern.interpret]
        | some v => rfl
    | _, _, _, .call (f := f) (rs := rs) (vs := ws) hk hh hts hvs' hf hp, L, vars, vs, tbl, e, s, hL, hσ, hvs, hag, ht, hcall, m => by
      obtain ⟨k, hk', hargs, -⟩ := sortOfTerm_app.mp ht
      obtain ⟨fn, hfnm, rfl, hlook⟩ := rhs_lookup_call hsc hL hk hh hp (Eval.lookupFn_ne hf) hk'
      obtain ⟨hcf, hcalls⟩ := heads_app hcall
      have ih := evalTerms_den (hpreTop := hpreTop) hts hL hσ hvs hag hargs hcalls
      have hws := EvalTerms.sorted hsc hts hL hσ hargs hvs'
      rw [kore_app, tr_symApp, ih.1 ws hvs' _ _ (fun _ => Iff.rfl) m]
      have := eval_den (hpreTop := hpreTop) hf hlook hws hcf.1 e m
      unfold KoreAML.den at this
      rw [tr_symApp] at this
      exact this
    | _, _, _, .callUndef (f := f) (rs := rs) hk hh hts hvs' hp, L, vars, vs, tbl, e, s, hL, hσ, hvs, hag, ht, hcall, m => by
      obtain ⟨k, hk', hargs, -⟩ := sortOfTerm_app.mp ht
      obtain ⟨-, hcalls⟩ := heads_app hcall
      have ih := evalTerms_den (hpreTop := hpreTop) hts hL hσ hvs hag hargs hcalls
      rw [kore_app, tr_symApp]
      simp only [Res, iff_false]
      exact ih.2 hvs' _ m
    | _, _, _, .ovlFn (f := f) (rs := rs) (vs := ws) (o := o) (kg := kg) (r := r) hk ho hts hvs' hlo hcov hf,
        L, vars, vs, tbl, e, s, hL, hσ, hvs, hag, ht, hcall, m => by
      obtain ⟨k, hk', hargs, -⟩ := sortOfTerm_app.mp ht
      obtain ⟨o', hlo', rfl⟩ := rhs_lookup_ovl hsc hL hk' ho
      rw [hlo] at hlo'; cases hlo'
      obtain ⟨hcf, hcalls⟩ := heads_app hcall
      have ih := evalTerms_den (hpreTop := hpreTop) hts hL hσ hvs hag hargs hcalls
      have hws := EvalTerms.sorted hsc hts hL hσ hargs hvs'
      obtain ⟨fn, hfn, hlook, hsig, hkg, hb, -, hus⟩ :=
        OvlLaws.fnCover_fn_ovlF ((inferInstance : OvlOK c).hyp hsc.trans).fnFacts hlo hws hcov
      have hname : kg.name = fn.label := by rw [hsig]
      have hres : kg.result = fn.result := by rw [hsig]
      have hgd := eval_den (hpreTop := hpreTop) hf hlook hus (hcf.2 o hlo kg hkg hb) e
      rw [kore_app, tr_symApp, ih.1 ws hvs' _ _ (fun _ => Iff.rfl) m]
      have := hnd.2 hlo hws hcov (namesNumbered_cover hnn hlo hcov)
        (fun v hv => by rw [hres]; exact Eval.sorted hsc hf hlook hus hv) e hgd m
      unfold KoreAML.den at this
      rw [tr_symApp] at this
      exact this
    | _, _, _, .ovl (f := f) (rs := rs) hk ho hts hnf, L, vars, vs, tbl, e, s, hL, hσ, hvs, hag, ht, hcall, m => by
      obtain ⟨k, hk', hargs, -⟩ := sortOfTerm_app.mp ht
      obtain ⟨o, hlo, rfl⟩ := rhs_lookup_ovl hsc hL hk' ho
      obtain ⟨-, hcalls⟩ := heads_app hcall
      have ih := evalTerms_den (hpreTop := hpreTop) hts hL hσ hvs hag hargs hcalls
      rw [kore_app, tr_symApp]
      cases hall : allSome rs with
      | none =>
        simp only [Option.map_none, Res, iff_false]
        exact ih.2 hall _ m
      | some ws =>
        have hws := EvalTerms.sorted hsc hts hL hσ hargs hall
        simp only [Option.map_some, Res]
        rw [ih.1 ws hall _ _ (fun _ => Iff.rfl) m]
        have := hnd.1 hlo hws (hnf ws hall) e m
        unfold KoreAML.den at this
        rw [tr_symApp] at this
        exact this
  termination_by structural _ _ _ h => h
  theorem evalTerms_den (hpreTop : c.clausesPreTop = true) : ∀ {σ : Subst} {ts : List Term} {rs : List (Option GroundTerm)}, EvalTerms c σ ts rs →
      ∀ {L : List CtorSig} {vars : List Srt} {vs : List KoreAML.Var} {tbl : VarTable} {e : Valuation M} {ss : List Srt},
      HeadsOK c L → c.WellSorted vars σ → vs.length = vars.length → Agrees c I tbl vs σ e →
      sortsOfTerms (c.rhsCtx L) vars ts = some ss → (∀ f ∈ Term.headsList ts, CallsAll c (Callable c) f) →
      (∀ ws, allSome rs = some ws → ∀ (acc acc' : KoreAML.P), (∀ m, acc.interpret I e m ↔ acc'.interpret I e m) →
        ∀ m, (KoreAML.trArgs ⟨tbl, []⟩ acc (Term.koreList c vs ts)).interpret I e m ↔
          (KoreAML.trArgs ⟨[], []⟩ acc' (GroundTerm.koreList c ws)).interpret I e m) ∧
      (allSome rs = none → ∀ (acc : KoreAML.P) m, ¬ (KoreAML.trArgs ⟨tbl, []⟩ acc (Term.koreList c vs ts)).interpret I e m)
    | _, _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _ => by
      refine ⟨fun ws hws acc acc' hacc m => ?_, fun h => by simp [allSome] at h⟩
      simp only [allSome, Option.some.injEq] at hws
      subst hws
      rw [Term.koreList, GroundTerm.koreList, KoreAML.trArgs_nil, KoreAML.trArgs_nil]
      exact hacc m
    | _, _, _, .cons (t := t) (ts := ts) (r := r) (rs := rs) h hs, L, vars, vs, tbl, e, ss, hL, hσ, hvs, hag, ht, hcall => by
      obtain ⟨s, ss', h1, h2, -⟩ := sortsOfTerms_cons.mp ht
      rw [Term.headsList] at hcall
      have ih1 := evalTerm_den (hpreTop := hpreTop) h hL hσ hvs hag h1 (fun g hg => hcall g (List.mem_append_left _ hg))
      have ih2 := evalTerms_den (hpreTop := hpreTop) hs hL hσ hvs hag h2 (fun g hg => hcall g (List.mem_append_right _ hg))
      constructor
      · intro ws hws acc acc' hacc m
        simp only [allSome, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hws
        obtain ⟨w, rfl, ws', hws', rfl⟩ := hws
        rw [Term.koreList, GroundTerm.koreList, KoreAML.trArgs_cons, KoreAML.trArgs_cons]
        exact ih2.1 ws' hws' _ _ (KoreAML.interp_app_congr hacc ih1) m
      · intro hn acc m
        rw [Term.koreList, KoreAML.trArgs_cons]
        cases r with
        | none =>
          exact trArgs_empty (fun m' hm' => by
            obtain ⟨_, b, _, hb, _⟩ := KoreAML.interp_app.mp hm'
            exact (ih1 b).mp hb) _ m
        | some w =>
          cases hrs : allSome rs with
          | none => exact ih2.2 hrs _ m
          | some ws' => simp [allSome, hrs] at hn
  termination_by structural _ _ _ h => h
end

end

end

/-! ## L4. A rule's step -/

section
variable {c : Semantics} {M : Type} {I : Interpretation KoreAML.Sym M}

/-- The valuation of a rule's axiom gives the rule's variable `i` its value's element. -/
noncomputable def ruleVal [Inhabited M] (c : Semantics) (I : Interpretation KoreAML.Sym M) (nvars : Nat)
    (σ : Subst) : VarKey → M
  | .evar n _ => match varIdx nvars n with
    | some i => match σ.lookup i with
      | some v => elemOf c I v
      | none => default
    | none => default
  | _ => default

/-- What `sortedOK` says of a rule. -/
theorem rule_ctx (hok : c.sortedOK = true) {r : Rule} (hr : r ∈ c.rules) :
    sortOfTerm c.patCtxAll r.vars r.lhs = some topCellSort ∧
      (∀ t, r.req = some t → sortOfTerm (c.rhsCtx (c.fns.map Fn.sig)) r.vars t = some Srt.bool) ∧
      sortOfTerm (c.rhsCtx (c.fns.map Fn.sig)) r.vars r.rhs = some topCellSort := by
  replace hok := Semantics.sortedOK_sorted hok
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  have h := hok.2 r hr
  simp only [Semantics.ruleSorted, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, -⟩, -⟩, -⟩, hreq⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hrhs⟩ := h
  replace hl := sortOfTerm_all_of_nf hl
  refine ⟨hl, fun t ht => ?_, hrhs⟩
  · rw [ht] at hreq
    simpa [reqOK] using hreq

/-- What `sortedOK` says of a rule's `ensures`: a Bool. -/
theorem rule_ctx_ens (hok : c.sortedOK = true) {r : Rule} (hr : r ∈ c.rules) :
    ∀ t, r.ens = some t → sortOfTerm (c.rhsCtx (c.fns.map Fn.sig)) r.vars t = some Srt.bool := by
  replace hok := Semantics.sortedOK_sorted hok
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  have h := hok.2 r hr
  simp only [Semantics.ruleSorted, Bool.and_eq_true, beq_iff_eq] at h
  intro t ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, hens⟩, -⟩, -⟩, -⟩, -⟩ := h
  rw [ht] at hens
  simpa [reqOK] using hens

theorem fns_headsOK : HeadsOK c (c.fns.map Fn.sig) := fun k hk => by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hk
  exact ⟨g, List.mem_append_left _ hg, rfl⟩

theorem top_numbered : topCellSort < nRegSorts + c.sortNames.length :=
  Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _)

/-- The axiom of a rule without competitors (`prioRuleK` with no rule of a smaller priority). -/
def ruleAxiom (c : Semantics) (r : Rule) : Kore.Axiom :=
  let C := srtOf c topCellSort
  let vs := canonVars c r.vars
  let right : Kore.Pattern := .and C [Term.kore c vs r.rhs, reqPat c C (r.ens.map (Term.kore c vs))]
  { sortVars := [],
    pattern := .rewrites C (.and C [Term.kore c vs r.lhs, reqPat c C (r.req.map (Term.kore c vs)),
      .ceil C C right]) right,
    attributes := [] }

/-- A configuration's element is in the configuration sort, as a rule's axiom writes it. -/
theorem elemOf_top [Inhabited M] {T : Premises KoreAML.Sym} [SndIn c T] (hI : I ⊧ᴵP T) [OvlOK c] (x : Config c) (tbl : VarTable) (e : Valuation M) :
    (KoreAML.inhOf (KoreAML.trSort tbl (srtOf c topCellSort))).interpret I e (elemOf c I x.val) := by
  unfold srtOf; rw [trSort_srt]; exact (elemOf_spec hI x.property e).2

/-- `⌈rhs⌉` at the configuration sort holds of every element of that sort where `rhs` denotes a
configuration's element: the premise of a rule's axiom that its right-hand side is defined. -/
theorem ceil_rhs_at [Inhabited M] (hI : I ⊧ᴵP Γ c) [OvlOK c] {tbl : VarTable} {e : Valuation M} {φ : Kore.Pattern}
    {y : Config c} (hφ : ∀ b, (KoreAML.tr ⟨tbl, []⟩ φ).interpret I e b ↔ (den c y.val).interpret I e b)
    {a : M} (ha : (KoreAML.inhOf (KoreAML.trSort tbl (srtOf c topCellSort))).interpret I e a) :
    (KoreAML.tr ⟨tbl, []⟩ (.ceil (srtOf c topCellSort) (srtOf c topCellSort) φ)).interpret I e a := by
  have hD := defOK hI
  have hc := sat_sigItem hI (sig_ceilDef (c := c))
  obtain ⟨σC, hσC1, hσC2⟩ := sortSing hI (top_numbered (c := c))
  have hSC : ∀ b, (KoreAML.trSort tbl (srtOf c topCellSort)).interpret I e b ↔ b = σC := by
    unfold srtOf; rw [trSort_srt]; exact hσC1
  obtain ⟨b, hb, hbs⟩ := den_single hI y.property e
  have hφs : ∀ b', (KoreAML.tr ⟨tbl, []⟩ φ).interpret I e b' → Inh I σC b' := fun b' hb' => by
    rw [(hb b').mp ((hφ b').mp hb')]
    exact (KoreAML.interp_inhOf_of (S := KoreAML.sym _) hσC1).mp hbs
  rw [KoreAML.tr, KoreAML.interp_sCeil hD hc hSC hSC hσC2 hσC2 hφs]
  exact ⟨⟨b, (hφ b).mpr ((hb b).mpr rfl)⟩, (KoreAML.interp_inhOf_of hSC).mp ha⟩

/-- A `requires` or an `ensures` that evaluates to `true` holds of every element of the
configuration sort: `reqPat` is `⊤` without one and `⌈t = true⌉` with one. -/
theorem reqPat_holds [Inhabited M] {T : Premises KoreAML.Sym} [SndIn c T] (hI : I ⊧ᴵP T) [OvlOK c] {tbl : VarTable} {e : Valuation M}
    {vs : List KoreAML.Var} {q : Option Term}
    (hq : ∀ t, q = some t → ∀ b, (KoreAML.tr ⟨tbl, []⟩ (Term.kore c vs t)).interpret I e b ↔
      (den c (bool true)).interpret I e b)
    {a : M} (ha : (KoreAML.inhOf (KoreAML.trSort tbl (srtOf c topCellSort))).interpret I e a) :
    (KoreAML.tr ⟨tbl, []⟩ (reqPat c (srtOf c topCellSort) (q.map (Term.kore c vs)))).interpret I e a := by
  have hD := defOK hI
  have hc := sat_sigItem hI (sig_ceilDef (c := c))
  obtain ⟨σC, hσC1, hσC2⟩ := sortSing hI (top_numbered (c := c))
  obtain ⟨σB, hσB1, hσB2⟩ := sortSing hI (bool_numbered (c := c))
  have hSC : ∀ b, (KoreAML.trSort tbl (srtOf c topCellSort)).interpret I e b ↔ b = σC := by
    unfold srtOf; rw [trSort_srt]; exact hσC1
  have haC : Inh I σC a := (KoreAML.interp_inhOf_of hSC).mp ha
  cases hqq : q with
  | none =>
    simp only [Option.map_none, reqPat]
    rw [KoreAML.tr, KoreAML.interp_sTop hD (by unfold srtOf; rw [trSort_srt]; rfl), KoreAML.interp_inhOf_of hSC]
    exact haC
  | some t =>
    simp only [Option.map_some, reqPat]
    rw [KoreAML.tr, KoreAML.interp_sEquals hD hc (by rw [trSort_srt]; exact hσB1) hSC hσB2 hσC2]
    refine ⟨haC, fun b _ => ?_⟩
    rw [hq t hqq b, KoreAML.tr_dv]
    show (den c (bool true)).interpret I e b ↔ _
    unfold den KoreAML.den bool
    rw [GroundTerm.kore, KoreAML.tr_dv]
    exact Iff.rfl

/-- A rule's right side `rhs ∧ ens` denotes the configuration the right-hand side denotes, where
`ens` holds of every element of the configuration sort. -/
theorem right_den [Inhabited M] (hI : I ⊧ᴵP Γ c) [OvlOK c] {tbl : VarTable} {e : Valuation M}
    {φ ψ : Kore.Pattern} {y : Config c}
    (hφ : ∀ b, (KoreAML.tr ⟨tbl, []⟩ φ).interpret I e b ↔ (den c y.val).interpret I e b)
    (hψ : ∀ a, (KoreAML.inhOf (KoreAML.trSort tbl (srtOf c topCellSort))).interpret I e a →
      (KoreAML.tr ⟨tbl, []⟩ ψ).interpret I e a) :
    ∀ b, (KoreAML.tr ⟨tbl, []⟩ (.and (srtOf c topCellSort) [φ, ψ])).interpret I e b ↔
      (den c y.val).interpret I e b := by
  intro b
  rw [tr_and2, KoreAML.interp_sAnd]
  refine ⟨fun h => (hφ b).mp h.1, fun h => ⟨(hφ b).mpr h, hψ b ?_⟩⟩
  obtain ⟨b0, hb0, hbs⟩ := den_single hI y.property e
  rw [(hb0 b).mp h]
  unfold srtOf; rw [trSort_srt]; exact hbs

/-- The free variables of a rule's left-hand side, `requires`, right-hand side and `ensures` are
its own. -/
theorem freeOf_rule_parts (hok : c.sortedOK = true) {r : Rule} (hr : r ∈ c.rules) {k : VarKey}
    (hk : k ∈ KoreAML.freeOf [] (Term.kore c (canonVars c r.vars) r.lhs) ∨
      k ∈ KoreAML.freeOf [] (reqPat c (srtOf c topCellSort) (r.req.map (Term.kore c (canonVars c r.vars)))) ∨
      k ∈ KoreAML.freeOf [] (Term.kore c (canonVars c r.vars) r.rhs) ∨
      k ∈ KoreAML.freeOf [] (reqPat c (srtOf c topCellSort) (r.ens.map (Term.kore c (canonVars c r.vars))))) :
    ∃ i < r.vars.length, k = canonKey c r.vars i := by
  obtain ⟨hlhs, hreqs, hrhss⟩ := rule_ctx hok hr
  have hens := rule_ctx_ens hok hr
  rcases hk with hk | hk | hk | hk
  · obtain ⟨i, hi, rfl⟩ := freeOf_kore c _ r.lhs hk
    exact ⟨i, varOccs_lt r.lhs hlhs i hi, rfl⟩
  · cases hq : r.req with
    | none => rw [hq] at hk; simp only [Option.map_none, reqPat] at hk; rw [KoreAML.freeOf] at hk; cases hk
    | some t =>
      rw [hq] at hk; simp only [Option.map_some, reqPat] at hk
      rw [KoreAML.freeOf] at hk
      rcases List.mem_append.mp hk with hk | hk
      · obtain ⟨i, hi, rfl⟩ := freeOf_kore c _ t hk
        exact ⟨i, varOccs_lt t (hreqs t hq) i hi, rfl⟩
      · rw [KoreAML.freeOf] at hk; cases hk
  · obtain ⟨i, hi, rfl⟩ := freeOf_kore c _ r.rhs hk
    exact ⟨i, varOccs_lt r.rhs hrhss i hi, rfl⟩
  · cases hq : r.ens with
    | none => rw [hq] at hk; simp only [Option.map_none, reqPat] at hk; rw [KoreAML.freeOf] at hk; cases hk
    | some t =>
      rw [hq] at hk; simp only [Option.map_some, reqPat] at hk
      rw [KoreAML.freeOf] at hk
      rcases List.mem_append.mp hk with hk | hk
      · obtain ⟨i, hi, rfl⟩ := freeOf_kore c _ t hk
        exact ⟨i, varOccs_lt t (hens t hq) i hi, rfl⟩
      · rw [KoreAML.freeOf] at hk; cases hk

/-- The free variables of a rule's right side `rhs ∧ ens` are its own. -/
theorem freeOf_right (hok : c.sortedOK = true) {r : Rule} (hr : r ∈ c.rules) {k : VarKey}
    (hk : k ∈ KoreAML.freeOf [] (.and (srtOf c topCellSort) [Term.kore c (canonVars c r.vars) r.rhs,
      reqPat c (srtOf c topCellSort) (r.ens.map (Term.kore c (canonVars c r.vars)))])) :
    ∃ i < r.vars.length, k = canonKey c r.vars i := by
  simp only [KoreAML.freeOf, KoreAML.freeOfList, List.append_nil, List.mem_append] at hk
  exact freeOf_rule_parts hok hr (Or.inr (Or.inr hk))

end

end Faithful

end KCore
