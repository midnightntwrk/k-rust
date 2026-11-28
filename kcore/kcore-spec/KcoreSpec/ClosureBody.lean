import KcoreSpec.ClosureBinder
import KcoreSpec.TieUnion
import KcoreSpec.Rename

namespace KCore.ClosureEntail
open ML KoreAML Rename TieAlpha

/-- The result occurs twice, under definedness at the source and membership at the successor. -/
structure ClosureBody where
  binders : List (EVar × P)
  term : P
  premises : List P
  cell : String
  successor : EVar
  result : P

abbrev ClosureBody.cellSort (d : ClosureBody) : P := sym (.sort d.cell)

def ClosureBody.side (d : ClosureBody) (ps : List P) (r : P) : P :=
  conjList (ps ++ [sCeil d.cellSort d.cellSort r, d.successor ∈∈ r])

def ClosureBody.branch (d : ClosureBody) (ps : List P) (r : P) : P :=
  bindAll d.binders (d.term ⋀ d.side ps r)

def closureBody? (q : P) : Option ClosureBody := do
  let (bs, body) := splitBinders acFuel q
  let (lhs, successor) ← conjParts body
  let (y, r) ← Print.asMember? successor
  let (term, rest) ← conjParts lhs
  let ps := conjOps acFuel rest
  let (.symbol (.sort c), _, _) ← Print.asSCeil? (← ps.getLast?) | none
  let d : ClosureBody := ⟨bs, term, ps.dropLast, c, y, r⟩
  guard (ps.getLast? == some (sCeil d.cellSort d.cellSort r))
  return d

theorem side_result {M : Type} {I : Interpretation KoreAML.Sym M} (hd : DefOK I)
    (d : ClosureBody) {r r' : P} (equiv : ∀ (e : Valuation M) u, r.interpret I e u ↔ r'.interpret I e u)
    (e : Valuation M) (m : M) : (d.side d.premises r).interpret I e m →
      (d.side d.premises r').interpret I e m := by
  intro h
  have hs := TieUnion.interp_conjListAll.mp h
  apply TieUnion.interp_conjListAll.mpr
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hs p (List.mem_append_left _ hp)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (interp_app_congr (fun _ => Iff.rfl) (equiv e) m).mp
        (hs _ (List.mem_append_right _ (.head _)))
    · exact (interp_member hd).mpr ((equiv e _).mp
        ((interp_member hd).mp (hs _ (List.mem_append_right _ (.tail _ (.head _))))))

/-- One generated premise and the rest of its disjunct. -/
def ClosureBody.rest (d : ClosureBody) (cond : P) : P :=
  d.side (d.premises.filter (· != cond)) d.result

def binderGuards (bs : List (EVar × P)) : P :=
  conjList (bs.map fun (x,s) => x ∈∈ inhOf s)

/-- A generated condition may bind variables local to one operand of an intersection.
Opening those binders in the comparison retains their sort guards. -/
theorem bindAtCurrent {M : Type} {I : Interpretation KoreAML.Sym M}
    {e : Valuation M} {m : M} {body : P} (hb : body.interpret I e m) :
    ∀ bs, (binderGuards bs).interpret I e m → (bindAll bs body).interpret I e m
  | [], _ => hb
  | (x,s) :: bs, hg => by
    have gs := TieUnion.interp_conjListAll.mp hg
    have upd : updE e x (e.evalEvar x) = e := by
      cases e with
      | mk ev sv =>
        unfold updE
        congr 1
        funext y
        by_cases hy : y = x
        · subst y; exact Function.update_same ..
        · exact Function.update_noteq hy ..
    apply interp_sExists.mpr
    refine ⟨e.evalEvar x, ?_⟩
    change ((x ∈∈ inhOf s : P).interpret I (updE e x (e.evalEvar x)) m ∧
      (bindAll bs body).interpret I (updE e x (e.evalEvar x)) m)
    rw [upd]
    exact ⟨gs _ (.head _), bindAtCurrent hb bs (TieUnion.interp_conjListAll.mpr
      (fun g h => gs g (.tail _ h)))⟩


/-- In a written branch the left side and its requirement are nested together under the guard. -/
def writtenBody? (p : P) : Option ClosureBody := do
  let d ← closureBody? p
  let (term, req) ← conjParts d.term
  return {d with term := term, premises := req :: d.premises}

/-- A finite cover of a body remains a cover under its existential prefix. Every case
keeps the witnesses that established the written branch. -/
theorem bindAll_cover {M : Type} {I : Interpretation KoreAML.Sym M} {α : Type}
    {p : P} {qs : List α} {body : α → P}
    (h : ∀ (e : Valuation M) m, p.interpret I e m → ∃ q ∈ qs, (body q).interpret I e m) :
    ∀ bs (e : Valuation M) m, (bindAll bs p).interpret I e m →
      ∃ q ∈ qs, (bindAll bs (body q)).interpret I e m
  | [], e, m, hp => h e m hp
  | (x,s) :: bs, e, m, hp => by
    obtain ⟨w,hw,hp⟩ := interp_sExists.mp hp
    obtain ⟨q,hq,hit⟩ := bindAll_cover h bs _ m hp
    exact ⟨q,hq,interp_sExists.mpr ⟨w,hw,hit⟩⟩

end KCore.ClosureEntail
