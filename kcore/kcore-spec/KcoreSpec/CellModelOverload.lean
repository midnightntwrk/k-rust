import KcoreSpec.CellModel

/-! Overload resolution on the least origins of sorted arguments. Applicable branches agree at a terminal signature, and projection recovers its arguments. -/

set_option autoImplicit false

namespace KCore.Faithful.Model.Witnessed.Overload
open ML CellCollection OvlLaws

variable {c : Semantics} {es : List Row}

/-- An overload covers an argument tuple when each argument origin is below its formal sort. -/
structure Fits (c : Semantics) (ls ss : List Srt) : Prop where
  length : ls.length = ss.length
  le : ∀ i (hl : i < ls.length) (hs : i < ss.length), c.le ls[i] ss[i] = true

structure Below (c : Semantics) (ls : List Srt) (k j : CtorSig) : Prop where
  over : ∃ o, c.lookupOvl k.name = some o ∧ o.sig = k ∧ j ∈ c.ovlOver o
  fits : Fits c ls j.args

variable {ls : List Srt} {a b d : CtorSig}

theorem Below.rank (F : OvlFnFacts c) (ab : Below c ls a b) : ovlRank c b.name < ovlRank c a.name := by
  obtain ⟨o,ho,rfl,hb⟩ := ab.over
  exact (over_ovlF F ho hb).2.2.2

/-- An overload step may select any applicable symbol. Coherence of the declarations
supplies a common applicable symbol one step below each choice, or equal to it. -/
theorem diamond (F : OvlFnFacts c) (ab : Below c ls a b) (ad : Below c ls a d) :
    ∃ j, (b = j ∨ Below c ls b j) ∧ (d = j ∨ Below c ls d j) := by
  obtain ⟨o,ho,rfl,hb⟩ := ab.over
  obtain ⟨o',ho',_,hd⟩ := ad.over
  obtain rfl := Option.some.inj (ho'.symm.trans ho)
  let lower (s t : Srt) := (s :: t :: c.subsorts.map (·.1)).filter fun l => c.le l s && c.le l t
  have mem (i : Nat) (ix : i < ls.length) (ib : i < b.args.length) (id : i < d.args.length) :
      ls[i] ∈ lower b.args[i] d.args[i] := by
    have lb := ab.fits.le i ix ib
    have ld := ad.fits.le i ix id
    apply List.mem_filter.mpr
    refine ⟨?_, by simp [lb,ld]⟩
    rcases le_iff.mp lb with eq | edge
    · simp [eq]
    · exact .tail _ (.tail _ (List.mem_map.mpr ⟨_,edge,rfl⟩))
  have coh := F.coh _ (mem_of_lookupOvl ho) _ hb _ hd
  simp only [Semantics.ovlCoherent,Bool.or_eq_true] at coh
  rcases coh with none | shared
  · obtain ⟨pair,hp,empty⟩ := List.any_eq_true.mp none
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
    simp only [List.length_zip] at hi
    have present := mem i (by have := ab.fits.length; omega) (by omega) (by omega)
    change (lower _ _).isEmpty = true at empty
    simp only [List.getElem_zip] at empty
    rw [List.isEmpty_iff.mp empty] at present
    contradiction
  · obtain ⟨j,jmem,checks⟩ := List.any_eq_true.mp shared
    obtain ⟨jb,jd⟩ := List.mem_filter.mp jmem
    have jd := List.contains_iff_mem.mp jd
    simp only [Bool.and_eq_true,beq_iff_eq] at checks
    have fit : Fits c ls j.args := by
      refine ⟨ab.fits.length.trans checks.1.symm, fun i hl hj => ?_⟩
      have ib : i < b.args.length := by omega
      have id : i < d.args.length := by have := ad.fits.length; omega
      have hpos : ((j.args[i],b.args[i]),d.args[i]) ∈ (j.args.zip b.args).zip d.args := by
        simpa only [List.getElem_zip] using List.getElem_mem (show i < ((j.args.zip b.args).zip d.args).length by simp; omega)
      exact List.all_eq_true.mp (List.all_eq_true.mp checks.2 _ hpos) _ (mem i hl ib id)
    have step {q : CtorSig} (hq : q ∈ c.ovlOver o') (hj : j ∈ c.ovlDown q) : q = j ∨ Below c ls q j := by
      rcases (down_parts_ovlF F hq hj).2.2.2 with rfl | over
      · exact .inl rfl
      · exact .inr ⟨over,fit⟩
    exact ⟨j,step hb jb,step hd jd⟩

/-- A terminal overload has no applicable symbol below it. -/
inductive Resolves (c : Semantics) (ls : List Srt) : CtorSig → CtorSig → Prop where
  | terminal {k} : (∀ j, ¬ Below c ls k j) → Resolves c ls k k
  | lower {k j l} : Below c ls k j → Resolves c ls j l → Resolves c ls k l

theorem resolves_exists (F : OvlFnFacts c) (ls : List Srt) (k : CtorSig) : ∃ j, Resolves c ls k j := by
  classical
  by_cases h : ∃ j, Below c ls k j
  · obtain ⟨j,step⟩ := h
    have := step.rank F
    obtain ⟨l,done⟩ := resolves_exists F ls j
    exact ⟨l,.lower step done⟩
  · exact ⟨k,.terminal fun j step => h ⟨j,step⟩⟩
termination_by ovlRank c k.name

theorem resolves_unique (F : OvlFnFacts c) {k l r : CtorSig}
    (left : Resolves c ls k l) (right : Resolves c ls k r) : l = r := by
  cases left with
  | terminal last =>
    cases right with
    | terminal => rfl
    | lower step _ => exact (last _ step).elim
  | lower k1 tail =>
    cases right with
    | terminal last => exact (last _ k1).elim
    | lower k2 tail' =>
      obtain ⟨j,step1,step2⟩ := diamond F k1 k2
      obtain ⟨l0,end0⟩ := resolves_exists F ls j
      have at1 := step1.elim (fun eq => eq ▸ end0) (fun st => Resolves.lower st end0)
      have at2 := step2.elim (fun eq => eq ▸ end0) (fun st => Resolves.lower st end0)
      have := k1.rank F
      have := k2.rank F
      exact (resolves_unique F tail at1).trans (resolves_unique F tail' at2).symm
termination_by ovlRank c k.name

inductive Args (c : Semantics) (es : List Row) :
    List (Srt × GroundTerm) → List Srt → List GroundTerm → Prop where
  | nil : Args c es [] [] []
  | cons {s v ps ss vs} : sortOf c es v = some s → Args c es ps ss vs →
      Args c es (origin es s v :: ps) (s :: ss) (v :: vs)

variable {ps : List (Srt × GroundTerm)} {ss as bs : List Srt} {vs us : List GroundTerm}

theorem Args.sorted (h : Args c es ps ss vs) : sortsOf c es vs = some ss := by
  induction h with
  | nil => rfl
  | cons hv _ ih => simp only [sortsOf,hv,ih]

theorem Args.of_sorted {ss vs} (h : sortsOf c es vs = some ss) : ∃ ps, Args c es ps ss vs := by
  induction vs generalizing ss with
  | nil => cases h; exact ⟨[],.nil⟩
  | cons v vs ih =>
    simp only [sortsOf] at h
    split at h <;> try contradiction
    rename_i s ss hv hs
    cases h
    obtain ⟨ps,tail⟩ := ih hs
    exact ⟨_,.cons hv tail⟩

theorem Args.length (h : Args c es ps ss vs) : vs.length = ss.length := by
  induction h <;> simp_all

theorem Args.origins (h : Args c es ps ss vs) : ps = List.zipWith (origin es) ss vs := by
  induction h <;> simp_all

theorem Args.presentations (H : Admitted c es) (tr : Trans c) (h : Args c es ps ss vs) :
    List.zipWith (present c es) ps ss = vs.map some := by
  induction h with
  | nil => rfl
  | cons hv _ ih => simp only [List.zipWith_cons_cons, List.map_cons, ih, (decompose H tr hv).2.2]

theorem Args.values (H : Admitted c es) (tr : Trans c) (h : Args c es ps ss vs)
    (h' : Args c es ps ss us) : vs = us := by
  exact (List.map_inj_right (f := some) (fun _ _ eq => Option.some.inj eq)).mp
    ((h.presentations H tr).symm.trans (h'.presentations H tr))

theorem Fits.cons {a b} (le : c.le a b = true) (f : Fits c as bs) : Fits c (a::as) (b::bs) :=
  ⟨congrArg Nat.succ f.length, fun
    | 0, _, _ => le
    | i+1, _, _ => f.le i (by simp_all) (by simp_all)⟩

theorem Fits.parts {a b} (f : Fits c (a::as) (b::bs)) : c.le a b = true ∧ Fits c as bs :=
  ⟨f.le 0 (by simp) (by simp), ⟨by simpa using f.length,
    fun i hi hj => f.le (i+1) (by simp; omega) (by simp; omega)⟩⟩

theorem Args.fits (H : Admitted c es) (tr : Trans c) (h : Args c es ps ss vs) :
    Fits c (ps.map Prod.fst) ss := by
  induction h with
  | nil => exact ⟨rfl,fun _ h => by cases h⟩
  | cons hv _ ih => exact ih.cons (decompose H tr hv).2.1

private theorem project_at (H : Admitted c es) (tr : Trans c) {a b v u}
    (ab : c.le a b = true) (hv : sortOf c es v = some b) :
    project c es a b v = some u ↔ sortOf c es u = some a ∧ origin es a u = origin es b v := by
  rw [project_iff H tr ab hv]
  constructor
  · rintro ⟨hu,rfl⟩
    obtain ⟨w,hw,_,ho⟩ := embed_origin H tr hu ab
    exact ⟨hu,by simpa only [embed,hw,Option.getD_some] using ho.symm⟩
  · rintro ⟨hu,ho⟩
    exact ⟨hu,by simp only [embed,embed?_present H tr hu ab,ho,(decompose H tr hv).2.2,Option.getD_some]⟩

theorem Args.of_project (H : Admitted c es) (tr : Trans c) (h : Args c es ps bs vs)
    (ab : Fits c as bs) (hp : projectArgs c es as bs vs = some us) : Args c es ps as us := by
  induction h generalizing as us with
  | nil =>
    cases as <;> cases hp
    exact .nil
  | @cons b v ps bs vs hv tail ih =>
    cases as with
    | nil => cases hp
    | cons a as =>
      simp only [projectArgs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hp
      obtain ⟨u,hu,us,hus,rfl⟩ := hp
      obtain ⟨hs,ho⟩ := (project_at H tr ab.parts.1 hv).mp hu
      rw [← ho]
      exact .cons hs (ih ab.parts.2 hus)

theorem Args.project (H : Admitted c es) (tr : Trans c) (h : Args c es ps bs vs)
    (ab : Fits c as bs) (fit : Fits c (ps.map Prod.fst) as) : ∃ us, projectArgs c es as bs vs = some us := by
  induction h generalizing as with
  | nil =>
    cases as with
    | nil => exact ⟨[],rfl⟩
    | cons a as => have := ab.length; simp at this
  | @cons b v ps bs vs hv tail ih =>
    cases as with
    | nil => have := ab.length; simp at this
    | cons a as =>
      obtain ⟨u,_,hu,ho⟩ := present_total H (decompose H tr hv).1 fit.parts.1
      have hp := (project_at H tr ab.parts.1 hv).mpr ⟨hu,ho⟩
      obtain ⟨us,hus⟩ := ih ab.parts.2 fit.parts.2
      exact ⟨u::us,by simp [projectArgs,hp,hus]⟩

theorem over_fits (F : OvlFnFacts c) {o : OvlSig} {g : CtorSig} {f : Sym}
    (ho : c.lookupOvl f = some o) (hg : g ∈ c.ovlOver o) : Fits c g.args o.sig.args :=
  ⟨(over_ovlF F ho hg).1, zip2_all_iff.mp (over_ovlF F ho hg).2.1⟩

private def coversAt (c : Semantics) (es : List Row) (a b : Srt) (v : GroundTerm) :=
  if es.isEmpty then c.lies a b v else c.le a b && (present c es (origin es b v) a).isSome

private theorem coversAt_iff (H : Admitted c es) (tr : Trans c) {a b v}
    (ab : c.le a b = true) (hv : sortOf c es v = some b) :
    coversAt c es a b v = true ↔ c.le (origin es b v).1 a = true := by
  constructor
  · intro hit
    cases es with
    | nil =>
      have lies : c.lies a b v = true := hit
      have old : c.sortOf v = some b := by simpa only [sortOf_nil] using hv
      have pr : project c [] a b v = some (strip a b v) := by simp [project_nil old ab,lies]
      obtain ⟨hu,eq⟩ := (project_iff H tr ab hv).mp pr
      exact origin_le_of_embed H tr hu ab eq
    | cons e es =>
      simp only [coversAt,List.isEmpty_cons,Bool.false_eq_true,ite_false,ab,Bool.true_and] at hit
      unfold present at hit
      split at hit
      · rename_i eq
        rw [eq]; exact le_refl _
      split at hit <;> first | assumption | contradiction
  · intro le
    obtain ⟨u,hp,hu,ho⟩ := present_total H (decompose H tr hv).1 le
    cases es with
    | nil =>
      have pr := (project_at H tr ab hv).mpr ⟨hu,ho⟩
      rw [project_nil (by simpa only [sortOf_nil] using hv) ab] at pr
      split at pr <;> first | assumption | contradiction
    | cons e es => simp [coversAt,ab,hp]

private theorem Args.checks (H : Admitted c es) (tr : Trans c) (h : Args c es ps bs vs)
    (ab : Fits c as bs) :
    ((as.zip bs).zip vs).all (fun ((a,b),v) => coversAt c es a b v) = true ↔
      Fits c (ps.map Prod.fst) as := by
  induction h generalizing as with
  | nil =>
    cases as with
    | nil => exact ⟨fun _ => ⟨rfl,fun _ h => by cases h⟩,fun _ => rfl⟩
    | cons _ _ => have := ab.length; simp at this
  | @cons b v ps bs vs hv _ ih =>
    cases as with
    | nil => have := ab.length; simp at this
    | cons a as =>
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true,coversAt_iff H tr ab.parts.1 hv,ih ab.parts.2]
      exact ⟨fun ⟨le,fit⟩ => fit.cons le, fun fit => fit.parts⟩

theorem uncovered_iff (H : Admitted c es) (tr : Trans c) (F : OvlFnFacts c) {o : OvlSig} {f}
    (ho : c.lookupOvl f = some o) (h : Args c es ps o.sig.args vs) :
    uncovered c es f vs = true ↔ ∀ j ∈ c.ovlOver o, ¬ Fits c (ps.map Prod.fst) j.args := by
  have check (g) (hg : g ∈ c.ovlOver o) := h.checks H tr (over_fits F ho hg)
  have len := h.length
  cases es with
  | nil =>
    simp only [uncovered,List.isEmpty_nil,ite_true,Semantics.uncovered,ho,List.all_eq_true,Bool.not_eq_true']
    refine forall_congr' fun g => forall_congr' fun hg => ?_
    have same := check g hg
    have gl := (over_fits F ho hg).length
    simpa only [Semantics.ovlCovers,coversAt,List.isEmpty_nil,ite_true,gl,len,beq_self_eq_true,
      Bool.true_and,Bool.eq_false_iff] using not_congr same
  | cons e es =>
    simp only [uncovered,List.isEmpty_cons,Bool.false_eq_true,ite_false,ho,List.all_eq_true,Bool.not_eq_true']
    refine forall_congr' fun g => forall_congr' fun hg => ?_
    have gl := (over_fits F ho hg).length
    simpa only [coversAt,List.isEmpty_cons,Bool.false_eq_true,ite_false,gl,len,beq_self_eq_true,
      Bool.true_and,Bool.eq_false_iff] using not_congr (check g hg)

private theorem covered_iff {o : OvlSig} {g : CtorSig} :
    (g,us) ∈ covered c es o vs ↔ g ∈ c.ovlOver o ∧ projectArgs c es g.args o.sig.args vs = some us := by
  simp only [covered,List.mem_filterMap,Option.map_eq_some_iff]
  constructor
  · rintro ⟨_,hg,_,hp,eq⟩
    cases eq
    exact ⟨hg,hp⟩
  · rintro ⟨hg,hp⟩
    exact ⟨g,hg,us,hp,rfl⟩

private theorem chosen (H : Admitted c es) (tr : Trans c) (F : OvlFnFacts c) {o : OvlSig} {g}
    (ho : c.lookupOvl o.sig.name = some o) (h : Args c es ps o.sig.args vs) (mem : (g,us) ∈ covered c es o vs) :
    Below c (ps.map Prod.fst) o.sig g ∧ Args c es ps g.args us ∧ c.le g.result o.sig.result = true := by
  obtain ⟨hg,hp⟩ := covered_iff.mp mem
  have args := h.of_project H tr (over_fits F ho hg) hp
  exact ⟨⟨⟨o,ho,rfl,hg⟩,args.fits H tr⟩,args,(over_ovlF F ho hg).2.2.1⟩

private theorem raw_sorted (H : Admitted c es) (tr : Trans c) (F : OvlFnFacts c) {k : CtorSig}
    (hk : KnownSig c k) (h : Args c es ps k.args vs) (last : ∀ j, ¬ Below c (ps.map Prod.fst) k j) :
    sortOf c es (.ctor k.name vs) = some k.result := by
  rcases knownSig_cases_ovlF F hk with ⟨hc,_⟩ | ⟨hc,o,ho,rfl⟩
  · simp [sortOf,hc,h.sorted]
  · have unc := (uncovered_iff H tr F ho h).mpr (fun j hj fit => last j ⟨⟨o,ho,rfl,hj⟩,fit⟩)
    simp only [sortOf,hc,ho,h.sorted,beq_self_eq_true,unc,Bool.and_self,ite_true]

/-- At a terminal signature the model either reads a function's sorted answers
or constructs the raw application at its own result sort. -/
def Answer (c : Semantics) (es : List Row) (k : CtorSig) (vs : List GroundTerm) (v : GroundTerm) : Prop :=
  sortOf c es v = some k.result ∧
    (if c.ovlByFn k then EvalAt c es k.name vs (some v) else v = .ctor k.name vs)

private def Reads (c : Semantics) (es : List Row) (k l : CtorSig) (us : List GroundTerm) (m : Elem) : Prop :=
  ∃ w, Answer c es l us w ∧ m = .val (embed c es l.result k.result w)

private theorem leCompose (tr : Trans c) {a b d} (ab : c.le a b = true) (bd : c.le b d = true) : c.le a d = true := by
  rcases le_iff.mp ab with rfl | ab
  · exact bd
  rcases le_iff.mp bd with rfl | bd
  · exact le_of_mem ab
  exact le_of_mem (tr _ _ _ ab bd)

/-- The fuelled interpretation reads the terminal signature at the arguments
with the same origins and embeds each answer at the declared result sort. -/
theorem normal (H : Admitted c es) (tr : Trans c) (F : OvlFnFacts c) {vs : List GroundTerm} {k : CtorSig} (hk : KnownSig c k)
    (h : Args c es ps k.args vs) (n : Nat) (rank : ovlRank c k.name ≤ n) :
    ∃ l us, Resolves c (ps.map Prod.fst) k l ∧ Args c es ps l.args us ∧ c.le l.result k.result = true ∧
      ∀ m, ovlResult c es n k vs m ↔ ∃ w, Answer c es l us w ∧ m = .val (embed c es l.result k.result w) := by
  have raw (last : ∀ j, ¬ Below c (ps.map Prod.fst) k j)
      (eq : ∀ m, ovlResult c es n k vs m ↔ m = .val (.ctor k.name vs)) :
      ∃ l us, Resolves c (ps.map Prod.fst) k l ∧ Args c es ps l.args us ∧ c.le l.result k.result = true ∧
        ∀ m, ovlResult c es n k vs m ↔ Reads c es k l us m := by
    refine ⟨k,vs,.terminal last,h,le_refl _,fun m => ?_⟩
    rw [eq]
    have hv := raw_sorted H tr F hk h last
    constructor
    · rintro rfl
      exact ⟨_,⟨hv,by simp [ovlByFn_of_known hk]⟩,by rw [embed_self H tr hv]⟩
    · rintro ⟨w,⟨hw,ans⟩,rfl⟩
      simpa only [ovlByFn_of_known hk,Bool.false_eq_true,ite_false,embed_self H tr hw,Elem.val.injEq] using ans
  cases ho : c.lookupOvl k.name with
  | none =>
    exact raw (fun _ ⟨⟨_,q,_,_⟩,_⟩ => by rw [ho] at q; contradiction) (fun _ => by cases n <;> simp [ovlResult,ho])
  | some o =>
    obtain ⟨_,_,_,_,_,pos⟩ := ovl_facts_ovlF F ho
    have eq : o.sig = k := by
      rcases knownSig_cases_ovlF F hk with ⟨_,none⟩ | ⟨_,o',ho',eq⟩
      · rw [ho] at none; contradiction
      · cases ho'.symm.trans ho; exact eq
    subst k
    cases n with
    | zero => omega
    | succ n =>
      cases hf : (covered c es o vs).find? (fun p => c.ovlByFn p.1) with
      | some pair =>
        obtain ⟨g,args⟩ := pair
        have fn := List.find?_some hf
        have mem := List.mem_of_find?_eq_some hf
        obtain ⟨below,sorted,le⟩ := chosen H tr F ho h mem
        have done_ : ∀ j, ¬ Below c (ps.map Prod.fst) g j := by
          rintro j ⟨⟨o',ho',_,_⟩,_⟩
          rw [lookupOvl_none_of_byFn fn] at ho'
          contradiction
        refine ⟨g,args,.lower below (.terminal done_),sorted,le,fun m => ?_⟩
        rw [ovlResult]
        simp only [ho,hf,Answer,fn,ite_true]
        exact exists_congr fun _ => ⟨fun ⟨ev,hs,eq⟩ => ⟨⟨hs,ev⟩,eq⟩, fun ⟨⟨hs,ev⟩,eq⟩ => ⟨ev,hs,eq⟩⟩
      | none =>
        cases first : (covered c es o vs).head? with
        | none =>
          have last : ∀ j, ¬ Below c (ps.map Prod.fst) o.sig j := by
            rintro j ⟨⟨o',ho',sig,hj⟩,fit⟩
            cases ho'.symm.trans ho
            obtain ⟨us,hp⟩ := h.project H tr (over_fits F ho hj) fit
            have mem : (j,us) ∈ covered c es o vs := covered_iff.mpr ⟨hj,hp⟩
            rw [List.head?_eq_none_iff.mp first] at mem
            contradiction
          exact raw last (fun _ => by simp only [ovlResult,ho,hf,first])
        | some pair =>
          obtain ⟨g,args⟩ := pair
          have mem := List.mem_of_head? first
          have fn := List.find?_eq_none.mp hf _ mem
          have hg := (covered_iff.mp mem).1
          obtain ⟨below,sorted,le⟩ := chosen H tr F ho h mem
          have lt := below.rank F
          obtain ⟨l,us,done_,args',le',read⟩ :=
            normal H tr F (known_of_not_byFn hg (by simpa using fn)) sorted n (by omega)
          have comp := leCompose tr le' le
          refine ⟨l,us,.lower below done_,args',comp,fun m => ?_⟩
          simp only [ovlResult,ho,hf,first]
          constructor
          · rintro ⟨v,hit,eq⟩
            obtain ⟨w,ans,eq'⟩ := (read _).mp hit
            cases eq'
            exact ⟨w,ans,by rw [← (value_laws H tr).2 le' le ans.1]; exact eq⟩
          · rintro ⟨w,ans,eq⟩
            exact ⟨_,(read _).mpr ⟨w,ans,rfl⟩,by rw [(value_laws H tr).2 le' le ans.1]; exact eq⟩
termination_by n

theorem result_normal (H : Admitted c es) (tr : Trans c) (F : OvlFnFacts c) {k : CtorSig}
    (hk : KnownSig c k) (h : Args c es ps k.args vs) :
    ∃ l us, Resolves c (ps.map Prod.fst) k l ∧ Args c es ps l.args us ∧ c.le l.result k.result = true ∧
      ∀ m, result c es k vs m ↔ ∃ w, Answer c es l us w ∧ m = .val (embed c es l.result k.result w) := by
  obtain ⟨l,us,res,args,le,read⟩ := normal H tr F hk h (c.ovls.length+1) (by have := ovlRank_le (c := c) k.name; omega)
  refine ⟨l,us,res,args,le,fun m => Iff.trans ?_ (read m)⟩
  rcases knownSig_cases_ovlF F hk with ⟨hc,ho⟩ | ⟨hc,o,ho,eq⟩
  · have ctor : c.isCtor k.name = true := by simp [Semantics.isCtor,hc]
    simp only [result,ctor,ite_true,ovlResult,ho]
  · have ov := (ovl_facts_ovlF F ho).2.2.1
    obtain ⟨ct,hh,hp,_,_⟩ := c.isOvl_parts ov
    have par : c.lookupParam k.name = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hp)
    simp only [result,ct,hh,par,ov,Bool.false_eq_true,ite_false,ite_true]

theorem Resolves.last {k l : CtorSig} (res : Resolves c ls k l) : ∀ j, ¬ Below c ls l j := by
  induction res <;> assumption

theorem Resolves.known (F : OvlFnFacts c) {k l : CtorSig} (r : Resolves c ls k l)
    (hk : KnownSig c k) (noFn : NoFnOver c k.name) : KnownSig c l := by
  induction r with
  | terminal => exact hk
  | lower step _ ih =>
    obtain ⟨o,ho,_,hj⟩ := step.over
    exact ih (known_of_not_byFn hj (noFn o ho _ hj)) (NoFnOver.over F noFn ho hj)

theorem Resolves.reach (F : OvlFnFacts c) {k l : CtorSig} (res : Resolves c ls k l) (n : Nat)
    (hr : ovlRank c k.name ≤ n) : l.name ∈ c.ovlReach n k.name := by
  induction res generalizing n with
  | terminal => exact ovlReach_head _ _
  | @lower k j l step tail ih =>
    obtain ⟨o,ho,_,hj⟩ := step.over
    have lt := step.rank F
    cases n with
    | zero => omega
    | succ n =>
      simp only [Semantics.ovlReach,ho,List.mem_cons,List.mem_flatMap]
      exact .inr ⟨_,mem_ovlOver hj,ih n (by omega)⟩

def FreeAt (c : Semantics) (ls : List Srt) (k : CtorSig) : Prop :=
  c.fnOvl (.ctor k) = false ∨ ∀ j, ¬ Below c ls k j

theorem known_of_free (F : OvlFnFacts c) {k l : CtorSig} (hk : KnownSig c k) (r : Resolves c ls k l)
    (h : FreeAt c ls k) : KnownSig c l := by
  rcases h with h | h
  · apply r.known F hk
    cases ho : c.lookupOvl k.name with
    | none => exact noFnOver_of_none ho
    | some o =>
      have ov := (ovl_facts_ovlF F ho).2.2.1
      simp only [Semantics.fnOvl,ov,ho,Option.isSome_some,Bool.and_self,Bool.true_and,
        Bool.eq_false_iff] at h
      exact noFnOver_of_not_fnOvl (fun hm => h (List.contains_iff_mem.mpr hm))
  · cases r with
    | terminal => exact hk
    | lower step _ => exact (h _ step).elim

theorem normal_free (H : Admitted c es) (tr : Trans c) (F : OvlFnFacts c) {k : CtorSig}
    (hk : KnownSig c k) (h : Args c es ps k.args vs) (free : FreeAt c (ps.map Prod.fst) k) :
    ∃ l us, Resolves c (ps.map Prod.fst) k l ∧ KnownSig c l ∧ Args c es ps l.args us ∧
      sortOf c es (.ctor l.name us) = some l.result ∧ c.le l.result k.result = true ∧
      ∀ m, result c es k vs m ↔ m = .val (embed c es l.result k.result (.ctor l.name us)) := by
  obtain ⟨l,us,res,args,le,read⟩ := result_normal H tr F hk h
  have hl := known_of_free F hk res free
  have hs := raw_sorted H tr F hl args res.last
  refine ⟨l,us,res,hl,args,hs,le,fun m => ?_⟩
  rw [read]
  simp only [Answer,ovlByFn_of_known hl,Bool.false_eq_true,ite_false]
  constructor
  · rintro ⟨_,⟨_,rfl⟩,eq⟩; exact eq
  · exact fun eq => ⟨_,⟨hs,rfl⟩,eq⟩

theorem Args.one_step {o : OvlSig} {g : CtorSig} (ho : c.lookupOvl o.sig.name = some o)
    (hg : g ∈ c.ovlOver o) (H : Admitted c es) (tr : Trans c) (args : Args c es ps g.args vs) :
    Below c (ps.map Prod.fst) o.sig g := ⟨⟨o,ho,rfl,hg⟩,args.fits H tr⟩

def liftArgs (c : Semantics) (es : List Row) (as bs : List Srt) (vs : List GroundTerm) :=
  ((as.zip bs).zip vs).map fun ((a,b),v) => embed c es a b v

theorem Args.lift (H : Admitted c es) (tr : Trans c) (h : Args c es ps as vs) (ab : Fits c as bs) :
    Args c es ps bs (liftArgs c es as bs vs) := by
  induction h generalizing bs with
  | nil => cases bs with
            | nil => exact .nil
            | cons _ _ => have := ab.length; simp at this
  | @cons a v ps as vs hv _ ih =>
    cases bs with
    | nil => have := ab.length; simp at this
    | cons b bs =>
      obtain ⟨w,hw,hs,ho⟩ := embed_origin H tr hv ab.parts.1
      change Args c es (origin es a v :: ps) (b::bs) (embed c es a b v :: liftArgs c es as bs vs)
      rw [←ho,embed,hw]
      exact .cons hs (ih ab.parts.2)

theorem result_step (H : Admitted c es) (tr : Trans c) (F : OvlFnFacts c) {o : OvlSig} {g : CtorSig}
    (ho : c.lookupOvl o.sig.name = some o) (hg : g ∈ c.ovlOver o) (hk : KnownSig c g)
    (h : Args c es ps g.args vs) (m : Elem) :
    result c es o.sig (liftArgs c es g.args o.sig.args vs) m ↔
      ∃ w, result c es g vs (.val w) ∧ m = .val (embed c es g.result o.sig.result w) := by
  have step := h.one_step ho hg H tr
  have ho' := (ovl_facts_ovlF F ho).2.2.2.2.1
  obtain ⟨l,us,res,args,_,read⟩ := result_normal H tr F ho' (h.lift H tr (over_fits F ho hg))
  obtain ⟨l',us',res',args',le',read'⟩ := result_normal H tr F hk h
  obtain rfl := resolves_unique F res (.lower step res')
  obtain rfl := args.values H tr args'
  have triangle {w} (hw : sortOf c es w = some l.result) := (value_laws H tr).2 le' (over_ovlF F ho hg).2.2.1 hw
  rw [read]
  constructor
  · rintro ⟨w,ans,eq⟩
    exact ⟨_,(read' _).mpr ⟨w,ans,rfl⟩,by rw [triangle ans.1]; exact eq⟩
  · rintro ⟨v,hit,eq⟩
    obtain ⟨w,ans,eq'⟩ := (read' _).mp hit
    cases eq'
    exact ⟨w,ans,by rw [← triangle ans.1]; exact eq⟩

theorem result_step_fn (H : Admitted c es) (tr : Trans c) (F : OvlFnFacts c) {o : OvlSig} {g : CtorSig}
    (ho : c.lookupOvl o.sig.name = some o) (hg : g ∈ c.ovlOver o) (fn : c.ovlByFn g = true)
    (h : Args c es ps g.args vs) (m : Elem) :
    result c es o.sig (liftArgs c es g.args o.sig.args vs) m ↔
      ∃ w, Answer c es g vs w ∧ m = .val (embed c es g.result o.sig.result w) := by
  have done_ : Resolves c (ps.map Prod.fst) g g := .terminal (fun _ ⟨⟨_,ho',_,_⟩,_⟩ => by
    rw [lookupOvl_none_of_byFn fn] at ho'; contradiction)
  obtain ⟨l,us,res,args,_,read⟩ := result_normal H tr F (ovl_facts_ovlF F ho).2.2.2.2.1
    (h.lift H tr (over_fits F ho hg))
  obtain rfl := resolves_unique F res (.lower (h.one_step ho hg H tr) done_)
  obtain rfl := args.values H tr h
  exact read m

/-- Select the value of a generator on an input where its graph is a singleton. -/
noncomputable def value (c : Semantics) (es : List Row) (k : CtorSig) (vs : List GroundTerm) : GroundTerm :=
  Classical.epsilon (fun w => result c es k vs (.val w))

private theorem value_of_single {k : CtorSig} {w : GroundTerm}
    (graph : ∀ m, result c es k vs m ↔ m = .val w) : value c es k vs = w :=
  Elem.val.inj ((graph _).mp (Classical.epsilon_spec (p := fun v => result c es k vs (.val v))
    ⟨w,(graph _).mpr rfl⟩))

structure Form (c : Semantics) (es : List Row) (k : CtorSig) (vs : List GroundTerm)
    (ps : List (Srt × GroundTerm)) (l : CtorSig) (us : List GroundTerm) : Prop where
  resolves : Resolves c (ps.map Prod.fst) k l
  known : KnownSig c l
  args : Args c es ps l.args us
  sorted : sortOf c es (.ctor l.name us) = some l.result
  le : c.le l.result k.result = true
  value_eq : value c es k vs = embed c es l.result k.result (.ctor l.name us)

theorem value_form (H : Admitted c es) (tr : Trans c) (F : OvlFnFacts c) {k : CtorSig}
    (hk : KnownSig c k) (h : Args c es ps k.args vs) (free : FreeAt c (ps.map Prod.fst) k) :
    ∃ l us, Form c es k vs ps l us ∧
      ∀ m, result c es k vs m ↔ m = .val (value c es k vs) := by
  obtain ⟨l,us,r,hl,args,hs,le,read⟩ := normal_free H tr F hk h free
  have eq := value_of_single read
  exact ⟨l,us,⟨r,hl,args,hs,le,eq⟩,fun m => eq ▸ read m⟩

theorem value_injective (H : Admitted c es) (tr : Trans c) (F : OvlFnFacts c) {k : CtorSig}
    {ps' : List (Srt × GroundTerm)} (hk : KnownSig c k) (args : Args c es ps k.args vs)
    (args' : Args c es ps' k.args us) (f : FreeAt c (ps.map Prod.fst) k) (f' : FreeAt c (ps'.map Prod.fst) k)
    (eq : value c es k vs = value c es k us) : vs = us := by
  obtain ⟨l,xs,h,_⟩ := value_form H tr F hk args f
  obtain ⟨l',ys,h',_⟩ := value_form H tr F hk args' f'
  have orig := congrArg (origin es k.result) eq
  rw [h.value_eq,h'.value_eq,origin_embed H tr h.sorted h.le,origin_embed H tr h'.sorted h'.le,
    origin_ctor,origin_ctor] at orig
  obtain ⟨hn,rfl⟩ := GroundTerm.ctor.inj (congrArg Prod.snd orig)
  obtain rfl := knownSig_inj h.known h'.known hn
  have same := h.args.origins.trans h'.args.origins.symm
  exact args.values H tr (same.symm ▸ args')

theorem terminal_of_uncovered (H : Admitted c es) (tr : Trans c) (F : OvlFnFacts c) {k : CtorSig}
    (h : Args c es ps k.args vs) (hu : uncovered c es k.name vs = true) :
    ∀ j, ¬ Below c (ps.map Prod.fst) k j := by
  rintro j ⟨⟨o,ho,rfl,hj⟩,fit⟩
  exact (uncovered_iff H tr F ho h).mp hu j hj fit

theorem value_raw (H : Admitted c es) (tr : Trans c) (F : OvlFnFacts c) {k : CtorSig}
    (hk : KnownSig c k) (h : Args c es ps k.args vs) (last : ∀ j, ¬ Below c (ps.map Prod.fst) k j) :
    value c es k vs = .ctor k.name vs := by
  obtain ⟨l,us,form,_⟩ := value_form H tr F hk h (.inr last)
  obtain rfl := resolves_unique F form.resolves (.terminal last)
  obtain rfl := form.args.values H tr h
  exact form.value_eq.trans (embed_self H tr form.sorted)

theorem Args.get (h : Args c es ps ss vs) (i : Nat) (hi : i < vs.length) (hj : i < ss.length) :
    sortOf c es vs[i] = some ss[i] := by
  induction h generalizing i with
  | nil => cases hi
  | cons hv _ ih =>
    cases i with
    | zero => exact hv
    | succ i => exact ih i (by simpa using hi) (by simpa using hj)

theorem result_value (H : Admitted c es) (tr : Trans c) (F : OvlFnFacts c) {k : CtorSig}
    (hk : KnownSig c k) (args : Args c es ps k.args vs) {m : Elem} (hit : result c es k vs m) :
    ∃ w, m = .val w ∧ sortOf c es w = some k.result := by
  obtain ⟨_,_,_,_,le,read⟩ := result_normal H tr F hk args
  obtain ⟨w,ans,rfl⟩ := (read m).mp hit
  exact ⟨_,rfl,sortOf_embed H tr ans.1 le⟩

end KCore.Faithful.Model.Witnessed.Overload
