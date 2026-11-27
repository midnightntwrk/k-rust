import KcoreSpec.FaithOK
import KcoreSpec.SpecConv

set_option autoImplicit false

namespace KCore.CellCollection
open Faithful

/-- A numbered instance/collection pair. The Map key sort is witnessed by the
first argument of every numbered constructor of the instance sort. -/
structure Row where
  cell : Srt
  coll : Srt
  elem : Sym
  mapKey : Option Srt
  deriving DecidableEq, Repr

def rowAt (rows : List Row) (s : Srt) := rows.find? (·.coll == s)

private def writtenHead (k : Kore.Definition) (c : Semantics) (f : CtorSig) : Bool :=
  (Spec.symDecls k).any fun d => d.name == c.symName f.name && d.params.isEmpty &&
    decide (d.args = f.args.map (srtOf c)) && decide (d.result = srtOf c f.result) &&
    d.attrs.any (fun a => a.head.ident.name == "cell" && a.sorts.isEmpty && a.args.isEmpty)

/-- Agreement of the numbered sorts and symbol with the written edge, the
collection-cell declaration and the instance and element declarations. -/
def Written (k : Kore.Definition) (c : Semantics) (e : Row) : Prop :=
  let C := srtOf c e.cell
  let Y := srtOf c e.coll
  let name := "Sort" ++ c.sortName e.coll
  let args := (e.mapKey.map (fun key => [srtOf c key, C])).getD [C]
  (Spec.subsortPairs k).any (fun p => decide (p = (C,Y))) = true ∧
    Spec.sortHook? k name = some (if e.mapKey.isSome then "MAP.Map" else "SET.Set") ∧
    Spec.elementSym? k name = some (c.symName e.elem) ∧ (Spec.cellElementSorts k Y).any (fun ss => decide (ss = args)) = true ∧
    (∃ f ∈ c.ctorSigs, f.result = e.cell ∧ writtenHead k c f = true) ∧
    ∀ f ∈ c.ctorSigs, f.result = e.cell → e.mapKey.isSome = true → writtenHead k c f = true

instance (k c e) : Decidable (Written k c e) := by
  dsimp only [Written]
  infer_instance

/-- Finite exhaustiveness checks for a Map's first-field projection. -/
def MapSources (c : Semantics) (C K : Srt) : Prop :=
  (∀ f ∈ c.ctorSigs, f.result = C → f.args.head? = some K) ∧
  (∀ o ∈ c.ovls, o.sig.result ≠ C) ∧
  (∀ p ∈ c.params, p.raw = true → p.sig.result ≠ C) ∧
  (∀ p ∈ c.subsorts, p.2 ≠ C) ∧ collSortOK c C = true

instance (c C K) : Decidable (MapSources c C K) := by unfold MapSources; infer_instance

def Typed (c : Semantics) (e : Row) : Prop :=
  (e.cell,e.coll) ∈ c.subsorts ∧ c.collOf e.cell = none ∧
  ∃ k ∈ c.allColls, c.collOf e.coll = some k ∧ k.elem = e.elem ∧
    match e.mapKey with
    | none => k.kind = .set ∧ k.key = e.cell
    | some key => k.kind = .map ∧ k.key = key ∧ k.val = some e.cell ∧ MapSources c e.cell key

instance (c e) : Decidable (Typed c e) := by
  unfold Typed
  cases e.mapKey <;> infer_instance

/-- Generator checks for the extended relation. At a collection target all
 strict incoming sources must factor through the witnessed instance. -/
def genWf (c : Semantics) (es : List Row) : Bool :=
  c.ctorSigs.all (fun k => (consSorts c).contains k.result) &&
  c.subsorts.all (fun p => ((consSorts c).contains p.2 || (rowAt es p.2).any (fun e => c.le p.1 e.cell)) && p.1 != p.2) &&
  (consSorts c).all (fun s => apartSort c s && s != Srt.int && s != Srt.bool && s != Srt.kconfigVar &&
    !c.lib.tokenSorts.contains s && !c.lib.byteSorts.contains s && (c.collOf s).isNone && s != Srt.float &&
    s != Srt.string && s != Srt.bytes) &&
  c.params.all (fun k => !k.raw || (consSorts c).contains k.sig.result) &&
  c.params.all (fun k => !k.raw ||
    (c.ctorSigs.all (fun g => g.name != k.sig.name && (g.result != k.sig.result || g.args.isEmpty)) &&
     c.ovlSigs.all (fun g => g.name != k.sig.name && g.result != k.sig.result) &&
     c.subsorts.all (fun p => p.2 != k.sig.result)))

structure Admitted (c : Semantics) (es : List Row) : Prop where
  unique : (es.map Row.coll).Nodup
  generators : genWf c es = true
  typed : ∀ e ∈ es, Typed c e
  collSort : ∀ e ∈ es, collSortOK c e.coll = true

def admit (k : Kore.Definition) (c : Semantics) (es : List Row) : Bool :=
  (es.isEmpty || (Spec.injName? k).isSome) && decide (es.map Row.coll).Nodup &&
  genWf c es && es.all (fun e => decide (Written k c e ∧ Typed c e) && collSortOK c e.coll)

theorem admit_sound {k c es} (h : admit k c es = true) : Admitted c es := by
  simp only [admit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.2, h.1.2, fun e he => (h.2 e he).1.2, fun e he => (h.2 e he).2⟩

theorem admit_written {k c es} (h : admit k c es = true) {e} (he : e ∈ es) : Written k c e := by
  simp only [admit, Bool.and_eq_true, List.all_eq_true] at h
  exact (of_decide_eq_true (h.2 e he).1).1

end KCore.CellCollection
