/-
  C3 `hook x equation`, the case of a library symbol: a user's equation of `_+Int_` (hook INT.add),
  on fixture c3-hook-eq-lib, `rule X +Int 0 => X` in a module importing INT, without
  `simplification`.
  The text is `f2-examples/c3-hook-eq-lib.kompile.kore`: the kompiled text that
  `test/constructs/fixtures/c3-hook-eq-lib/kompile.txt` records, with its paths restored.
  Run from the package root: `lake env lean -j1 test/C3HookEqLib.lean`. Every statement is on the
  literal `defn`, for every interpretation H; nothing reads `Parse.parse` or `emit`.

  kompile writes the rule as an equation in the function form, `\implies{R}(\and{R}(\top{R}(),
  \and{R}(X0 ∈ VarX, \and{R}(X1 ∈ 0, \top{R}()))), \equals{SortInt{}, R}(_+Int_(X0, X1),
  \and{SortInt{}}(VarX, \top{SortInt{}}())))` (axiom `lemAx`). It states the value of `_+Int_`, a
  symbol whose value the registry gives, at every element of Int: the reader leaves it out of Γ
  (`Parse.regLemmaEqn`), and the account lists it owed at values (`user lemma at values`).

  - `lem_text`: the sentence is `fnPlusZero`'s pattern, over the one sort variable `R`.
  - `lem_regLemma`: the reader takes the sentence for a user's equation of a symbol whose value the
    registry gives (`Parse.regLemmaEqn` at the module's scan).
  - `lem_ev`: **the sentence holds at values, for every H** (`EntailsAtValues`, the direction of
    the class `user lemma at values`): at an integer x, `_+Int_` at x and 0 is x + 0 = x
    (`LibEv.FnEqn.entailed_reg`).
-/
import KcoreSpec

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace KCore.C3HookEqLib

open KCore ML Faithful KoreAML LibEv

kore_term kore from "f2-examples/c3-hook-eq-lib.kompile.kore"
definition_of defn from "f2-examples/c3-hook-eq-lib.kompile.kore"
user_axioms U from "f2-examples/c3-hook-eq-lib.kompile.kore" module "C3-HOOK-EQ-LIB"

/-! ### `Parse.regLemmaEqn` decided over the declarations it reads

`Parse.regLemmaEqn (Parse.scan l)` reads the symbol declarations and their classification
(`Scan.syms`, `Scan.genSyms`, `Scan.userSyms`, `Scan.userHooked`), each the sentences of `l` that `isReadIn`
classifies read; of those it looks only at a declaration of the equation's symbol (`genEqnFn`) or a
hooked symbol of that name (`eqnHookedHead?`). Decided as written, the kernel classifies every
sentence of `l`, each compared by content with the library's text (`kBuiltinModule?`): on these
kompiled texts that one decision peaks at 10 GiB. `regLemmaEqn_scan` states the same function with
each sentence classified after the name test, so that only those declarations are classified. -/

theorem any_filterMap_filter {α β : Type} (p : α → Bool) (g : α → Option β) (q : β → Bool) (l : List α) :
    ((l.filter p).filterMap g).any q = l.any (fun s => (g s).any q && p s) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, List.any_cons]
    cases hp : p a <;> cases hg : g a <;> simp [hg, ih]

theorem find?_filter_filterMap_filter {α β : Type} (p : α → Bool) (g : α → Option β) (r q : β → Bool)
    (l : List α) :
    (((l.filter p).filterMap g).filter r).find? q =
      l.findSome? (fun s => (g s).filter (fun h => q h && r h && p s)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findSome?_cons]
    cases hp : p a
    · rw [List.filter_cons_of_neg (by simp [hp]), ih]
      cases g a <;> simp [Option.filter]
    · rw [List.filter_cons_of_pos hp]
      cases hg : g a with
      | none => rw [List.filterMap_cons_none hg, ih]; rfl
      | some b =>
        rw [List.filterMap_cons_some hg]
        cases hr : r b
        · rw [List.filter_cons_of_neg (by simp [hr]), ih]
          simp only [Option.filter, hr, Bool.and_false, Bool.false_and]; rfl
        · rw [List.filter_cons_of_pos hr]
          cases hq : q b
          · rw [List.find?_cons_of_neg (by simp [hq]), ih]
            simp only [Option.filter, hq, Bool.false_and]; rfl
          · rw [List.find?_cons_of_pos (by simp [hq])]
            simp only [Option.filter, hq, hr, Bool.and_true, ite_true]

/-- `Parse.regLemmaEqn` at the scan of the sentences `l`, each sentence of `l` classified
(`isReadIn`) only where it declares the equation's symbol. -/
theorem regLemmaEqn_scan (l : List Kore.Sentence) :
    Parse.regLemmaEqn (Parse.scan l) = fun e =>
      !e.dom && !Parse.hasAttr e.attrs "symbol-overload" &&
      !(l.any (fun s => (Parse.scanGenSym (Parse.scanCtx l).declaredSorts.contains s).any
          (·.symbol.ident.ident.name == e.fn) && Parse.isReadIn (Parse.scanCtx l) s) ||
        l.any (fun s => (Parse.scanSym s).any (fun x => x.symbol.ident.ident.name == e.fn &&
          (Parse.isKernelSentence (.symbol x) || (Parse.isLibrarySentence (.symbol x) && Parse.genDeclShape x))) &&
          Parse.isReadIn (Parse.scanCtx l) s)) &&
      ((Parse.regHas e.fn && !l.any (fun s => (Parse.scanUserSym (Parse.scanCtx l).declaredSorts.contains s).any
          (·.symbol.ident.ident.name == e.fn) && Parse.isReadIn (Parse.scanCtx l) s)) ||
        (l.findSome? fun s => (Parse.scanUserHooked s).filter fun h =>
          (h.symbol.ident.ident.name == e.fn ||
            (!h.symbol.sortVars.isEmpty && Parse.instNameOf h.symbol.ident.ident.name e.fn)) &&
          !Parse.hookFnSym (Parse.scan l) h && Parse.isReadIn (Parse.scanCtx l) s).any
          (fun h => (Parse.attrStr? h.attributes "hook").isSome)) := by
  funext e
  simp only [Parse.regLemmaEqn, Parse.genEqnFn, Parse.eqnHookedHead?]
  rw [show (Parse.scan l).syms = (l.filter (Parse.isReadIn (Parse.scanCtx l))).filterMap Parse.scanSym from rfl,
    show (Parse.scan l).userHooked =
      (l.filter (Parse.isReadIn (Parse.scanCtx l))).filterMap Parse.scanUserHooked from rfl,
    show (Parse.scan l).genSyms = (l.filter (Parse.isReadIn (Parse.scanCtx l))).filterMap
      (Parse.scanGenSym (Parse.scanCtx l).declaredSorts.contains) from rfl,
    show (Parse.scan l).userSyms = (l.filter (Parse.isReadIn (Parse.scanCtx l))).filterMap
      (Parse.scanUserSym (Parse.scanCtx l).declaredSorts.contains) from rfl]
  simp only [any_filterMap_filter, find?_filter_filterMap_filter]

noncomputable abbrev c : Semantics := defn.sem
noncomputable abbrev cH (H : HookParams) : Semantics := c.withHooks H

theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
theorem coreOK : c.coreOK = true := by decide_cheap
theorem coreOKH (H : HookParams) : (cH H).coreOK = true := (Semantics.coreOK_withHooks c H).trans coreOK
theorem shapesOK_c : c.shapesOK = true := by decide_cheap
theorem shapesOKH (H : HookParams) : (cH H).shapesOK = true := shapesOK_c

/-- The user's equation. -/
noncomputable abbrev lemAx : AxiomDecl := U.ax154

/-- `X +Int 0 => X` in the function form: `_+Int_` at the argument variables `X0`, `X1`, matched
by the patterns `VarX` and `0`, has the value of `VarX`. -/
def fnPlusZero : FnEqn :=
  ⟨[("VarX", Srt.int)], intAdd, [(Srt.int, .var 0, none), (Srt.int, intT 0, none)], Srt.int, none, .var 0⟩

theorem fnPlusZero_holds {c : Semantics} (hs : c.shapesOK = true) : fnPlusZero.Holds c := by
  intro σ hσ _ hm
  obtain ⟨x, hx⟩ := int_at hs hσ 0 (n := "VarX") rfl
  obtain ⟨h1, -, h2, -, -⟩ := hm
  rw [fq_val_var] at h1
  have h1' : σ.lookup 1 = some (int x) := h1.symm.trans hx
  have h2' : σ.lookup 2 = some (int 0) := by
    have h := h2.symm
    simp only [fnPlusZero, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, val, intT, dv_int] at h
    exact h
  fq_eval [fnPlusZero, h1', h2', hx, hv_intAdd, Int.add_zero]

/-- **The sentence is `fnPlusZero`'s pattern**, over the one sort variable `R`, and translated
without the text's declarations. -/
theorem lem_text : lemAx.ax.pattern = fnPlusZero.patR c.registryNames ∧ lemAx.ax.sortVars = [Rv] ∧
    fnPlusZero.regular c.registryNames = true ∧ fnPlusZero.typed c = true ∧
    (trAxiom kore.symbolDecls kore.aliasNames lemAx).pat = (trAxiom [] [] lemAx).pat := by
  decide +kernel

kernel_rfl typed_wh : ∀ H : HookParams, fnPlusZero.typed (cH H) = fnPlusZero.typed c

/-- The reader takes the sentence for a user's equation of a symbol whose value the registry gives:
it leaves it out of Γ, owed. -/
theorem lem_regLemma : (Parse.rawEqn? lemAx.ax).any
    (Parse.regLemmaEqn (Parse.scan ((kore.modules.getLast?.map (·.sentences)).getD []))) = true := by
  rw [regLemmaEqn_scan]; decide +kernel

/-- **`X +Int 0 = X` holds at values, for every H**: in every model of Γ, at every valuation that
sends `X`, `X0`, `X1` to values. -/
theorem lem_ev (H : HookParams) : EntailsAtValues (cH H) lemAx (trAxiom [] [] lemAx).pat :=
  FnEqn.entailed_reg (coreOKH H) fnPlusZero lem_text.2.2.1 ((typed_wh H).trans lem_text.2.2.2.1)
    (fnPlusZero_holds (shapesOKH H)) lemAx lem_text.1 lem_text.2.1

end KCore.C3HookEqLib

#print axioms KCore.C3HookEqLib.lem_text
#print axioms KCore.C3HookEqLib.lem_regLemma
#print axioms KCore.C3HookEqLib.lem_ev
