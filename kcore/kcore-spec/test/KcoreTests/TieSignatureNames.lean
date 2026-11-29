import KcoreSpec.ParseCmd

/-! Certify the reader's sort and symbol spellings once for a tie. Reducing
`surplusItem` directly asks the kernel to classify the whole module and build
its environment in each signature range. Here each block is checked against
`scanWith` in the context of the entire module. -/

namespace KcoreTests.TieSignatureNames

open KCore Parse Lean Elab Command Meta

private def lastModule (k : Kore.Definition) := k.modules.getLastD default

private def envNames (m : Kore.Module) (S : Scan) : List String × List String :=
  match envOf m S with
  | .ok E => (E.N.sorts, E.N.syms)
  | .error _ => ([], [])

private theorem names_of_scan (k : Kore.Definition) (P : ScanCtx) (S : Scan)
    (ns : List String × List String)
    (last : k.modules.getLast? = some (lastModule k))
    (ctx : scanCtx (lastModule k).sentences = P)
    (blocks : scanWith P (lastModule k).sentences = S)
    (names : envNames (lastModule k) S = ns) :
    ((namesOf k).sorts, (namesOf k).syms) = ns := by
  subst ns
  unfold namesOf
  rw [last]
  simp only [scan, ctx, blocks, envNames]
  cases envOf (lastModule k) S <;> rfl

private theorem scan_from (P : ScanCtx) (ss : List Kore.Sentence) (a n : Nat)
    (front rest : Scan)
    (h : scanWith P ((ss.drop a).take n) = front)
    (t : scanWith P (ss.drop (a + n)) = rest) :
    scanWith P (ss.drop a) = front.append rest := by
  rw [← List.take_append_drop n (ss.drop a), scanWith_append, h, List.drop_drop, t]

private theorem sort_names (k : Kore.Definition) (ns : List String × List String)
    (h : ((namesOf k).sorts, (namesOf k).syms) = ns) : (namesOf k).sorts = ns.1 :=
  congrArg Prod.fst h

private theorem symbol_names (k : Kore.Definition) (ns : List String × List String)
    (h : ((namesOf k).sorts, (namesOf k).syms) = ns) : (namesOf k).syms = ns.2 :=
  congrArg Prod.snd h

/-- Generate kernel-checked equalities `id.sorts_eq` and `id.syms_eq` for
`namesOf k`. Reading the file supplies literal hints only. -/
elab "tie_signature_names " id:ident " for " termK:ident " from " path:str : command => do
  let k ← IO.ofExcept (← Kore.parseFile path.getString)
  let m := lastModule k
  let P := scanCtx m.sentences
  let kExpr := mkConst (← resolveGlobalConstNoOverload termK)
  let mExpr := mkApp (mkConst ``lastModule) kExpr
  let ss := mkApp (mkConst ``Kore.Module.sentences) mExpr
  let base := (← getCurrNamespace) ++ id.getId
  liftCoreM <| withOptions (Elab.async.set · false) do
    let data (n : Name) (ty value : Expr) : CoreM Expr := do
      addDecl <| .defnDecl {
        name := base ++ n, levelParams := [], type := ty,
        value, hints := .regular 0, safety := .safe }
      return mkConst (base ++ n)
    let fact (n : Name) (ty value : Expr) : CoreM Expr := do
      let name := base ++ n
      try
        profileitM Exception "signature certificate" (decl := name) (← getOptions) do
          addDecl <| .thmDecl { name, levelParams := [], type := ty, value }
      catch e => throwError "{name}: {e.toMessageData}"
      return mkConst name
    -- All operands are concrete data in Type. Supplying their types keeps
    -- elaborator unification from normalizing the module to infer arguments.
    let eqn := fun ty lhs rhs => mkApp3 (mkConst ``Eq [1]) ty lhs rhs
    let checked := fun n ty lhs rhs =>
      fact n (eqn ty lhs rhs) (mkApp2 (mkConst ``Eq.refl [1]) ty rhs)
    let scanTy := mkConst ``Scan
    let sent := mkConst ``Kore.Sentence
    let drop := fun (a : Nat) => mkApp3 (mkConst ``List.drop [0]) sent (toExpr a) ss
    let someVal := fun ty x => mkApp2 (mkConst ``Option.some [0]) ty x
    let ctx ← data `context (mkConst ``ScanCtx) (mkApp4 (mkConst ``ScanCtx.mk)
      (toExpr P.pairs) (toExpr P.macros)
      (someVal (mkConst ``Kore.Definition) (mkApp (mkConst ``scanText) ss)) (toExpr P.generated))
    let ctxEq ← checked `context_eq (mkConst ``ScanCtx) (mkApp (mkConst ``scanCtx) ss) ctx
    let scanAt := mkApp (mkConst ``scanWith) ctx
    let blockSize := 24
    let length := m.sentences.length
    let mut rest ← data `empty scanTy (toExpr (scanWith P []))
    let mut restEq ← checked `end_eq scanTy (mkApp scanAt (drop length)) rest
    for i in (List.range ((length + blockSize - 1) / blockSize)).reverse do
      let a := i * blockSize
      let n := min blockSize (length - a)
      let chunk ← data (.mkSimple s!"block{i}") scanTy
        (toExpr (scanWith P ((m.sentences.drop a).take n)))
      let part := mkApp3 (mkConst ``List.take [0]) sent (toExpr n) (drop a)
      let h ← checked (.mkSimple s!"block{i}_eq") scanTy (mkApp scanAt part) chunk
      restEq := mkAppN (mkConst ``scan_from) #[ctx, ss, toExpr a, toExpr n, chunk, rest, h, restEq]
      rest := mkApp2 (mkConst ``Scan.append) chunk rest
    let nsTy := toTypeExpr (List String × List String)
    let ns ← data `spellings nsTy (toExpr (envNames m (scan m.sentences)))
    let hn ← checked `spellings_eq nsTy (mkApp2 (mkConst ``envNames) mExpr rest) ns
    let modTy := mkConst ``Kore.Module
    let last ← checked `last_eq (mkApp (mkConst ``Option [0]) modTy)
      (mkApp2 (mkConst ``List.getLast? [0]) modTy (mkApp (mkConst ``Kore.Definition.modules) kExpr))
      (someVal modTy mExpr)
    let hp := mkAppN (mkConst ``names_of_scan) #[kExpr, ctx, rest, ns, last, ctxEq, restEq, hn]
    let strs := toTypeExpr (List String)
    let names := mkApp (mkConst ``namesOf) kExpr
    for (n, proj, field, proofName) in [(`sorts_eq, ``Prod.fst, ``Names.sorts, ``sort_names),
        (`syms_eq, ``Prod.snd, ``Names.syms, ``symbol_names)] do
      let rhs := mkApp3 (mkConst proj [0, 0]) strs strs ns
      discard <| fact n (eqn strs (mkApp (mkConst field) names) rhs)
        (mkApp3 (mkConst proofName) kExpr ns hp)

end KcoreTests.TieSignatureNames
