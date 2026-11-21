/-
  KCore, the tie to a KORE text (C14, layer 1): the `total` flag of the semantics' functions against
  the text. `attrsAgree` (KcoreSpec/TieDefs.lean) compares what a definition takes from the text's
  attributes and does not read `Fn.total`. That flag selects the functions `FnHyp` owes a value for
  at every argument list (its second conjunct) and the functional axioms of `ΓTotal`. `totals`
  decides that a function of the semantics is `total` exactly where the text declares it so: by the
  sentence `\exists{R}(V, \equals{s, R}(V, f(…)))` with the function at its head, or by `total{}` or
  `functional{}` on the function's declaration.

  A test file states `AttrsAgree.totals kore defn.sem = true` per text by a kernel decision; no module
  of the library reads it.

  - `fnlHead` accepts any sentence of that shape whose left side is a variable and whose right side
    applies a symbol at no sort argument; it does not compare the sentence with the function's
    signature. A sentence of the shape that is not the function's functional axiom requires the flag
    true, so the check errs to the side where `FnHyp` owes more.
  - A sentence that applies the symbol at sort arguments (`f{S}(…)`) is not read; an instance of a
    sort-parametric declaration is compared by its declaration's attributes (`symDeclsAt`).
-/
import KcoreSpec.TieDefs

set_option autoImplicit false

namespace KCore.AttrsAgree

/-- The symbol whose totality the sentence `\exists{R}(V, \equals{s, R}(V, f(…)))` states: `f`,
applied at no sort argument, where the left side of the equation is a variable. -/
def fnlHead : Kore.Pattern → Option String
  | .exist _ _ (.equals _ _ (.var _) (.app h [] _)) => some h.ident.name
  | _ => none

/-- A function of the semantics is `total` exactly where the text declares it so: by the sentence
`\exists(V, \equals(V, f(…)))` with the function at its head (`fnlHead`), or by `total{}` or
`functional{}` on its declaration (for an instance, the sort-parametric declaration's,
`symDeclsAt`). `Fn.total` selects the functions `FnHyp` owes a value for at every argument list. -/
def totals (k : Kore.Definition) (c : Semantics) : Bool :=
  let hs := (k.axiomDecls.map (·.ax)).filterMap (fnlHead ·.pattern)
  let ds := symDeclsAt k c
  c.fns.all fun f =>
    f.total == (hs.contains (c.symName f.label) ||
      ds.any fun (m, as) => m == c.symName f.label && (has as "total" || has as "functional"))

end KCore.AttrsAgree
