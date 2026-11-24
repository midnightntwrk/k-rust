/-
  kk:t34-collection-values `[ruling.kore]` (2)(c) in the standard interpretation (lane L23c).

  The statement that `stdI`, the interpretation the other collection sentences are read in
  (`ModelDomains.sat_collNoJunk`), satisfies `CollDistinctSem.CollDistinct` at each collection of
  the semantics. **Stated, not proved yet**: `CollDistinctModel` is a proposition, to be replaced
  by its theorem (by induction on the items, with `coll_symE`).
-/
import KcoreSpec.ModelDomains
import KcoreSpec.CollDistinctSem

set_option autoImplicit false

namespace KCore
namespace Faithful
namespace Model

open ML

/-- **(2)(c) holds in the standard interpretation (statement; not proved yet).** At each collection
`k` of a semantics with `HypModelCore`: items of the key sort (for a map or a range map, of the key
and value sorts), the collection's sort and its unit, element and concatenation symbols. -/
def CollDistinctModel : Prop :=
  ∀ (c : Semantics), HypModelCore c → ∀ k ∈ c.allColls,
    CollDistinctSem.CollDistinct (stdI c) (decide (k.kind = .list)) (c.sortName k.sort)
      ((elemArgs k).map c.sortName) (c.symName k.unit) (c.symName k.elem) (c.symName k.concat)

end Model
end Faithful
end KCore
