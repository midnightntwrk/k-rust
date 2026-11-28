import KcoreSpec.Value

namespace KCore.Semantics

/-- The connected families of productions linked by overload equations. Two heads can belong to
the same family through a shared more specific production. The reader lists heads after their
overloads, so the first signature of each component names one of its most general heads. -/
def ovlFamilies (c : Semantics) : List (List CtorSig) :=
  c.ovls.foldl (init := []) fun families o =>
    let members := o.sig :: c.ovlOver o
    let (joined, rest) := families.partition fun family =>
      family.any fun k => members.any (·.name == k.name)
    (members ++ joined.flatten).eraseDups :: rest

/-- Closure of one overload family under meets of argument tuples (overload-uncovered-arguments).
At each position, the common lower sorts include the endpoints by reflexivity. If every position
has a lower bound, one family production must be below both tuples and above every common lower
bound, componentwise. Results and sort inhabitedness do not enter the test. -/
def ovlMeetClosed (c : Semantics) (family : List CtorSig) : Bool :=
  let subs := c.subsorts
  let le := fun (a b : Srt) => a == b || subs.contains (a, b)
  let sources := (subs.map Prod.fst).eraseDups
  let lower := fun (a b : Srt) =>
    (a :: b :: sources).filter fun s => le s a && le s b
  family.all fun p => family.all fun q =>
    -- Tuples of different arities have no common lower tuple.
    p.args.length != q.args.length || p.args == q.args || Id.run do
      let bounds := (p.args.zip q.args).map fun (a, b) => lower a b
      if bounds.any List.isEmpty then return true
      return family.any fun m =>
        m.args.length == bounds.length && (m.args.zip bounds).all fun (s, bs) =>
          bs.contains s && bs.all (le · s)

end KCore.Semantics
