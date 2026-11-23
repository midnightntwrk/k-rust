/-
  Helper-lemma spike on kore.k's own semantics, shared part: the equations of `app`, `lookup`,
  `mkInj` and `match` as literals (each function tied to the definition's semantics by
  `kernel_rfl`). The values the statements are over, and the sorts of those values, are User.KkKit's.

  The statements of User.SpikeHand and User.SpikeCascade are `F.eval` (the function's result at
  the values of a Lean function's arguments is the value of the Lean function's result) and
  `F.eval_iff` (it is the only result, by `Eval.functional KK.coherent`), at the interpretation
  `HookParams.none`. A list of terms is kore.k's `Ts` (`tsOf`), a list of numbered clause lists its
  `Fns` (`fnsOf`), a found clause list or nothing its `Look` (`lookOf`); terms, bindings and
  subsort lists are values of their sorts.
-/
import User.KkKit

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace KK.Spike

open KCore KCore.Det RefKk KK KK.Kit

/-! ## The equations -/

/-- The clause of `app` from kore.k's rule `app-nil`. -/
def appNil : Clause :=
  { vars := [45],
    pats := [.app 408 [], .var 0],
    req := none,
    rhs := .var 0,
    ens := none,
    prio := 50,
    aside := false,
    exs := [],
    pre := .top,
    post := .top }

/-- The clause of `app` from kore.k's rule `app-cons`. -/
def appCons : Clause :=
  { vars := [33, 45, 45],
    pats := [.app 409 [.var 0, .var 1], .var 2],
    req := none,
    rhs := .app 409 [.var 0, .app 456 [.var 1, .var 2]],
    ens := none,
    prio := 50,
    aside := false,
    exs := [],
    pre := .top,
    post := .top }

/-- `app` (symbol 456) as the definition's semantics holds it. -/
def fnApp : Fn :=
  { label := 456, args := [45, 45], result := 45,
    clauses := [appNil, appCons], total := false }

theorem lookup_app : c₀.lookupFn 456 = some fnApp := by kernel_rfl

/-- The clause of `lookup` from kore.k's rule `lookup-hit`. -/
def lkHit : Clause :=
  { vars := [3, 3, 36, 40],
    pats := [.var 0, .app 425 [.var 1, .var 2, .var 3]],
    req := some (.app 23 [.var 0, .var 1]),
    rhs := .app 426 [.var 2],
    ens := none,
    prio := 50,
    aside := false,
    exs := [],
    pre := .top,
    post := .top }

/-- The clause of `lookup` from kore.k's rule `lookup-miss`. -/
def lkMiss : Clause :=
  { vars := [3, 3, 36, 40],
    pats := [.var 0, .app 425 [.var 1, .var 2, .var 3]],
    req := some (.app 24 [.var 0, .var 1]),
    rhs := .app 500 [.var 0, .var 3],
    ens := none,
    prio := 50,
    aside := false,
    exs := [],
    pre := .top,
    post := .top }

/-- The clause of `lookup` from kore.k's rule `lookup-nil`. -/
def lkNil : Clause :=
  { vars := [3],
    pats := [.var 0, .app 404 []],
    req := none,
    rhs := .app 438 [],
    ens := none,
    prio := 50,
    aside := false,
    exs := [],
    pre := .top,
    post := .top }

/-- `lookup` (symbol 500) as the definition's semantics holds it. -/
def fnLookup : Fn :=
  { label := 500, args := [3, 40], result := 41,
    clauses := [lkHit, lkMiss, lkNil], total := false }

theorem lookup_lookup : c₀.lookupFn 500 = some fnLookup := by kernel_rfl

/-- The clause of `match` from kore.k's rule `m-app`. -/
def mApp : Clause :=
  { vars := [3, 48, 32, 3, 45, 45],
    pats := [.app 410 [.var 0, .var 5], .app 410 [.var 3, .var 4], .var 1, .var 2],
    req := some (.app 23 [.var 0, .var 3]),
    rhs := .app 504 [.var 5, .var 4, .var 1, .var 2],
    ens := none,
    prio := 50,
    aside := false,
    exs := [],
    pre := .top,
    post := .top }

/-- The clause of `match` from kore.k's rule `m-as`. -/
def mAs : Clause :=
  { vars := [48, 33, 3, 33, 32],
    pats := [.app 411 [.var 1, .var 2], .var 3, .var 0, .var 4],
    req := none,
    rhs := .app 461 [.var 2, .var 3, .app 501 [.var 1, .var 3, .var 0, .var 4]],
    ens := none,
    prio := 50,
    aside := false,
    exs := [],
    pre := .top,
    post := .top }

/-- The clause of `match` from kore.k's rule `m-bool`. -/
def mBool : Clause :=
  { vars := [2, 2, 32, 48],
    pats := [.app 415 [.var 0], .app 415 [.var 1], .var 3, .var 2],
    req := some (.app 10 [.var 0, .var 1]),
    rhs := .app 434 [.var 3, .app 405 []],
    ens := none,
    prio := 50,
    aside := false,
    exs := [],
    pre := .top,
    post := .top }

/-- The clause of `match` from kore.k's rule `m-col`. -/
def mCol : Clause :=
  { vars := [48, 32, 3, 45, 34, 3, 45, 34],
    pats := [.app 416 [.var 7, .var 2, .var 3], .app 418 [.var 4, .var 5, .var 6], .var 0, .var 1],
    req := none,
    rhs := .app 502 [.var 7, .var 2, .var 3, .var 6, .var 0, .var 1],
    ens := none,
    prio := 50,
    aside := false,
    exs := [],
    pre := .top,
    post := .top }

/-- The clause of `match` from kore.k's rule `m-el`. -/
def mEl : Clause :=
  { vars := [33, 48, 32, 33],
    pats := [.app 422 [.var 3], .app 422 [.var 0], .var 1, .var 2],
    req := none,
    rhs := .app 501 [.var 3, .var 0, .var 1, .var 2],
    ens := none,
    prio := 50,
    aside := false,
    exs := [],
    pre := .top,
    post := .top }

/-- The clause of `match` from kore.k's rule `m-inj-same`. -/
def mInjSame : Clause :=
  { vars := [3, 3, 33, 48, 32, 3, 33, 3],
    pats := [.app 429 [.var 0, .var 1, .var 6], .app 429 [.var 7, .var 5, .var 2], .var 3, .var 4],
    req := some (.app 23 [.var 0, .var 7]),
    rhs := .app 501 [.var 6, .var 2, .var 3, .var 4],
    ens := none,
    prio := 50,
    aside := false,
    exs := [],
    pre := .top,
    post := .top }

/-- The clause of `match` from kore.k's rule `m-inj-sub`. -/
def mInjSub : Clause :=
  { vars := [3, 3, 33, 3, 3, 33, 48, 32],
    pats := [.app 429 [.var 3, .var 4, .var 5], .app 429 [.var 0, .var 1, .var 2], .var 6, .var 7],
    req := some (.app 4 [.app 24 [.var 3, .var 0], .app 497 [.var 0, .var 3, .var 7]]),
    rhs := .app 501 [.var 5, .app 429 [.var 0, .var 3, .var 2], .var 6, .var 7],
    ens := none,
    prio := 50,
    aside := false,
    exs := [],
    pre := .top,
    post := .top }

/-- The clause of `match` from kore.k's rule `m-int`. -/
def mInt : Clause :=
  { vars := [3, 48, 32, 3],
    pats := [.app 431 [.var 3], .app 431 [.var 0], .var 1, .var 2],
    req := some (.app 23 [.var 3, .var 0]),
    rhs := .app 434 [.var 1, .app 405 []],
    ens := none,
    prio := 50,
    aside := false,
    exs := [],
    pre := .top,
    post := .top }

/-- The clause of `match` from kore.k's rule `m-kv`. -/
def mKv : Clause :=
  { vars := [33, 33, 48, 32, 33, 33],
    pats := [.app 432 [.var 4, .var 5], .app 432 [.var 0, .var 1], .var 2, .var 3],
    req := none,
    rhs := .app 504 [.app 409 [.var 4, .app 409 [.var 5, .app 408 []]], .app 409 [.var 0, .app 409 [.var 1, .app 408 []]], .var 2, .var 3],
    ens := none,
    prio := 50,
    aside := false,
    exs := [],
    pre := .top,
    post := .top }

/-- The clause of `match` from kore.k's rule `m-tok`. -/
def mTok : Clause :=
  { vars := [3, 10, 48, 32, 3, 10],
    pats := [.app 452 [.var 4, .var 5], .app 452 [.var 0, .var 1], .var 2, .var 3],
    req := some (.app 4 [.app 23 [.var 4, .var 0], .app 285 [.var 5, .var 1]]),
    rhs := .app 434 [.var 2, .app 405 []],
    ens := none,
    prio := 50,
    aside := false,
    exs := [],
    pre := .top,
    post := .top }

/-- The clause of `match` from kore.k's rule `m-var`. -/
def mVar : Clause :=
  { vars := [32, 3, 33, 48],
    pats := [.app 454 [.var 1], .var 2, .var 3, .var 0],
    req := none,
    rhs := .app 462 [.var 1, .var 2, .var 3, .app 499 [.var 1, .var 3]],
    ens := none,
    prio := 50,
    aside := false,
    exs := [],
    pre := .top,
    post := .top }

/-- The clause of `match` from kore.k's rule `m-fail`. -/
def mFail : Clause :=
  { vars := [33, 33, 48, 32],
    pats := [.var 0, .var 1, .var 2, .var 3],
    req := none,
    rhs := .app 405 [],
    ens := none,
    prio := 200,
    aside := false,
    exs := [],
    pre := .top,
    post := .top }

/-- `match` (symbol 501) as the definition's semantics holds it. -/
def fnMatch : Fn :=
  { label := 501, args := [33, 33, 48, 32], result := 38,
    clauses := [mApp, mAs, mBool, mCol, mEl, mInjSame, mInjSub, mInt, mKv, mTok, mVar, mFail], total := false }

theorem lookup_match : c₀.lookupFn 501 = some fnMatch := by kernel_rfl

/-- The clause of `mkInj` from kore.k's rule `inj-compose`. -/
def injCompose : Clause :=
  { vars := [3, 33, 3, 3, 3],
    pats := [.var 2, .var 3, .app 429 [.var 4, .var 0, .var 1]],
    req := none,
    rhs := .app 429 [.var 4, .var 3, .var 1],
    ens := none,
    prio := 50,
    aside := false,
    exs := [],
    pre := .top,
    post := .top }

/-- The clause of `mkInj` from kore.k's rule `inj-bot`. -/
def injBot : Clause :=
  { vars := [3, 3, 33],
    pats := [.var 0, .var 1, .as (.app 414 []) 2],
    req := none,
    rhs := .var 2,
    ens := none,
    prio := 50,
    aside := false,
    exs := [],
    pre := .top,
    post := .top }

/-- The clause of `mkInj` from kore.k's rule `inj-new`. -/
def injNew : Clause :=
  { vars := [3, 3, 33],
    pats := [.var 0, .var 1, .var 2],
    req := none,
    rhs := .app 429 [.var 0, .var 1, .var 2],
    ens := none,
    prio := 200,
    aside := false,
    exs := [],
    pre := .top,
    post := .top }

/-- `mkInj` (symbol 508) as the definition's semantics holds it. -/
def fnMkInj : Fn :=
  { label := 508, args := [3, 3, 33], result := 33,
    clauses := [injCompose, injBot, injNew], total := false }

theorem lookup_mkInj : c₀.lookupFn 508 = some fnMkInj := by kernel_rfl

end KK.Spike
