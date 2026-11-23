//! The `hook-fn` package's semantics: a language whose two functions are computed by the
//! package's hooks crate (`hooks = { crate = "language_hooks", .. }` in its manifest).
//!
//! `addOne` is total: its hook function returns a value on every argument. `half` is partial: its
//! hook function returns `None` at an odd argument, where the application has no value. A rule
//! whose result applies `half` there reaches no state, so `halve 7` takes no step, and of the two
//! rules that rewrite `either 41` only `either_inc` reaches a state.

use krs::KResult;
use krs::Term;
use krs::builtin::{Int, KSequence};

krs::sorts! {
    Stmt;
}

/// The statements: three that apply the hooked functions, and the result they reach.
#[krs::constructors(sort = Stmt, result = KResult)]
pub enum StmtSyntax {
    #[krs::syntax("inc {n}")]
    Inc { n: Int },
    #[krs::syntax("halve {n}")]
    Halve { n: Int },
    #[krs::syntax("either {n}")]
    Either { n: Int },
    #[krs::syntax("done {n}")]
    Done { n: Int },
}

/// One more than `n`, computed by the hooks crate's `add_one`.
#[krs::function(total, sort = Int, syntax = "addOne({n})", hook = language_hooks::add_one)]
pub struct AddOne {
    pub n: Term<Int>,
}

/// Half of an even `n`, computed by the hooks crate's `half`; no value at an odd `n`.
#[krs::function(partial, sort = Int, syntax = "half({n})", hook = language_hooks::half)]
pub struct Half {
    pub n: Term<Int>,
}

#[krs::configuration]
pub struct Machine {
    #[krs::cell]
    pub k: KSequence,
}

impl Machine {
    #[krs::init]
    pub fn init(pgm: Stmt) -> Self {
        Self { k: krs::k![pgm] }
    }
}

krs::rules! {
    for Machine;
    use StmtSyntax::*;

    inc: { k: [Inc { n }, ..] } => { k: [Done { n: AddOne(n) }, ..] };
    halve: { k: [Halve { n }, ..] } => { k: [Done { n: Half(n) }, ..] };
    // Two rules rewrite `either n`, one nondeterministic choice: a search from it reaches every
    // state they reach.
    #[k::rule(nondet = either)]
    either_inc: { k: [Either { n }, ..] } => { k: [Done { n: AddOne(n) }, ..] };
    #[k::rule(nondet = either)]
    either_halve: { k: [Either { n }, ..] } => { k: [Done { n: Half(n) }, ..] };
}

krs::claims! {
    for Machine;
    use StmtSyntax::*;

    // A step through the total hook.
    #[krs::claim(all_paths)]
    increments: { k: [Inc { n: 41 }] } => { k: [Done { n: 42 }] };

    // A step through the partial hook where it has a value.
    #[krs::claim(all_paths)]
    halves: { k: [Halve { n: 8 }] } => { k: [Done { n: 4 }] };

    // Holds because `half(41)` has no value: `either_halve` reaches no state from `either 41`,
    // so every path is `either_inc`'s.
    #[krs::claim(all_paths)]
    prunes: { k: [Either { n: 41 }] } => { k: [Done { n: 42 }] };

    // Fails: from `either 40`, `either_halve` reaches `done 20`, which is not `done 41`.
    #[krs::claim(all_paths)]
    branches: { k: [Either { n: 40 }] } => { k: [Done { n: 41 }] };
}
