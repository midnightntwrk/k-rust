//! Peano numbers: zero and successor, a predecessor function, and a machine that counts down.

use k::builtin::KSequence;
use k::{KResult, Term};

k::sorts! {
    Nat;
}

/// The datatype: numbers built from zero and successor.
#[k::constructors(sort = Nat, result = KResult)]
pub enum NatSyntax {
    #[k::syntax("z")]
    Z(),
    #[k::syntax("s({n})")]
    S { n: Nat },
}

/// The predecessor of a number.
#[k::function(partial, syntax = "pred({n})")]
pub fn Pred(n: Term<Nat>) -> Term<Nat>;

k::equations! {
    for Pred;
    use NatSyntax::*;

    pred_s:     (S(n)) => n;
    #[k::equation(owise)]
    pred_other: _      => Z();
}

k::sorts! {
    State;
    Val;
    impl Val for Nat;
}

/// The machine's two states.
#[k::constructors(sort = State, result = KResult)]
pub enum StateSyntax {
    #[k::syntax("run({n})")]
    Run { n: Nat },
    #[k::syntax("done({v})")]
    Done { v: Val },
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
}

impl Machine {
    #[k::init]
    pub fn init(pgm: State) -> Self {
        Self { k: k::k![pgm] }
    }
}

k::rules! {
    for Machine;
    use NatSyntax::*;
    use StateSyntax::*;

    count_down: {
        k: [Run(S(n))],
    } => {
        k: [Run(Pred(S(n)))],
    };
    finish: {
        k: [Run(Z())],
    } => {
        k: [Done(Z())],
    };
}
