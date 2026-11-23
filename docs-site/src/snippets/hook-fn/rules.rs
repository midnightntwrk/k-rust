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
