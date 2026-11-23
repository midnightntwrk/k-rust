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
