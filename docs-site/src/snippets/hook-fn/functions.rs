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
