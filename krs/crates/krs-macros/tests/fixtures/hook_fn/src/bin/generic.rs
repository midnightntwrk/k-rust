//! A generic hook function.

#[k::hook_fn]
pub fn generic<T>(value: T) -> bool {
    //~^ ERROR a hook function cannot be generic
    //~^^ ERROR cannot read this type
    drop(value);
    true
}

fn main() {}
