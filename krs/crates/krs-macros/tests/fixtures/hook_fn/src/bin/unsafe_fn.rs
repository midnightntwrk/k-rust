//! An `unsafe` hook function.

#[k::hook_fn]
pub unsafe fn unsafe_fn() -> bool {
    //~^ ERROR a hook function cannot be `unsafe`
    true
}

fn main() {}
