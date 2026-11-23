//! A hook function that takes `self`.

/// A type with a method.
pub struct Holder;

impl Holder {
    #[k::hook_fn]
    pub fn receiver(&self) -> bool {
        //~^ ERROR a hook function cannot take `self`
        true
    }
}

fn main() {}
