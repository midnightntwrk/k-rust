//! The attribute on an item that is no function.

#[k::hook_fn]
pub struct NotAFunction; //~ ERROR `#[k::hook_fn]` applies to a `pub fn` of a hooks crate

fn main() {}
