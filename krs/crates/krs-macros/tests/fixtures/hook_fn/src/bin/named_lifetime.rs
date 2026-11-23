//! A hook function with a named lifetime, which makes it generic.

#[k::hook_fn]
pub fn named_lifetime<'a>(bytes: &'a [u8]) -> bool {
    //~^ ERROR a hook function cannot be generic
    //~^^ ERROR a named lifetime makes the function generic
    bytes.is_empty()
}

fn main() {}
