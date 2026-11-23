//! A hook function that would write its argument.

#[k::hook_fn]
pub fn mutable_reference(bytes: &mut Vec<u8>) -> bool {
    //~^ ERROR an argument is read, never written
    bytes.is_empty()
}

fn main() {}
