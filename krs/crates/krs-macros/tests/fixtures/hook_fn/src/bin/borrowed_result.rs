//! A hook function whose result is borrowed.

#[k::hook_fn]
pub fn borrowed_result(bytes: &[u8]) -> &[u8] {
    //~^ ERROR a result is owned
    bytes
}

fn main() {}
