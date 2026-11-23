//! A hook function of a fixed-width integer.

#[k::hook_fn]
pub fn fixed_width(value: u64) -> bool {
    //~^ ERROR K's `Int` is unbounded, so it is `BigInt`
    value == 0
}

fn main() {}
