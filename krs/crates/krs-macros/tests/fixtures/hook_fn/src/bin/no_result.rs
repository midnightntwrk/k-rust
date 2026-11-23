//! A hook function that returns nothing.

#[k::hook_fn]
pub fn no_result(value: bool) {
    //~^ ERROR a hook function returns its application's value
    drop(value);
}

fn main() {}
