//! A hook function that is not `pub`.

#[k::hook_fn]
fn private(value: bool) -> bool {
    //~^ ERROR a hook function must be `pub`
    value
}

fn main() {}
