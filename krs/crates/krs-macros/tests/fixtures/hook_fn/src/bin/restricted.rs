//! A hook function whose visibility is restricted.

#[k::hook_fn]
pub(crate) fn restricted(value: bool) -> bool {
    //~^ ERROR not restricted
    value
}

fn main() {}
