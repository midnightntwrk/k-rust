//! A hook function whose attribute has arguments.

#[k::hook_fn(name = "other")] //~ ERROR `#[k::hook_fn]` takes no arguments
pub fn arguments(value: bool) -> bool {
    value
}

fn main() {}
