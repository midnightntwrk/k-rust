//! An `async` hook function.

#[k::hook_fn]
pub async fn async_fn() -> bool {
    //~^ ERROR a hook function cannot be `async`
    true
}

fn main() {}
