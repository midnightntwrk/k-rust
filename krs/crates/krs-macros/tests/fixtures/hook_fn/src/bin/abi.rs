//! A hook function with an ABI.

#[k::hook_fn]
pub extern "C" fn abi() -> bool {
    //~^ ERROR a hook function cannot declare an ABI
    true
}

fn main() {}
