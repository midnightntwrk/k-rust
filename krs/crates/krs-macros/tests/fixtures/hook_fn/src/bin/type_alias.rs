//! A hook function whose parameter type is an alias, which the attribute cannot read.

/// Bytes, by another name.
pub type Bytes = Vec<u8>;

#[k::hook_fn]
pub fn type_alias(bytes: Bytes) -> bool {
    //~^ ERROR `#[k::hook_fn]` cannot read this type
    bytes.is_empty()
}

fn main() {}
