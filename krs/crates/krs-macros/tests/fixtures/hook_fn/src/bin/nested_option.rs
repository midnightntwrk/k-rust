//! A hook function whose result nests an `Option`.

#[k::hook_fn]
pub fn nested_option(value: bool) -> Vec<Option<bool>> {
    //~^ ERROR `Option` is the outermost type of a result
    vec![Some(value)]
}

fn main() {}
