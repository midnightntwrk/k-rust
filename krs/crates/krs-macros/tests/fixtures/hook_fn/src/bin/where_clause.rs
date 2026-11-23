//! A hook function with a `where` clause.

#[k::hook_fn]
pub fn where_clause(value: bool) -> bool
where
    //~^ ERROR cannot have a `where` clause
    bool: Copy,
{
    value
}

fn main() {}
