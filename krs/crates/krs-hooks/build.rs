//! Declares the `krs_hook_module` cfg, which the wrapper krs generates over a hooks crate sets
//! when it builds the crate as a hook module.

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    println!("cargo::rustc-check-cfg=cfg(krs_hook_module)");
}
