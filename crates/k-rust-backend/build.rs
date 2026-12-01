//! Exposes the optimization level this crate is compiled at as `cfg(k_rust_opt_level = "N")`,
//! and writes `open_point::PARAMETERS` from KCore's registry (`$OUT_DIR/registry_parameters.rs`;
//! `build/registry.rs` says what it holds).
//!
//! Packaging this crate (`cargo package`) is unsupported until someone needs it: the build reads
//! `kcore/open-points.toml` and the catalogue's `entry.toml` files from the workspace, outside the
//! crate. After editing the readings of an entry a registry row names (or the registry itself),
//! run `cargo check -p k-rust-backend --tests`: a row, reading or policy that the edit dropped and
//! krust's code names fails it, in one line naming the row, its entry file and the reading or
//! policy (every point is made by `OpenPoint::at`, and every reading named by constants is a
//! named constant of `ParameterReading::at`; `ParameterReading::of`, for a point or reading chosen
//! at run time, is checked at run time; the `open_point` module doc says which). A file the script
//! cannot read as it expects fails the build in one line too (`cargo::error`), and so does a
//! decided row whose default or policy pick names no `[[reading]]` of its entry, `rest` included,
//! on a departure as on any row.
//!
//! The native stack a recursion takes per level is a property of the generated code: the
//! optimization level decides how large each frame is and how many frames a level takes, and
//! debug assertions add checks and the data they read. The stack the backend provides per level
//! of a pattern (`nesting::STACK_PER_LEVEL`) and the tests that bound the stack of a recursion
//! per level, tight enough that a regression in frame size fails, need that level, and Cargo
//! tells it only to build scripts.

use std::path::PathBuf;

#[path = "build/registry.rs"]
mod registry;

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    println!(
        "cargo::rustc-check-cfg=cfg(k_rust_opt_level, values(\"0\", \"1\", \"2\", \"3\", \"s\", \"z\"))"
    );
    let level = std::env::var("OPT_LEVEL").expect("Cargo sets OPT_LEVEL for build scripts");
    println!("cargo::rustc-cfg=k_rust_opt_level=\"{level}\"");

    println!("cargo::rerun-if-changed=build/registry.rs");
    println!("cargo::rerun-if-changed=src/registry_frontend_rows.rs");
    let manifest = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").expect("Cargo sets it"));
    let generated = registry::parameters(&manifest.join("../.."));
    for input in &generated.inputs {
        println!("cargo::rerun-if-changed={}", input.display());
    }
    let text = generated.text.unwrap_or_else(|message| {
        // Cargo fails a build whose script emits `cargo::error`; the script exits successfully
        // so that Cargo shows that line alone and not the script's output after it.
        println!("cargo::error={}", message.replace('\n', " "));
        std::process::exit(0)
    });
    let out = PathBuf::from(std::env::var_os("OUT_DIR").expect("Cargo sets OUT_DIR"));
    std::fs::write(out.join("registry_parameters.rs"), text)
        .expect("the build script writes registry_parameters.rs");
}
