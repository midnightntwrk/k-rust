//! Exposes the optimization level kink-patch is compiled at as `cfg(kink_opt_level = "N")`, as
//! k-rust's build scripts expose theirs (`k_rust_opt_level`).
//!
//! The native stack a recursion takes per level is a property of the generated code, and the
//! stack kink-patch provides per level of a JSON document (`digest::JSON_STACK_PER_LEVEL`) and the
//! deepest document it reads (`MAX_JSON_DEPTH`) follow it; Cargo tells the level only to build
//! scripts. Every workspace crate is built at the same level within one profile, so the level is
//! also that of the crates that drop the documents kink-patch parses.
//!
//! Writes `$OUT_DIR/kink-source-digest`, which `repo::BUILD_SOURCE_DIGEST` embeds: the source
//! digest (`build/source_digest.rs`) of the checkout this build runs in when
//! `KINK_BUILD_SOURCE_DIGEST` is set to a non-empty value, else `unverified: <reason>`. Only with
//! the variable is every hashed file a rerun trigger, so an ordinary build does not rebuild every
//! kink crate for an edit of one test.

#[path = "build/source_digest.rs"]
#[allow(
    dead_code,
    reason = "kink_patch::repo uses the digest of a whole checkout; this script the parts"
)]
mod source_digest;

use std::{env, fs, path::Path};

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    println!("cargo::rerun-if-changed=build/source_digest.rs");
    println!(
        "cargo::rustc-check-cfg=cfg(kink_opt_level, values(\"0\", \"1\", \"2\", \"3\", \"s\", \"z\"))"
    );
    let level = env::var("OPT_LEVEL").expect("Cargo sets OPT_LEVEL for build scripts");
    println!("cargo::rustc-cfg=kink_opt_level=\"{level}\"");

    println!(
        "cargo::rerun-if-env-changed={}",
        source_digest::BUILD_VARIABLE
    );
    let out = env::var_os("OUT_DIR").expect("Cargo sets OUT_DIR");
    let recorded = if env::var_os(source_digest::BUILD_VARIABLE).is_some_and(|v| !v.is_empty()) {
        let manifest = env::var("CARGO_MANIFEST_DIR").expect("Cargo sets CARGO_MANIFEST_DIR");
        let root = Path::new(&manifest).join("../../..");
        match source_digest::source_files(&root) {
            Ok(sources) => {
                for path in &sources.watched {
                    println!("cargo::rerun-if-changed={}", path.display());
                }
                match source_digest::digest_of(&root, &sources) {
                    Ok(digest) => digest,
                    Err(reason) => format!("unverified: {reason}"),
                }
            }
            Err(reason) => format!("unverified: {reason}"),
        }
    } else {
        format!(
            "unverified: built without {}=1",
            source_digest::BUILD_VARIABLE
        )
    };
    fs::write(Path::new(&out).join("kink-source-digest"), recorded).expect("OUT_DIR is writable");
}
