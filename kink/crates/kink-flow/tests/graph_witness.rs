//! The toolchain property kink-flow's evaluation identity relies on to read the feature set the
//! linked crates were compiled with (`kink_flow::evaluation`, "Features"): a type's `TypeId`
//! moves when a transitive dependency of its crate is compiled with another feature set, and
//! stays when only sources change, on a rebuild, and in another checkout directory.
//!
//! The test builds a workspace of four empty-ish crates with this test's own `cargo`: `a` (the
//! witness, as kink-flow) depends on `b`, which depends on `c` (one feature `f`); `d` enables
//! `c/f`, and `a`'s dev-dependency on `c` enables it too. `a`'s binary prints the witness the
//! way `kink_flow::evaluation::graph_witness` computes it.

use std::path::Path;
use std::process::Command;

fn write(root: &Path, path: &str, text: &str) {
    let file = root.join(path);
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    std::fs::write(file, text).unwrap();
}

fn package(name: &str, rest: &str) -> String {
    format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n{rest}")
}

/// The toy workspace at `root`.
fn workspace(root: &Path) {
    write(
        root,
        "Cargo.toml",
        "[workspace]\nresolver = \"3\"\nmembers = [\"a\", \"b\", \"c\", \"d\"]\n",
    );
    write(root, "c/Cargo.toml", &package("c", "[features]\nf = []\n"));
    write(
        root,
        "c/src/lib.rs",
        "pub fn c() -> u32 { if cfg!(feature = \"f\") { 1 } else { 0 } }\n",
    );
    write(
        root,
        "b/Cargo.toml",
        &package("b", "[dependencies]\nc = { path = \"../c\" }\n"),
    );
    write(root, "b/src/lib.rs", "pub fn b() -> u32 { c::c() }\n");
    write(
        root,
        "a/Cargo.toml",
        &package(
            "a",
            "[dependencies]\nb = { path = \"../b\" }\n\
             [dev-dependencies]\nc = { path = \"../c\", features = [\"f\"] }\n",
        ),
    );
    write(
        root,
        "a/src/lib.rs",
        r#"struct GraphWitness;
pub fn witness() -> String {
    struct Bytes(Vec<u8>);
    impl std::hash::Hasher for Bytes {
        fn finish(&self) -> u64 { 0 }
        fn write(&mut self, bytes: &[u8]) { self.0.extend_from_slice(bytes); }
    }
    let mut bytes = Bytes(Vec::new());
    std::hash::Hash::hash(&std::any::TypeId::of::<GraphWitness>(), &mut bytes);
    let hex: String = bytes.0.iter().map(|byte| format!("{byte:02x}")).collect();
    format!("{hex} c={}", b::b())
}
"#,
    );
    write(
        root,
        "a/src/main.rs",
        "fn main() { println!(\"{}\", a::witness()); }\n",
    );
    write(
        root,
        "a/tests/t.rs",
        "#[test] fn t() { let out = std::process::Command::new(env!(\"CARGO_BIN_EXE_a\")).output().unwrap(); \
         std::fs::write(std::env::var(\"WITNESS_OUT\").unwrap(), out.stdout).unwrap(); }\n",
    );
    write(
        root,
        "d/Cargo.toml",
        &package(
            "d",
            "[dependencies]\nc = { path = \"../c\", features = [\"f\"] }\n",
        ),
    );
    write(root, "d/src/lib.rs", "");
}

fn cargo(root: &Path, args: &[&str]) {
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_owned());
    let status = Command::new(cargo)
        .args(args)
        .args(["--quiet", "--offline"])
        .current_dir(root)
        .env("CARGO_TARGET_DIR", root.join("target"))
        .env("WITNESS_OUT", root.join("witness.txt"))
        .env_remove("RUSTC_WRAPPER")
        .env_remove("RUSTFLAGS")
        .env_remove("CARGO_ENCODED_RUSTFLAGS")
        .status()
        .unwrap();
    assert!(status.success(), "cargo {args:?} in {}", root.display());
}

/// The witness `a`'s binary prints after `cargo build` with `args`.
fn built(root: &Path, args: &[&str]) -> String {
    let mut build = vec!["build"];
    build.extend_from_slice(args);
    cargo(root, &build);
    let out = Command::new(root.join("target/debug/a")).output().unwrap();
    String::from_utf8(out.stdout).unwrap().trim().to_owned()
}

/// The witness of the `a` binary `cargo test -p a` builds (with the dev-dependency's feature).
fn tested(root: &Path) -> String {
    cargo(root, &["test", "-p", "a"]);
    std::fs::read_to_string(root.join("witness.txt"))
        .unwrap()
        .trim()
        .to_owned()
}

#[test]
fn the_witness_moves_with_unified_features_only() {
    let base = Path::new(env!("CARGO_TARGET_TMPDIR")).join("graph_witness");
    let _ = std::fs::remove_dir_all(&base);
    let (one, two) = (base.join("one"), base.join("two"));
    workspace(&one);
    workspace(&two);

    let plain = built(&one, &["-p", "a"]);
    assert!(plain.ends_with(" c=0"), "{plain}");
    let sibling = built(&one, &["-p", "a", "-p", "d"]);
    assert!(sibling.ends_with(" c=1"), "{sibling}");
    let dev = tested(&one);
    assert!(dev.ends_with(" c=1"), "{dev}");
    let witness = |line: &str| line.split(' ').next().unwrap().to_owned();
    assert_ne!(
        witness(&plain),
        witness(&sibling),
        "a sibling's feature moves it"
    );
    assert_ne!(
        witness(&plain),
        witness(&dev),
        "a dev-dependency's feature moves it"
    );
    assert_eq!(built(&one, &["-p", "a"]), plain, "a rebuild keeps it");

    for file in ["a/src/lib.rs", "b/src/lib.rs", "c/src/lib.rs"] {
        let path = one.join(file);
        let mut text = std::fs::read_to_string(&path).unwrap();
        text.push_str("// a source edit\n");
        std::fs::write(&path, text).unwrap();
    }
    assert_eq!(built(&one, &["-p", "a"]), plain, "source edits keep it");
    assert_eq!(
        built(&two, &["-p", "a"]),
        plain,
        "another directory keeps it"
    );
    let _ = std::fs::remove_dir_all(&base);
}
