#!/usr/bin/env python3
"""Write the hook-fn package three ways under OUT, as hook_fn_package.rs's `materialize` does:
accepted (HOOKFN), importing (HOOKFN_IMPORT) and looping (HOOKFN_LOOP: add_one never returns)."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
KRS = ROOT / "krs/crates/krs"
KRS_HOOKS = ROOT / "krs/crates/krs-hooks"
SEMANTICS = (ROOT / "krs/tests/hook-fn/language/src/lib.rs").read_text()
HOOKS = (ROOT / "krs/tests/hook-fn/hooks/src/lib.rs").read_text()
IMPORTING = (ROOT / "krs/tests/hook-fn/import-hooks/src/lib.rs").read_text()
LOOPING = '''//! The hook-fn hooks crate with an `add_one` that never returns: the browser's fuel meter must
//! stop it, and the page must stay responsive.

use num_bigint::BigInt;

#[k::hook_fn]
pub fn add_one(n: &BigInt) -> BigInt {
    let mut m = n.clone();
    loop {
        m = core::hint::black_box(m);
    }
}

#[k::hook_fn]
pub fn half(n: &BigInt) -> Option<BigInt> {
    (n % 2u32 == BigInt::from(0u32)).then(|| n / 2u32)
}
'''


def lit(path: Path) -> str:
    return '"' + str(path) + '"'


def write(out: Path, hooks: str, namespace: str) -> Path:
    hooks_dir = out / "hooks"
    (hooks_dir / "src").mkdir(parents=True, exist_ok=True)
    (hooks_dir / "Cargo.toml").write_text(
        '[package]\nname = "language-hooks"\nversion = "0.1.0"\nedition = "2024"\npublish = false\n\n'
        f'[dependencies]\nk = {{ package = "krs-hooks", path = {lit(KRS_HOOKS)} }}\nnum-bigint = "0.4"\n\n'
        "[lints.rust]\nunexpected_cfgs = { level = \"warn\", check-cfg = ['cfg(krs_hook_module)'] }\n"
    )
    (hooks_dir / "src/lib.rs").write_text(hooks)
    project = out / "language"
    (project / "src").mkdir(parents=True, exist_ok=True)
    (project / "src/lib.rs").write_text(SEMANTICS)
    (project / "Cargo.toml").write_text(
        '[package]\nname = "krs-hook-fn"\nversion = "0.0.0"\nedition = "2024"\npublish = false\n\n'
        f'[dependencies]\nkrs = {{ path = {lit(KRS)} }}\n'
        f'language_hooks = {{ package = "language-hooks", path = {lit(hooks_dir)} }}\n\n'
        f'[package.metadata.krs]\nk-namespace = "KRS-HOOK-FN"\nhooks = {{ crate = "language_hooks", namespace = "{namespace}" }}\n\n'
        "[package.metadata.krs.definitions.main]\n\n[workspace]\n"
    )
    return project


out = Path(sys.argv[1])
for name, hooks, namespace in [
    ("accepted", HOOKS, "HOOKFN"),
    ("importing", IMPORTING, "HOOKFN_IMPORT"),
    ("looping", LOOPING, "HOOKFN_LOOP"),
]:
    print(write(out / name, hooks, namespace))
