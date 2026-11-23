#[cfg(krs_hook_module)]
#[link(wasm_import_module = "host")]
unsafe extern "C" {
    /// An offset the host would supply: the module's one import.
    safe fn host_offset() -> u32;
}

/// The native build's stand-in for the import, never called.
#[cfg(not(krs_hook_module))]
const fn host_offset() -> u32 {
    0
}

/// `n` plus the host's offset.
#[k::hook_fn]
pub fn add_one(n: &BigInt) -> BigInt {
    n + host_offset()
}
