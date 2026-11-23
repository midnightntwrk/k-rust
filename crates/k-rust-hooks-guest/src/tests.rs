//! The buffers and the fixed failure encoding; `tests/glue.rs` tests evaluation.

use k_rust_hooks::Outcome;
use k_rust_hooks_abi::decode_outcome;

use crate::{FAILED_UNENCODABLE, UNENCODABLE, alloc, dealloc, into_raw};

#[test]
fn the_fixed_failure_decodes_as_failed() {
    let message = String::from_utf8(UNENCODABLE.to_vec()).expect("ASCII");
    assert_eq!(
        decode_outcome(&FAILED_UNENCODABLE),
        Ok(Outcome::Failed(message))
    );
}

#[test]
fn alloc_gives_writable_buffers_dealloc_frees() {
    for len in [0, 1, 7, 4096] {
        let ptr = alloc(len);
        assert!(!ptr.is_null());
        // SAFETY: `alloc(len)` gave `len` writable bytes at `ptr`.
        unsafe {
            std::ptr::write_bytes(ptr, 0xa5, len);
            assert!(
                std::slice::from_raw_parts(ptr, len)
                    .iter()
                    .all(|&b| b == 0xa5)
            );
            dealloc(ptr, len);
        }
    }
}

#[test]
fn a_span_buffer_has_its_length_and_dealloc_frees_it() {
    for bytes in [vec![], vec![1], vec![1, 2, 3, 4, 5]] {
        let expected = bytes.clone();
        let (ptr, len) = into_raw(bytes);
        assert_eq!(len, expected.len());
        // SAFETY: `into_raw` gave a buffer of `len` initialised bytes at `ptr`, freed once.
        unsafe {
            assert_eq!(std::slice::from_raw_parts(ptr, len), expected.as_slice());
            dealloc(ptr, len);
        }
    }
}
