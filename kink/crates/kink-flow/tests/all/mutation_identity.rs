//! The identity of every mutation written as edits alone: its memo entry, its patch digest and
//! its list's identity, pinned at cb6762b437, before `[[mutation.insert]]` existed. Declared
//! insertions (`tests/all/mutation_insert.rs`) must leave each of them byte-identical, so no
//! memo record, cached result, outcome record or lock row of such a mutation moves.

use crate::flow_support::flow;
use kink_corpus::load_source;
use kink_flow::{
    FlowManifest,
    admit::corpus_source,
    memo::mutation_entry,
    mutation::{MutationList, resolve},
};
use kink_patch::{canonical_json, sha256};

/// The list's identity, then per mutation the SHA-256 of the canonical JSON of its memo entry
/// and its patch digest (or the reason it has none).
fn identities(fixture: &str, list: &str) -> Vec<String> {
    let dir = flow(fixture);
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    let loaded = load_source(&corpus_source(&manifest)).unwrap();
    let list = MutationList::read(&dir.join(list)).unwrap();
    let mut out = vec![format!("{fixture}/{} {}", "list", list.identity_sha256())];
    for mutation in &list.mutations {
        let entry = sha256(canonical_json(&mutation_entry(mutation)).as_bytes());
        let digest = resolve(&manifest, &loaded, mutation).map_or_else(
            |e| format!("invalid {}", e.reason.as_str()),
            |r| r.digest.to_string(),
        );
        out.push(format!("{} {entry} {digest}", mutation.id));
    }
    out
}

#[test]
fn mutations_without_insertions_keep_their_identity() {
    let got = [
        identities("calc", "MUTATIONS.toml"),
        identities("register", "MUTATIONS.toml"),
        identities("markdown", "MUTATIONS.toml"),
    ]
    .concat()
    .join("\n");
    assert_eq!(got, PINNED.trim(), "\n{got}\n");
}

const PINNED: &str = "
calc/list 572589bfd0ba3281caa1b47d955302964f82ad7d1681292204906f4eb86e8b29
add-becomes-sub 87eb0a544cdb0c7f4cc0691c0f41723eee7bf3001bb548c119e1a327ba5b508c d15d8d753679a5e327d5316419da89cd000c5467784790e1cc101b52d5623c28
sub-off-by-one 4db896ab9510ca08e318b9f12470b6494ca20fc65ed03f8fc7b1d30655d245f4 94e773675ccfeb7f0de70f04915b4c178efce7f94df4b429b5c9c2193221a3a6
mul-becomes-add 9fa4defbd8d47f15e5718e332a378d97572c1dc3a632b93bd8887f2ba33ff75a e117bcccdd67b58d8735a44244108c13c6c4d3ac513c4931c443d885330ff064
no-mul 87318f318a16a670b5cb6824a059e3472b04e7a6defa4a0d7457b2b711c38b3a c5236e3887de2e7441ab230528cf95b99a3211fc1b8682f5f081954772606698
add-swaps-operands 42316f7582592e62b993eedd621006d365be3837c47032212c753c1e3396b2f2 7ad5588ea4a1cede3c82a3a93ce8bba9b41948b3f57d61c366bc363202c2e104
register/list 4563e2a7e56c78202dfc601be30b6fde9ae76939ff01e71ab0fb817b24e41e13
put-and-get-offset ba5ed642bf4910ee49fb58405811bb0e1836ac87010fe30f6ea8a0bdde52dbb7 2580cba44ce9b8805e4df2a21c281c09ba4003ae027039d89fc33ae56bdb5998
put-offset ba252c7f1317527fced73ba94a0c9e7ea57e1111db3fcb994ee4930c2bdf4db5 e63c450021d412c0935715be0fdc09f8afea861af5f0ee9659dfa62bcd33fec4
get-offset 99aa4f7d6d92a26aac85c3ce40e3cc3c58e85d092b037d818fea07a0616b5eeb 5f1404f734d27ccbdb42c446f7fcd531761356e6169ceb06ab436105e8545bd6
no-seq 4f15c5e42b15925e2bc3d7eccefd0add73c93319b79a3969279b6d3a4a14955f e1c7a4d2539873fff0d684b53687ad17fa80280c9bb1e8b79f5e1d9234910d32
markdown/list d9f2d38f469f984794ba76bb1db532d2a9484adc4fdf23f0729f8ef6af905cce
inc-adds-two 334ad92cef0347422db390aeeb01da0c4c83274596c13d86fd01193cad831471 237ec77782d94de60eda5723ed59f3589dd46ae3df47d22512e84c2caa6d58ef
add-becomes-sub 4f119e9e414bc31834a9a3328c1cc2d260b22c4ddc73fb91111e9572e18918b3 e9338e84adf32fe418676ef2ccc500c32f486029e2a4c2a2afffcb0a02dbc57c
dec-subtracts-two 5762f3d52d4fd1a51af170180e0d8f567719aada78a8b9d61dab108ce97f6c3e f96c1dfd81850744ad392d3ef86902ee88efbaa7aa0d9c04b1fb65d60f5b3e24
twice-adds-two-at-once c56ddeaab3a74ac7a658e34cce8566bfbf9bc78e3a42beda6e174fc1b5cf3fb1 304167c7e430f2e233823ea5d9c72e0fc348acf2d56c877c8cd1d0a9f2fa9bb9
add-swaps-operands 4ad411ad2b556f7145872ffd72e975b780ab89d003fd8fa2f00f3049e3b9238f e9d9f4481febe2b5e92d390653e8ea7d6e6f82423727544a3bcc29549d50479d
no-dec 53c03a4864423e66a5b10048c9404dde5136a42ada1ad306b9268e5810b36e7c bc5708f856f3d232e8a91321d59900f126509e837177aa09cb77cad13e42ad53
twice-ambiguous b429e327eec5085ee411cbf613a719fbc1c308c5fcd993bd1410000da60be868 invalid find-ambiguous
file-ambiguous 3bc0c6a7b9d54f7534b79fa5e1bda4d8b02d3efc129a86ff4339e80e5f9265d7 invalid find-ambiguous
prose-only 1279dced3f9b76813e8374c535ab79375619832de16f889c2b8eb1f422c8bd2f invalid find-not-found
ghost-rule a5628ae7d9067b1e23a77495e2fd3c17fac2dab6465d1a0036c2342e96be8748 invalid unknown-label
";
