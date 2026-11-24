# Complete-IMP native parity evidence

There are no known native/reference semantic blockers in the complete-IMP
surface.
IMP.5 `native-kore` (`phase_native` in `tests/imp/verify.py`) proves it on
every gate run and requires exactly this comparator summary:

```text
PASS native KORE: reference=1187 native=1187 reference_injective_withheld=1 native_transport_rewrites=35 native_selector_contracts=38 native_builtin_definedness_rules=5 reference_lambda_symbols=0 native_lambda_symbols=0
reference: accepted as kk:t35-set-concat-overlap: 1
```

All non-claim sentences and all 20 claims match.
The comparator removes only its enumerated renderer and context metadata attributes, alpha-normalizes variables per sentence while preserving kind and sort, canonicalizes constructor-tagged no-confusion pairs by symbol and argument sorts, canonicalizes constructor-tagged no-junk alternatives after independent alpha normalization, and applies 20 individual reviewed label mappings; it leaves out each side's ruled compiler errata through `errata::matching`, today kk:t35-set-concat-overlap, and removes no other sentence, so a named field projection that only one route declares is a difference.
K-rust's `docs/compatibility.md` Comparison contract specifies dependency-first declaration order for emitted sentences.
The no-confusion pair normalization applies `scripts/reference-normalisations.toml` N30 to the commutative conjunction ordered by K's `Production.ord`.
The no-junk normalization applies N6 to the commutative top-level disjunction of complete existentially wrapped constructor alternatives and retains multiplicity; N13 compares sentences as a multiset.
It applies four further k-rust normalizations, each restricted to the exact generated shapes its entry names.
N33 drops `injective` from a reference declaration that carries `macro`, `alias`, `anywhere`, `macro-rec`, or `alias-rec` only when the native route declares the same symbol without it; in complete IMP this is the one `zeroAlias` declaration.
N37 removes k-rust's private configuration-value transport from the native module: the `#KConfigValue` and `#unboxKConfigValue` declarations, the box's functional, injectivity, and no-confusion axioms, its `KItem` no-junk alternative, and its decoder equation, and it translates each cell initializer's `project:S(#unboxKConfigValue(lookup))` back to the reference's `project:S(kseq(lookup, dotk))`.
In complete IMP these are 35 removals and translations, two of them the `$PGM` and `$ENV` initializer reads.
N37 fails when the reference mentions either private symbol or when a mention survives on the native route.
N51 removes the native selector domain and inverse axioms (`<id>.selector-domain`, `<id>.selector-inverse`) of each compiler sort projection, only as a pair and only when both equal the pair rebuilt from the projection's identity equation `<id>`, which stays compared; in complete IMP these are 19 pairs.
N52 removes the five definedness rules of k-rust's builtin `domains.md`, `#Ceil(I1 divInt I2)` and `#Ceil(bitRangeInt(I, O, L))` (AM-10) and `#Ceil(I1 ^Int I2)`, `#Ceil(I1 ^%Int I2 I3)`, and `#Ceil(log2Int(I))` (AM-12), matched by their exact KORE and source.
It performs no other parenthesis, associative/commutative, or claim-specific normalization.

The separate incomplete-proof residual comparator permits
associative/commutative normalization only for KORE conjunction and exact Map
concatenation. It then applies adjacent-existential and alpha normalization;
ordinary application argument order remains exact. This proof-result policy
does not weaken the native definition comparator described above.

The native comparator treats directly adjacent existential binders as commuting and orders them by first bound occurrence before alpha normalization.
The pinned frontend documents lexical existential ordering in `docs/compatibility.md`, “Comparison contract”.
The native adapter keeps injective existential names with a `?` prefix, independently of that lexical order.

The pinned frontend allocates each generated `_GenN` name once per sentence, whatever its sort, so the adapter emits `definition.kore` unchanged and needs no variable-sort repair.

## Reproduction

`phase_native` is the reproduction; run the gate rather than a hand-written
command line.
It compares the reference `definition.kore`, which IMP.4 compiles from the
claim-free emitted `definition.k` with K's Haskell backend, against the native
one, which IMP.3 builds with `krs build --backend haskell`.
It wraps the 20 emitted claims of `spec.k` in the `KRS-IMP-SPEC` module,
obtains its `spec.kore` with `kprove --dry-run`, and passes that module to
`krs-gate kore-compare` as `--reference-claims`.
It passes one `--label` mapping per entry of `native_comparison.label_map` in
`tests/imp/pins.json`, each from `KRS-IMP-SPEC.<label>` to `KRS-IMP.<label>`,
and rejects a map that is not exactly that 20-claim mapping.
Two native builds must be byte-identical; `pins.json` pins only their KRS-owned artifacts (`native_artifact_sha256`), the ownership marker and `k2lean-sidecar.json`, the declared cell type `env: Map<Id, Value>` that k2lean reads, since the KORE is k-rust's output.

The LLVM route omits all 20 claims, since that backend executes but does not
prove; its two builds must be byte-identical too.
