# N3: native kore.k's construct set

`N3.json` lists the sorts, symbols, aliases, attribute keys and hooks in the compiled KORE of native kore.k.
For each one it records which axioms apply it.
`n3.ts` generates the file through the k-rust napi binding (`crates/k-rust-napi`, its native functions).
It never kompiles.

Its consumers are KCore's must-be-complete set (K7 and K9) and family 1 of HP and N1.

## Source

- **Text of record:** native/kompiled.toml's current row: the one row with id `kore-k` whose key is the file's top-level `current`. The table may also hold rows of earlier kore.k builds that a consumer pins by key; n3.ts reads none of them. N3.json's `source` records `selected = "current"`, the pin, the key and the definition's sha256.
  Since LAND (2026-12-11) that is pin `k-7.1.337-4a46d1231473`, key `a1a07d6984201edb8f60faf1b00521a8fe3b9e3e67b4233589ac8ffd49b33e3a` (before it, INTEGRATE's `3ca207b4…`, REFKOMPILE's `b7559aeb…`, ERRATA2B's `11e55fe0…`, integ's record's `b0abf26b…`, H1's `53a8db6e…`, H0b Addendum 1's `dc17e60f…`, H0b's `62c99a87…`, H0's `1cfedcbb…`, and L0-K9's `90a4c0e3…`).
- **Where it is read:** the reference kompile's `kompiled/definition.kore` in the kompiled cache, at `<root>/<pin>/<key>/`.
  `<root>` is the cache root, resolved as tools/excerpt.ts resolves it; `KK_KOMPILED` moves it.
- **Hash check:** n3.ts refuses a definition whose sha256 is not the row's `definition_kore_sha256` (`f2dc409c…` at the current key).
- **KCore's fixture:** KCore's K7 fixture `kcore/kcore-spec/test/fixtures/kore-k-native` was cut from H1's key `53a8db6e…` (definition sha256 `7bedca04…`), whose row the table keeps; the key of record is the one the fixture's `FIXTURE.txt` names, and KCore's check reads that key's row, so the fixture follows it until KCore re-cuts it.
  N3 does not check the fixture: that it matches its row is KCore's check (`check-kk.sh`), so a KCore re-cut never turns N3's `--check` red.
- **A new build:** when a new kore.k build becomes the current row, `--check` fails until `N3.json` is regenerated.

## Regenerate and check

From `krs/semantics/kore`:

```sh
export K_RUST_NAPI=<a checkout>/crates/k-rust-napi   # with its native module built; a fresh worktree has none
bun native/n3/n3.ts           # rewrites native/n3/N3.json
bun native/n3/n3.ts --check   # regenerates and compares with the committed file as JSON (exit 1 on a difference)
node native/n3/n3.ts --check  # the same under Node (TOML is then read by python3 -I tomllib)
```

The gate `kore-native-documents` (`scripts/gates.toml`, `native/check-documents.sh`) runs `--check` under bun, on a binding it builds.

## What N3.json holds

- **`counts`:** sentences by kind, for the whole definition and per module.
  It also gives the numbers of hooks, hooked sorts, hooked symbols and attribute keys, and, per origin group, what that group's axioms apply.
- **`groups`:** the origin groups (below), with their sentences counted by kind and by module.
- **`sorts`, `symbols`, `aliases`:** one record per declaration, in the binding's module and sentence order.
  Each record gives:
  - its `name` and `module`, and its `index` in that module;
  - its origin `group`;
  - `printed`, the declaration as the binding prints it, compact, with its attributes left out;
  - `hooked` and `hook`, where the declaration has them;
  - `appliedBy`, the groups whose axioms apply it.
- **`attributeKeys`:** each key, in first-appearance order. For each it counts the sentences carrying it, by kind (`onKind`), by group (`onGroup`), and among axioms only (`onAxiomGroup`). It also counts the modules carrying it (`onModule`) and whether the definition carries it (`onDefinition`).
- **`hooks`:** each distinct hook string, in first-appearance order, with the sorts and symbols carrying it and the groups whose axioms apply one of them.

"Applied" means a node of the axiom's pattern names the declaration: an `App` node (or the `symbol` of a `LeftAssoc` or `RightAssoc` node) for a symbol or alias, a `SortApp` node for a sort.
No other tag of the binding's pattern JSON names a symbol or a sort.
This definition's axiom patterns use no `LeftAssoc` or `RightAssoc` node.
Every hooked declaration has both the `hooked` flag and a `hook` string, so `counts.hookedSorts` and `counts.hookedSymbols` count either one.
n3.ts finds these nodes by walking the binding's JSON of each axiom pattern and joins them to the declarations by their exact `name` field.
That walk is the only place it traverses the binding's JSON.
An axiom's attributes are not part of this walk; they give the attribute keys.

## The origin gap

The binding has no field that names the file a sentence comes from.
`koreSentenceAttributeStringNative` returns the Source attribute as kompile writes it: one string that wraps the absolute path of the kompile's input.
Deciding "from kore.k" from that string would mean matching an attribute string, which N3's rules forbid.

So sentences are grouped by the exact string, used only as an opaque key. Groups are numbered by first appearance, with 0 for no Source.
The strings are never written out, because they hold host paths.
N3 does not say which group is kore.k's.
The counts identify it: on key `53a8db6e…`, group 4 is the one with 586 symbols and 1266 axioms (543 and 1149 on `dc17e60f…`, 542 and 1147 on `62c99a87…`, 503 and 1077 on `1cfedcbb…`, 484 and 1040 on `90a4c0e3…`, 483 and 1039 on `3058e50c…`).
A field such as the Source path, or the file a sentence's Source names, would let N3 name the group.

## Cross-check against the survey (key 3058e50c…)

| Survey (GOAL-DAG-KRS-ANSWERS.md Q2, Q4) | N3 |
|---|---|
| 98 sorts, 872 symbols, 3057 axioms | Module KORE-NATIVE alone. The whole definition adds BASIC-K's 2 sorts, KSEQ's 3 symbols and 2 axioms, INJ's 1 symbol and 1 axiom, and K's 3 aliases: 100, 876 and 3060. |
| 1039 axioms from kore.k | Group 4's axioms. Group 1 has 111 axioms; the other 1910 have no Source. |
| 121 declared hooks | 121 distinct hook strings, carried by 8 hooked sorts and 113 hooked symbols (`counts`). |
| 41 applied | 41 hooked symbols are applied by group 4's axioms. Counting sort hooks too, 47 hook strings are applied there (`counts.appliedByGroup`). |

On key `90a4c0e3…` (L0-K9: kore.k's `answerUnsupported`, and `answerRefused` one rule fewer) KORE-NATIVE holds 98 sorts, 873 symbols and 3059 axioms, and the whole definition 100, 877 and 3062. Group 4 has 484 symbols and 1040 axioms, and the axioms with no Source are 1911. The hook counts are unchanged.

On key `1cfedcbb…` (H0: kore.k's section 9, INT.add on two Int literals) KORE-NATIVE holds 99 sorts, 894 symbols and 3123 axioms, and the whole definition 101, 898 and 3126. Group 4 has 503 symbols and 1077 axioms, and the axioms with no Source are 1938. The definition declares 122 hook strings on 8 hooked sorts and 114 hooked symbols; the new one is kore.k's own `koreString` (`STRING.string2token`). Group 4's axioms apply 50 hook strings (47 before) and 44 hooked symbols (41 before).

On key `62c99a87…` (H0b: kore.k's section 10, one ticket per construct and the gate's walk) KORE-NATIVE holds 100 sorts, 935 symbols and 3240 axioms, and the whole definition 102, 939 and 3243. Group 4 has 542 symbols and 1147 axioms. The hook counts are unchanged: 122 hook strings on 8 hooked sorts and 114 hooked symbols, of which group 4's axioms apply 50 hook strings and 44 hooked symbols.

On key `dc17e60f…` (H0b's Addendum 1: `priorityText` guarded, `priorityEsc`) KORE-NATIVE holds 100 sorts, 936 symbols and 3243 axioms, and the whole definition 102, 940 and 3246. Group 4 has 543 symbols and 1149 axioms. The hook counts are unchanged.

On key `53a8db6e…` (H1: kore.k's sections 9 and 11, the total INT and BOOL hooks, a `\dv` of Int or Bool as a value, the literal facts) KORE-NATIVE holds 104 sorts, 987 symbols and 3446 axioms, and the whole definition 106, 991 and 3449. Group 4 has 586 symbols and 1266 axioms. The definition still declares 122 hook strings on 8 hooked sorts and 114 hooked symbols; group 4's axioms now apply 63 hook strings (50 before), 57 hooked symbols (44 before) and 6 hooked sorts: the INT and BOOL operations kore.k's hook table applies.

N3 gives no per-family hook tallies: a hook's family is not a binding field.
