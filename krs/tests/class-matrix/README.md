# Class-test expectations

`expected.toml` states the expected outcome of every case that `krs_test_support::class_matrix`
generates: one construct in one slot of an accepted base, for readable records and claims, `cells!`
rules, initializers, the strict-subsort axis, every term shape at the term positions of every
sentence form, the module-import axis, every sentence attribute on every sentence form, and the
readable records and `cells!` rules again on the run base, which K7 runs (the run families, K7
below). `pending.toml` lists the cases known not to conform.
The schema and the rules that read both files are documented in the `class_matrix` module.

For the term families (`terms/..`, `import/..`, `notation/..`) and the attribute axis (`attrs/..`,
K8 below), the outcome comes from the oracle (`class_matrix::oracle`, `class_matrix::attributes`),
not from refusal rules. Each term case carries its position (the form,
the slot, what a term there means: matched, evaluated, built or a guard, its root role and its
nesting) and its construct's nodes as data, and the oracle states, per construct, where the
construct means something and which mistake it is elsewhere. The precedence for a term case:

1. a refusal the oracle tells from the spelling and its position decides;
2. otherwise the most specific refusal rule of `expected.toml` decides: the rules left for these
   families name a term's sort and names (`condition-sort`, `let-sort`, `unbound-name`,
   `record-update-base`, `binder-sort`, `list-notation-sort`, `matches-pattern-binder`, ..), never
   its position;
3. otherwise a refusal the oracle tells by what a path resolves to or an operand's sort decides
   (a function in a pattern, a predicate as an operand), since a name or sort mistake is met first;
4. otherwise the case is accepted, with the K its accept entry records.

The term family's positions (`class_matrix::terms`) are of three kinds, each a path of openings
from a slot's root, so a case's position is data the oracle reads, never parsed from its ID:

- the argument positions of the 17 sentence forms (`terms/rule/subject/..`), a readable record's
  collection entries among them: a map read's key and value, and the elements of a List cell, a
  cons list (`terms/readable/cons-element/..`) and a List collection's instances
  (`terms/readable/collection-child/..`), which a pattern matches (decision D1), and an
  initializer's computation item, in an initializer that binds no name (`terms/init/item/..`, where
  a spelling's `x` is unbound) and in one whose configuration variable `x` the computation cell
  reads (`terms/init/variable-item/..`);
- the slots' roots: a fn's, an equation's, a simplification's, a context's and a static clause's
  whole subject, a `for KItem` clause's bare and in `k::term!` (`terms/sort-rule/subject-root-term/..`),
  a result's, a constant's and a computation item's (`terms/readable/item-root/..`);
- depth 2, a construct inside a position another construct opens (a set's element among them), at
  one host per kind (matched,
  evaluated, built, guard): `terms/sort-rule/result/let-body/Size(x)` is `Size(x)` as a `let`
  block's result in a `for Stmt` clause's result.

Besides the constructs of the product's table, the catalog applies the terms base's two static
productions, `Cmd::Dz()` (marked `#[k::desugar]`, expanding to `Cmd::Pair(2, 3)`) and `Cmd::Az()`
(marked `#[k::alias]`, to `Cmd::Pair(4, 5)`), at the matched positions of depth 1 below a subject's
root (`terms/desugar/subject/Cmd::Dz()`): the construct of NT-8-4 and NT-8 M2. A desugar's or an
alias's result root whose sort is not below its production's (a Bool, a String, a map, a `KItem`
term at a `Stmt` production) is the mistake `static-result-sort`, which `expected.toml` refuses
by the spelling's sort. The oracle reads
their application as the value it expands to (decision NT-14: a static application below a
desugar's or an alias's subject root expands when the expansion needs no value, as a ground
one's never does), KRS writes the expansion in the clause, and K7 runs it on a program writing
the application; `cargo test -p krs-test-support --test k7` names a static production the base
gains without a spelling. Below a static subject's root, which static expansion matches as
written, a construct that computes (a function's application, a collection literal that builds,
an index, a method, a sort test) would stand for its spelling rather than its value, and the
oracle refuses it with the class a pattern's has (decision NT-11-5); a collection of two or more
parts (a set's concatenation, a list of an element and a rest) is one of its spellings, since
static expansion neither reorders nor regroups parts (`collection-in-static-subject`).

The static subjects (`terms/{desugar,alias}/subject/..`) also hold spellings of their own
(`static_subject_spellings`): applications of the base's static productions whose expansion its
clauses decide, `Cmd::Dn(1)` (two clauses, one matching), `Cmd::Rc(1)` (recursive), `Cmd::Qb(..)`
and `Cmd::Tw(x)`, `Cmd::Tw(Cmd::Hold(x))`, `Cmd::Tw(y @ Cmd::Hold(x))` (one clause copying a plain
name), each with its expansion as its value and a counter-witness whose copies differ, and those
that stand for no one term (`Cmd::Dn(x)`, `Cmd::Tw(_)`, `Cmd::Dn(2)`, `Cmd::Lp(0)`, which never
ends, and `Cmd::Pb(Cmd::Go())`, whose expansion would apply a clause that is not recursive twice
on one path), the class `unexpandable-static-application`; alternatives at two arguments; and
Bytes tokens holding each character K escapes. Openers at depth 2 put the static applications
below a constructor, an alias and an alternative there (`terms/desugar/subject/or-branch/..`), and
`set-concat` a set's concatenation. Three slots of their own: `subject-typed`, a binder a typed
parameter restricts, the form `sort-test-in-pattern` advises there; `subject-written`, where a
rule of the case's own writes the clause's production applied to the witness (`drive(N) =>
cNAME(1, w)`, `N` the case's own number), which kompile expands as it expands every rule, so a
term KRS writes must meet the subject KRS writes, or the definition does not build (K6); and
`subject-beside` (NT-22), the desugar's subject beside a second clause of its production,
`cNAME(x, pair(7, 7)) => pair(x, x)`: a name or `_` in the hole overlaps it and is refused (class
`overlapping-static-clauses`, since a static clause states no order), while `1` and `hold(x)` do
not, and K7 also runs `cNAME(1, pair(7, 7))`, which the second clause expands. A static
subject's counter runs are programs its subject does not match, whose expansion must leave the
case's production unexpanded ("survived expansion", the status `unexpanded`); and a builtin
token witness is also written in a second spelling of its value (`01`, `1.50`, `"\x73"`,
`b"\x61\x62"`), which the subject must meet, since static expansion matches a token by its value
(finding NT-14-2; a `Bool` has one spelling per value). The slot `terms/cells/result-map-framed/..` writes one key under two
spellings over the map a framed `cells!` subject leaves (`map![x -> 1, (x) -> HOLE, ..rest]`); the
slot `terms/cells/result-map-whole/..` writes an entry over a map the subject binds whole
(`map![x -> HOLE, ..m]` over `Cell(m)`), and `terms/cells/result-map-framed-key/..` writes a key
the framed subject may not match over the remainder it leaves (`map![HOLE -> 1, ..rest]` over
`map![x -> v, rest @ ..]`, finding NT-9-1 at a key other than `x`), which the remainder may already
hold, so the result is the update chain over the remainder, bound on the left only.

A map key reads by its parent (decision D2): a key of a map in a pattern is evaluated, and a
pattern-only construct there selects an entry by matching the map's evaluated keys while a computed
one is looked up; a key of a map that is built is built. A position keeps every collection entry it
lies in (D4). The catalog covers every construct of the product's table, every notation form, and
the collection forms; `cargo test -p krs-test-support --test positions` fails, naming what is
missing, when a form of the table has no position, a slot of a form no root or argument case (but
the listed exceptions), or a construct, notation form or builtin operator no spelling.

The oracle is written independently of the product's position table (`krs_syntax::positions`),
which is written per position; `cargo test -p krs-test-support --test positions` compares the two
on every term case, and a case they disagree on must be pending.

A refusal of the oracle lies at the spelling, or at the entry (the outer construct's text) when the
refused construct is the one a depth-2 case's construct stands in.

**Size.** The term family is 5,063 cases, the import axis 172 and the attribute axis (`attrs/..`,
18 forms × 26 attributes, 26 malformed attributes and 20 extra cases, in the first shard of the
fast tier) 514, the run families (`readable-run/..` 194 and `cells-run/..` 201, in the first shard
of the fast tier too) 395, of 6,982 in all, and
the notation family (`notation/..`: the term family's positions, templates and oracle for the
collection notation, `m[k]`, `s.contains(x)`, `map![k -> v]` and `set![x]`, and the calls it
denotes) 2,862. The generator caps
each shard of the fast tier at `FRONT_CASE_CAP` (6,000), whose documentation argues the fast tier's
budget (7.5 ms a case single-threaded); the notation family and the term family are shards of
their own (`FRONT_SHARDS`), one test of `class_front` each. The full tier's `terms` shard takes about 5
minutes with 22 workers, its `notation` shard about 3, and its `attrs` shard about one. The accept
entries of the families the oracle judges (the term families and the attribute axis) are most of
the table, so they live in `accepted-terms.toml`, in `expected.toml`'s accept schema and written by
the same record mode; `expected.toml` keeps the classes, the refusal rules and the other families'
accept entries, and holds none of theirs (`class_matrix::table`).

**Cases through a local** (`class_matrix::through`, GEN M1). A local names the value its
pattern matched, and a block denotes its result, so `{ let y = S; y }` and `{ let y = { S }; y }`
mean what `S` means wherever a block stands. Each term and notation case is written again in the
first block at every position where the rule holds (`terms-local/..`, `notation-local/..`, depth 2
included) and in the second at the positions of depth 1 and the slots' roots
(`terms-local-block/..`, `notation-local-block/..`); the ID is its direct case's with the family
renamed, `terms-local/rule/result/x + 1` of `terms/rule/result/x + 1`. Where the rule holds is the
generator's (`terms/local.rs`, each exception with its reason): a term built or a condition
computed, where the oracle admits a block (not in a pattern, `let-outside-term`, nor in a
constant's ground value); not in a key a pattern computes, which reads two ways where a block reads
one (a lookup); and no matching-logic predicate at a condition, where it is a formula and a block's
result an object term. The table holds no entry for these cases: each is expected what its direct
case is (`table::resolve`), accepted with its accept entry, or refused with its class, inside `S`
(the case's spelling; its entry is the block). Not below a key or a set's element a pattern
computes either, whose notation is the key's at every depth (`A | B` alternatives, R-K1) where a
block's value is a built term; and no cell fragment, which is cell-state notation, no value. A unit
test of `terms/local.rs` checks that the oracle reads every derived block as its value, case by
case.

Their K: K defines `#let P = A #in B` as `#fun(P => B)(A)`, so the identity block `( #let Y:S = T
#in Y:S )` is `T`. Where KRS writes the block in place, K3 compares the derived case's K, with the
outermost identity block read as its value (`through::reductions`), against the direct case's
recorded K (a mismatch is K2's "other K than the table records"), and the full tier judges the case
by K1 to K3 alone: K6 and K7 judge K, which is then the direct case's, judged by them there, and the
`{ let y = x; y }` spelling at every slot shows an identity block runs as its value. Its K7 status is
`judged by its direct case`. Where the K differs beyond the block (`Through::differs`: KRS lifts a
block into a function in a claim's states and conditions and a static clause's result; a
projection's sort test is hoisted into the condition where it stands directly; a framed `cells!`
map result writes the matched key's entry in place), its K is not compared and the case is judged
in full, K6 and K7 by its direct case's plans. A derived case is never recorded.

What they cost (2026-11-10, 9 workers, under a host load of 40 to 120 from other work, and with
the reds the derived cases found still unrecorded, each re-judged alone): `terms` went from 5,646
cases (1,590 package builds, K6 372 checks, K7 2,096 programs, 525 s) to 9,743 (2,959 builds, 539
of them the alone re-runs; K6 405 checks; K7 2,449 programs; 1,634 s), `notation` from 2,864 (747
builds, K6 208 checks, K7 1,093 programs, 304 s) to 4,943 (1,555 builds, 452 alone; K6 226 checks;
K7 1,209 programs; 2,266 s). The batch builds, which collect and lower, grow by about half; K6's
checks by a tenth, the derived cases judged in full; the wall times are the load's and the alone
re-runs' as much as the cases'.

**Kept sentences by kind** (`kinds::groups::kept_grid`, GEN2). An equation's function context, a
context alias and a `#[k::context]` keep a `cells!` pattern as they matched it, so each entry there
means what it means in a rule's subject over a cell the sentence keeps (P0). Beside G6's listed
entries, each of the three sentences holds the kinds grid's `cells!` subject spellings (every mark
on every stack, at the path the grid's array gives the pair), one case per (stack, answer): the
first spelling of a stack that the oracle answers alike, judged as `Form::Cells` with the
sentence's own path rule (`record_level`: a function context and a context alias judge every
marked ancestor) and the table's `fixed-cells-only` limit. A kept sentence is no rule, so none of
its cases stands for a sweep cell. 190 cases (63, 63 and 64), each packaged alone: the 226 kept
cases ran in 286 package builds and 170 s on 6 workers (K6 30 checks).

**The audits' openers** (GEN2). Sentences of the kinds base's groups (`kinds::groups`, in
readable, claim and `cells!`): an operator value beside the call it denotes (`op-..`: `x + 1` and
`k::builtin::int::add(x, 1)`, `-(x + 1)` and `int::sub(0, ..)`, `x < 1` and `int::lt(x, 1)`) at a
leaf, inside a `?` leaf's `Some(..)`, at a created instance's child, and wrongly at a `?` leaf, a
Map leaf and a plain leaf's `Some(..)`, each operator case's accept naming its call's in
`same_k_as`; two `?` children in one record at a configuration position (`pr-..`), an
instance's (the limit `instance-child-multiplicity` once the whole is admitted, P5's and Q1's
refusals before it) and a `?` group's; and a created instance's group child written `..`
(`bd-..`, P6: the template's defaults). Beside them, the 2-child group's result record whose `..`
follows both children (`same_k_as` its exact record, as the compiled sweep's `c30` its `c29`), and
four group records built with `..` at the results of depth 1 of an equation, a `#[k::rule]` fn, an
alias, a desugar and a sort rule (`terms::built_record_spellings`, `open-record-outside-pattern`).
The sweep's reader reads an operator as the opaque call the product's entry reader reads. Since
the twin writes `int::sub(0, ..)`, the advice `notation-in-pattern` gives `-(x + 1)`, K8 checks
that advice: the call stands at a simplification's subject too (`terms::advised_spellings`), the
class's second advised case.

**A child and its twin** (`class_matrix::child_twins`, TWINORACLE). An instance's child, and a
group record's child, is a cell, read by its declared kind as if it were written as its own cell
(the language reference's "Each child of a record there is that child cell's entry" and "An
instance child is a cell"). So each spelling of a child means what the same spelling means at a
top-level cell of the child's kind and sort, its *twin*. The family `child-twins/..` (base
`Base::ChildTwins`: the computation `k`, the twins `tk tl tm te tn tq` at the top level, and a child
of every kind in a List collection's instance `queue.job` of `J`, a Map collection's `bank.acct` of `A`
keyed by `aid`, the fixed group `gg` of `Gg` and the `?` group `og` of `Og`) writes each row of
`child_twins::ROWS` (the computation, `List`, `Map`, `Set`, `Int` and a `KSequence` leaf: brackets
with `..` at either end and `[..]`, named rests, map braces with `..` and a named rest, `k::k![..]`
and `k::map![..]`, a constant after `..`, a remainder written into another kind, the remainder saved
whole into the `KSequence` leaf, and brackets on kinds they denote nothing in) at each place, in a
readable rule, a `cells!` rule and a `cells!` claim, on the subject,
the result or both, and once at the top level. IDs are `child-twins/FORM/SIDE/PLACE/KIND/SPELLING`,
`child-twins/cells/both/map-child/list/[_, ..] => [x, ..]`; a twin's PLACE is `top`, and its
`cells!` spelling wraps the content (`k::configuration::Cell([_, ..])`, a computation's items in
`KCell(..)`, which `[..]` and `k::k![..]` children both are). The record around a child is the
same on both sides and matches its instance or group with `..`; a result over a subject that leaves
the child in the record's `..` is twinned with a result over a top-level cell the subject leaves
out.

The relation is the oracle. The table holds entries for the twins only, each stated from what the
spelling denotes at its cell, and a child case is expected what its twin is (`table::resolve`,
`child_twins::twin_of`), accepted with the twin's accept entry or refused with its class, as a case
through a local is its direct case's; an accept entry naming a child is a table error. A child's K
is compared with its twin's read at the twin's place (`child_twins::projection`: a rewrite of the
whole holder that writes its other cells alike on both sides is the child's rewrite, as a group the
rule writes as one term is printed; the instance or group cell and the collection cell around the
child are taken away where they hold nothing but frames and cells holding a wildcard, `_:S` (the
`_` of the cell's own sort, as KRS writes every wildcard); the child's cell is
renamed its twin's), as `case_k` records a K, equal or equal under `closure::twin_equal`'s rules,
then K3's reading of a variable used once as `_`: a computation cell's explicit rest `<c> A ~> T:K
=> B ~> T:K </c>` is its frame `<c> A => B ... </c>` where `T` occurs nowhere else, as K3 reads
`k`'s, since a readable record writes a kept computation rest as the variable and a `cells!` record
as the frame; `.Map [ K <- V ]` is `K |-> V` (the reference's "one entry is `K |-> V`, which is
`.Map [ K <- V ]` whatever `K` is"), and `K |-> A R => R [ K <- B ]` is `K |-> A R => K |-> B R`,
since `R` holds no entry of `K`; a cell's unit beside its frame (`.Map ...`, `.K ...`) and its frame
alone are `_`; and `_:List` (`Map`, `Set`) at a cell's content edge is `_`. A twin's lint
(`no-effect-entry`) is a child's only at a fixed group (`child_twins::owes_twin_lint`): an instance
record requires an instance, and `Some(..)` the group's presence. It states
agreement, not a verdict: a child that disagrees with its twin is a red whose triage decides by
meaning which of the two is wrong, and a twin the product refuses where its spelling means something
is accepted without K and pending, so its children are expected accepted too. A readable computation
child's twin is the `cells!` twin (`child_twins::twin_form`): a readable record brackets one
computation cell per rule (`computation-brackets-per-rule`), while a record's computation child is
"no second cell of the record". Where a child genuinely cannot mean what its twin means, by a limit
the documentation states, the relation does not apply and the child has entries of its own
(`child_twins::stated`, each predicate with its reason): a `?` group's computation child, not
supported yet in a rule, and a group record child's kept result rest (`nested-anonymous-rest`).
A leaf of sort `KSequence` (`tq`, `Cell<KSequence>`) holds the computation's remainder saved whole
(`tq: Cell(tail)`, a child's `jq: tail`); a declaration holding one writes every leaf with its
wrapper, so the base declares every leaf so (TWINFIX: `krs expand` prints such a base's initializer
by each cell's declared kind, `Cell::new(k::k![])` for that leaf).

TWINWIDE widened the family in four steps. *Spellings:* `_` and a bare binder `b` at every kind,
and an alias (`b @ [y, ..]`, `b @ { 0 -> v, .. }`, `b @ 0`). *Places* (`Place::widened`, each kind's
representative rows only, `Reach::Core`, in a readable and a `cells!` rule): a top-level `?` leaf's
present content (`pl: Some([y, ..])`, the `cells!` `pl: Some(k::configuration::Cell([y, ..]))`,
"`Some(..)` holds the present cell's content as a record's entry does"; a row that writes only the
result matches `Some(_)`), a Set collection's instance child (`club.memb` of `E`) and a group child
inside a List instance's child (`jh: Hh { hl: .., .. }` in `J`). *Sentences* (`Form::writes`): a
readable claim at TWINORACLE's places; a `#[k::context]` there too, and a context alias and a
function context at the top and at a fixed group's child named through its struct
(`crate::Gg::gl:`, `Place::GroupPath`), the only child they read ("A context alias and an
equation's function context read fixed leaf cells only"), each on a core row's subject; and a
single-body rule's rewrite of a cell's whole content (`jn: k::rewrite!(y => x)`, twinned with
`tn: k::configuration::Cell(k::rewrite!(y => x))`) at the top, an instance's, a group's and a `?`
group's child and a `?` leaf's present content. *Computation rows after KSEQSPLITS:* `[b, ..]`,
`[b, c, ..]` and `[Keep { body: b }, b, ..]` with `b: KSequence` (readable `where b: KSequence`).
On the computation a bare `_` or binder is the entry, not a content (`Row::bare`): its twin is the
same bare entry at the top (`tk: _`), which the table refuses `cell-wrapper` as it does the
computation cell's (P3c). TWINWIDE's stated differences: a group inside an instance record keeps no
result rest in its child (`nested-anonymous-rest`, as a group record's child) and holds no
computation's items (`instance-group-computation-child`, the reference's "not supported yet where
the group must be one term", CHILDKIND's C6); a readable `?` leaf's `Some([..])` keeps no result
rest (`nested-anonymous-rest`, "inside `Some([..])` .. a result's `..` is not supported yet"); a
single-body rewrite of a `?` group's child stands below the root of the optional cell's present
content, which "has no lowering yet" (`rewrite-below-present-root`). New twins' classes:
`computation-split` (KSEQSPLITS: `KCell(b, ..)` with `b: KSequence` splits in more than one way;
its advised case is `[i, ..]` with `i: KItem`), and `computation-k-part-place` (KTAIL:
`[Keep { body: b }, b, ..]` splits one way, but `b` stands before the rest, which the target does
not match in a rule; the claims keep it). `closure::twin_equal` gained one rule: a cell
whose whole content is one parenthesized rewrite, `<c> (A => B) </c>`, is `<c> A => B </c>`, only
where the parentheses hold the whole content and a rewrite at their top level (parentheses group
and denote nothing; a single-body rewrite in a group's record is printed in them).

The family runs in the `cells`
shard and the first shard of the fast tier: 1,011 cases (TWINWIDE, 2026-11-13, 6 workers, kept
scratch: alone 997 of them in 279 package builds and 341 s, K6 25 checks, where TWINFIX's 477 took
144 builds and 152 s on the same host; the whole `cells` shard, 1,643 cases, took 887 builds and
1,072 s under a load of 25 to 150 from other work; TWINORACLE's 467 took 205 builds and 63 s warm).

The generator's own tests check that every base expands, that every case's ranges point at its
construct, and that both files parse:

```sh
cargo test -p krs-test-support --test class_matrix
```

## The full tier: gate `krs-class`

`scripts/krs-class.sh` runs every case through Cargo, rustc, the collector, and `emit-k`'s lowering
(`krs/crates/krs-cli/tests/class_matrix.rs`). The rule-level cases of one base share batch packages,
one command constructor per case; a rustc or collector error is attributed to the case whose text
holds it, a failure no case owns is bisected, and once a batch collects, each case is lowered from
the descriptors of the base and its own. A case is judged by

- K2: when refused, exactly one error, with a registered KRS code of the author kind (the registry's
  `CodeKind`; a rustc error forwarded as `krs::rust-expansion::uncoded-error` does not count), located (its
  primary range or one of its labels) inside the site the table's rule names (the entry by default), without a panic or an internal error;
  and the table's outcome: accepted with the K the table records, or refused with the code of the
  case's mistake class. The table covers every case: a new case needs its entry.
  At a position rustc parses as Rust before any KRS macro reads it (a `#[k::rule]`,
  `#[k::equation]` or `#[k::simplification]` result, a `#[k::function]` shorthand's body, a
  `#[k::constant]` value; the generator marks these slots), a construct rustc's parser refuses
  (`y @ P`) is reported by rustc whatever KRS does. There the refusal conforms with rustc's parse
  error (an uncoded rustc error) beside KRS's one error, both inside the construct, and K2 judges
  KRS's error alone. The front stops at the same parse error (`krs::expand::parse`) and leaves the
  case to the full tier. No other position has this rule (`class_matrix::invariants`);
- K1, once collected: every anchor of the case's descriptors lies inside the case's text, and no
  semantic key is found twice during lowering;
- K3, once accepted (initializers aside): each case emits the K of every case its `same_k_as`
  names, the documented equal spellings; and the accepted cases of a batch are printed together by
  `krs expand`, the printed source is collected again, and each case's own K sentences must be
  emitted again, byte for byte or after the normalization of `class_matrix/closure.rs`
  (alpha-renaming, `... </k>` for an explicit computation rest, `...` for a frame variable used
  once or `_` there, with its sort, `_:Map`, or without, and the digest of a generated label). A case the printed source holds no item
  of (a clause under `#[cfg(any())]`, which denotes no sentence) is judged by its command's
  declaration alone. A panic of `krs expand` is recorded as the printed surface refused, with its
  message. Each shard prints, per form, how many cases are byte-identical, equal after
  normalization, different, or refused in the printed source. `KRS_CLASS_CLOSURE=0` skips it;
- K6, once accepted (initializers included) and not refused by the table: the definition the case
  emits, its base and the case alone, passes the judgement `krs check` makes without `--backend`
  (`krs_cli::CollectedDefinition::check`, the function `krs check` itself runs): `emit-k`'s
  emission, every native route's capability table, `krs build`'s native compile on both backends,
  and on the `native-rust` route the definition load of `krs run`, `krs search` and `krs prove`.
  K6 asks whether any `krs` command can use the K KRS wrote: a case KRS accepts but a native
  route refuses cannot be built, run or proved, however good its K. A refusal or a panic is a
  deviation keyed `k6/<case ID>`. A refusal's signature is the refusing route or command, as the
  note `krs check` adds names it (`native-rust`, `native-llvm`, `every native route`, `load` for
  the definition load, `emit-k`), and the code of each error, for example `every native route
  IllegalFunctionOnLhs`. `krs check` reports a panic of one of its route workers as the uncoded
  error "a check worker panicked", before any route note, so its signature is `uncoded: a check
  worker panicked` and names no route (a panic in the definition load is reported, and signed,
  under the `native-rust` and `load` notes); a panic on the harness's own thread (lowering,
  emission, the capability tables) is `panic: <message>`. The TSV's `k6-refusal` lines hold each
  refusal's messages.

  The native compile of a base costs far more than a case adds to it (on 2026-10-30, about 2 s a
  check for the machine base, the case's lowering under 0.01 s), so the accepted cases of a batch
  are judged together, as one definition, when it is exactly theirs: its emitted sentences are the
  base's and each case's own, as each emits alone. A refusal is bisected, as a collection failure
  is, down to the case whose definition alone is refused; a batch whose cases lower otherwise
  together is judged case by case. Each shard prints how many cases K6 judged, in how many checks,
  and the workers' time they took. `KRS_CLASS_NATIVE=0` skips K6, and `KRS_CLASS_NATIVE=alone`
  judges every case alone, which must give the same verdicts. K6 compiles natively, so the tier
  links the Z3 release `Krs.lock` pins (`KRS_Z3_LIB`, or the Nix store);
- K7, once K6 accepts the case: the case runs, and its sentence applies, with the value the
  generator states. Accepted K is K some command can load; K7 asks whether it does anything, and
  the right thing: a rule that never applies, a program that cannot be expanded and a built term
  with another value all look accepted to K1 to K6.

  *Batch interference*: a case's sentence changes only what its own command runs, so its verdict
  must not depend on the cases it shares a definition with. A case whose run deviates beside others
  is run again alone, and judged by that run, its meaning: where the two verdicts differ in any way
  (it conforms alone, or deviates otherwise), the shard fails with `batch interference`, naming the
  neighbours (bisected) beside which its verdict still differs from its own, and their sentences:
  one that changes a symbol of the base, as an equation's function context on `Probe` does, makes
  its slot `.alone()`. Where no half of the neighbours reproduces the difference and the whole set,
  run beside the case once more, does not either, the shard fails with `K7's batched verdict did
  not reproduce` instead (a flaky run, a timeout under load), naming no neighbour.

  *The printed state is the state* (NT-23, NT-36): K7 reads values structurally, so it also reads
  a conforming run's state back as `krs run` prints it, by the rule `KRS_CHECK_PRINTS=1` checks
  `krs run`'s prints with (`Semantics::read_back`, `krs/crates/krs-exec/src/read_back.rs`, one
  source for both): the computation cell's first item and every other leaf cell, each printed and
  read back with its aliases expanded again, must be the term the state holds, value for value,
  instance for instance. A cell whose content is program text throughout (every symbol a
  production of the program grammar, every token's print read back as the token where it stands)
  is read with the program grammar at the cell's sort (a `<k>` item's, the sort it is injected
  from, and where that does not read it the sort of `$PGM`, at which an alias of a wider sort reads
  back as the item's value: `ak` for `1`), tokens with their sorts. Every other cell (one holding
  `SetItem`, `_|->_` or a semantics-module production, or of a sort the program grammar does not
  have, such as a `Map` cell) is read with the main module's grammar, which writes them; that
  grammar holds every token sort and reads `word` as an `Id` wherever it stands (NT-24-1), so its
  tokens compare by text. A cell is skipped, for a stated reason, where its print has a warning
  (a KAST fallback, or a parametric application whose instance no text fixes, printed as KORE:
  `Wrap::<KItem>(1)` printed `wrap(1)` read back at `Int`), where its sort has parameters, and
  where it holds a part no grammar of the definition writes (a variable, a cell, the `Id` `$x`).
  The printer is the one the case has alone, the base's aliases and its own, so a verdict does not
  depend on the batch (`KRS_CLASS_NATIVE=alone` gives the same). An alias whose subject applies a
  symbol no program writes (`SetItem`) is not reversed (NT-36, NT-35-1). The terms base holds
  aliases for printing of each shape of clause (`ah`, `am`, `av`, `ac`, `bp`, `bq`, `ak`; see
  `DRIVER_BASE` in `class_matrix/terms.rs`).

  *Witnesses and values* (`class_matrix::k7`, the spellings in `class_matrix/terms.rs`) are
  generator data, stated from what each construct denotes, never from what KRS emits or runs,
  with the templates' binders at fixed values (`x` is 1): a spelling's *witness* is a ground term
  it matches (`Cmd::Hold(x)` matches `Cmd::Hold(1)`, `_` matches `0`), its *value* what it denotes
  where it is built (`x + 1` is 2, `map![x -> 1, 2 -> 3]` the map `{1 ↦ 1, 2 ↦ 3}`,
  `set![x, 1]` the set `{1}`, `k::matches!(x, Cmd::Hold(_))` false). A spelling with none says
  why (a computed term matches no evaluated term; a pattern builds nothing; `{ let y @
  Cmd::Hold(_) = x; y }` has no value at `x` = 1), and the openers compose them: the witness of
  `y @ HOLE` is the hole's, of `set::item(HOLE)` the set of it, the value of `Wk(HOLE)`
  `Wrap::<KItem>` of the hole's (the base defines `Wk` by that equation, built or looked up as a
  key; `Size` has no equation, so `Size(x)` has no stated value). A spelling a pattern reads
  also has *counter-witnesses* where they exist, ground terms it must not match (`Cmd::Hold(x)`
  must not match `Cmd::Pair(0, 0)`, `y @ Cmd::Hold(_)` neither): its case runs a program on each,
  which must stop before the case's sentence, so a pattern lowered too loosely is caught. A
  collection a pattern reads exactly has a counter-witness with an item more (`set::item(x)` must
  match neither `{}` nor `{1, 2}`, `map![]` not `{1 ↦ 1}`), and one it reads with `..` a witness
  with an item more than it writes (`[x, ..]` matches `[1, 2]`): so is the collection the hole
  stands in, where the slot leaves it open (a map read's `..`: the driver writes `{k ↦ 0, 99 ↦ 0}`;
  a list's, `[w, 99]`; a collection's other instances, added first) or reads it exactly (a set's
  singleton around the hole: a counter run on `{w, 99}`). So a lowering that reads an exact
  collection as open, or an open one as exact, does not run as stated
  (`every_term_collection_spelling_follows_the_rule`, the plans pinned beside it). A
  disagreement with KRS is a finding, triaged as an oracle or a product bug.

  *Drivers* (`class_matrix/terms/drivers.rs`), one per slot, write the program that applies the
  case's sentence and state the cells the run ends with. A rule's command is applied to the
  witness (`Cmd::NAME(x, HOLE)` takes `cNAME(1, w)` and ends with `hold(1)`) or read for its
  value (`cNAME(1, 0)` ends with `hold(v)`); a condition's value decides whether the rule
  applies, and a condition with no value at `x` = 1 (`{ let Cmd::Hold(_) = x; true }`) does not
  hold; a map key and a set's element, a Set collection's instance included, read as decision D2
  reads them: a computed one is looked up by its value (`set::item(int::add(x, 1))` takes
  `sone(2)`), a selection by its witness; a map key, a list or cons element and a collection's instance are first set up by the
  terms base's driver commands (`then(setenv(..), cNAME(1, 0))`), one step each at priority 10,
  so that no driver rule overlaps a case's; an equation's function is applied from the base's
  rules `call(a, b) => hold(probe(a, b))`, `callk(a, b) => hold(probek(a, b))`,
  `sizeof(a) => hold(size(a))`, `callz(a, b) => hold(zero(a, b))` and `callkz(a) => hold(kz(a))`,
  and where the hole is an argument in an equation's result it is
  `Wk`'s, in `ProbeK(Cmd::NAME(), x) => Wk(HOLE)`, so that the run ends with `hold(wrap(v))`, a
  value (`Size` has no equation, so `size(v)` would name none); a simplification rewrites `Zero`,
  whose equation makes it 0, to 0 or to `Kz(HOLE)`, which is 0 too, so that it states an equation
  its definition's equations entail, under the condition where a spelling with no value at some
  `x` has one (`Size(x)` none: `false`); one whose root is the hole states `HOLE => 0` and
  `ProbeK(Cmd::NAME(), x) => HOLE` under `false`, which no definition entails otherwise (NT-43;
  `terms.rs` module docs, "Simplification equations"). A simplification is a lemma, which a
  concrete run does not apply, so K7 runs its twin (`SIMPLIFICATION_TWIN`): both sides evaluated
  at each input by the definition's equations (`callz(cTAG, t)` at the term `t` the subject's hole
  stands for, `callz(cTAG, x)` for a guard's and a result's left side, `callkz(v)` at the result
  hole's value `v`), each of which must end `hold(0)`; a definition in which the lemma is false
  gives a side another value. The lemma takes no part in such a run, so its dependency check
  states it unchanged. A context heats the
  token `word`, which is no `KResult`; a desugar's or an alias's subject is written in the program,
  which the run's parse expands, and its result read in the expansion; an initializer, of the
  term family or of the configuration families' `init` (the machine and typed bases, with `$PGM`
  bound to `go` and `-c ANY=1`), is read before any step, and every cell of the initial configuration is compared with the value its initializer denotes: the case's own spelling in its cell, the base's values elsewhere, an optional cell written `Some(v)` holding `v` and one written `k::absent!(t)` absent (decision NT-12-6; the bases write `k::absent!(..)`) and a collection, whose initializer writes an instance's template, holding none. Values the program grammar cannot write (a map, a set, a list, `$x`,
  `Wrap::<KItem>(..)`) are written through the base's makers, functions that build exactly them,
  which a static clause's expansion meets unevaluated, so a witness only a maker writes is no
  witness for a desugar's or an alias's subject. Claims and simplifications need a prover (L4
  keeps claims in the fixture gates); a context alias acts only through a production strict in
  it, which neither the base nor a case declares; a `#[k::function(internal)]` shorthand and a
  constant have no program syntax and no base sentence can name the case's: these have no driver.
  Nor have the readable, claim and `cells!` families on the machine, typed and kinds bases, whose cells
  start at fixed values and which have no driver commands; the run families run the readable
  records and the `cells!` rules instead (claims stay a prover's).
  `cargo test -p krs-test-support --test k7` lists the spellings without a witness, a value or a
  counter-witness and the slots without a driver, with their reasons, counts every case's K7
  status (each skip reason, and the counter runs), and pins a plan of each driver kind.

  *The run families* (`readable-run/..`, `cells-run/..`, the shard `runs`) are the readable
  records' and the `cells!` rules' slot templates and spellings instantiated again on the run base
  (`Base::Run`, `class_matrix::machine::run_base`): the machine base's cells under the same names
  and declarations, a Set collection `shelf.bag` whose instances hold a map cell (`Obj { key: Int,
  m: Map }`), and driver commands that each set one cell up in one step, at priority 10, apart from
  the cases': `then(a, b)`, `skip`, `setpc`, `setstack`, `setenv`, `setret`, `setcounter` (one rule
  for a present optional cell and one, at 11, that creates an absent one, so the plans do not
  depend on how the cell starts), `dropcounter`, `addjob`, `addobj` and `pushjob` (a `Job` cell
  record as the computation's first item, as a readable result writes one), with the terms base's map
  and list makers. One slot list is instantiated twice rather than copied: each template writes
  the same item on both bases, so a spelling the family gains reaches the run base by
  construction, and the machine base's cases, and the K they record, stay as they are. A run
  case's *twin* is the machine-base case of the same slot and spelling: the table matches the
  twin's ID against the refusal rules (`table::twin`), so twins are refused alike, and each run case
  has an accept entry of its own, whose K is its twin's byte for byte (`cargo test -p
  krs-test-support --test class_matrix every_run_case_is_expected_what_its_twin_is` checks both);
  a twin of a pending case is pending under its twin's finding. The Set collection's spellings
  have no twin (the machine base has no Set collection): an instance whose map cell is exact
  (`map![1 -> 2]` in a readable record, a literal there; `k::map![1 -> 2]` in a `cells!` fragment,
  the cell's map), one whose key is computed, two whose exact map computes its value or its key,
  each looked up as the set's element (decision D1a, NT-10's review M1), one whose map reads an
  entry and leaves the others open (`{ 1 -> 2, .. }`, `k::map![1 -> 2, ..]`) and an instance record
  with `..` (`Obj { key: 1, .. }`), which select, and in a readable record the literal
  `map![1 -> 2, ..]`, which at the map child, its content root, is the child's map read, the
  `{ 1 -> 2, .. }` case's meaning and K (MAPROOT); on the result side, an instance written with
  each (the map read `map![x -> y, ..]` is `map-read-in-result`).
  Eight `cells!` map results have no twin either: each is written over a framed subject of its
  own (`cells::FRAMED_MAP_RESULTS`, finding NT-9-1), `k::map![5 -> old, rest @ ..]` or
  `k::map![5 -> old, ..]` over `{5 ↦ 5, 1 ↦ 7}`, whose rest `{1 ↦ 7}` holds the key `x` = 1 the
  result writes: one key, two, one beside the matched key, one equal to it at run time
  (`int::add(x, 4)`), the matched key spelled `0x5`, the rest moved into `map::update(rest, x, y)`
  or into the value of an exact map, `k::map![y -> map::size(rest)]`, which ends without the rest's
  entries, and an anonymous rest; K7 checks the map each ends with.

  Their plans (`class_matrix::config_drivers`) state what each spelling denotes in its cell. A
  subject case's witness is written by the driver commands before the case's command
  (`then(setpc(0), cNAME)`, three steps that leave the computation cell empty), or is the start
  configuration where every value is one (a binder, `_`, a group record of binders); each
  counter-witness, run apart, must stop before the command (`then(setpc(1), cNAME)` takes two
  steps). Exact and open, the rule: a spelling that reads a collection whole (`[]`, the map of
  `Obj { key: 1, m: map![1 -> 2] }`) has a counter-witness with one item more, and one whose `..`
  leaves items open a witness with more than it writes (`[x, ..]` on `[0, 0]`, `{ y -> x, .. }` on
  `{1 ↦ 0, 2 ↦ 0}`, `KCell(x, ..)` after `then(go, go)`, two jobs, the object 9 beside the one an
  instance spelling reads, and for `Obj { key: 1, .. }` a map that is not the template's): each
  subject plan states the collections it reads (`class_matrix::Reading`), and `cargo test -p
  krs-test-support --test k7 every_run_spelling_reads_its_collections_by_the_rule` checks the rule
  on the items its programs write (`RUN_READS`), listing the spellings that read no collection
  (`RUN_UNREAD`: a binder, `_`, a leaf, an optional cell, a one-child group's record). The
  machine base's groups and instances have one child, so a record's `..` is tested on
  `Obj { key: 1, .. }` alone. A result case's program first writes a value the subject's `old` matches and no result
  writes, then applies its command with `x` = 1 and `y` = 2 (`y` = 1 for a map whose two keys may be
  equal, whose later entry is the map's): `then(setpc(5), cNAME(1, 2))` ends with `pc = 1`. The
  computation cell's subject case holds no command, so its program is the witness (`go`, a
  computation with an item; `skip`, which empties it) and the run ends with `pc = 1`; its result
  case writes the computation after `then(cNAME(1, 2), go)`, whose `go` is the rest. A run reads a
  leaf by its path (`frame.ret`), a repeated cell by its instances' children (`queue.job[payload]`
  a List collection's in order, `shelf.bag{key,m}` a Set collection's as a set, each instance named
  after the collection), and an optional cell the state does not hold as `absent`. Claims stay
  without a driver (a prover's), and a spelling written in another kind's notation than its cell's
  denotes nothing there. `cargo test -p krs-test-support --test k7` pins each run family's statuses
  by reason and count (`RUN_STATUSES`), the cases without a witness, a value or a counter-witness
  (`RUN_UNSTATED`: a cell record behind the computation's first item, which no driver command
  writes, and one as a List cell's element, which a readable result reads as instances; `_` and an
  anonymous rest in a result whose subject reads the cell whole; `x`, an `Int`, at a cell of another
  sort; a map literal's anonymous rest; a binder, `_`, `..` alone or a record of binders, which
  every value matches), and a plan of each kind (`the_run_drivers_write_their_programs_and_cells`).

  The run families are a shard of their own, so the `readable` and `cells` shards hold the cases
  they held before. On 2026-10-31, at 15 workers under a load of 11 to 85 from other work, `runs`
  (387 cases, 77 accepted, 74 judged by K6 in 14 checks) took 61 s, with K7 (72 programs and their
  counter runs in 0.3 s of worker time) and without it alike, while `readable` took 64 s and
  `cells` 55 s, as before (66 s and 56 s). No case of the run families deviates at K7; their reds
  are their twins' (each pending under its twin's finding) and the Set collection's, NT-19-1 (a
  `cells!` result's map literal with an anonymous rest answers another code than a readable
  record's) and NT-19-2 (a readable record cannot read an instance's map cell with `..`, which the
  literal's refusal advises: K2 and K8). A lowering that reads an exact map cell as open, or an
  open one as exact, is caught by K7: forcing every exact instance map open turns the 4 exact-map
  instances red, at their counter-witness with an entry more; dropping every subject map's `..`
  turns red the 3 open maps of the `runs` shard's map and instance subjects and all 73 runnable
  `terms/{readable,cells}/{map-key,map-value}/..` cases (2026-10-31, in a scratch worktree).

  *Running*: where K6's check loads the definition the run commands load (on the `native-rust`
  route, `krs_cli::CollectedDefinition::check_visiting`), each accepted case's program is
  configured and run there exactly as `krs run` reads a file (`Semantics::configure`, then
  `Semantics::run`), on the compile K6 judged, and the run's verdicts are kept when the check
  passes; a case K6 refuses is not run. The run is bounded by the driver's step count, so a
  sentence that applies again to what it wrote is observed after its application, and by a time
  limit per program (`KRS_CLASS_RUN_SECONDS`, 60 by default), enforced by cancelling the
  backend's request: the program's configuration (its parse, the expansion of its desugars and
  aliases) and its run are one cancellable request (`k7_bounds_a_program_whose_expansion_or_run_does_not_end`
  shows an initializer that does not end giving a deviation at the limit). A panic of a run is its
  case's verdict, and the cases after it run on a definition apart. Each case's command is its own, so only its sentence can take its program;
  a sentence that holds no command of its own (a subject's root: a context's, an equation's, a
  simplification's) could take another case's, so where one shares K6's check with other cases,
  it and the others are run on definitions apart. The final cells are decoded
  (`StateView::value`) and compared with the plan's terms. A deviation is keyed `k7/<case ID>`:
  `not applied: N of M steps, then HALT; CELLS`, `no defined result: ..` (a sentence matched and
  its result has no value), `applied where it should not`, `counter-witness `PROGRAM`: ..` (the
  counter run's deviation), `in its run of `PROGRAM`: ..` (a run at another of the spelling's
  inputs, below, or a simplification twin's other side), `ended HALT after N steps, where the
  construct has no value ..` (a construct with no value whose run did not end stuck), `ended HALT
  after N steps, where the sentence's result has no value ..` (a result with no value whose run did
  not end undefined), `failed: ERROR`
  (the program's parse or expansion, or the run), `time limit: ..`, `no configuration
  (\bottom)`, or `another value: CELLS, where the plan states CELLS`. Each shard prints how many
  programs K7 ran, in how much worker time, and what it checked of each case K6 accepted: a
  stated `value`, `liveness` only (a witness, or a value the generator does not state),
  `undefined` and `undefined result` (below), or why nothing (`no driver`, `no witness`, `no
  value`). A conforming run's TSV line is `ran as stated (STATUS)`.

  *Other inputs* (NT-43). A value stated at one input shows only that the lowering computes the
  construct's value there: a lowering that folded in a constant, dropped `x`, swapped two operands
  that agree at 1 (`x << 1` and `1 << x`) or wrote another operator of the class conforms at
  `x = 1`. So each spelling that reads `x` states its witness and its value as functions of `x`'s
  value (a Rust function per spelling, written from what the construct denotes, which reads no
  lowering or emitted K), the value at 1 computed from it, and the other inputs it runs at
  (`terms.rs` `SECOND`, -2, for the `Int` spellings; `ABOVE`, 3, too for the comparisons, at
  which `<` and `!=`, and `==` and `>=`, part; `ODD_NEGATIVE`, -3, for `x / 2`, `x % 2` and
  `x >> 1`, at which truncating and Euclidean rounding part; 2 too for `map![x -> 1, 2 -> 3]`, at
  which the later of two equal keys wins; `go`, `Cmd::Hold(-2)` or `pair(5, 6)` where the meaning
  turns on the term's shape; `false` for the `Bool` ones), or why it has none (a value the same at
  every `x`, a construct with no value at any). Each case whose spelling has them runs its plan
  there too (`Case::k7_inputs`), where the slot's program takes `x` (not a static clause's
  `subject-written`, whose rule writes the witness at 1 into the source); a case whose construct
  has no value at 1 and whose sentence does not match it there (`x && true` narrows `x` to
  `Bool`) is planned at the first input where it has one. `tests/k7.rs`
  `every_spelling_that_reads_x_states_its_inputs_or_why_not` requires the meaning to differ at
  one of them, and
  `every_operator_spelling_differs_from_every_other_operator_of_its_class_on_its_inputs` that the
  inputs separate each operator spelling from every other operator of its class substituted in
  (and `/`, `%` from their Euclidean readings, `>>` from a truncating division).

  *Constructs with no value* (NT-43). Where a condition, or a key or a set's element a pattern
  computes and looks up, has no value at the input (a lookup in the empty map, a refutable `let`
  whose pattern fails, a projection of a term of another sort), the sentence does not apply: the
  plan (`Status::Undefined`) takes the steps before the sentence's, the collection holding `x`,
  the term the construct reads its value from, and the run must end stuck there, not at an
  undefined state (a sentence that applied to a term with no value) or an error, with the
  computation cell holding the command the sentence would take. Its counterfactual is the run
  without the sentence (`Run::applies` is false). Where the term a result builds has no value (a
  refutable `let`, a record update, a lookup in the empty map, `Size(x)`), the sentence applies
  and its next state is undefined (NT-37 D3: a result is not tested): the plan
  (`Status::UndefinedResult`) takes the steps before the sentence's and must end undefined, or,
  where no step precedes it (a static clause's result, an initializer), with no configuration
  (`\bottom`). `KRS_CLASS_RUN=0` skips K7; without K6
  (`KRS_CLASS_NATIVE=0`) it does not run, and says so.

  *The dependency check* (`Worker::check_dependency`). A run is evidence of what a case states
  only if it depends on it. So each case whose run conforms is run again, by the same plans, on a
  definition without what the case states (`Case::removal`), and judged by its steps and cells
  only (a print is the printer's, so it is not read back there):
  - a term case: the base and every case's command, with no case's sentence; a static clause's
    production is unmarked there (with no clause nothing expands it), and the case's rule that
    writes the production (`drive(N) => Cmd::NAME(1, w)`) kept. One definition serves a batch,
    since each case's command is its own production;
  - an initializer's case: the base with its own initializer (collected once per run);
  - an attribute case: the case without its attribute (a key left out of its marker, a helper
    line left empty, a production's key off the command), its sentence and its sibling kept,
    collected as one package per batch. Its counter run is run too, since an attribute that orders
    the sentence among its sibling's (`owise`) shows where both match.

  The check shows that what the case states takes part in the run: a rule's step is not taken
  (`not applied: 0 of 1 steps`), an expansion leaves the production, a value or a cell differs.
  It does not show that the run's value depends on how the construct at the hole is lowered: for
  a rule, removing the sentence mostly removes the step, and the old `hold(size(v))` witnesses,
  which stated an application no equation evaluates, would have passed it. That is shown, for a
  value the generator states, by the value itself, and where it is computed from `x`, by the run
  at the other inputs (*Other inputs*, above).

  Dependence is shown only by a run that completes and ends otherwise (`depends: ..`). A run that
  ends as stated deviates (`the runs end as stated without what the case states too`). A run that
  does not complete (the program does not configure, the time limit, a state that does not
  decode) shows nothing: the check is not made, and the case deviates with why (`K7's dependency
  check: not made: ..`), as where the definition without it is refused (bisected down to one case,
  so that the reason is the case's own, and given by its codes; the messages are in the TSV only).
  A run that panics stops its semantics' use: the cases after it run on a fresh load. The
  generator states where nothing changes by design (`k7::Removed`), and the check requires it:
  a plan that states its sentence does not apply (`Run::applies`; a case at the same slot whose
  sentence applies, `class_matrix::applied_sibling`, shows that it takes part, and
  `tests/k7.rs` requires one), an initializer's field order, an initializer that writes its
  base's value of the cell or a collection's template (which no run creates), an attribute whose
  plan is the slot's own (a label, a condition that holds, `concrete`, `smt_lemma`,
  `priority = 40`, which orders the sentence after its sibling's 30 as the default 50 does), a
  static clause's result at its root whose hole has no stated value (`Size(x)`, which no equation
  evaluates: the plan states only that the computation ends with one item, as the unexpanded
  command does; the clause's whole effect is the term it builds, which the twin check below
  compares with its rule twin's, whose run takes the rule's step, and `tests/k7.rs` requires
  that twin); and
  where no definition is without it (`exists`, `fresh`: the result uses the name the attribute
  binds; `nondet`: the sentence overlaps its sibling), each such case collected alone. Every outcome is
  a TSV line (`k7-dependency`: `depends`, `unchanged, as stated`, `refused, as stated`,
  `independent`, `not made`), and each shard prints the counts. `KRS_CLASS_DEPENDS=0` skips the
  check. Its cost is about one check per accepted K6 check, and one collection more per batch of
  attribute cases; under `KRS_CLASS_NATIVE=alone`, which checks each case alone, it doubles K6's
  checks. On 2026-11-02, before the attribute and initializer counterfactuals, it made 15 checks
  and 80 runs in the `runs` shard (54 s of worker time beside K6's 50 s; the shard took 134 s
  against 122 s), 16 checks and 90 runs in `import` (65 s beside K6's 132 s) and 11 checks and 88
  runs in `attrs` (38 s beside 160 s), and on samples of `terms` (677 cases, 276 runs) and
  `notation` (320 cases, 132 runs) about half K6's worker time.

  *The twin check* (`class_matrix::twins`, keyed `twin/<case ID>`). A static clause's result is
  the term a program's expansion writes in place of the clause's production, which then evaluates
  as the same term in a rule's result does. So each case at a desugar's or an alias's result (its
  root, ground or not, or a constructor's argument there) has a twin, the case of the same family,
  openings and construct at a `#[k::rule]` fn's result, and both are run by the check itself
  (`class_matrix::twin_runs`), whatever K7's plans state, on each witness of the result's `x`
  (`TWIN_WITNESSES`): `1`, the plans' witness, and `go`, a term of a user sort strictly below `x`'s
  `KItem`, where a program's term and the clause's binder differ in sort. Each run ends as
  `builds T`, `T` the term at the hole as the state holds it, in KORE, instances and injections
  included (the computation's item, or that item's last argument: `hold(v)`, `pair(1, v)`),
  `has no value`, `does not apply` (a rule that takes no step, a static production that survives
  the program's expansion), or what else it showed, and the static case's ends must be its
  twin's. K7 judges each case against its own plan, so a construct whose static result is lowered
  or read otherwise shows there only where its plan states a value the static run misses
  (NT-12-1 and NT-12-2 each needed one), a `liveness` plan (`Size(x)`) shows nothing, and an
  instance or an injection, which plans' values leave out, never; the twin check states the class
  once. `cargo test -p krs-test-support --test k7
  every_static_result_has_a_rule_twin_with_runs_on_each_witness` checks that every static result
  case has its twin and that both have the runs.

  K7 runs on K6's compile, so it costs its programs' runs (a few milliseconds each) and the
  checks apart: on 2026-10-30, 1,489 programs in the `terms` shard took 9.5 s of worker time and 2
  checks apart 4.1 s, 870 in `notation` 5.2 s, 99 in `import` 0.6 s and 1 check apart 2.2 s; each
  shard's wall time with and without K7 was within the noise of a loaded host (`terms` 356 s and
  364 s, `notation` 206 s and 205 s, at 15 workers).
- K8, the attribute axis and the advice check (`class_matrix::attributes`, `class_matrix::advice`).

  *Attributes × forms.* The `attrs` family (`attrs/FORM/ATTRIBUTE`, a shard of its own) writes
  every attribute an author can write on a sentence on every sentence form: each key of a
  sentence's marker (`#[k::rule(owise)]`, `#[k::equation(concrete)]`, `concrete(x)`,
  `#[k::claim(all_paths, trusted)]`, `#[k::desugar(unbound_variables = [y])]`, `heat, hole = x,
  result = Word`, ..) and each helper beside it (`#[k::requires(..)]` and `#[k::ensures(..)]`,
  each holding and failing, `#[k::exists(..)]`, `#[k::fresh(..)]`, the retired
  `#[k::priority(..)]`), each with a representative well-formed value, on each of the term
  family's 18 slot forms, written on the form's subject slot template with the marker's own keys
  removed; a few malformed values (a value of the wrong shape or range, a key written twice, an
  unknown key, a missing key) and keys that cannot stand together (`owise` with `priority`,
  `heat` with `cool`, ..); and 20 extra cases (`attributes::EXTRAS`, named by what they write): a
  helper before its marker, two conditions on one sentence, `#[doc]`, `#[cfg(all())]` and
  `#[cfg(any())]` on a clause, `recursive` on a static production's own marker, and `smt_lemma`
  on an equation, a table row and a simplification of a function the case declares with
  `smtlib`. The attribute list is read from the product: `cargo test -p krs-test-support --test
  attributes` scans every function of `krs-syntax/src/attribute/` for the literals it compares a
  key with (a match arm, `==`, `matches!`, directly or through a `&str` constant) and fails on a
  key no attribute of the axis writes (or the other way round), the functions that parse a
  declaration's keys listed apart; reads the attribute names the clause macros' takers
  (`k::rules!`, `k::claims!`, `k::equations!`) recognize, each a sentence macro the axis writes on
  a clause; and checks that the sentence macros of `krs_syntax::surface::AttributeMacro` are
  exactly the forms' markers and the axis's helpers, each written where the axis says. What each
  pair means is the oracle's statement (`attributes::means`), from what the attribute denotes on
  that kind of sentence; a refused pair is judged by K2 like any case (one author error, at the
  attribute), with the class the oracle states (`attributes::expected`), which names the mistake
  whatever the form it is made on (an order on a sentence chosen against none, `owise` on a
  simplification apart, a restriction outside a function, a key the marker does not take, ..).
  An accepted pair runs by K7 where its form has a driver, and the run shows what the attribute
  does: a condition or a postcondition that does not hold, and `symbolic` on concrete values,
  leave the sentence unapplied; `owise` beside a sibling at `priority = 60` applies where the
  sibling does not, and its counter run, where both match, shows the sibling's result; beside a
  sibling at `priority = 30`, `priority = 20` wins where both match and `priority = 40` loses
  there, opposite winners, so a key dropped from both sentences shows whichever way the tie
  breaks (`owise` has no such pair: an `owise` sentence never wins where its sibling matches);
  `heat` applies where its hole is no result (`word`) and not at `1`, `cool` the other way round,
  and `result = Word` turns that round (it heats `1`, no `Word`, and leaves `word`); an anywhere
  rule applies below `hold(..)` as the configuration is built; a clause under `#[cfg(any())]`
  does not apply; a label, `nondet` (beside a sibling of its group), a restriction, `ensures`
  that holds, an existential or a fresh value leave the sentence applying as its slot's driver
  states (`concrete` runs on concrete values only: what it restricts needs a symbolic run, which
  K7 does not make). The terms base's driver rules have priority 10, before every case's (20,
  40) and sibling's (30, 60), and match only the driver commands, which no case's sentence does:
  a case's priority neither shares a priority with them nor is applied after one of them at the
  case's command.

  *Advice.* Every class carries `advice`, reviewed against its messages: `"none"` where its
  refusal advises no rewrite, otherwise the cases that write what it advises, each an ID the
  table must accept or a template whose `{form}` is the refused case's form
  (`attrs/{form}/priority = 20`: the retired `#[k::priority(N)]` is advised, on each form, that
  form's own key), a list where the refusal advises different forms at different sites. What a
  refusal advises is read mechanically (`class_matrix::advice`), from its message and help lines:
  an advice verb in the imperative at a clause's start (`write`, `use`, `mark`, `replace ..
  with`, `move`, `drop`, `remove`, `state`, `split`, .., read whatever its case) and the code span
  of its clause (not one after `instead of`, `rather than`, `not`, or a `where` or `if` clause),
  an imperative after `or` being an alternative of the one before; the form a construct `is
  written` or `is written as`; how something `writes` a thing `as` a form; a help line's form
  after a colon at its end. The registry's summaries are read the same way (`--test attributes`
  fails on a class marked `none` whose code's summary advises a form). K8 judges, keyed
  `k8/<case ID>`: each case a class advises, on the forms where the table accepts it, which must
  be accepted, pass K6 and run as K7 states where it ran (`advice of CLASS: refused: ..`, `..
  K6: ..`, `.. K7: ..`); and every refused case, pending ones included, by what its KRS errors
  advise: a class marked `none` whose refusal advises a form (`CLASS advises none, and its
  refusal advises ..`, the backstop of the reviewed field); a class whose advised case does not
  exist or is refused on the refused case's form while the refusal advises (`CLASS advises ID,
  which the table refuses`); an advised case that does not write the form the refusal proposes
  (or writes the one it says to drop), compared up to whitespace, with `..` and one-letter names
  as placeholders, where some generated case writes that form (`CLASS's refusal advises `F`,
  which ID does not write`); a form no generated case writes is left to the reviewed field and
  printed `unchecked`, as is advice in prose; and a case the table accepts whose refusal advises a
  form (`refused where the table accepts, advising ..`). Unchecked advice is reviewed once per
  class and forms (`UNCHECKED` in `krs-test-support`'s `class_matrix::advice`: the class, a glob
  over the forms K8 lists, the shards whose refusals propose them, and why no generated case
  writes them). How many refusals meet a reviewed advice follows from the cases and is not kept,
  so a change that routes more cases to it changes no entry. Every run, filtered or not, fails
  on unchecked advice no entry reviews, or one whose entry does not list the shard; a whole run
  also fails on an entry of the shard no refusal meets any more. So a new class, or a message
  that adds advice no generated case writes, is reviewed before it is listed, and a shard with no
  entry has none.

  K8 costs its own shard and a scan: on 2026-10-31, under a load of about 20 to 80 from other
  work, `attrs` (514 cases, 139 accepted) took 85 s at 15 workers, K6 54 checks in 66 s of worker
  time; the advice check reads each refused case's errors and builds, once a shard, the own text
  of every accepted case to look a form up in, below measurement beside a shard's builds. The
  shards took `init` 75 s, `readable` 66 s, `cells` 56 s, `import` 65 s, `notation` 203 s and
  `terms` 351 s at 15 workers. Of the advice verdicts, 849 refusals follow their class's advised
  case and 480 propose only forms no generated case writes (`unchecked`, 440 of them in `terms`,
  mostly `notation-in-pattern`'s calls such as `int::bit_and(..)`). `none-in-initializer`
  advises `k::absent!(template)` (`init/counter/k::absent!(0)`). The redundant `initial` that
  `redundant-initial` refuses is the one case of a base of its own (`Base::Initial`, the machine
  base, whose case writes its declarations with `counter` declared `initial`), so no other case
  moves.

The `k4` shard compares KRS's sort judges with k-rust's subsort relations of each base's emitted
definition; its disagreements are keyed `lattice/class-BASE/JUDGE~JUDGE/CLASS`, and those about
`KItem ≤ K` or a list's element are only counted.

The `k5` shard checks `class_matrix::entry_points`: one package that uses all 53 entry points of
`krs-macros`, and one mutation per entry point that breaks its header and keeps every dependent.
Each mutation must give exactly one diagnostic, an error, under `krs check --message-format json`,
and exactly one error under plain `cargo check`, whose warnings are counted and not judged: a
failed item leaves its imports unused (`unused_imports`), which no proc macro can avoid without a
second error, and which `krs check` relays away. Its entry is keyed by the mutation,
`entry/attribute/cell`.

Run one shard (`readable`, `cells`, `runs`, `init`, `sweep`, `terms`, `import`, `notation`, `attrs`, `k4`, `k5`), and choose the worker count yourself
when the default (from the available memory, 3 GiB per worker) does not suit:

```sh
scripts/krs-class.sh --shard cells --workers 4
```

To iterate on a few cases, run the test directly with a glob over case IDs, and write one TSV line
per case and verdict to a directory:

```sh
KRS_CLASS_FILTER='readable/result/pc/*' KRS_CLASS_OUT=/tmp/class \
  cargo test -p krs-cli --no-default-features --features z3-inference-gh-release --test class_matrix -- --ignored readable
```

`z3-inference-gh-release` downloads and links the Z3 release `krs/Krs.lock` `[solver] linked` names,
as `scripts/krs-class.sh` does by default. To link a copy of that release the machine already has,
build with `--features z3-inference` and its library directory first on `LIBRARY_PATH` and
`LD_LIBRARY_PATH`, and run `--test z3_version` with the same features, which fails when the build
links another release.

K6 judges with the sort inference `krs check` uses, Z3's, so the test refuses to judge K6 when it
was built without `z3-inference`; `KRS_CLASS_NATIVE=0` runs the other checks without it.

## Recording the accepted K

An accepted case's K, the sentences it adds to its base after K3's normalization with the case's
tag written `TAG` (for an initializer, its `configuration`), is written by the record mode, never by
hand:

```sh
scripts/krs-class.sh --record --shard readable --shard cells --shard runs --shard init --shard sweep --shard terms --shard import --shard notation
```

It writes `k` for every accepted case that the table does not refuse (the oracle included),
creating its `[accept."ID"]` entry if needed, and keeps `same_k_as`. Review the change to
`expected.toml` as a diff: a changed K is a changed emission.

## Pending entries

A case that deviates fails the suite until `pending.toml` records it, keyed by the test and the case
(`readable/result/pc/None` for K2, `k1/..`, `k3/..`, `k6/..`, `k7/..` and `k8/..` for K1, K3, K6, K7 and K8), with its finding and the
deviation exactly as the harness prints it. `KRS_CLASS_OUT` writes the entries of every unrecorded
deviation to `<shard>.pending.toml`, with `finding = "unassigned"`, for review: name the finding. A pending case that
conforms, or deviates differently, also fails: remove its entry, or record the new deviation. A
run that `KRS_CLASS_FILTER` narrows judges the entries of the cases it selects as a whole run
does, every prefix alike (`k3/`, `k6/`, `k7/`, `k8/`, `full/`): an entry of a selected case that
no verdict of its test names fails it (`pending, but k8 made no verdict on this case in this
run`: it conforms, or a test before it now stops it, which that test's line shows), as one of a
test the run does not run (`KRS_CLASS_NATIVE=0`) does not; a `twin/` entry is
judged where the run selects the case's twin too. Each failure names what moved: the deviation,
and what the case should have done. An accepted case whose K is not the recorded K deviates as
`accepted, with other K than recorded`, with the first line where the two differ.

A **family entry** (`[[family]]`: `match`, a glob over keys in `expected.toml`'s syntax, `finding`
and `kind`) pends, under one finding, every red of one diagnostic kind whose key the glob matches:
`diagnostic` (and `diagnostic+rust-syntax`), `lint-missing`, `lint-unowed` and `k8`, a program the
table refuses or accepts as it should, with the wrong code, site, warning or advice. One fix moves
such a family whole, so one entry per case would turn the fix into a rewrite of all of them.
Every other kind (an under- or over-refusal, other K, K1, K3, K4, K6, K7, the twin check, an
internal code, a panic) stays exact, and the harness refuses a family of it; so do `full/..` keys.
A glob starts with a literal segment (`k8/..` for K8, the case's family for K2); no key is matched
by two families, and a K2 family matches only cases the table refuses
(`the_shipped_table_and_red_list_parse`). The rules: an exact entry wins over a family; a red the
family matches that is of another kind fails (`a {kind} red, but the family entry .. pends {kind}
reds only`); a case it matches that conforms passes; a whole run of a shard that reaches a family
(one of its verdict keys matches the glob) and pends no red with it fails as stale, which a
filtered run cannot tell and does not judge. What is given up: a family does not notice a red
moving from one wrong code to another, nor one of its cases conforming while another is red.
The writer proposes every new red exact; `scripts/krs-class-collapse-pending.py TSV_DIR` collapses
exact diagnostic entries into families (per finding, kind and shard, the fewest globs it finds
that match exactly those keys among every key of a whole run's TSVs), and the ignored test
`the_collapsed_red_list_pends_what_the_exact_one_did` (`KRS_PENDING_PROOF_TSV=TSV_DIR
KRS_PENDING_PROOF_OLD=FILE`) proves a collapse over the same TSVs: every verdict line pended alike,
under the same finding, no family stale, and no family matching a case that is not a red of its
finding and kind. A lane that fixes a family deletes its entry; one that leaves part of it red
narrows the glob, or leaves it while the stale rule does not fire.

Every finding is registered in `findings.toml` (`class_matrix::findings`), one table per finding,
sorted: its `owner` (a ticket `NT-n`, a step `S1` to `S6`, or `kept: REF` for a limit a decision
keeps; `by_test` gives one test's entries another owner), its `kind` (`bug`, `feature`,
`diagnostic` or `generator`), one line of `what`, and on a finding that holds an under-refusal a
`risk`: what the K KRS writes means. A step owns findings, not entries, so an entry has no `step`.
Every shard, filtered or not, and `cargo test -p krs-test-support --test class_matrix` fail where
an entry names an unregistered finding, a registered finding has no entry left (remove it: it is
done), or a red's computed kind is not one its finding's kind admits: an under-refusal (accepted,
where the table refuses), a red whose deviation names an internal code, and a red that records a
panic (K2's `panic` part, another test's `panic: ..` or `panicked`) only under a `bug`, whatever
its test; an over-refusal, other K, or a K1, K3, K4, K6, K7 or twin red never under a
`diagnostic`; a K2 red of a case the table does not decide only under a `generator`. Each shard
prints its reds by kind, by owner, and by kind and finding, and its TSV carries a `red` line per
red (key, kind, finding, owner) and a `summary` line per kind and finding. The fast tier
(`krs-expand`'s `class_front`) runs the same audit for the entries of the reds it sees, and prints
their summary.
