# Decision register (settled — do not re-litigate)

Every decision the readability investigation settled, stated as a rule an
implementer can follow, with one line of rationale and a citation into the
deliberation record (cited as doc numbers and as round numbers `rN`;
the record itself is not part of this repository). **The citations are for rationale
only; this register is the normative statement.** If a statement here ever
contradicts the specimen `imp.rs`, the specimen wins and this file has a
bug — report it, don't guess.

## A. Architecture

- **A1 — Two surfaces.** Layer 1 (authoring, this spec's `imp.rs`) is what humans and agents write; deterministic `krs expand` projects it to the byte-exact layer-2 reference in `tests/imp/goldens/imp.expanded.rs`.
  Layer 2's ceremony is constitutive (stable identity and provenance anchors) and is not to be cleaned up. [08; r6]
- **A2 — Every layer-1 construct is defined by its expansion.** Valid Rust
  outer syntax, identical resolved IR, stable identities and spans. No
  layer-1 form may exist without a specified layer-2 rendering. [08]
- **A3 — The emitted `.k` is a first-class review view** (for the IMP
  specimen it is essentially the original `expr.k`/`calc.k`/`imp.k`).
  The full K-mirror DSL was rejected. [05, 05b]
- **A4 — Stay Rust-shaped.** No construct may depend on tooling that
  doesn't exist: rustc/rust-analyzer must see real items where the design
  promises them, measured by LSP goldens, never assumed. No stringly
  embedded languages beyond the checked `#[k::syntax]` templates. [07 §2]
  *A4 amendment: raw K escapes (2026-10 feature build, decided in review
  2026-10-07).* Two unchecked K strings are admitted, only as an explicit
  per-package escape: a quoted hook, `hook = "NAMESPACE.name"` in
  `#[k::function]` (K's exact hook name, which must exist in the hook
  registry pinned from k-rust's `hook-capabilities.toml`, and must not be
  a hook the typed catalog covers), and `k::raw_k!("...")`, one K `rule`,
  `claim`, or `context` sentence placed verbatim in the package's
  semantics module and parsed by K with that module's grammar.
  1. Without `allow-raw-k = true` in `[package.metadata.krs]` (beside
     `k-namespace`; default `false`), either one is an error in every
     profile (`krs::policy::raw-k-not-allowed`).
  2. With it, every use warns on every build (`krs::expand::raw-hook`,
     with the hook's native capability; `krs::semantic::raw-k`), and
     `profile = "strict"` (or `krs --profile strict`, which overrides the
     package) turns those warnings back into errors. The default profile
     is `"standard"`.
  3. Typed catalog hooks (`hook = krypto::sha256_raw`) are checked paths
     and need no opt-in.
  4. A raw sentence is never a transition descriptor (F2 excludes it), and
     the native route fails closed on any K parse error in it.
  Alternatives rejected: no raw K at all (upstream features KRS cannot yet
  express would block ports and the reading of upstream K); raw K allowed
  by default with warnings (it breaks A4 silently in every package);
  `profile = "strict"` as the default with `"standard"` as the opt-out (a
  profile name hides what is being allowed, while the opt-in key names it,
  sits in Cargo metadata, and is visible in review); raw modules (a raw
  module cannot refer to the definition's grammar without an import
  cycle). Rationale: A4's default stays intact, and every escape is
  visible in the package manifest and in every build's warnings.
  *A4 extension: the `smt_hook` SMT-LIB template is a checked template
  (2026-10 feature build, KF-044).* `#[k::function(.., smt_hook = "..")]`
  gives a function a meaning in the SMT solver as an SMT-LIB term, such as
  `"(ite (< {value} 0) (- 0 {value}) {value})"`. It is a checked
  foreign-language template, the same category as `#[k::syntax]`:
  SMT-LIB is Z3's input language and has no Rust spelling.
  1. Each `{field}` placeholder must name a field of the function (an
     unknown name reports the closest field); a field may occur any
     number of times. Braces use std `format!` escaping (`{{`, `}}`).
  2. The text must be one balanced S-expression; K's positional `#N`
     (with the `{field}` it stands for as a suggestion) and a `"` are
     rejected.
  3. The emitted `smt-hook(..)` renumbers each placeholder to the field's
     one-based nonterminal position, on both routes.
  4. `smtlib = "sym"` (an SMT-LIB simple symbol) names the function in
     the solver instead; the two keys are mutually exclusive (K would let
     `smt-hook` win silently), and `smtlib` may be combined with `hook`.
     Two functions with one `smtlib` symbol are an error.
  Neither key is checked against the function's equations: both are
  trusted. Alternatives rejected: K's positional `#N` templates (C4/C5
  removed positional codes); SMT-LIB as Rust token trees (SMT-LIB symbols
  do not survive Rust tokenisation); a separate `#[k::smt(..)]` attribute
  (SMT metadata is function semantics and belongs in `#[k::function]`);
  the keys on constructors for now (deferred; the same keys are planned).

## B. Sorts

- **B1 — `k::sorts!` declares sorts; `impl` lines declare membership.**
  `Value: Expr + KResult;` is elided supertrait syntax; `impl Value for
  Int, Bool;` is elided impl syntax, one impl per type in the expansion
  (`#[k::subsort(sort = Value)] impl ValueSort for Int {}`). Membership sits under the
  sort it populates. The separate `k::subsorts!` block is gone. [r8.2,
  superseding r6]
- **B2 — Sort aliases.** Each sort generates a membership trait
  (`ExprSort`) and a type alias (`type Expr = Term<dyn ExprSort>;`); the
  frequent job gets the good name. `Term<…>` never appears in layer 1
  (closed builtin sorts are self-denoting); the expansion spells it. [r3,
  r6d] A turbofish on a parametric production head has one spelling per
  layer: layer 1 names the sort (`Choose::<Exp>`), layer 2 only the
  marker that goes inside `Term<…>` (`Choose::<dyn ExpSort>`, which
  `krs expand` renders). Each layer rejects the other's spelling with a
  did-you-mean; in layer 2 the alias would make rustc read the fields as
  `Term<Term<…>>`. [KF-027 follow-up; user decision 2026-10-10]
  Layer 2 has the one aliased sort form that `krs expand` renders:
  `#[k::sort(alias = Expr)] pub trait ExprSort {}` with
  `pub type Expr = Term<dyn ExprSort>;`, and
  `#[k::subsort(sort = Value)] impl ValueSort for Int {}`. A sort path
  names the alias and `Term<dyn ExprSort>` the same sort through its
  marker, in every position. The older un-aliased form, a bare
  `#[k::sort]` on a trait that was itself the sort, and `#[k::subsort]`
  without `sort =`, is removed: `dyn` could not name it, and it existed
  only for history. Framework sorts come from the facade (B3). [user
  decision 2026-10-10]
- **B3 — Framework sorts are imported, not declared.** `use k::KResult;`
  — the sorts block declares only the language's own categories. [r7.1]
- **B4 — `#[k::bracket("(", ")")]`** names the sort's grouping delimiters
  directly (no template, no magic hole name); bracket delimiters are
  tight in the pretty-print default. [r7.3]

## C. Grammar

- **C1 — Enum families are the default** for all grammars
  (`#[k::constructors(sort = …, result = …)]`); per-production structs are
  the exception, reserved for productions needing standalone Rust type
  identity or their own rustdoc page. [r4]
  *Note (2026-10, one family form):* a family names `result = …`
  (readable) or bare `reference`; every variant constructs `sort`, and
  the enum is never a sort. The older closed form, `#[k::constructors(sort
  = X)]` alone, which made the enum a sort of its own beneath `X`, is
  removed: no port used it, and `k::sorts!` (`Name: X;`) with
  `sort = Name` writes the same K. Struct productions
  (`#[k::constructor(sort = …, syntax = …)]`) stay as the exception above;
  they are also the only spelling of a parametric production (KF-027):
  a K sort parameter belongs to one production, so enum families reject
  generics. [user decision 2026-10-10, C8.3]
- **C2 — Family naming**: a natural name when one exists (`Op`), else
  `<Sort>Syntax` (`StmtSyntax`). `<Sort>Kind` rejected: under the open-sort
  model an enum is a *contribution* to a sort, never its definition, and
  `Kind` teaches exactly that wrong assumption. [r4, r6f]
  *Note (2026-10 feature build, closed sorts):* `#[k::syntax_list]` enums,
  like token structs, declare a closed sort: the enum is the sort's
  definition, not a contribution to an open sort. Membership in open sorts
  still goes through `k::sorts!` `impl` lines.
  *Note (2026-10, strict lists, KF-020):* exactly one sort may join a list
  sort: the value list of a strict list, K's idiom
  `syntax Vals ::= List{Val, ","}`, `syntax Exps ::= Vals`,
  `syntax KResult ::= Vals` for `syntax Exps ::= List{Exp, ","} [strict]`.
  KRS writes it as K does, `impl Exps for Vals;` and `impl KResult for Vals;`
  in `k::sorts!`, with no new key. The value list is a non-strict
  `#[k::syntax_list]` with the strict list's separator and `non_empty` flag;
  its elements are a subsort of the strict list's elements; it and its
  elements are subsorts of the strict list's strictness result; a strict
  list has one value list and a value list serves one strict list. KRS
  derives K's `overload` key (the strict list's cons symbol) on both
  productions of both lists, so an evaluated list is a value list, hence a
  result, and the strictness of whatever contains it stops heating it.
  Without a value list a strict list only heats its elements: the list
  itself never becomes a result. Rejected: a `values = Vals` key on
  `#[k::syntax_list]` (a second spelling of a subsort that `k::sorts!`
  already states); deriving `KResult ::= Vals` (K states it, and an
  explicit line keeps the result sort visible).
- **C3 — Syntax-first attribute.** `#[k::syntax("template", …)]` is always
  the production's first attribute, so a grammar section scans as a column
  of templates in K's own reading order. On structs it is the proc-macro
  driver; on enum variants an inert helper of `#[k::constructors]`. [r2a]
- **C4 — Templates use std `format!` escaping** (`"{{{body}}}"`), no KRS
  dialect; documented deviations table + did-you-mean-`{{` diagnostic.
  Placeholders name fields and are checked 1:1 against them at expansion.
  [r6 validated; existing krs-syntax behavior]
- **C5 — Template spacing is the pretty-print default.** `#[k::format]`
  exists only for real layout, as the same named-placeholder template plus
  K's layout codes (`%n`, `%i`, `%d`). Positional `%N` codes are gone from
  both layers; K codes are generated at `.k` emission. K's `% ` escape is
  treated as a plain space (accepted compromise). [r2b]
  *Note (2026-10 feature build, terminals as `%N`):* the generated codes
  refer to terminals by position as well, as K's own formats do
  (`format(%1 %2%3%4 %5)` for `while ({condition}) {body}`): the literal runs
  of a format are matched greedily, in order, against the template's
  terminals, a matched run becomes its position, and unmatched text stays
  literal. Authors still write no `%N`; the layout codes gain K's colour
  controls `%c` and `%r`, which need a `color` or `colors` key. There is no
  `% ` escape.
- **C6 — Strictness keeps K's names.** Bare `#[k::strict]`/`#[k::seqstrict]`
  = all fields; a field list (`#[k::strict(lhs)]`) restricts — K's
  `strict(1)` with names. `result = KResult` is hoisted onto
  `#[k::constructors]` and defines "evaluated". Discoverability lives in
  attribute rustdoc, not renaming. [r6e; r6 validated]
- **C7 — Precedence is one enum-level chain attribute.**
  `#[k::precedence((Neg, Not) > left (Mul, Div) > …)]`: elements are
  parenthesized member lists, optionally prefixed by associativity
  (`left`/`right`/`non_assoc`; bare = **no associativity constraint**,
  which is K's bare `>` — an unannotated priority block imposes no
  same-tier nesting restriction, so iterated unary `!!x` parses and
  ambiguous same-tier binary nesting surfaces as K's ambiguity error at
  the use site) and an optional group name
  (`stmt (…) > right seq_stmt (…)`; `left`/`right`/`non_assoc` reserved
  in name position). `non_assoc` maps to K's explicit non-associativity
  (`syntax non-assoc` in emitted K, equivalent to an inline `non-assoc:`
  block) and forbids members as leftmost/rightmost direct children of
  members — it is opt-in only, never the bare default: applying it to
  self-nesting tiers (unary operators, statement sorts) rejects valid programs.
  *(Corrects the earlier "bare = non-associative" wording, which was an
  unverified assumption falsified against the K manual — see resolved
  open-questions §8.)* `>` reads "binds tighter than". Checking is exhaustive
  and local: every variant appears exactly once — missing, unknown
  (did-you-mean), duplicate are hard expansion-time errors. Variant order
  in the enum body is purely presentational. Layer 2: per-variant
  `group = …` plus freestanding `precedence!`/`associativity!` blocks with
  generated (`op_tier0`…) or author-named identities; the freestanding
  `k::precedence!` chain block survives as the names-only case for
  cross-family precedence. Positional tier markers are rejected (two
  rounds of review + ecosystem survey). [r9; 11]
  *Amendment (2026-10, SM83 feedback, optional chain):* the chain is
  required exactly when it could change a parse. Its relations restrict only
  a direct child at the first or last item of a parent of the same family,
  so it matters exactly when some variant's template begins or ends with a
  field whose sort admits the family's sort: the sort itself, a supersort
  in the assembled subsort order, or `KItem`/`K`, which admit every sort.
  Otherwise it may be omitted; the variants then belong to no production
  group, and the reference form names no `group` (a reference family groups
  all its variants or none). Because the subsort order is a fact of the
  whole definition, the requirement is the analysis error
  `krs::analysis::missing-precedence-chain`, raised on every path that
  lowers a definition (`check`, `emit-k`, `build`, `run`, `prove`). A
  present chain stays exhaustive and fail-fast at expansion: once a chain
  can matter, a variant left out of it could still decide an ambiguity at
  its parent's edge, so no variant gets a default tier. Declaration order
  never supplies the chain.
- **C8 — Nullary constructors are zero-field tuple variants**
  (`EmptyBlock()`) so the same spelling is a legal Rust pattern and
  constructor everywhere. [r6a]
- **C9 — Enum tables carry `#[rustfmt::skip]`** to keep the
  attribute-pair-per-line table layout (stable, intended tool; the macro
  tables don't need it). [16 §H; r round-2 item 4]
- **C10 — `avoid`** (dangling-else) and production doc comments are
  layer-1 constructs carried to layer 2 and the emitted `.k`. [r2a]
  *Note (2026-10 follow-up, token visibility):* token productions take the
  Rust visibility of their `#[k::token]` carrier, struct or type alias, like
  every other production: a carrier that is not `pub` emits its tokens K
  `private` in `<NS>`, so only the package's own rules lex them. A program
  production whose field sort is a token sort with only private tokens is
  rejected (`krs::analysis::invalid-token-sort`), since no program could
  spell that field. Generated bracket productions still follow their sort
  and are never private.
  *Note (2026-10 follow-up, token collisions; revised 2026-11-25):* a token
  regex spelled exactly like a K 7.1.337 `kast.md` token regex (`#LowerId`,
  `#UpperId`, `#CellName`, ...) at another `prec` is valid K: each token
  production keeps its own `prec`, and where both are in view the higher one
  takes every text both match (kk:t429-token-two-prec-int-syntax). It is a
  route capability, not an analysis error: the k-rust and native LLVM routes
  run it, and the Java K routes refuse it before kompile
  (`krs::capability::unavailable`, `KTokenRegexOtherPrecedence`), because the
  pinned kompile keys a regex token by its text. `krs check` still rejects
  (`krs::analysis::token-collision`) a regex that matches a whole
  configuration cell name or cell property name at a `prec` at least as high
  as K's strongest token for it, which Java K's configuration parser then
  cannot read.
  *Note (2026-10 follow-up, symbol collisions; superseded 2026-10-21):* a
  production's emitted symbol depends only on its own declaration. A struct's
  is its name with a lowercase first letter; an enum variant's is always its
  enum's name with a lowercase first letter followed by the variant name
  (`ExpSyntax::Dot` is `expSyntaxDot`, `Op::Add` is `opAdd`), and
  `#[k::symbol]` on a struct or a variant pins another. The earlier rule
  prefixed a variant only when another production shared its name, so adding
  a declaration anywhere, even in a dependency, could rename an unrelated
  symbol. A symbol that two productions derive, or that K generates itself
  (`isExp`, `initKCell`), is rejected
  (`krs::analysis::symbol-name-collision`); nothing is renamed.
- **C11 — A function may be declared by a `fn`, and a function that is
  not program syntax may omit its template** (2026-10, SM83 feedback
  item 3). `#[k::function(..)]` on a `fn` is pure sugar for the struct
  plus, when the `fn` has a body, its one `#[k::equation]`: the
  parameters are the fields, the return type is the sort, and the body is
  the equation over those variables (parameters are plain names; cases
  belong to a table). The `fn` is named as its applications are written,
  `fn Byte`, so declaration and uses spell one token; its equation takes
  the snake-case name (`byte`), the name hand-written equations already
  use, so migrating keeps every equation identity. A `fn` ending with `;`
  declares the symbol only. `syntax` may be omitted on any function that
  is `internal` or not `pub`; the default is the K symbol applied to the
  fields, `byte({value})`. A program-syntax function keeps an explicit
  template, because a default terminal would shadow an object-language
  token in programs (`krs::syntax::missing-function-syntax`); a Map/List
  field's automatic `<NS>` placement does not count, since it rests on K's
  module layout. Rejected: deriving the struct name from a snake-case `fn`
  (the struct's name would be written nowhere), a `name = ..` key (a
  second spelling), and pattern parameters (Rust parameters are
  irrefutable).

## D. Configuration

- **D1 — Wrapper-free `#[k::configuration]` struct.** `Cell<…>`/`KCell`
  belong to the expansion (they are injectable `PhantomData` markers).
  `#[k::cell]` marks leaf cells (carries metadata like `color`); the
  computation cell is the field of sort `KSequence`. [r6g]
- **D2 — The init fn stays** (`#[k::init]`), rustc-checked; config-var
  names derive from its parameters (`pgm` → `$PGM`); `main` defaults to
  the variable that initializes the computation cell. `#[k::config_var]`
  survives as override and `parser_module` carrier. [r6g]
- **D3 — A configuration module only when a dependency needs it.** Each
  package emits `<NS>-SYNTAX` and `<NS>`, and the configuration lives in the
  configured package's `<NS>`. When a dependency package's rules need that
  configuration (a `for Sort` rule names the computation cell), its module
  would import `<NS>` while `<NS>` imports it, which K rejects. The
  configuration then moves to `<NS>-CONFIGURATION`, importing `<NS>-SYNTAX`
  and the imports of `<NS>` that do not reach `<NS>`; the dependency imports
  it instead of `<NS>`, and `<NS>` imports it too. Rust crates cannot depend
  on each other cyclically, so such an import exists only for the
  configuration. The configuration sentence names the productions of its
  initial terms, and a declaration needs only its sorts, so
  `<NS>-CONFIGURATION` declares each production the configuration names
  that its imports do not supply; the equations stay in the production's
  package, which reaches `<NS>-CONFIGURATION`. Such a production is named
  by two modules and is emitted without `private`. A production over a cell
  sort, or in a group that a precedence or associativity sentence orders,
  cannot be declared there, and a configuration that names one is rejected
  (`krs::partition::configuration-visibility`). The configuration sentence
  is typed in its module too, and a module reads only its own subsort
  sentences and those of its imports, so `<NS>-CONFIGURATION` also holds
  each subsort sentence, not program syntax, by which a term of the
  configuration stands where another sort is expected; a subsort sentence
  needs only its two sorts.

## E. Rules

- **E1 — `k::rules!` tables; `for Sort;` is K rule completion**: every
  clause is anchored at the head of the computation cell with the tail
  framed (never unanchored context-closure — an oracle-parity hazard).
  The right side is a term, a spliced sequence `k![a, b]` (K's `~>`), or
  `()` (K's `.K`). `use` is block-local. [r5, r6c, r6h; 09]
  *E1 note: a `K` item splices into a result sequence (2026-10).* An item
  of sort `K`, such as `io::write`, `io::putc`, or `io::log`, may stand
  anywhere in a result sequence beside `KItem`s, and splices into it as
  K's `~>` does (`k: [io::write(1, "hi\n"), Next(), ..]` is K's
  `#write(1, "hi\n") ~> next ~> REST`, KORE `append`). The sequence's
  items then have sort `K`, so a rule that writes and continues is one
  rule, not two. Patterns and configuration initializers keep the single
  most-specific common item sort, and a `K` item beside `KItem`s there is
  still an error.
- **E2 — Clauses are unordered and expand to independent named rules.**
  Overlap is a static diagnostic (ISLE posture), never first-wins.
  Labels default to the clause name with `_` → `-`; raw identifiers
  (`r#while`) cover K labels that are Rust keywords. [r5]
- **E3 — Binder sorts are inferred from all occurrences** (K's own
  behavior); literals self-narrow; explicit `where` narrowing is required
  exactly where inference fails or where narrowing is semantics (K's
  `V:Value` — without it a rule fires too early) or separates overlapping
  clauses (the `Eq`/`Ne` pairs). Binders are K-style metavariables by
  convention (`c`, `s1`), not descriptive names. [r6b, r6i; round-1
  item 3]
- **E4 — `=>` belongs to rewrites alone**; map entries spell `k -> v`
  (`map![name -> value, ..]`). [round-2 item 1]
- **E5 — The evocative-Rust contract** (stated deviations from literal
  Rust, documented not hidden): positional constructor application on
  named-field variants, non-linear binders (a name twice = equality
  constraint), slice patterns on the k sequence (`[head, ..]`, head-first
  — K's cons cell, not a Vec stack), result-side `..` (the framed tail).
  [r6a]
  *E5 amendment (2026-10-21, SM83 feedback item 4).* The k-sequence
  slice pattern is a front prefix of any length: `[p1, .., pn, ..]` (at
  least n items, the rest kept) or `[p1, .., pn]` (exactly n items; `[]`
  is `.K`). `..` ends the pattern and is anonymous, since the cell is the
  continuation, read from its front; `[..]` alone is rejected. The result
  is open exactly when the pattern is, so a missing `..` never drops the
  continuation; dropping or capturing it stays in `cells!`. A `k` entry
  the result leaves out is read only, like any other cell (E7). The rules
  stay in the head-rule IR, which carries the items and an `exact` flag:
  readable binder sorts are inferred (E3) and `cells!` binders are typed,
  so one surface form keeps one IR.
- **E6 — Builtins are term functions** (`int::add(lhs, rhs)`,
  `map::update(e, k, v)` — persistent update returning a new map); K's
  `E[X <- V]` sugar is removed from the language. Lowercase builtin
  modules (`k::builtin::{int, bool, map}`). No method-call sugar (blocked
  by r10: K functions are partial/symbolic; no Rust trait resolution in
  term position). [r2c; r6 validated]
- **E7 — Multi-cell rules are the anonymous cell record (candidate A).**
  Rules touching more than the k head use `for Machine;` with
  `{ cell: pat, … } => { cell: term, … }` — the record mirrors the
  configuration struct and the layer-2 expansion nearly 1:1 (truest to
  mechanism; easiest to debug). A cell in the pattern but absent from the
  result is unchanged (framed) — the invisible-frame convention is
  accepted, mitigated by documentation (the Verus precedent).
  A non-computation leaf cell may carry an ordinary constructor or literal pattern plus an ordinary replacement term.
  *E7 note: a matched cell may be left out of the result (2026-10).*
  A fixed cell, leaf or nested group, that the pattern matches and the result leaves out is read only (`CellPost::Preserve`), as the framing convention above says; so is one the result restates as the same term, which denotes the same rule.
  An entry `cell: _` left out of the result constrains and binds nothing, so it is a syntax error that asks for the entry to be removed.
  This is the protocol-16 W1 extension qualified by KWasm's `<valstack>` operand-loading rules; it preserves the distinct framed-map forms and does not imply repeated symbolic equality in patterns.
  *E7 note: the computation cell may be omitted (2026-10, KF-015).*
  The record may leave the computation cell out; it is then framed like
  every omitted cell, so the rule names only the cells it needs, as a K
  rule does, and fires whenever they match, interleaved with the program
  (`burn: { fuel: f, acc: a } => { .. }` emits a rule with no `<k>`). No
  marker is written: an explicit `k: ..` would be inconsistent with this
  decision. Such a rule is rejected when it changes no cell, and when every
  cell pattern is an unguarded variable or `_` of the cell's sort, because
  it is then always enabled and execution never terminates. A `k::cells!`
  rule is judged the same way (2026-11-05): a rule whose result restates
  its subject is legal K, but once enabled it repeats forever and changes
  nothing, so it is refused on both routes. A claim is no step and is
  judged by neither check.
  *E7 note: a record value follows the cell's declared type (2026-10,
  KF-016).* In a cell entry, and inside `Some(..)` of an optional cell,
  a record `Frame { pc: p, gas: g }` whose path rustc resolves to a
  `#[k::cell]` struct is the whole nested cell, the same group term as
  `k::fragment![Frame { pc: p, gas: g }]`; a record naming a production
  stays an ordinary term. The path resolves as in the author's Rust,
  with the block's `use Enum::*` in scope, so a variant of the same name
  wins and `crate::Frame { .. }` names the struct. Inside other terms
  (`list::item(..)`), a group is still written with `k::fragment!`.
  The same holds for a bracketed value (KF-023): `[Job { payload: p },
  ..] => [..]` is the front instance of a List collection `job` and the
  head of the computation cell `k`, and the cell's declared type, which
  the collector knows, picks the reading; a value that reads only one way
  (`[.., Job { payload, .. }]`, `[Push(), ..]`) is read that way, and a
  rule has one computation cell. This replaces a syntactic rule that read
  a front record naming every child as the computation cell's head.
  *E7 note: builtin `List` brackets (2026-10, T2).* At a position whose
  sort is K's builtin `List`, brackets are the list of their elements,
  `[a, ..mid, z]` the term `list::concat(list::item(a), list::concat(mid,
  list::item(z)))`, so list items need no longer be written with
  `list::item`. A bracket holds at most one rest, anywhere, in patterns
  and results: `_List_` is associative with unit `.List`, so the term has
  one meaning however it nests, and a pattern with one rest matches a
  list in at most one way while one with two (`Left ListItem(V) Right`,
  also rejected when written explicitly) matches some lists in several.
  A closed list is its items, without a trailing `.List`. A bracketed
  value now has four readings, the computation cell's head, a List
  collection's instances, and a cons list's or a `List`'s elements; a
  value that reads as elements and as instances is read as elements and
  carries its instances reading for the collector, which picks it on a
  `*` cell. A cons list keeps its front-only rule, checked by analysis
  once the position's sort is known.
  *E7 note: the cell shorthand (2026-10, F4).* An entry that is a lone
  cell name, `{ pc, gas }`, is Rust's field-init shorthand for `{ pc: pc,
  gas: gas }` on either side; the binder is the name's own token. It is a
  spelling of the long entry, so it inherits that entry's meaning: a
  subject entry binds and reads the cell, a result entry writes the
  binder, `{ gas } => { gas }` is a read, and a group cell's name binds the
  whole nested cell.
  *E7 note: updating a matched record (2026-10, F5).* `t @ Ctor { f: p,
  .. }` then `Ctor { f: e, ..t }` (Rust's struct update, extended to enum
  variants with the meaning "same constructor, these fields replaced") and
  the same for `#[k::cell]` group records. K has no field projection, so
  the update is defined by expansion in semantic lowering: each field an
  update of `t` leaves out is bound in `t`'s record pattern, to the binder
  the pattern gives it or to a hidden binder (`( p #as Hidden )` when the
  pattern constrains it), and the update writes that binder back; an alias
  used only as a base carries no `#as`. The base must be the alias of one
  record of the same constructor or cell, bound once outside `|`, which
  makes the meaning total and static. A subject group record may leave
  children out, as a constructor record may. `krs expand` writes the long
  form, so the reference `cells!` surface gains nothing and rejects the
  notation.
  *E7 note: readable claims (2026-10, F7).* `k::claims! { for Machine;
  label: { .. } => { .. }; }` is to `#[k::claim] fn` what `k::rules!` is to
  `#[k::rule] fn`: a clause is a readable record clause, with the same
  grammar, framing, and binder inference, whose descriptor is a claim
  carrying its `#[k::claim(..)]` modality and flags; the label is the
  clause name. It adds no claim semantics: the emitted claim is the
  reference fn's, which `krs expand` writes.
  Multi-cell rules are laid out multi-line, one cell per line (single-cell table
  clauses stay one-liners) — **conditional on `krs fmt` enforcing the
  layout (F1)**; the recorded fallback if that ever fails is the
  trailing-per-cell-clause form (14 §C/D). Costs accepted knowingly: no
  rustc/rust-analyzer support inside the record pattern (RFC 2584
  territory), the for-Sort/for-Machine mechanism cliff. [12, 13, 14
  §Verdict; 16]
- **E8 — The fn/`cells!` form is purely the reference surface** and the
  graduation target for rules that outgrow `pattern => result (+ where)`.
  [r5]
- **E9 — `k::equations!` tables are labelled equations** (2026-10, SM83
  feedback item 2). `for F;` names a non-parametric function; each row
  `label: args => result;` is the equation `F(args) = result` named
  `label`, with `args` one pattern or a parenthesized list, and
  `#[k::equation(..)]`/`#[k::requires(..)]` per row. Rows are unordered
  and the label is the identity (F3.4), so reordering rows changes
  nothing; the index is always written, never taken from an enum's
  declaration order, which C7 keeps presentational. The table's `use`
  items reach its rows only, and rustc resolves the rows' unqualified
  names through them. Equations stay outside the overlap check of
  transitions (F2.1); instead two table-local checks fail fast (F4), and
  E11's overlap check of equations reads every equation of the function:
  two unguarded rows at one
  priority with the same literal arguments
  (`krs::syntax::duplicate-equation-row`), and a catch-all row beside
  others at its priority, which needs `owise`
  (`krs::syntax::catch-all-equation-row`). `krs expand` prints each row as
  its `#[k::equation]` fn, and `krs fmt` lays tables out as F5 lays out
  `k::rules!`.
- **E10 — `total` is linted for coverage, not proved** (2026-10, SM83
  feedback item 5). `total` claims a value on every argument; where no
  equation applies the value exists but is unconstrained, so a gap is
  under-specification, never unsoundness, and the definition stays legal:
  a warning, `krs::analysis::uncovered-total-function`, on by default and
  reported by every command, never a fail-fast error (F4 does not apply).
  It is judged on the assembled definition, because another package may
  add constructors, subsorts, or a parametric constructor to a sort.
  Priorities and `owise` decide which equation applies, never whether one
  does, so they play no part. A guarded equation counts only through a
  sound abstraction of its `requires` (Boolean structure, comparisons with
  integer constants and between two integers, opaque atoms) whose every
  operation is defined on every argument: a wrong "covered" is worse than
  a false warning. Since 2026-10-22 (bit templates, E11) the abstraction
  reads comparisons of `bitRangeInt(t, o, l)` and `t &Int m` (constant
  `o`, `l`, `m`) as facts about the bits of `t` and skips valuations no
  integer realizes, and counts `bitRangeInt` with constant non-negative
  `o` and `l` as defined (it is `(I >>Int IDX) modInt (1 <<Int LEN)`,
  defined for non-negative shifts); and where E11's ground analysis applies
  to all of a function's equations, coverage is decided by evaluation
  instead, exactly, with the first uncovered argument as the witness. Partial, hooked and `smt_hook` functions, and total
  functions (or parametric instances) with no equation, are not linted.
  `#[k::function(total, underspecified = "reason")]` states a gap on
  purpose; it is KRS-only (lowering drops it before K) and warns when the
  equations cover every argument after all
  (`krs::analysis::stale-underspecified`).
- **E11 — `k::bits!` templates are `Int` patterns, pure sugar** (2026-10,
  from feedback on writing an SM83 definition).
  `k::bits!("00 yyy 100")` stands in an `Int` argument of a rule's,
  equation's, or table row's left-hand side, never in a result, a guard, a
  cell pattern, a context, or an alternative of `|`. A template is a string
  because Rust's lexer rejects `0b00yyy100`. Its characters are `0`/`1`
  (fixed), `_` (either), a lowercase letter (a field bit), and spaces
  (groups); its width is its number of bits. It matches exactly the
  integers `0 <= n < 2^width` whose fixed bits are as written, and a field,
  whose bits must be adjacent (a scattered field would need an assembly
  order the template cannot state), names `bitRangeInt(n, offset,
  length)`. The long form, written into the sentence before it is parsed:
  the template becomes a variable, `op` for `op @ k::bits!(..)` and
  otherwise a hidden binder holding the reserved marker, which no author
  can write, shadow, or collide with (authored identifiers with the hidden
  prefix are rejected before the rewrite, and only the binders the rewrite
  inserts are exempt from the reserved-marker check); the `requires`
  gains, before any authored condition (the template is part of the
  pattern, and `&&` evaluates left to right, so an authored condition is
  never evaluated outside the template's values), `n >= 0 && n <
  2^width` and one `bitRangeInt(n, o, l) == v` per maximal run of fixed
  bits within a space-separated group (so templates written on one grid
  test the same terms); each field
  occurrence becomes `n.bit_range::<Int>(o, l)`; and a template without
  free bits is its decimal literal. A field letter that is also a binder,
  a field of another template, or rebound by a `let` or `k::matches!` is
  `krs::syntax::bit-field-collision`; a malformed template is
  `krs::syntax::invalid-bit-template`; a misplaced one, or an unnamed one
  in a sentence that lists its binders, is
  `krs::syntax::bit-template-position`. In a table, two rows that match one
  argument with templates of different widths are
  `krs::syntax::bit-template-width-mismatch`, and E9's duplicate-row check
  reads literals and templates as sets: two rows without an authored
  `requires` at one priority whose sets meet in every argument are
  `krs::syntax::duplicate-equation-row`, with a common argument. The
  overlap check reads the guards as F2 clause 4's Int facts. No IR change.
  Since 2026-10-22, equations of one function at one priority are checked
  for overlap on the assembled definition, table rows and `#[k::equation]`
  fns alike, guarded or not, by a ground analysis: when every equation
  bounds each `Int` argument its `requires` reads to finitely many values
  (literals, or top-level comparisons with constants, which a template's
  range is) and those values, with one more outside them per argument, are
  at most 2^16 argument vectors, every `requires` is evaluated on each
  (outside the bounded values a bounded equation does not apply and the
  others do not read the argument, so one value stands for all). Two
  equations that apply to one argument with results that differ once it
  is substituted and builtins on literals are evaluated are
  `krs::analysis::overlapping-equations`, an error: equations are
  unordered, so they would state the two results equal, which with free
  constructors is a contradiction and on a backend an arbitrary choice.
  Identical results agree, so the equations are confluent there and
  nothing is reported; a warning would be noise nobody can silence. The
  analysis decides nothing it is unsure of: a function call, an unbound
  binder, an overflow, or an undefined operation not excluded by a false
  top-level conjunct (matching logic reads `true orElseBool ⊥` as
  undefined, a short-circuiting backend as true) gives up on the set,
  which then is not checked. It is a new code, not a generalized
  `duplicate-equation-row`, because it judges the assembled definition
  across tables, fns and packages, at the analysis stage. The syntactic
  table checks stay: they fail fast in the macro (an IDE nicety), and
  they cover what the analysis does not, templates of any width in
  unguarded rows; the analysis covers guarded rows and fns, which they
  cannot read. SM83's HALT (`01 110 110`) against `LD r,r'` (`01 yyy
  zzz`) without `op != 118` is the case in point. On the four ports the
  analysis enumerates no equation group (their Int-keyed functions have
  non-`Int` arguments or unbounded guards), adds no finding, and costs
  under a millisecond.
  `krs expand` prints the long form and names a hidden binder `bits` (or a
  fresh variant) there. Rejected: a structured template in the IR (the
  sugar and its long form would be checked differently), a guard spelled
  as one `&Int` mask (different masks are unrelated terms, so neither a
  simplifier nor a solver refutes two of them), and expansion into one
  literal equation per value (exponential in the free bits).
  The test form `k::bits!(e, "..")` (2026-10-22) is a `Bool` term,
  allowed wherever one is (conditions, claims, results): `e >= 0 && e <
  2^width` and the per-run `bitRangeInt` equalities, the pattern's guard
  terms in the guard's order, so a claim can state exactly what a row
  tests; an all-fixed template tests the same terms. Its letters and `_`
  constrain and bind nothing (letters are accepted so a row's template
  copies verbatim). `e` is a variable, a field, or a bit range of a
  variable with literal bounds: the long form repeats it once per term, so
  a larger term is named first (`op @`, `let`); terms are pure, so the
  restriction is about the size and readability of the long form, not
  meaning. In a pattern, `k::bits!` takes only the template; a second
  argument is reserved for modifiers such as signed fields.
- **E12 — `krs check` warns at a skipped operand, from k-rust's analysis**
  (2026-11). `d != 0 && n / d > 1` in a value has no value where `d` is
  0 under KRS's meaning (`&&` is one strict function), while a backend that
  returns the selected operand alone gives `false`, so the emitted K means
  different things on different backends. `krs check`, on the `native-rust`
  route, warns (`krs::analysis::skipped-operand`) where a value or a
  condition depends on an operand `&&`, `||`, `bool::and`, `bool::or`,
  `bool::implies` or `kequal::ite` skips and that may have no value.
  1. The lint reads k-rust's analysis of the loaded definition
     (`k_rust_backend::short_circuit`), the analysis kink reads, rather than
     a KRS-level one: with one analysis the two cannot disagree about which
     sentences depend on the reading, and a definition with no warning, no
     key and no `krs::analysis::dead-guard` warning (which reports a
     condition's construct alone) is one kink's analysis flags no rule of.
  2. It warns at each origin, the operator where a dependence starts, not
     at every sentence that applies a dependent function: the author can
     fix it only there. Every origin a sentence depends on is warned, each
     at its own place, because the author fixes them one at a time; an
     expression in a `let` block k-rust lifts into a local function is read
     where the block stands, so writing a `let` changes no origin's warning.
     A dependence that starts in the prelude is warned at each application
     of the prelude function that holds it.
  3. `skipped_operand = "reason"` silences the warnings at the sentences of
     the item that states it, as `underspecified` silences the coverage
     lint: on `#[k::function(..)]` every equation of the function, on
     `#[k::rule(..)]` and `#[k::equation(..)]` the sentence the item writes;
     a key that silences nothing is `krs::analysis::stale-skipped-operand`,
     and a finding the lint drops (a construct `dead-guard` reports alone)
     is nothing a key silences, since removing the key changes no warning.
     The key is per item because Rust has no stable attribute on an
     expression, and the item is what the author edits; a rule is an item
     that carries attributes, and moving its expression into a keyed
     function only to silence the warning would change the emitted K. A
     claim is not a sentence of the definition the lint reads, so its marker
     takes no such key.

## F. Tooling (co-deliverables, not afterthoughts)

- **F1 — `krs fmt`, built after verusfmt.** Workspace-member binary;
  krs-syntax is its parser (one grammar — no duplication); `pretty`-crate
  Wadler layout; comments as first-class trivia; elide-and-splice rustfmt
  coexistence with the block-indent fixpoint as a tested invariant;
  `--stdin` + `--check` day one; RA `overrideCommand` delivery via a
  checked-in `rust-analyzer.toml`; in-binary idempotence check by
  default; cargo-metadata discovery; blocking CI job; four test layers +
  corpus refresh; `k::rules!` braces mandated (paren/bracket forms
  linted). Full decision with adopted/deviation lists: 16 §Verdict.
- **F2 — Overlap diagnostic.** After semantic sort inference, the compiler collects readable `HeadRule` declarations in deterministic stable-identity order and unifies their normalized configuration pre-patterns.
  The unifier is cross-table (`for Machine` can overlap `for Stmt` at the k head), sort-aware (`where` refinements separate the `Eq`/`Ne` pairs), constructor- and literal-aware, and preserves repeated-variable equality constraints.
  Two framed map-item requirements remain conservatively overlapping because distinct entries may satisfy them.
  The first overlapping pair is a typed lowering error; rule order is never a tie-breaker. [r5, r6b; resolved 2026-08-26]
  *F2 amendment (2026-10 workflow decision, revised in review 2026-10-07).*
  Each clause names the feature that implements it; the clauses not yet
  built are part of this decision and are implemented later in
  `overlap.rs` without editing this section.
  1. *Scope (KF-012).* The check covers every transition on every
     surface: readable tables; `#[k::rule]` term rules, completed to the
     computation-cell head (`KCell(subject, tail @ ..)`); and `cells!`
     rules. It excludes equations (guard-separated equation chains are the
     K norm), heat, cool, and anywhere rules, generated strictness rules,
     contexts, and `raw_k!` sentences, which are never transition
     descriptors.
  2. *Different priorities* never overlap (existing). `owise` is priority
     200 and `#[k::rule(priority = N)]` is N (KF-010).
  3. *One `nondet = g` group (KF-012).* Overlap within a group is
     intended. The group is validated: it has at least two rules, every
     rule overlaps another rule of the group, and all its rules share one
     priority. A group is scoped to its package; the key is check-only and
     emits nothing.
  4. *Complementary guards (KF-012)* separate two rules, decided
     syntactically after unification with the unifier's substitution, with
     no arithmetic beyond literals and no solver. The builtin catalog states
     what each Bool-valued builtin means as a guard conjunct (a literal of a
     canonical relation with a polarity, a connective, or opaque, with the
     reason); a compile-time assertion makes that classification cover
     exactly the Bool-valued builtins. Two conjuncts are complementary when
     one is `bool::not` of the other, or both are literals of one relation
     on the same operands (in either order for an equality) with opposite
     polarity: `eq`/`ne` for Int, Bool, String, K (`kequal`) and Float,
     `bool::xor` against `bool::eq`, and `lt`/`ge` and `le`/`gt` for Int and
     String, whose orders are total. The Float orders are opaque: with a NaN
     operand `a <Float b` and `a >=Float b` are both false, so neither is
     the negation of the other. A conjunct of either guard that the
     substitution makes ground is evaluated, and a false one separates the
     rules on its own: an Int or String relation on two literals, a Bool
     literal (a bare Bool guard the other rule binds to `false`), a
     connective decided by its operands, and `kequal::eq`/`ne` on terms
     built only from literals and free constructors (no function, hook,
     alias, desugar or bracket production, and no anywhere rule's head),
     which are equal exactly when they are identical. A rule on `0` and a
     rule on `x` with `int::ge(x, 10)` give `0 >=Int 10` (K tutorial lesson
     1.21, which therefore needs no `nondet` group). Int literals outside the
     128-bit range, Float literals and arithmetic operands are not evaluated
     (decided 2026-10-10; extended to the catalog's relations 2026-10-20,
     CS-11-3). Since 2026-10-21 (SM83 feedback, bit templates, E11) ground
     evaluation also computes the builtin Int operations `+`, `-`, `*`,
     `&Int`, `>>Int` by a non-negative amount, `divInt` and `modInt` by a
     non-zero divisor, and `bitRangeInt` with a non-negative index and
     length on literals within 128 bits, and the conjuncts of both guards
     are read as *Int facts* about terms: `bitRangeInt(t, o, l) ==Int v` and
     `t &Int m ==Int v` (literal `o`, `l`, `m`, `v`) fix bits of `t`'s two's
     complement, `t ==Int c` fixes its value, and `c <=Int t`, `t <Int c`
     and their converses bound it. Two guards separate their rules when the
     facts about one term (terms compared after the substitution) cannot all
     hold: a bit both 0 and 1, two values, a value against a bit or bound,
     an empty interval, or a non-negative term below a bound its known one
     bits exceed. Each fact is implied by its conjunct, so this is sound;
     an unrecognized conjunct states nothing. It keeps `k::bits!` templates
     that differ in a fixed bit disjoint, and their hand-written guards
     equally. Any other guard pair, including a disjoint but
     non-complementary one such as `int::lt` against `int::gt` on the same
     operands, is treated as possibly overlapping.
  5. *Disjoint footprints* are independent, because the rules commute
     (KF-015). The footprint of a rule is the cells it reads or writes
     (every cell in its pattern or result, the computation cell included
     when present) plus the transitive cell context of every
     function-context equation reachable from its requires clause and
     right-hand side: the closure over the function symbols applied there,
     then in those functions' equations' requires clauses and right-hand
     sides (decided in review, R5). Rules that share a cell are unified on
     the shared cells; a cell in a footprint only through a function
     context is unified as an unconstrained variable (conservative).
     KF-015 implements the clause without function contexts and KF-025
     adds them.
  6. *Cell collections* are unified per instance (KF-023): two rules
     overlap only if some pair of their instance patterns, or the
     computation heads of the same implicit instance, unify;
     cross-instance interleaving is intended concurrency and is not
     reported.
  7. *Unifier extensions:* (a) tokens are literals compared by canonical
     text (KF-003, KF-006, KF-008, KF-033); (b) `#as` unifies as its
     subpattern with the alias equal to the subpattern, and `#Or`
     contributes the cross product of its alternatives (KF-029, KF-030);
     (c) members of one overload family count as unifiable heads when their
     argument sorts are compatible (KF-038, after the KF-012 collection);
     (d) a parametric application's identity is its (symbol, instance)
     pair (KF-027); (e) List, Set and K-sequence patterns are unified
     modulo their axioms (`_List_` and `~>` associative with a unit,
     `_Set_` associative and commutative with a unit on disjoint operands),
     because configurations hold collections modulo those axioms and a
     syntactic mismatch of two collection patterns proves nothing. Each
     side is flattened into elements and open segments (collection
     variables, `K`-sorted items other than constructor applications, terms
     the unifier does not model, and a cell's frame). Sequences unify their
     forced positions, the elements before the first and after the last
     open segment of both sides, and a closed side must have room for the
     other's elements; sets compare cardinalities and unify elements only
     when one element on each side is forced; anything else may overlap.
     Bindings are committed only for forced positions, so the guard
     procedure of clause 4 never reads an element pairing the unifier
     chose (CS-11-2, decided 2026-10-20).
  8. *Intra-pattern check (KF-030),* for every sentence kind: two
     variable-binding or-alternatives that unify are rejected.

  The overlap error reads: "rules `A` and `B` can both apply to the same
  configuration at the same priority; K would take either one
  (nondeterminism). If that is intended, put both in one group with
  `#[k::rule(nondet = NAME)]`; otherwise refine a pattern, add disjoint
  `where` sorts or complementary requires guards, or order them with
  `owise` or `priority = N`." Rejected: reporting pairs with disjoint
  footprints; footprints from written clauses only; Z3-decided guards
  (machine-dependent diagnostics); first-match ordering (E2).
- **F3 — The four method gates** every construct must pass: (1) rustc/
  rust-analyzer visibility, measured by the LSP goldens; (2) the
  collector's re-parse of authored source with byte-exact provenance
  anchors; (3) the `ProvenanceRole` catalog as a frozen protocol seam;
  (4) stable item identity (no span-derived nonces in anything authors
  reorder). [readability README §Method]
- **F4 — Fail-fast expansion diagnostics** are part of every construct's
  definition (precedence-chain totality C7 once a chain is written,
  template↔field agreement C4,
  reorder/rename producing compile errors not silent staleness). [r9;
  07 §1]
- **F5 — Canonical `k::rules!` layout: deterministic collapse,
  whole-table alignment.** Single-cell clauses are one line each
  after any interior source comment is normalized to leading position
  per F7; multi-cell rules never collapse — one cell per line. No
  width-based collapse heuristics. Expanded multi-cell rules use the
  normative specimen's 14 §Verdict placement: the label and opening
  pattern brace share a line; the closing pattern brace, `=>`, and
  opening result brace share a line; `where` starts its own
  clause-level line after the result. The `:`, `=>`, and `where`
  columns are aligned across the **entire `k::rules!` block**, not per
  blank-line group: concept
  separation belongs in separate `k::rules!` blocks, so sub-grouping
  implicit in whitespace is a fragile signal the formatter must not
  depend on. Blank lines between clauses are preserved verbatim as
  presentation but carry no formatter semantics. Accepted consequence:
  one long label reflows the whole table (bounded by table size — a
  table that reflows too much is a table that wants splitting); an
  edit-stability fixture pins that renaming a label changes only
  column-padding whitespace, never structure. Only the layout of
  trailing clause comments — aligned comment column or fixed gutter —
  remains for snapshot fixtures to settle. [14 §Verdict; 16 §I; user
  decision 2026-08-23, resolving open-questions §1–2]
  *F5 amendment (2026-11, Foldiboy feedback FB46).* A label is written
  as Rust writes a field, `label:`, and the table pads after the colon
  to its pattern column, as rustfmt's own alignment does. Every row keeps
  its label in the label column: a row that does not fit on one line in
  the table's pattern and result columns (too long, or its padding would
  push the columns past the width) keeps its pattern at the pattern
  column and continues with `=> result` on a line of its own at that
  column, `where` on the next; a pattern that breaks keeps `=> result` on
  its last line when it fits there. So every line of a table starts with
  a label or with a row's continuation at the pattern column, and an
  `=>` after a one-line pattern is in the result column or starts a
  continuation line. Only a row that the continuation would carry past
  the width (a deep record under a wide label column) while it fits
  broken after its label is broken after its label, one level in.
- **F6 — Formatting is provenance-preserving re-anchoring.** After
  `krs fmt`, byte offsets are recomputed; stable identities, the
  provenance-key topology, and the semantic payload (parse equality)
  are unchanged; the new anchors are byte-exact against the formatted
  text. This invariant is a check in the formatter's test ladder,
  discharging gates F3.2/F3.4 under reformatting. [16 §I; resolving
  open-questions §3]
- **F7 — Trivia is a gap-classified facade; DSL-body comments are
  line comments only.** krs-syntax keeps `syn` and every grammar
  production unchanged; trivia (comments/whitespace) is recovered by
  classifying the byte **gaps** between proc-macro2's tokens
  (`span-locations`), with a totality assertion (tokens ∪ trivia =
  every byte — union token ranges first, doc-comment desugaring
  shares one range). One lexical authority (`trivia::lex_gaps`);
  nothing else may ever scan source for `//`. New
  `parse_*_source_with_trivia -> (Ast, TriviaTable)` entry points
  beside the untouched existing ones; trivia keyed by byte offset,
  attached to **tokens** (cedar's first-`\n` split: gap text before
  the first newline trails the left token, the rest leads the right
  token), never to AST nodes. Three in-binary oracles: ordered comment-payload
  preservation (on loss, keep the author's original bytes),
  span-blind DSL token-payload equality after re-parsing (the semantic-payload
  part of F6), idempotence — plus a UUID-injection comment fuzz
  target (dropped and reordered are distinct failures). Rowan-CST
  rewrite is the named escape hatch, triggered by a comment-placement
  handler table exceeding ~15 entries or multi-error recovery becoming
  a hard requirement.
  **Non-doc `/* */` block comments are a hard error inside DSL macro
  bodies** (`k::rules!`/`cells!`/`map!`), diagnosed by `krs fmt` and
  the collector's source re-parse (proc macros cannot see comments;
  `fmt --check` is the blocking gate, F1). Scope: DSL bodies only —
  host Rust stays rustfmt's domain; `/** */` doc comments are
  unaffected (structural, `#[doc]`). Rationale: trailing comments are
  then provably newline-free, making the attachment split exact and
  idempotent, and it deletes the inline-between-tokens, multi-line
  reindentation, and nesting failure classes outright (Zig removed
  multiline comments language-wide for this reason; cedar's clean
  model exists because it only has `//`; zero occurrences in the KRS
  corpus at decision time). A `//` comment interior to a clause is
  normalized to leading position above the clause. The gap classifier
  still lexes block comments (for good error spans), so relaxing the
  ban later is purely additive. [formatter trivia-architecture
  investigation; user decision 2026-08-23, resolving open-questions §4]
- **F8 — Mutations of KRS output are K patches; kink decides them.**
  A mutation of a KRS specification is a text edit of the emitted K, addressed to a rule sentence by its label and resolved against the current K on every run; it is never a Rust edit.
  The decision, its reasons and its measured evidence are kink's decision register, entry M1 ([`kink/decisions.md`](../../../kink/decisions.md)).
  What KRS owes it:
  1. every emitted rule sentence's label names the KRS item that produced it and is derived from the item's stable identity (F3), so it does not change when the sentence's text changes; branch equations of an if/else or match body are named by position unless they carry `#[k::label(..)]`;
  2. the emitted K lets a reader map each sentence to the Rust item and file that produced it, without building;
  3. the emitted K tells the nodes KRS inserted on its own (definedness tests, key guards, implicit frames, generated binders) from the text that renders authored syntax, which stays editable, so that an edit changing only inserted nodes, or one whose derived nodes are not what KRS derives from the edited authored node, can be refused;
  4. emitting an unchanged specification again gives the same K bytes, and a sentence's text never depends on other items' positions, so a patch's anchor goes stale only when the sentence it edits changes or, for a branch equation named by position, when a branch before it is inserted or removed.
  Rationale: kink checks a K patch for staleness by exact text comparison, which needs anchors that change only with the sentences they name. [kink `decisions.md` M1; Sebastien, 2026-11-03]
