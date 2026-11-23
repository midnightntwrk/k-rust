# Hook-module ABI, version 1

A hook module is a WebAssembly core module that serves parameter hooks: hooked symbols whose meaning is a function the definition leaves to its implementation.
It is the module form of a `HookProvider` of [`k-rust-hooks`](../crates/k-rust-hooks/src/lib.rs): it declares a manifest and evaluates entries on argument readings, and the host serves it through its hook table as it serves a native provider.
This document states what a module must provide and what a host does with it, so that a module author can implement either side from it.
The types it encodes (`Manifest`, `Entry`, `Kind`, `Value`, `Reading`, `Outcome` and their parts) are those of `k-rust-hooks`, whose documentation gives their meaning; this document gives their encoding and the calling convention.
[`k-rust-hooks-abi`](../crates/k-rust-hooks-abi/src/lib.rs) implements the encoding for both sides.

The key words must, must not, should, should not and may are to be read as described in RFC 2119.

## Why the rules hold

A run reads a hook's outcome as the value of a function of its arguments, and a proof that evaluates a hook holds relative to the module it evaluated, named by its identity.
Both need the outcome of a call to be a function of the module's bytes and the request alone, the same on every host.
WebAssembly execution is deterministic apart from four sources: imports, floating-point NaN bits, resource exhaustion, and state kept between calls.
The rules below remove each of them:

- a module imports nothing, so it reads nothing but its request;
- a module contains no floating-point code, so no NaN bit pattern can differ between engines;
- exhaustion of a resource the host meters (fuel, memory, time) is a stop, and a trap is a failure, never an outcome, so no outcome depends on a host's limits;
- what a call returns depends on no state an earlier call left.

## The module

A hook module must be a WebAssembly core module in the binary format, not a component.

- **Imports.** A module must not import anything: no function, memory, table, global or tag.
- **Floats.** A module must not contain a floating-point value type (`f32`, `f64`) anywhere (a parameter, a result, a local, a global, a block type) nor any floating-point or float vector instruction (arithmetic, comparisons, conversions, `reinterpret`).
  A host must refuse such a module at load, before instantiating it; validating the module with the `floats` feature disabled (wasmparser's `WasmFeatures::FLOATS`) is a complete check.
  A host must not substitute NaN canonicalisation for this rule: a browser engine offers none, so canonicalisation would make the outcome depend on the host.
- **Features.** A module may use these features beyond the WebAssembly 1.0 core: mutable globals, sign extension, multiple values, bulk memory and reference types restricted to `funcref` (no `externref`: a module imports nothing, so no host reference can reach it) (rustc's `wasm32-unknown-unknown` default; its `nontrapping-fptoint` instructions are float instructions, which the float rule already excludes).
  A module must not use any other feature: no SIMD, threads or shared memory, 64-bit memory, multiple memories, exceptions, tail calls or garbage collection; a host must refuse such a module.
- **Start.** A module must not declare a start function, so instantiating it runs no code.
- **Memory.** A module must define exactly one memory, 32-bit and not shared, and export it.
  It may declare a maximum size; a host may refuse a module whose declared maximum exceeds the host's memory cap.
- **Custom sections.** A module must not contain custom sections (`name`, `producers`, `target_features`, DWARF `.debug_*`): it is shipped stripped (`wasm-tools strip --all`), so the bytes a host loads are the bytes its identity names.
  A host must refuse a module that contains one.
- **Other exports.** A module may export items beyond those below (a Rust `cdylib` exports `__data_end` and `__heap_base`); a host ignores them.
  A module must not export anything, of any kind, under a [reserved name](#reserved-exports); a host must refuse a module that does.

A Rust module built for `wasm32-unknown-unknown` with `panic = "abort"` meets the import and float rules without a stub or a build setting when its dependencies call no float code on a reachable path; the host's load-time check is what establishes it for a given module.

## Identity

A module's identity is the SHA-256 digest of its bytes, the stripped module, written as 64 lowercase hexadecimal digits.
A host must name a module by its identity wherever a result depends on the module: run and proof reports, cache keys, corpus provenance.
Two builds of one source give one identity only when the toolchain, `Cargo.lock`, the profile and the flags are the same and the build paths are remapped; the identity names the bytes, not the source.
A host that instruments a module before instantiating it (the browser, [Fuel in the browser](#fuel-in-the-browser)) still names it by the digest of the bytes it loaded and validated, not of the instrumented bytes it runs: the instrumentation is part of how that host executes the module, so the instrumenter belongs to the host's trusted base as its engine does.

## Exports

A module must export these items, with exactly these types:

| export | type | role |
|---|---|---|
| `memory` | memory | the module's linear memory |
| `alloc` | `(len: i32) -> i32` | a buffer of `len` bytes the host may write |
| `dealloc` | `(ptr: i32, len: i32) -> ()` | frees a buffer the module handed out |
| `manifest` | `() -> i64` | the span of the encoded manifest |
| `evaluate` | `(ptr: i32, len: i32) -> i64` | the span of the encoded outcome of the request at `ptr` |

### Reserved exports

These export names are reserved for a host's fuel instrumentation ([Fuel in the browser](#fuel-in-the-browser)), which adds them to the module it runs:

| export | added as | role |
|---|---|---|
| `k_rust_meter_fuel` | a mutable `i64` global | the fuel left, set by the host before each call |
| `k_rust_meter_exhausted` | a mutable `i32` global | nonzero when the instrumentation stopped the call because the fuel ran out |

Every host refuses a module that exports either name, whatever its kind, at the static check (step 1 of [Loading](#loading); `k_rust_hook_validate::Refusal::ReservedExport`), including a host that does not instrument: a module is then loadable on one host exactly when it is loadable on every other.

Every `i32` that is an address or a length is read as unsigned.
A *span* is a buffer in the module's memory returned as one `i64`: its address in the low 32 bits and its length in the high 32 bits (`span = len << 32 | ptr`; `k_rust_hooks_abi::Span`).

## Calling convention

### Buffers

- `alloc(len)` must return the address of `len` bytes of the module's memory that the host may write and that nothing else in the module uses until they are freed.
  `alloc(0)` must return an address that `dealloc(ptr, 0)` accepts.
  A module that cannot allocate traps.
- `dealloc(ptr, len)` must be called only with an address and a length the module handed out together, by `alloc` or as a returned span, and at most once for each.
- The buffer of a returned span is the module's allocation of exactly that length: `dealloc(span.ptr, span.len)` frees it.
- The host owns every buffer it allocated and every span returned to it, and frees each with `dealloc` once it has read it.
  A host that discards the instance after a call may skip those `dealloc` calls.
- The module must not free, and must not write after `evaluate` returns, the request buffer the host passed it.
- A span's bytes must lie within the module's memory, read after the call returns (memory may have grown during it).
  A host must check this before reading; a span outside memory is a failure of the call.
- Likewise, the `len` bytes at the address `alloc` returns must lie within the module's memory, read after `alloc` returns (it may have grown it); a host must check this before writing, and an address outside memory is a failure of the call.

### Loading

To load a module, a host:

1. checks the module's bytes against the rules of [The module](#the-module), refusing it with a diagnostic naming the offence;
2. computes its identity;
3. instantiates it with no imports, under the limits it applies to calls (see [Outcomes, failures and stops](#outcomes-failures-and-stops));
4. calls `manifest`, reads the span, and decodes the manifest ([Manifest](#manifest));
5. validates the manifest (`Manifest::validate`: namespaces well formed, every name and alias in a served namespace, no name given twice, each entry's requirement indices, mismatch outcome and classes consistent), and checks its namespaces against the namespaces already served: a namespace of KCore's registry, of the host's builtins, of the K library k-rust ships (the namespace of any `hook(..)` attribute in `crates/k-rust/builtin`, such as `JSON`, `KREFLECTION` or `TIMER`), or of another loaded provider is refused (`k_rust_hook_validate::RESERVED_NAMESPACES` and `check_namespaces`).

A trap, an exhausted resource, a span outside memory, an undecodable manifest or an invalid one refuses the module.
`manifest` must return the same bytes on every call; a host calls it once per load.
The manifest is a call, not a custom section, because stripping removes custom sections; a host that validates before instantiating (the browser page) therefore validates the bytes first and the manifest after the first instantiation.

### Evaluating

For an application of an entry, after the protocol's lookup, arity check and reading of the arguments (`k-rust-hooks`, "The host's protocol"), and when no top-level reading is `Mismatch` (the host applies the entry's mismatch outcome without calling the module), the host:

1. polls its `StopPoll` once (`check`); if the poll stops, the evaluation is stopped and the module is not called;
2. encodes the [request](#request): the entry's index in the manifest and the readings;
3. calls `alloc(len)` and writes the request at the returned address;
4. calls `evaluate(ptr, len)`;
5. reads the returned span, decodes the [outcome](#outcome), and frees both buffers;
6. checks the outcome against the entry ([Outcome checks](#outcome-checks)).

A host must call `evaluate` only with an entry index of the manifest, as many readings as the entry has parameters, no top-level `Mismatch`, and each reading of the form `Reading` states for its parameter's kind (`Reading::conforms`).
A module may rely on this; a module given another request should return `Failed`.

A module cannot poll: it imports nothing, so it cannot call back into the host.
The host's single poll before each call is the module route's only poll; the fuel the host meters is the module's stop inside a call.
A native build of the same provider may poll more often (KRYPTO's digests poll once per 64 KiB chunk), so a run's poll bound stops the two routes at different points.

### State between calls

The outcome of `evaluate` must depend only on the module's bytes and the request.
The bytes a call returns (an encoded manifest or outcome) must depend only on the module and that call's request, never on anything an earlier call (of `evaluate`, `manifest` or `alloc`) left in its memory or globals.
A module's allocator may read its own bookkeeping, since that decides only where a buffer lies, not what it holds.
A host should run each call in a fresh instance or in an instance reset to its state after instantiation; a host that reuses an instance as it is relies on the module meeting this rule.

## Outcomes, failures and stops

A call of `evaluate` ends in exactly one of three ways.

- **An outcome.** The call returned, the span lies in memory, its bytes decode as an outcome, and the outcome passes the checks below: the host takes it as the provider's `Outcome`.
  A module reports its own failures (a broken invariant, a request it cannot read) as `Outcome::Failed`.
- **A failure.** The call trapped (`unreachable`, an out-of-bounds access, an integer division by zero, a Rust panic under `panic = "abort"`), or `alloc` trapped, or the span lies outside memory, or its bytes do not decode, or the outcome fails a check: the host gives `Outcome::Failed` with a message naming the module and the cause.
  `Failed` is a hook failure of the run, never `\bottom`: `\bottom` would be a claim about the hook's meaning, and a trap is a defect of the module.
- **A stop.** The host's runtime exhausted a resource it meters during the call: the host reports `StopPoll::exhausted(Exhausted::Fuel)` for its instruction budget, `Exhausted::Memory` for its memory cap, `Exhausted::Time` for a wall-clock limit enforced outside the module, `Exhausted::Stack` for the engine's call stack (whose depth is the engine's, not the module's, so an overflow must not be a failure that differs between hosts), and returns the `Stopped` it gives.
  A stop is never an outcome: the call gave no value, and a value obtained under a limit would depend on the host's limit, not on the hook's meaning.

A host may cap a module's tables as it caps its memory; a refused `table.grow` under that cap is `Exhausted::Memory` as well.
A host must report `Exhausted::Memory` when its cap refused a `memory.grow` during the call, whatever the module did next: a module whose allocation fails typically traps, and that trap is a consequence of the host's limit, not a defect of the module.
A host's limits (the fuel budget, the memory cap, the wall-clock limit) are the host's and are not part of this ABI; no outcome may depend on them.
A browser engine meters no fuel itself; the browser host meters it by instrumentation ([Fuel in the browser](#fuel-in-the-browser)).

### Fuel in the browser

The browser host meters fuel by rewriting the module before the page instantiates it (`k-rust-hook-meter`, HM-60b; `k-rust-wasm`'s `instantiation_bytes` is where the rewritten bytes replace the validated ones).
The rewrite appends two globals and exports them under the [reserved names](#reserved-exports), charges each function body and `loop` body its operator count when control enters it and each bulk memory or table operation its length before it runs, and, when a charge exceeds the fuel left, sets `k_rust_meter_exhausted` and traps.
The module's own code cannot reach the two globals, since it was validated against an index space without them, so no outcome depends on the fuel.
Before a call the host sets `k_rust_meter_exhausted` to 0 and `k_rust_meter_fuel` to its budget. A call after which the memory exceeds the host's cap is `Exhausted::Memory`, whatever the module did next (the page cannot intercept a `memory.grow`, so it applies the cap after the call); otherwise a trap is `Exhausted::Fuel` when the flag is set, `Exhausted::Stack` for a stack overflow, and `Failed` for anything else.
Its fuel counts are not wasmtime's; like the budget, they are the host's and not part of this ABI.
A wall-clock limit (`Time`) may bound a call as well.

### Outcome checks

A module's outcome is untrusted. A host must give `Failed` instead of an outcome that:

- has a value (`Value`, `Chosen`'s value, an `Alternative::Value`) that does not conform to the entry's result kind (`Value::conforms` with the entry's requirements);
- has a value `Constructed` at a requirement the definition does not identify (the host cannot build it);
- carries a class (`Outcome::chosen_class`) the entry does not list in its chosen classes;
- has an `Alternative::Argument(i)` with `i` not below the entry's arity.

## Encoding

All encodings are byte strings.
Every value of the interface's types has exactly one encoding, and a decoder must refuse every byte string that is not exactly the encoding of a value: an unknown tag, a flag other than 0 or 1, a non-shortest integer, malformed UTF-8, a length or count beyond the bytes that remain, nesting deeper than the limit, or bytes after the end.
Encoding and decoding are syntactic: whether a reading or an outcome conforms to an entry, and whether a manifest is valid, are the host's checks above, not the decoder's.
Sequences keep their order; nothing is sorted or deduplicated.

### Primitives

| name | encoding |
|---|---|
| `u8` | one byte |
| `u32` | four bytes, little-endian |
| `flag` | one byte, `0x00` (false) or `0x01` (true) |
| `bytes` | a `u32` length `n`, then `n` bytes |
| `string` | `bytes` holding UTF-8 (no normalisation; NUL is allowed) |
| `int` | `bytes` holding the integer's shortest big-endian two's-complement form: zero is the empty string, and a nonzero integer's first byte is not `0x00` followed by a byte below `0x80`, nor `0xff` followed by a byte of `0x80` or above |
| `seq(T)` | a `u32` count `n`, then `n` items `T` |
| `index` | a `u32`: an entry, a requirement or an argument index |

Lengths and indices are `u32` because a module's memory is 32-bit; an encoder refuses a length or an index above `u32::MAX`.

### Value

A `Value` is a tag byte and its fields.

| tag | value | fields |
|---|---|---|
| `0x00` | `Int` | `int` |
| `0x01` | `Bool` | `flag` |
| `0x02` | `Bytes` | `bytes` |
| `0x03` | `String` | `string` |
| `0x04` | `Constructed` | requirement `index`, fields `seq(Value)` |
| `0x05` | `List` | elements `seq(Value)` |

### Reading

| tag | reading | fields |
|---|---|---|
| `0x00` | `Value` | `Value` |
| `0x01` | `Mismatch` | |
| `0x02` | `Opaque` | |
| `0x03` | `List` | complete `flag`, elements `seq(Reading)` |

A list reading's elements are readings, so `Mismatch` and `Opaque` occur inside lists, at any depth.
An incomplete list reading has `complete` 0: its elements are the known ones, and the list has others.
The encoding admits every `Reading`, including `Value(List(..))`, which the host never passes (a list argument arrives element-wise).

### Outcome

| tag | outcome | fields |
|---|---|---|
| `0x00` | `Value` | `Value` |
| `0x01` | `Undefined(Stated)` | |
| `0x02` | `Undefined(Undescribed)` | alternatives `seq(Alternative)` |
| `0x03` | `Chosen` | value `Value`, class `ChosenClass`, alternatives `seq(Alternative)` |
| `0x04` | `NotApplicable` | |
| `0x05` | `Failed` | message `string` |

| tag | `Alternative` | fields |
|---|---|---|
| `0x00` | `Value` | `Value` |
| `0x01` | `Argument` | argument `index`, from 0 |

| tag | `ChosenClass` |
|---|---|
| `0x00` | `outside-domain` (`OutsideDomain`) |

### Request

A request is the entry's `index` in the manifest's entries, then the readings, `seq(Reading)`.

### Manifest

A manifest is a header, then its fields:

| field | encoding |
|---|---|
| magic | the four bytes `00 6b 68 6d` (`"\0khm"`) |
| ABI version | `u32`, 1 for this version |
| provider | `string`, the provider's name for diagnostics |
| namespaces | `seq(string)` |
| entries | `seq(Entry)`; an entry's position is its index |

| `Entry` field | encoding |
|---|---|
| name | `string`, `NAMESPACE.local` |
| aliases | `seq(string)` |
| requirements | `seq(Requirement)`; a requirement's position is its index |
| parameters | `seq(Kind)` |
| result | `Kind` |
| definedness | `u8`: `0x00` `OnEveryArgument`, `0x01` `Partial` |
| mismatch | `flag`, then, when 1, the mismatch `Outcome` |
| chosen classes | `seq(ChosenClass)` |

| `Requirement` field | encoding |
|---|---|
| sort | `string`, the result sort's name as K declares it (`G1Point`) |
| fields | `seq(BuiltinSort)` |

| tag | `Kind` | fields |
|---|---|---|
| `0x00` | `Sort` | `BuiltinSort` |
| `0x01` | `Constructor` | requirement `index` |
| `0x02` | `List` | element `Kind` |

| tag | `BuiltinSort` |
|---|---|
| `0x00` | `Int` |
| `0x01` | `Bool` |
| `0x02` | `Bytes` |
| `0x03` | `String` |

A manifest declares one namespace or several.
KRYPTO's module serves `KRYPTO`, `HASH` and `SECP256K1`, since `HASH.keccak256` and `SECP256K1.ecdsaRecover` are aliases of its `KRYPTO` entries; a module KRS generates for a package declares exactly one namespace, the package's.

### Depth

Values, readings and kinds nest; their depth is limited to 64 (`k_rust_hooks_abi::MAX_DEPTH`).
A top-level `Value`, `Reading` or `Kind` (an outcome's value, an alternative's value, a request's reading, a parameter or result kind, a mismatch outcome's value) is at depth 1.
A `Constructed` value's fields, a `List` value's elements, a list reading's elements and a list kind's element are one level deeper than their container; the value of a `Value` reading is at the reading's depth.
An encoder must refuse, and a decoder must refuse, nesting deeper than the limit, so that neither side's stack depends on its input.

### Examples

Bytes in hexadecimal; `|` separates fields.

| item | encoding |
|---|---|
| `Int(0)` | `00` \| `00000000` |
| `Int(-1)` | `00` \| `01000000` `ff` |
| `Int(128)` | `00` \| `02000000` `0080` |
| `Int(-129)` | `00` \| `02000000` `ff7f` |
| `Bool(true)` | `01` \| `01` |
| `String("ab")` | `03` \| `02000000` `6162` |
| `Constructed { requirement: 0, fields: [Int(1), Int(2)] }` | `04` \| `00000000` \| `02000000` \| `00 01000000 01` \| `00 01000000 02` |
| `Reading::List { elements: [Opaque], complete: false }` | `03` \| `00` \| `01000000` \| `02` |
| `Undefined(Undescribed { alternatives: [Argument(0)] })` | `02` \| `01000000` \| `01 00000000` |
| `Chosen { value: String(""), class: OutsideDomain, alternatives: [Value(String("00"))] }` | `03` \| `03 00000000` \| `00` \| `01000000` \| `00 03 02000000 3030` |
| a request of entry 2 on `[Opaque]` | `02000000` \| `01000000` \| `02` |
| the header of a version-1 manifest | `006b686d` \| `01000000` |

`the_documented_examples_hold` in `k-rust-hooks-abi` checks these.

## Versioning and compatibility

The ABI version is the `u32` after the manifest's magic.
A module implements exactly one version; a host may implement several, and must refuse a module of a version it does not implement, reading nothing of the manifest after the header.
Every version keeps the `manifest` export with type `() -> i64`, the span convention, `memory`, `dealloc` and the eight-byte header, so that any host can read any module's version and free its manifest.

Any other change needs a new version:

- a new tag in any table (a new `ChosenClass`, `BuiltinSort`, `Reading` or `Outcome` form), since a version-1 decoder refuses an unknown tag;
- a changed field, primitive, depth limit or canonical form;
- a new required export, a changed signature, or a changed meaning of a call.

There are no optional fields and no minor versions: a module's bytes fix its encoding, and its identity names those bytes.
A class or a form that `k-rust-hooks` gains needs a new ABI version that gives it a tag; `ChosenClass` is a closed enum, so the encoder does not compile until it does.

## Design notes

- **Binary, not JSON.** `Bytes` arguments dominate (digest inputs, keys, signatures); a binary encoding carries them without escaping, and fixed-width lengths with one integer form give one encoding per value without a canonicalisation pass.
- **A core module, not a component.** Browser engines run core modules natively and do not run components; hooks are pure functions over a few value forms and need no resources, imports or callbacks.
  KRS's `#[k::hook_fn]` gives authors the typed surface that a WIT world would.
- **No floats rather than canonicalised NaNs.** The browser route runs the module in the page's own engine, which offers no NaN canonicalisation; a module rewrite that inserts canonicalisation before digesting would be the route for a future float hook.
