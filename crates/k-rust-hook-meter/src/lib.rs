//! Fuel metering of a hook module by instrumentation (HM-60b).
//!
//! A browser engine meters no fuel, so a host that runs a hook module there
//! (`docs/hook-module-abi.md`) cannot bound a call by its instruction budget the way the wasmtime
//! provider does. [`instrument`] rewrites a validated module so that it meters itself: the
//! rewritten module counts down a fuel global that the host sets before a call, and stops the call
//! when the fuel runs out. The host then reads the stop as `k_rust_hooks::Exhausted::Fuel` and any
//! other trap as a failure, as the ABI's "Outcomes, failures and stops" requires.
//!
//! # The rewritten module
//!
//! [`instrument`] first checks the bytes with [`k_rust_hook_validate::validate`], then:
//!
//! - appends two globals to the module's global section (creating the section, just before the
//!   export section, when the module has none): a mutable `i64` fuel, initially 0, and a mutable
//!   `i32` exhausted flag, initially 0. They are appended, so every index the module uses keeps
//!   its meaning and every section other than the global, export and code sections is copied byte
//!   for byte;
//! - exports them as [`FUEL_EXPORT`] and [`EXHAUSTED_EXPORT`]. A module that already exports
//!   either name is refused ([`MeterError::ExportCollision`]), so the names are fixed and a host
//!   may use the constants;
//! - inserts a *charge* at the start of every function body and of every `loop` body, and a
//!   *length charge* just before every bulk operation (`memory.copy`, `memory.fill`,
//!   `memory.init`, `table.copy`, `table.fill`, `table.init`). A function with a bulk operation
//!   gets one `i32` local appended to its locals for them. Every operator of the module is copied
//!   byte for byte; only the charges and that local are new bytes.
//!
//! A charge of cost `c` is this stack-neutral sequence, which uses no local:
//!
//! ```text
//! global.get $fuel  i64.const c  i64.lt_s
//! if  i32.const 1  global.set $exhausted  unreachable  end
//! global.get $fuel  i64.const c  i64.sub  global.set $fuel
//! ```
//!
//! The comparison is signed and comes before the subtraction: a fuel below `c`, a negative one
//! included, sets the flag and traps, so a host that sets no fuel, or a negative one (a JavaScript
//! `BigInt` of 2^63 or more wraps to one), fails closed, and the subtraction never overflows. The
//! budget a host may give is therefore `0..2^63`. After a charge that passed, the fuel is at least
//! 0, and every call starts with one (its function's).
//!
//! A length charge takes the operation's length `n`, the `i32` on top of the stack, and leaves it
//! there:
//!
//! ```text
//! local.tee $n  global.get $fuel  local.get $n  i64.extend_i32_u  i64.sub  global.set $fuel
//! global.get $fuel  i64.const 0  i64.lt_s
//! if  i32.const 1  global.set $exhausted  unreachable  end
//! ```
//!
//! It runs after a charge that passed, so the fuel it subtracts from is in `0..2^63` and `n` is
//! below 2^32: the difference does not overflow, and it is negative exactly when `n` exceeds the
//! fuel.
//!
//! The module's own code cannot read or write either global: it was validated against its own
//! index space, in which the appended globals do not exist. So the flag is set exactly when a
//! charge stopped the call, immediately before the `unreachable` that ends it, and no outcome of
//! the module can depend on the fuel it was given.
//!
//! # The cost model ([`CostModel::OperatorsAndBulkLengths`])
//!
//! A function's operators (as wasmparser decodes them, each `end` included) are partitioned into
//! *regions*: the body of each `loop`, from the operator after the `loop` to its matching `end`,
//! and the function body. Each operator belongs to the innermost region that contains it; a
//! `loop` operator belongs to the region around it. A region's cost is the number of its
//! operators. Its charge runs each time control enters it: on entry to the function, and on
//! every entry into the loop's body, by falling into it or by a branch to the loop's label.
//!
//! A bulk operation's work is proportional to its length, not bounded by a constant, so it costs,
//! besides its one operator, its length `n` (bytes or table elements), charged just before it
//! runs. `memory.grow` and `table.grow` are not charged by their length: the memory and table
//! caps bound what one call can grow in total, and a refused growth is `Exhausted::Memory`.
//!
//! Every region costs at least 1 (it holds at least its `end`). Within one entry of a region its
//! operators run at most once each, since the only backward transfers of control in the ABI's
//! feature set are branches to a loop's label, which enter that loop's region again, and a call
//! enters the callee's function region. So a call given fuel `F` runs at most `F` operators of
//! the original module, and moves at most `F` bytes or elements in bulk operations, before it
//! returns, traps, or exhausts; every loop iteration and every call is charged. The fuel a call
//! consumes is the sum of the costs of the regions it entered and of the lengths of the bulk
//! operations it ran: it is a function of the module and the request, the same on every host. A
//! region is charged in advance, so one whose code branches past part of it is charged in full.
//! A call exhausts with fuel `F` exactly when the running sum exceeds `F` at some charge, so a
//! call that needs `N` completes under every `F >= N` and exhausts under every `F < N`.
//!
//! The counts are not wasmtime's, which charges each operator as it runs (and bulk operations by
//! length too); this model charges regions in advance, so the budgets of the two hosts are not
//! interchangeable.
//!
//! # The host's protocol
//!
//! For a call sequence (`alloc`, then `evaluate`; or `manifest` at load) on an instance of
//! [`Instrumented::bytes`], a host:
//!
//! 1. sets [`EXHAUSTED_EXPORT`] to 0 and [`FUEL_EXPORT`] to its budget, in `0..2^63`. In
//!    JavaScript the fuel's `value` is a `BigInt` (assigning a `Number` throws a `TypeError`) and
//!    the flag's a `Number`. An instance fresh from instantiation has both at 0, so its fuel must
//!    be set; one budget covers the whole sequence, as the wasmtime provider's does;
//! 2. makes the calls;
//! 3. when a call throws, decides in this order, as the ABI orders the stops:
//!    - the host's cap refused a growth during the sequence: `Exhausted::Memory`, whatever else;
//!    - the flag is set ([`TrapCause::of_flag`]): `Exhausted::Fuel`, a stop. The flag is set only
//!      immediately before the `unreachable` that ends the call, so this needs no error class;
//!    - the engine's call stack overflowed: `Exhausted::Stack`. Telling this from a trap depends
//!      on the engine's error class, which the host establishes per engine: V8 (node 24) throws a
//!      `RangeError` for it and a `WebAssembly.RuntimeError` for a trap;
//!    - any other trap, the flag clear: the module's trap, `Outcome::Failed`.
//!
//! A host that reuses an instance resets the flag and the fuel before each sequence; the ABI's
//! fresh-instance advice is unchanged. The remaining fuel after a sequence that returned is the
//! budget minus the fuel consumed; a host may read it, but no outcome may depend on it.
//!
//! The module's identity ([`ValidatedModule::identity`] in [`Instrumented::validated`]) is the
//! digest of the bytes given to [`instrument`], the stripped module the ABI names. The engine
//! runs the instrumented bytes, so this transformation is part of what a browser result trusts:
//! it is deterministic (the same input gives the same bytes) and preserves the module's behaviour
//! on every call that does not exhaust.
//!
//! # Dependency choice
//!
//! The published instrumenters were considered first (GLOBAL-PRACTICE-1); none covers the
//! contract above, so the transformation is written here on the wasm-tools crates:
//!
//! - **wasmparser 0.263.0** (the workspace's, already used by the validator) decodes the module
//!   and gives every operator's byte offset. Using the validator's parser means the bytes the
//!   validator accepted are the bytes this crate reads.
//! - **wasm-encoder `=0.263.0`** (2026-10-30, the same wasm-tools release, already in the
//!   lockfile through `wat`; its only dependency is `leb128fmt`, `no_std`) encodes the new
//!   sections and the charges. Maintained by the Bytecode Alliance with wasmparser, and builds for
//!   `wasm32-unknown-unknown`. Its `wasmparser` feature (`reencode`) is not used: operators are
//!   copied as bytes, not decoded and re-encoded, so nothing of the module's code is rewritten.
//!
//! Rejected:
//!
//! - **wasm-instrument 0.4.0** (Parity, 2022-11-26, last release): built on parity-wasm 0.45,
//!   whose repository states it is deprecated and unmaintained and whose features include no
//!   reference types, which the ABI's feature set has. Unmaintained, and cannot read every module
//!   the validator accepts.
//! - **finite-wasm 0.6.1** (NEAR, 2026-06-15): its analyses are specified and tested against a
//!   modified reference interpreter, but its README calls its transformation rudimentary, written
//!   for that test suite; the transformation appends imports and calls them at each charge
//!   (against the ABI's no-import rule, and a JavaScript call per charge in the browser); and it
//!   depends on wasmparser 0.228, a second copy of the parser beside the validator's.
//! - **walrus 0.27.3** (rustwasm; 0.28.0 is under two weeks old): a whole-module IR that
//!   rewrites every function through it, with no metering pass of its own (the pass would be
//!   written here anyway), and depends on wasmparser and wasm-encoder 0.245 plus gimli, id-arena,
//!   anyhow and log; heavier for a pass that only inserts bytes.
//! - an engine with built-in fuel inside k-rust-wasm (wasmi, wasmtime with Pulley): D4 runs
//!   modules in the page's own engine, which compiles them; this crate is the route that keeps it.

#[cfg(test)]
mod tests;

use std::fmt;

use k_rust_hook_validate::{Limits, Refusal, ValidatedModule, validate};
use wasm_encoder::Encode;
use wasm_encoder::{
    BlockType, CodeSection, ConstExpr, ExportKind, ExportSection, GlobalSection, GlobalType,
    InstructionSink, Module, RawSection, ValType,
};
use wasmparser::{
    BinaryReaderError, CompositeInnerType, ExternalKind, FunctionBody, Operator, Parser, Payload,
    SectionLimited,
};

/// The export name of the injected fuel global, a mutable `i64`.
pub const FUEL_EXPORT: &str = "k_rust_meter_fuel";

/// The export name of the injected exhausted flag, a mutable `i32`: nonzero when a charge stopped
/// the call.
pub const EXHAUSTED_EXPORT: &str = "k_rust_meter_exhausted";

/// How the instrumentation charges fuel.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub enum CostModel {
    /// Each region (a function body, a `loop` body) charges the number of its operators each time
    /// control enters it, and each bulk operation charges its length before it runs; the crate
    /// documentation, "The cost model", states it.
    OperatorsAndBulkLengths,
}

/// The names under which the instrumented module exports its meter.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MeterExports {
    /// The fuel, a mutable `i64` global: [`FUEL_EXPORT`].
    pub fuel: &'static str,
    /// The exhausted flag, a mutable `i32` global: [`EXHAUSTED_EXPORT`].
    pub exhausted: &'static str,
}

/// An instrumented module.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Instrumented {
    /// The bytes the host instantiates in place of the module's.
    pub bytes: Vec<u8>,
    /// The static check of the original bytes, with their identity: the module's identity is the
    /// digest of the bytes given to [`instrument`], not of [`Instrumented::bytes`].
    pub validated: ValidatedModule,
    /// The meter's export names.
    pub exports: MeterExports,
    /// The cost model the charges follow.
    pub cost_model: CostModel,
    /// The number of charges inserted: one per function body, one per `loop` and one per bulk
    /// operation.
    pub charges: usize,
}

/// What a trap of an instrumented module was, read from its exhausted flag after the trap.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum TrapCause {
    /// A charge found too little fuel: the host reports `Exhausted::Fuel`, a stop.
    Fuel,
    /// The module trapped by itself: the host gives `Outcome::Failed`.
    Module,
}

impl TrapCause {
    /// The cause of a trap whose instance's [`EXHAUSTED_EXPORT`] reads `flag`: any nonzero flag is
    /// the meter's (the injected code writes only 1, and the module cannot write it).
    #[must_use]
    pub const fn of_flag(flag: i32) -> Self {
        if flag == 0 { Self::Module } else { Self::Fuel }
    }
}

/// Why a module was not instrumented.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum MeterError {
    /// The module fails the static check of the hook-module ABI.
    Refused(Refusal),
    /// The module already exports one of the meter's names.
    ExportCollision {
        /// The name: [`FUEL_EXPORT`] or [`EXHAUSTED_EXPORT`].
        name: &'static str,
    },
    /// The parser failed on bytes the validator accepted (a defect of this crate or of the
    /// parser, not of the module).
    Malformed {
        /// wasmparser's message.
        message: String,
        /// The byte offset it gives.
        offset: u64,
    },
    /// The module holds an item outside the ABI's feature set that the validator accepted (a
    /// defect of this crate or of the validator): an operator of another proposal, or an export
    /// of another kind.
    Unsupported {
        /// The item: `operator TryTable`, `export kind FuncExact`, ….
        item: String,
        /// The byte offset of the item.
        offset: u64,
    },
}

impl fmt::Display for MeterError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Refused(refusal) => write!(f, "the module is refused: {refusal}"),
            Self::ExportCollision { name } => write!(
                f,
                "the module already exports {name:?}, a name the fuel meter reserves"
            ),
            Self::Malformed { message, offset } => write!(
                f,
                "the instrumentation could not parse the validated module: {message} (at offset {offset:#x})"
            ),
            Self::Unsupported { item, offset } => write!(
                f,
                "the instrumentation does not support the {item} (at offset {offset:#x}), outside the hook-module ABI's features"
            ),
        }
    }
}

impl std::error::Error for MeterError {}

impl From<BinaryReaderError> for MeterError {
    fn from(error: BinaryReaderError) -> Self {
        Self::Malformed {
            message: error.message().into(),
            offset: error.offset(),
        }
    }
}

/// Checks `bytes` against the hook-module ABI v1 under `limits`, then instruments them with a fuel
/// meter under `cost_model`.
///
/// # Errors
///
/// [`MeterError::Refused`] for a module the static check refuses, [`MeterError::ExportCollision`]
/// for one that exports a meter name; the other variants are defects of this crate.
pub fn instrument(
    bytes: &[u8],
    limits: &Limits,
    cost_model: CostModel,
) -> Result<Instrumented, MeterError> {
    let CostModel::OperatorsAndBulkLengths = cost_model;
    let validated = validate(bytes, limits).map_err(MeterError::Refused)?;
    let mut module = Module::new();
    // With no imports, the module's globals are numbered from 0 in its global section, so the
    // meter's are the next two indices.
    let mut meter: Option<Meter> = None;
    let mut code: Option<(CodeSection, u32)> = None;
    let mut charges = 0;
    // The parameter count of each type, and the type of each function (both by index); with no
    // imports, the function section lists every function and the code section's bodies follow it.
    let mut type_params: Vec<u32> = Vec::new();
    let mut function_types: Vec<u32> = Vec::new();
    let mut function = 0;
    for payload in Parser::new(0).parse_all(bytes) {
        let payload = payload?;
        match &payload {
            Payload::TypeSection(reader) => {
                for group in reader.clone() {
                    for ty in group?.into_types() {
                        type_params.push(match &ty.composite_type.inner {
                            CompositeInnerType::Func(ty) => u32::try_from(ty.params().len())
                                .map_err(|_| MeterError::Malformed {
                                    message: "a function type with too many parameters".into(),
                                    offset: reader.range().start,
                                })?,
                            _ => 0,
                        });
                    }
                }
            }
            Payload::FunctionSection(reader) => {
                for ty in reader.clone() {
                    function_types.push(ty?);
                }
            }
            _ => {}
        }
        match payload {
            Payload::GlobalSection(reader) => {
                let mut section = GlobalSection::new();
                for item in items(bytes, &reader)? {
                    section.raw(item);
                }
                let installed = Meter::at(reader.count());
                Meter::globals(&mut section);
                module.section(&section);
                meter = Some(installed);
            }
            Payload::ExportSection(reader) => {
                let installed = *meter.get_or_insert_with(|| {
                    let installed = Meter::at(0);
                    let mut section = GlobalSection::new();
                    Meter::globals(&mut section);
                    module.section(&section);
                    installed
                });
                let mut section = ExportSection::new();
                for export in reader.into_iter_with_offsets() {
                    let (offset, export) = export?;
                    if let Some(name) = [FUEL_EXPORT, EXHAUSTED_EXPORT]
                        .into_iter()
                        .find(|name| *name == export.name)
                    {
                        return Err(MeterError::ExportCollision { name });
                    }
                    section.export(export.name, export_kind(export.kind, offset)?, export.index);
                }
                section.export(FUEL_EXPORT, ExportKind::Global, installed.fuel);
                section.export(EXHAUSTED_EXPORT, ExportKind::Global, installed.exhausted);
                module.section(&section);
            }
            Payload::CodeSectionStart { count, .. } => {
                if count == 0 {
                    module.section(&CodeSection::new());
                } else {
                    code = Some((CodeSection::new(), count));
                }
            }
            Payload::CodeSectionEntry(body) => {
                // The validator requires the export section, which precedes the code section, so
                // the meter is installed by now; and a code section entry follows its start.
                let (Some(installed), Some((section, left))) = (meter, code.as_mut()) else {
                    return Err(MeterError::Malformed {
                        message: "a function body before the export section".into(),
                        offset: body.range().start,
                    });
                };
                let params = function_types
                    .get(function)
                    .and_then(|&ty| type_params.get(usize::try_from(ty).ok()?))
                    .copied()
                    .ok_or_else(|| MeterError::Malformed {
                        message: "a function body without a function type".into(),
                        offset: body.range().start,
                    })?;
                function += 1;
                charges += instrument_body(bytes, &body, params, installed, section)?;
                *left -= 1;
                if *left == 0 {
                    module.section(section);
                    code = None;
                }
            }
            payload => {
                if let Some((id, range)) = payload.as_section() {
                    module.section(&RawSection {
                        id,
                        data: &bytes[span(range)?],
                    });
                }
            }
        }
    }
    Ok(Instrumented {
        bytes: module.finish(),
        validated,
        exports: MeterExports {
            fuel: FUEL_EXPORT,
            exhausted: EXHAUSTED_EXPORT,
        },
        cost_model,
        charges,
    })
}

/// The indices of the meter's two globals.
#[derive(Clone, Copy)]
struct Meter {
    fuel: u32,
    exhausted: u32,
}

impl Meter {
    /// The meter after a module's `count` globals.
    const fn at(count: u32) -> Self {
        Self {
            fuel: count,
            exhausted: count + 1,
        }
    }

    /// Appends the meter's globals, both mutable and initially 0.
    fn globals(section: &mut GlobalSection) {
        let mutable = |val_type| GlobalType {
            val_type,
            mutable: true,
            shared: false,
        };
        section.global(mutable(ValType::I64), &ConstExpr::i64_const(0));
        section.global(mutable(ValType::I32), &ConstExpr::i32_const(0));
    }

    /// Appends the charge of a region of `cost` operators (crate documentation, "The rewritten
    /// module").
    fn charge(self, cost: i64, sink: &mut Vec<u8>) {
        InstructionSink::new(sink)
            .global_get(self.fuel)
            .i64_const(cost)
            .i64_lt_s()
            .if_(BlockType::Empty)
            .i32_const(1)
            .global_set(self.exhausted)
            .unreachable()
            .end()
            .global_get(self.fuel)
            .i64_const(cost)
            .i64_sub()
            .global_set(self.fuel);
    }

    /// Appends the charge of a bulk operation's length, the `i32` on top of the stack, which it
    /// leaves there; `scratch` is an `i32` local the function does not otherwise use.
    fn charge_length(self, scratch: u32, sink: &mut Vec<u8>) {
        InstructionSink::new(sink)
            .local_tee(scratch)
            .global_get(self.fuel)
            .local_get(scratch)
            .i64_extend_i32_u()
            .i64_sub()
            .global_set(self.fuel)
            .global_get(self.fuel)
            .i64_const(0)
            .i64_lt_s()
            .if_(BlockType::Empty)
            .i32_const(1)
            .global_set(self.exhausted)
            .unreachable()
            .end();
    }
}

/// An insertion into a function body, at the offset of the operator it precedes.
#[derive(Clone, Copy)]
enum Charge {
    /// The charge of a region of this many operators, before the region's first operator.
    Region(i64),
    /// The charge of a bulk operation's length, just before the operation.
    Length,
}

/// A byte offset of the module as an index into its bytes.
fn index(at: u64) -> Result<usize, MeterError> {
    usize::try_from(at).map_err(|_| MeterError::Malformed {
        message: "an offset beyond the address space".into(),
        offset: at,
    })
}

/// A byte range of the module as indices into its bytes.
fn span(range: std::ops::Range<u64>) -> Result<std::ops::Range<usize>, MeterError> {
    Ok(index(range.start)?..index(range.end)?)
}

/// The bytes of each item of a section, in order.
fn items<'a, T>(
    bytes: &'a [u8],
    reader: &SectionLimited<'a, T>,
) -> Result<Vec<&'a [u8]>, MeterError>
where
    T: wasmparser::FromReader<'a>,
{
    let mut starts = Vec::new();
    for item in reader.clone().into_iter_with_offsets() {
        starts.push(index(item?.0)?);
    }
    let end = span(reader.range())?.end;
    let ends = starts.iter().skip(1).copied().chain([end]);
    Ok(starts
        .iter()
        .zip(ends)
        .map(|(&start, end)| &bytes[start..end])
        .collect())
}

fn export_kind(kind: ExternalKind, offset: u64) -> Result<ExportKind, MeterError> {
    match kind {
        ExternalKind::Func => Ok(ExportKind::Func),
        ExternalKind::Table => Ok(ExportKind::Table),
        ExternalKind::Memory => Ok(ExportKind::Memory),
        ExternalKind::Global => Ok(ExportKind::Global),
        ExternalKind::Tag | ExternalKind::FuncExact => Err(MeterError::Unsupported {
            item: format!("export kind {kind:?}"),
            offset,
        }),
    }
}

/// Instruments one function body, of a function with `params` parameters, into `section`;
/// returns the number of charges inserted.
///
/// The first pass finds the regions (crate documentation, "The cost model"), each one's charge
/// going before its first operator with its cost, and the bulk operations. The second copies the
/// body with the charges spliced in at those offsets and, when the body has a bulk operation, one
/// `i32` local appended to its locals for the length charges.
fn instrument_body(
    bytes: &[u8],
    body: &FunctionBody<'_>,
    params: u32,
    meter: Meter,
    section: &mut CodeSection,
) -> Result<usize, MeterError> {
    let range = span(body.range())?;
    let mut locals = body.get_locals_reader()?;
    let groups = locals.get_count();
    let groups_start = index(locals.original_position())?;
    let mut declared = params;
    for _ in 0..groups {
        declared = declared.saturating_add(locals.read()?.0);
    }
    let operators = body.get_operators_reader()?;
    let first = index(operators.original_position())?;
    // The charges, in body order, and where each goes. A region's cost is filled in when it closes.
    let mut charges: Vec<(usize, Charge)> = vec![(first, Charge::Region(0))];
    // The open regions, innermost last, as indices into `charges`.
    let mut open = vec![0];
    // The open blocks, innermost last: whether each is a region (a `loop` or the function).
    let mut frames = vec![true];
    let mut loop_opened = false;
    for operator in operators.into_iter_with_offsets() {
        let (operator, offset) = operator?;
        if loop_opened {
            charges.push((index(offset)?, Charge::Region(0)));
            open.push(charges.len() - 1);
            frames.push(true);
            loop_opened = false;
        }
        let proposal = proposal(&operator);
        if !matches!(
            proposal,
            "mvp" | "sign_extension" | "bulk_memory" | "reference_types"
        ) {
            return Err(MeterError::Unsupported {
                item: format!("operator {operator:?} ({proposal})"),
                offset,
            });
        }
        let innermost = *open.last().ok_or_else(|| MeterError::Malformed {
            message: "an operator after the function's end".into(),
            offset,
        })?;
        if let (_, Charge::Region(cost)) = &mut charges[innermost] {
            *cost += 1;
        }
        match operator {
            Operator::Loop { .. } => loop_opened = true,
            Operator::Block { .. } | Operator::If { .. } => frames.push(false),
            Operator::End => {
                let closes_region = frames.pop() == Some(true);
                if closes_region {
                    open.pop();
                }
            }
            // Their length operand, on top of the stack, is an `i32`: the ABI's memory and tables
            // are 32-bit.
            Operator::MemoryCopy { .. }
            | Operator::MemoryFill { .. }
            | Operator::MemoryInit { .. }
            | Operator::TableCopy { .. }
            | Operator::TableFill { .. }
            | Operator::TableInit { .. } => charges.push((index(offset)?, Charge::Length)),
            _ => {}
        }
    }
    let lengths = charges
        .iter()
        .any(|(_, charge)| matches!(charge, Charge::Length));
    // `charges` is in offset order: each is pushed at its operator, and a region's charge before
    // a length charge at the same operator, its first.
    let mut function = Vec::with_capacity(range.len() + 24 * charges.len());
    let scratch = declared;
    if lengths {
        // The scratch local follows the parameters and the declared locals; the validator's (and
        // the engines') limit on a function's locals counts both.
        if declared >= MAX_FUNCTION_LOCALS {
            return Err(MeterError::Unsupported {
                item: format!("function with {declared} locals, the most a function may have"),
                offset: body.range().start,
            });
        }
        (groups + 1).encode(&mut function);
        function.extend_from_slice(&bytes[groups_start..first]);
        1u32.encode(&mut function);
        ValType::I32.encode(&mut function);
    } else {
        function.extend_from_slice(&bytes[range.start..first]);
    }
    let mut copied = first;
    for &(at, charge) in &charges {
        function.extend_from_slice(&bytes[copied..at]);
        match charge {
            Charge::Region(cost) => meter.charge(cost, &mut function),
            Charge::Length => meter.charge_length(scratch, &mut function),
        }
        copied = at;
    }
    function.extend_from_slice(&bytes[copied..range.end]);
    section.raw(&function);
    Ok(charges.len())
}

/// The most locals (parameters included) a function may have: wasmparser's limit, and the
/// JavaScript API's.
const MAX_FUNCTION_LOCALS: u32 = 50_000;

/// The proposal that introduces `operator`, as wasmparser's operator table names it (`mvp`,
/// `bulk_memory`, `exceptions`, …).
fn proposal(operator: &Operator<'_>) -> &'static str {
    macro_rules! classify {
        ($( @$proposal:ident $op:ident $({ $($arg:ident: $argty:ty),* })? => $visit:ident ($($ann:tt)*))*) => {
            match operator {
                $( Operator::$op { .. } => stringify!($proposal), )*
                _ => "unknown",
            }
        };
    }
    wasmparser::for_each_operator!(classify)
}
