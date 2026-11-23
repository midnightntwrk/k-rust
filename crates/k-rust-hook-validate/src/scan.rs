//! The crate's own pass over a module: the offences that get a diagnostic of their own.
//!
//! wasmparser's validator refuses every one of them too (except an import, a start function, a
//! memory above the cap and a custom section, which are valid WebAssembly), but its errors carry
//! only a message, so this pass finds them first and names them.

use std::collections::BTreeMap;

use wasmparser::{
    BinaryReaderError, BlockType, CompositeInnerType, Encoding, ExternalKind, FunctionBody,
    KnownCustom, Name, Operator, Parser, Payload, ValType,
};

use crate::{FloatSite, Limits, MemoryLimits, PAGE_BYTES, Refusal};

/// What the scan of an unrefused module found.
pub(crate) struct Scan {
    /// The module's one memory, if it defines one.
    pub(crate) memory: Option<MemoryLimits>,
    /// Every export: name, kind, index, and the offset of the export.
    pub(crate) exports: Vec<(String, ExternalKind, u32, u64)>,
    /// The first custom section's name and offset, refused only when nothing else is.
    pub(crate) custom_section: Option<(String, u64)>,
}

pub(crate) fn invalid(error: &BinaryReaderError) -> Refusal {
    Refusal::Invalid {
        message: error.message().into(),
        offset: error.offset(),
    }
}

/// The first offence of the scan, in byte order, or what it found.
///
/// After an offence the scan reads on only for the `name` section, so that a function's name
/// can be attached to a float found in its body; an unparsable section after the offence does
/// not displace it.
pub(crate) fn scan(bytes: &[u8], limits: &Limits) -> Result<Scan, Refusal> {
    let mut found = Scan {
        memory: None,
        exports: Vec::new(),
        custom_section: None,
    };
    let mut offence = None;
    let mut names = BTreeMap::new();
    let mut function = 0;
    for payload in Parser::new(0).parse_all(bytes) {
        let payload = match payload {
            Ok(payload) => payload,
            Err(error) => return Err(offence.unwrap_or_else(|| invalid(&error))),
        };
        if let Payload::CustomSection(reader) = &payload {
            if found.custom_section.is_none() {
                found.custom_section = Some((reader.name().into(), reader.range().start));
            }
            if let KnownCustom::Name(reader) = reader.as_known() {
                function_names(reader, &mut names);
            }
        } else if offence.is_none()
            && let Err(refusal) = check(&payload, limits, &mut found, &mut function)
        {
            offence = Some(refusal);
        }
    }
    match offence {
        None => Ok(found),
        Some(mut refusal) => {
            if let Refusal::Float {
                site: FloatSite::Function { index, name },
                ..
            } = &mut refusal
            {
                name.clone_from(&names.get(index).cloned());
            }
            Err(refusal)
        }
    }
}

/// The function names of a `name` section, best effort: a malformed subsection is skipped, since
/// the names only decorate a diagnostic and the section is refused anyway.
fn function_names(reader: wasmparser::NameSectionReader<'_>, names: &mut BTreeMap<u32, String>) {
    for subsection in reader.into_iter().flatten() {
        if let Name::Function(map) = subsection {
            for naming in map.into_iter().flatten() {
                names.insert(naming.index, naming.name.into());
            }
        }
    }
}

/// The offence of one payload, if any; records memories and exports in `found`.
fn check(
    payload: &Payload<'_>,
    limits: &Limits,
    found: &mut Scan,
    function: &mut u32,
) -> Result<(), Refusal> {
    let invalid = |error: BinaryReaderError| invalid(&error);
    match payload {
        Payload::Version {
            encoding: Encoding::Component,
            range,
            ..
        } => Err(Refusal::Component {
            offset: range.start,
        }),
        Payload::ImportSection(reader) => match reader.clone().into_imports_with_offsets().next() {
            None => Ok(()),
            Some(import) => {
                let (offset, import) = import.map_err(invalid)?;
                Err(Refusal::Import {
                    module: import.module.into(),
                    name: import.name.into(),
                    offset,
                })
            }
        },
        Payload::TypeSection(reader) => {
            let mut index = 0;
            for group in reader.clone() {
                for (offset, ty) in group.map_err(invalid)?.into_types_and_offsets() {
                    if let CompositeInnerType::Func(ty) = &ty.composite_type.inner {
                        let roles = ty
                            .params()
                            .iter()
                            .map(|ty| ("parameter", ty))
                            .chain(ty.results().iter().map(|ty| ("result", ty)));
                        for (role, ty) in roles {
                            if let Some(float) = float(*ty) {
                                return Err(Refusal::Float {
                                    site: FloatSite::Type { index },
                                    construct: format!("{role} of type {float}"),
                                    offset,
                                });
                            }
                        }
                    }
                    index += 1;
                }
            }
            Ok(())
        }
        Payload::GlobalSection(reader) => {
            for (index, global) in (0..).zip(reader.clone().into_iter_with_offsets()) {
                let (offset, global) = global.map_err(invalid)?;
                if let Some(float) = float(global.ty.content_type) {
                    return Err(Refusal::Float {
                        site: FloatSite::Global { index },
                        construct: format!("global of type {float}"),
                        offset,
                    });
                }
            }
            Ok(())
        }
        Payload::MemorySection(reader) => {
            for memory in reader.clone().into_iter_with_offsets() {
                let (offset, memory) = memory.map_err(invalid)?;
                if found.memory.is_some() {
                    return Err(Refusal::MultipleMemories { offset });
                }
                if memory.memory64 {
                    return Err(Refusal::Memory64 { offset });
                }
                if memory.shared {
                    return Err(Refusal::SharedMemory { offset });
                }
                let cap_bytes = limits.memory_cap_bytes;
                let above_cap = |pages: u64| pages.saturating_mul(PAGE_BYTES) > cap_bytes;
                if above_cap(memory.initial) {
                    return Err(Refusal::MemoryMinimumAboveCap {
                        minimum_pages: memory.initial,
                        cap_bytes,
                        offset,
                    });
                }
                if let Some(maximum) = memory.maximum.filter(|&maximum| above_cap(maximum)) {
                    return Err(Refusal::MemoryMaximumAboveCap {
                        maximum_pages: maximum,
                        cap_bytes,
                        offset,
                    });
                }
                found.memory = Some(MemoryLimits {
                    minimum_pages: memory.initial,
                    maximum_pages: memory.maximum,
                });
            }
            Ok(())
        }
        Payload::ExportSection(reader) => {
            for export in reader.clone().into_iter_with_offsets() {
                let (offset, export) = export.map_err(invalid)?;
                found
                    .exports
                    .push((export.name.into(), export.kind, export.index, offset));
            }
            Ok(())
        }
        Payload::StartSection { func, range } => Err(Refusal::Start {
            function: *func,
            offset: range.start,
        }),
        Payload::CodeSectionEntry(body) => {
            // A module that reaches its code section imports nothing (an import is an offence
            // found earlier), so the function index space starts with its own functions.
            let index = *function;
            *function += 1;
            body_float(body)
                .map_err(invalid)?
                .map_or(Ok(()), |(construct, offset)| {
                    Err(Refusal::Float {
                        site: FloatSite::Function { index, name: None },
                        construct,
                        offset,
                    })
                })
        }
        _ => Ok(()),
    }
}

/// The first float construct of a function body: a local, a block type, a typed `select`, or an
/// instruction.
fn body_float(body: &FunctionBody<'_>) -> Result<Option<(String, u64)>, BinaryReaderError> {
    let mut locals = body.get_locals_reader()?;
    for _ in 0..locals.get_count() {
        let offset = locals.original_position();
        let (_, ty) = locals.read()?;
        if let Some(float) = float(ty) {
            return Ok(Some((format!("local of type {float}"), offset)));
        }
    }
    for operator in body.get_operators_reader()?.into_iter_with_offsets() {
        let (operator, offset) = operator?;
        if let Some(construct) = operator_float(&operator) {
            return Ok(Some((construct, offset)));
        }
    }
    Ok(None)
}

fn operator_float(operator: &Operator<'_>) -> Option<String> {
    match operator {
        Operator::Block { blockty } | Operator::Loop { blockty } | Operator::If { blockty } => {
            match blockty {
                BlockType::Type(ty) => float(*ty).map(|float| format!("block type {float}")),
                // A block of a function type is refused at the type.
                BlockType::Empty | BlockType::FuncType(_) => None,
            }
        }
        Operator::TypedSelect { ty } => float(*ty).map(|float| format!("select of type {float}")),
        Operator::TypedSelectMulti { tys } => tys
            .iter()
            .find_map(|ty| float(*ty))
            .map(|float| format!("select of type {float}")),
        _ => float_instruction(operator).map(|name| format!("instruction {name}")),
    }
}

/// The name of `operator` if it is a floating-point instruction: one whose name has `f32` or
/// `f64` in it, which are exactly the instructions that take, produce, load, store or convert a
/// float (`f64.add`, `f32.load`, `i32.trunc_f64_s`, `i64.reinterpret_f64`, `i32.trunc_sat_f32_s`,
/// `f32x4.*`, …). The list is wasmparser's own operator table.
pub(crate) fn float_instruction(operator: &Operator<'_>) -> Option<&'static str> {
    macro_rules! classify {
        ($( @$proposal:ident $op:ident $({ $($arg:ident: $argty:ty),* })? => $visit:ident ($($ann:tt)*))*) => {
            match operator {
                $(
                    Operator::$op { .. } => {
                        const FLOAT: bool = names_a_float(stringify!($visit));
                        if FLOAT { Some(stringify!($op)) } else { None }
                    }
                )*
                _ => None,
            }
        };
    }
    wasmparser::for_each_operator!(classify)
}

/// Whether `name` contains `f32` or `f64`.
const fn names_a_float(name: &str) -> bool {
    let name = name.as_bytes();
    let mut at = 0;
    while at + 3 <= name.len() {
        if name[at] == b'f'
            && ((name[at + 1] == b'3' && name[at + 2] == b'2')
                || (name[at + 1] == b'6' && name[at + 2] == b'4'))
        {
            return true;
        }
        at += 1;
    }
    false
}

/// `f32` or `f64` for a float type.
fn float(ty: ValType) -> Option<&'static str> {
    match ty {
        ValType::F32 => Some("f32"),
        ValType::F64 => Some("f64"),
        ValType::I32 | ValType::I64 | ValType::V128 | ValType::Ref(_) => None,
    }
}

/// A function type written as the ABI document writes it: `(i32, i32) -> i64`, `(i32) -> ()`.
pub(crate) fn signature(params: &[ValType], results: &[ValType]) -> String {
    let list = |types: &[ValType]| {
        types
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(", ")
    };
    match results {
        [result] => format!("({}) -> {result}", list(params)),
        _ => format!("({}) -> ({})", list(params), list(results)),
    }
}

pub(crate) fn kind_name(kind: ExternalKind) -> &'static str {
    match kind {
        ExternalKind::Func => "a function",
        ExternalKind::FuncExact => "an exact function",
        ExternalKind::Table => "a table",
        ExternalKind::Memory => "a memory",
        ExternalKind::Global => "a global",
        ExternalKind::Tag => "a tag",
    }
}
