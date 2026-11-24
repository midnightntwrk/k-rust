//! Declaration classification at the pinned backend, separate from campaign verdicts.

use std::{collections::BTreeMap, fmt, sync::OnceLock};

use k_rust::names::{BuiltinSort, KoreAttribute};
use k_rust::{
    builtin,
    kompile::{CompilationBackend, CompileOptions},
    kore::{
        ast::{Attributes, Sentence},
        parser::parse_definition,
    },
    outer::{LoadOptions, ResolvedSource},
};
use k_rust_backend::{
    builtin::{BuiltinResult, UnsupportedHookReason, evaluate_hook},
    definition::BackendDefinition,
    term::{CollectionMetadata, CollectionSymbols, Sort, SortNode, Symbol},
};
use kink_patch::Baseline;

use crate::{NativeValidator, ValidatedDefinition};

/// Domain of the canonical census document and its payload digest. v2 (kink27 GK-3): the
/// reference adds blockchain-k-plugin's `krypto.md`, so a declaration of one of its hooks with its
/// signature passes rule H where v1 flagged it U, and its eight hooks k-rust leaves unimplemented
/// are checked by rule H instead of listed inert. v3 (KN-1): rule H passes `STRING.token2string`
/// at `(T) -> String` and `STRING.string2token` at `(String) -> T`, `T` an unhooked token sort of
/// the definition, where v2 flagged them H (`natural_token_hook`), and the expectation of an H
/// finding of either hook names that signature beside the reference's.
pub const CENSUS_DOMAIN: &str = "kink/declaration-census/v3";

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
/// A census is natural exactly when it contains no finding.
pub enum CensusVerdict {
    Natural,
    Flagged,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
/// Rules N (sort names), H (signatures), C (roles), and U (unknown hooks).
pub enum CensusClass {
    N,
    H,
    C,
    U,
}

#[derive(Clone, Debug, Eq, PartialEq)]
/// A declaration that fails a census rule, with compiled KORE provenance.
pub struct CensusFinding {
    pub class: CensusClass,
    pub symbol: String,
    pub hook: Option<String>,
    pub arguments: Vec<String>,
    pub result: String,
    pub expected: Option<String>,
    pub source: Option<String>,
    pub location: Option<[u32; 4]>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
/// An unknown hook verified to produce no value at the pinned backend.
pub struct InertDeclaration {
    pub symbol: String,
    pub hook: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
/// Deterministic declaration findings and verified inert hooks.
pub struct DeclarationCensus {
    findings: Vec<CensusFinding>,
    inert: Vec<InertDeclaration>,
}

impl DeclarationCensus {
    pub fn verdict(&self) -> CensusVerdict {
        if self.findings.is_empty() {
            CensusVerdict::Natural
        } else {
            CensusVerdict::Flagged
        }
    }
    pub fn findings(&self) -> &[CensusFinding] {
        &self.findings
    }
    pub fn inert(&self) -> &[InertDeclaration] {
        &self.inert
    }
    pub fn value(&self) -> serde_json::Value {
        serde_json::json!({
            "census": CENSUS_DOMAIN,
            "k_rust": crate::K_RUST_REVISION,
            "verdict": match self.verdict() { CensusVerdict::Natural => "natural", CensusVerdict::Flagged => "flagged" },
            "findings": self.findings.iter().map(|f| serde_json::json!({
                "class": format!("{:?}", f.class), "symbol": f.symbol, "hook": f.hook,
                "declared": {"arguments": f.arguments, "result": f.result},
                "expected": f.expected, "source": f.source, "location": f.location,
            })).collect::<Vec<_>>(),
            "inert": self.inert.iter().map(|i| serde_json::json!({"symbol": i.symbol, "hook": i.hook})).collect::<Vec<_>>(),
        })
    }
    /// The census whose [`Self::value`] is `value`, or `None` when `value` is not exactly the
    /// value of a census of this build: another census domain or k-rust revision, a verdict that
    /// is not its findings', a malformed member, or any member [`Self::value`] would not write.
    /// kink-flow's census memo reads a stored census with it (re-pin L1-4).
    pub fn from_value(value: &serde_json::Value) -> Option<Self> {
        let text = |v: &serde_json::Value| v.as_str().map(str::to_owned);
        let optional = |v: &serde_json::Value| -> Option<Option<String>> {
            if v.is_null() {
                Some(None)
            } else {
                text(v).map(Some)
            }
        };
        let findings = value["findings"]
            .as_array()?
            .iter()
            .map(|f| {
                let location = if f["location"].is_null() {
                    None
                } else {
                    let parts = f["location"]
                        .as_array()?
                        .iter()
                        .map(|n| n.as_u64().and_then(|n| u32::try_from(n).ok()))
                        .collect::<Option<Vec<_>>>()?;
                    Some(<[u32; 4]>::try_from(parts).ok()?)
                };
                Some(CensusFinding {
                    class: match f["class"].as_str()? {
                        "N" => CensusClass::N,
                        "H" => CensusClass::H,
                        "C" => CensusClass::C,
                        "U" => CensusClass::U,
                        _ => return None,
                    },
                    symbol: text(&f["symbol"])?,
                    hook: optional(&f["hook"])?,
                    arguments: f["declared"]["arguments"]
                        .as_array()?
                        .iter()
                        .map(text)
                        .collect::<Option<Vec<_>>>()?,
                    result: text(&f["declared"]["result"])?,
                    expected: optional(&f["expected"])?,
                    source: optional(&f["source"])?,
                    location,
                })
            })
            .collect::<Option<Vec<_>>>()?;
        let inert = value["inert"]
            .as_array()?
            .iter()
            .map(|i| {
                Some(InertDeclaration {
                    symbol: text(&i["symbol"])?,
                    hook: text(&i["hook"])?,
                })
            })
            .collect::<Option<Vec<_>>>()?;
        let census = Self { findings, inert };
        (census.value() == *value).then_some(census)
    }

    pub fn text(&self) -> String {
        kink_patch::canonical_json(&self.value())
    }
    pub fn digest(&self) -> kink_patch::Sha256Digest {
        kink_patch::payload_digest(CENSUS_DOMAIN, self.text().as_bytes())
    }
}

/// Computes declarations only. No campaign verdict path calls this function.
pub fn declaration_census(side: &ValidatedDefinition) -> Result<DeclarationCensus, CensusError> {
    let reference = reference()?;
    let backend = internalize(side)?;
    census_backend(&backend, &declaration_attributes(side)?, reference)
}

fn census_backend(
    backend: &BackendDefinition,
    attributes: &BTreeMap<String, Attributes>,
    reference: &Reference,
) -> Result<DeclarationCensus, CensusError> {
    let mut census = DeclarationCensus {
        findings: Vec::new(),
        inert: Vec::new(),
    };
    for builtin in BuiltinSort::ALL {
        let name = builtin.kore_name();
        if let Some(sort) = backend.sorts().get(name) {
            let canonical = canonical_sort_hook(builtin);
            if sort.hook.as_deref() != canonical {
                let mut finding = CensusFinding {
                    class: CensusClass::N,
                    symbol: name.to_owned(),
                    hook: sort.hook.as_ref().map(ToString::to_string),
                    arguments: Vec::new(),
                    result: name.to_owned(),
                    expected: Some(format!("hook {canonical:?}")),
                    source: None,
                    location: None,
                };
                provenance(&mut finding, attributes.get(name))?;
                census.findings.push(finding);
            }
        }
    }
    for symbol in backend.symbols().values() {
        if let Some(collection) = &symbol.attributes.collection
            && !natural_role(symbol, collection, backend)
        {
            census.findings.push(symbol_finding(
                CensusClass::C,
                symbol,
                Some(role_expectation(collection)),
                attributes,
            )?);
        }
        let Some(hook) = symbol.attributes.hook.as_deref() else {
            continue;
        };
        if let Some(signatures) = reference.hooks.get(hook) {
            if !signatures
                .iter()
                .any(|signature| signature_matches(signature, symbol))
                && !natural_collection_hook(symbol, backend, signatures)
                && !natural_token_hook(symbol, backend)
            {
                let mut expected = signatures
                    .iter()
                    .map(signature_text)
                    .collect::<Vec<_>>()
                    .join(" or ");
                if let Some(at_token_sort) = token_hook_signature(hook) {
                    expected.push_str(", or ");
                    expected.push_str(at_token_sort);
                }
                census.findings.push(symbol_finding(
                    CensusClass::H,
                    symbol,
                    Some(expected),
                    attributes,
                )?);
            }
        } else if crate::exclusion::provided_hook(backend, hook)
            && k_rust_backend::hook_table::default_table()
                .lookup(hook)
                .is_none()
        {
            // A hook a project module serves (the definition's table serves it and the default
            // table does not): it has a value, so it is not inert, and no reference file declares
            // it; the exclusion judges its outcomes (`exclusion::provided_hook`, trust.md). A name
            // the default table serves outside the reference stays a U finding: it is k-rust's
            // own, judged against the pinned reference.
            continue;
        } else if inert_hook(hook) {
            census.inert.push(InertDeclaration {
                symbol: symbol.name.to_string(),
                hook: hook.to_owned(),
            });
        } else {
            census.findings.push(symbol_finding(
                CensusClass::U,
                symbol,
                Some("reference declaration or verified inert hook".to_owned()),
                attributes,
            )?);
        }
    }
    census
        .findings
        .sort_by(|a, b| (&a.symbol, &a.hook).cmp(&(&b.symbol, &b.hook)));
    census
        .inert
        .sort_by(|a, b| (&a.symbol, &a.hook).cmp(&(&b.symbol, &b.hook)));
    Ok(census)
}

fn canonical_sort_hook(sort: BuiltinSort) -> Option<&'static str> {
    match sort {
        BuiltinSort::Int => Some("INT.Int"),
        BuiltinSort::Bool => Some("BOOL.Bool"),
        BuiltinSort::String => Some("STRING.String"),
        BuiltinSort::Bytes => Some("BYTES.Bytes"),
        BuiltinSort::Float => Some("FLOAT.Float"),
        BuiltinSort::Map => Some("MAP.Map"),
        BuiltinSort::List => Some("LIST.List"),
        BuiltinSort::Set => Some("SET.Set"),
        BuiltinSort::K
        | BuiltinSort::KItem
        | BuiltinSort::KConfigVar
        | BuiltinSort::GeneratedTopCell
        | BuiltinSort::GeneratedCounterCell => None,
    }
}

/// A hook absent from the reference (k-rust's builtin files and the pinned `krypto.md`) that
/// k-rust leaves unimplemented and the definition's table does not serve (the caller asks
/// `exclusion::provided_hook` first: `evaluate_hook` here reads the default table only). Only such hooks reach here: a reference hook goes to rule H
/// first, whatever its name, so the constant-folding hooks of k-rust 927b9ce6 (every one a
/// reference hook) need no exclusion here (re-pin L2-1, finding C-07, which removed the dead
/// `FOLDED_HOOKS` clause).
fn inert_hook(hook: &str) -> bool {
    !hook.starts_with("IO.")
        && matches!(
            std::panic::catch_unwind(|| evaluate_hook(hook, &[])),
            Ok(Ok(Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::NotImplemented
            ))))
        )
}

fn sort_text(sort: &Sort) -> String {
    match sort.node() {
        SortNode::Variable(name) => name.to_string(),
        SortNode::Application { name, arguments } if arguments.is_empty() => name.to_string(),
        SortNode::Application { name, arguments } => format!(
            "{}{{{}}}",
            name,
            arguments
                .iter()
                .map(sort_text)
                .collect::<Vec<_>>()
                .join(",")
        ),
    }
}
fn signature_text(symbol: &Symbol) -> String {
    format!(
        "({}) -> {}",
        symbol
            .argument_sorts
            .iter()
            .map(sort_text)
            .collect::<Vec<_>>()
            .join(", "),
        sort_text(&symbol.result_sort)
    )
}
/// The signature rule H admits for one of K's two token conversions beside the reference's, as
/// the finding's expectation states it ([`natural_token_hook`]); `None` for every other hook.
/// The text is read beside the K source, so it holds no word that starts as a KORE name does.
fn token_hook_signature(hook: &str) -> Option<&'static str> {
    match hook {
        "STRING.token2string" => {
            Some("(T) -> SortString at a [token] sort T of the definition with no sort hook")
        }
        "STRING.string2token" => {
            Some("(SortString) -> T at a [token] sort T of the definition with no sort hook")
        }
        _ => None,
    }
}

/// Whether `symbol` is one of K's two token conversions at a token sort of `backend` (KN-1):
/// `STRING.token2string` at `(T) -> String`, or `STRING.string2token` at `(String) -> T`, where
/// `T` is a sort of the definition with a `[token]` declaration (it has domain values) and no
/// sort hook, and is no builtin sort.
///
/// Rule H asks whether K's text states the hook at the symbol's sorts. The reference declares
/// `STRING.token2string` only at `Id` (`Id2String`, domains.md:2295) and `STRING.string2token`
/// only at `Id` and `KVar` (`String2Id`, domains.md:2296, and `String2KVar`), but K's text states
/// them at any token sort: the manual says "The hook `STRING.token2string` allows conversion of
/// any token to a string", of `FooToString(Foo)` at a sort of the user's own, and "Similarly, the
/// hook `STRING.string2Token` allows the inverse" (user_manual.md:620-631), which the catalogue
/// settles as the hooks' reach (kk:t405-hook-attribute, statement (A) and reason (1)). So the
/// value is K's: the token's text as a String, and the token of `T` that a String writes.
///
/// The reach stops at an unhooked, non-builtin token sort. At a builtin or hooked sort (`Int`,
/// `Bytes`, a sort hooked `INT.Int`) a token is a value of that sort's domain, not a text, and
/// kink-native refuses every test state of a definition declaring the hooks there
/// (`bridge::validate_test_initial_state`, TB-02 review 4 F1), and a constructor sort with no
/// `[token]` declaration has no token to convert; each stays rule H's finding. What a run's
/// `String2Token` of a text that names no token of `T` gives is the run's, never the census's:
/// k-rust gives a partial symbol's application `\bottom`, marked `outside-domain` on the run's
/// `implementationChosenValues` list, and leaves a `total` symbol's application unevaluated as
/// a value the definition does not determine (`UnsupportedHookReason::Unspecified`).
fn natural_token_hook(symbol: &Symbol, backend: &BackendDefinition) -> bool {
    let token_sort = |sort: &Sort| {
        matches!(sort.node(), SortNode::Application { name, arguments }
            if arguments.is_empty()
                && !BuiltinSort::ALL.iter().any(|builtin| sort.is_builtin(*builtin))
                && backend
                    .sorts()
                    .get(name)
                    .is_some_and(|info| info.hook.is_none() && info.has_domain_values))
    };
    let string = |sort: &Sort| sort.is_builtin(BuiltinSort::String);
    match (
        symbol.attributes.hook.as_deref(),
        symbol.argument_sorts.as_slice(),
    ) {
        (Some("STRING.token2string"), [argument]) => {
            token_sort(argument) && string(&symbol.result_sort)
        }
        (Some("STRING.string2token"), [argument]) => {
            string(argument) && token_sort(&symbol.result_sort)
        }
        _ => false,
    }
}

fn signature_matches(reference: &Symbol, symbol: &Symbol) -> bool {
    if reference.argument_sorts.len() != symbol.argument_sorts.len() {
        return false;
    }
    let mut bindings = BTreeMap::new();
    reference
        .argument_sorts
        .iter()
        .zip(&symbol.argument_sorts)
        .chain(std::iter::once((
            &reference.result_sort,
            &symbol.result_sort,
        )))
        .all(|(formal, actual)| {
            match_sort(formal, actual, &reference.sort_variables, &mut bindings)
        })
}
fn match_sort(
    formal: &Sort,
    actual: &Sort,
    variables: &[k_rust_backend::term::Name],
    bindings: &mut BTreeMap<String, Sort>,
) -> bool {
    match (formal.node(), actual.node()) {
        (SortNode::Variable(name), _) if variables.contains(name) => {
            match bindings.get(name.as_ref()) {
                Some(previous) => previous == actual,
                None => {
                    bindings.insert(name.to_string(), *actual);
                    true
                }
            }
        }
        (
            SortNode::Application { name, arguments },
            SortNode::Application {
                name: actual_name,
                arguments: actual_arguments,
            },
        ) => {
            name == actual_name
                && arguments.len() == actual_arguments.len()
                && arguments
                    .iter()
                    .zip(actual_arguments)
                    .all(|(f, a)| match_sort(f, a, variables, bindings))
        }
        _ => formal == actual,
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RolePosition {
    Collection,
    Key,
    Value,
    Element,
    Bool,
}
use RolePosition::{Bool, Collection, Element, Key, Value};

/// Which symbols may carry a C-H hook over a non-standard collection sort C.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RoleCarrier {
    /// Only C's own metadata symbol of this role: `Term::application` canonicalizes exactly
    /// that symbol into a C collection, while any other symbol with the hook is evaluated by
    /// the builtin, which builds K's standard List/Map/Set value whatever its declared sort
    /// (kb/builtin/list.rs `element`/`unit`, map.rs, set.rs; CS-01 review 1, VI-T13 V6).
    Unit,
    Element,
    Concat,
    /// Any symbol: the hook's value is a Bool, not a collection.
    AnySymbol,
}

/// Closed C-H table: positions are taken from the corresponding domains.md declarations.
const COLLECTION_ROLE_POSITIONS: &[(&str, &[RolePosition], RolePosition, RoleCarrier)] = &[
    (
        "MAP.concat",
        &[Collection, Collection],
        Collection,
        RoleCarrier::Concat,
    ),
    ("MAP.unit", &[], Collection, RoleCarrier::Unit),
    (
        "MAP.element",
        &[Key, Value],
        Collection,
        RoleCarrier::Element,
    ),
    (
        "MAP.in_keys",
        &[Key, Collection],
        Bool,
        RoleCarrier::AnySymbol,
    ),
    (
        "SET.concat",
        &[Collection, Collection],
        Collection,
        RoleCarrier::Concat,
    ),
    ("SET.unit", &[], Collection, RoleCarrier::Unit),
    ("SET.element", &[Element], Collection, RoleCarrier::Element),
    (
        "LIST.concat",
        &[Collection, Collection],
        Collection,
        RoleCarrier::Concat,
    ),
    ("LIST.unit", &[], Collection, RoleCarrier::Unit),
    ("LIST.element", &[Element], Collection, RoleCarrier::Element),
];

struct CollectionRoles<'a> {
    namespace: &'static str,
    sort: &'a str,
    symbols: &'a CollectionSymbols,
    key: Option<&'a Sort>,
    value: Option<&'a Sort>,
    element: Option<&'a Sort>,
}
fn collection_roles(metadata: &CollectionMetadata) -> CollectionRoles<'_> {
    match metadata {
        CollectionMetadata::Map(d) => CollectionRoles {
            namespace: "MAP",
            sort: &d.map_sort,
            symbols: &d.symbols,
            key: Some(&d.key_sort),
            value: Some(&d.value_sort),
            element: None,
        },
        CollectionMetadata::List(d) => CollectionRoles {
            namespace: "LIST",
            sort: &d.list_sort,
            symbols: &d.symbols,
            key: None,
            value: None,
            element: Some(&d.element_sort),
        },
        CollectionMetadata::Set(d) => CollectionRoles {
            namespace: "SET",
            sort: &d.list_sort,
            symbols: &d.symbols,
            key: None,
            value: None,
            element: Some(&d.element_sort),
        },
    }
}
fn role_sort(position: RolePosition, roles: &CollectionRoles<'_>) -> Option<Sort> {
    match position {
        Collection => Some(Sort::simple(roles.sort)),
        Key => roles.key.cloned(),
        Value => roles.value.cloned(),
        Element => roles.element.cloned(),
        Bool => Some(Sort::simple("SortBool")),
    }
}
fn role_signature(
    symbol: &Symbol,
    positions: &[RolePosition],
    result: RolePosition,
    roles: &CollectionRoles<'_>,
) -> bool {
    symbol.sort_variables.is_empty()
        && symbol.argument_sorts.len() == positions.len()
        && symbol
            .argument_sorts
            .iter()
            .zip(positions)
            .all(|(sort, p)| role_sort(*p, roles).as_ref() == Some(sort))
        && role_sort(result, roles).as_ref() == Some(&symbol.result_sort)
}
fn natural_role(
    symbol: &Symbol,
    metadata: &CollectionMetadata,
    backend: &BackendDefinition,
) -> bool {
    let roles = collection_roles(metadata);
    let role = if symbol.name == roles.symbols.unit {
        "unit"
    } else if symbol.name == roles.symbols.element {
        "element"
    } else if symbol.name == roles.symbols.concat {
        "concat"
    } else {
        return false;
    };
    let hook = format!("{}.{role}", roles.namespace);
    symbol.attributes.hook.as_deref() == Some(hook.as_str())
        && backend.sorts().get(roles.sort).is_some_and(|s| {
            s.hook.as_deref()
                == Some(
                    format!(
                        "{}.{}",
                        roles.namespace,
                        match roles.namespace {
                            "MAP" => "Map",
                            "LIST" => "List",
                            _ => "Set",
                        }
                    )
                    .as_str(),
                )
        })
        && COLLECTION_ROLE_POSITIONS
            .iter()
            .any(|(h, args, result, _)| *h == hook && role_signature(symbol, args, *result, &roles))
}
/// Whether `symbol` is a natural collection role (rules C and C-H): its
/// own metadata's unit, element or concat, with the namespace's role hook, over a sort with the
/// namespace's sort hook, at the role's signature.
pub(crate) fn natural_collection_symbol(symbol: &Symbol, backend: &BackendDefinition) -> bool {
    symbol
        .attributes
        .collection
        .as_ref()
        .is_some_and(|metadata| natural_role(symbol, metadata, backend))
}
fn natural_collection_hook(
    symbol: &Symbol,
    backend: &BackendDefinition,
    signatures: &[Symbol],
) -> bool {
    let Some(hook) = symbol.attributes.hook.as_deref() else {
        return false;
    };
    let Some((_, positions, result, carrier)) = COLLECTION_ROLE_POSITIONS
        .iter()
        .find(|(h, _, _, _)| *h == hook)
    else {
        return false;
    };
    // A collection-building role is natural only on the symbol whose own metadata names it
    // for that role; every other metadata, and every symbol without metadata, is a finding.
    let candidates: Vec<&CollectionMetadata> = match carrier {
        RoleCarrier::AnySymbol => backend
            .symbols()
            .values()
            .filter_map(|s| s.attributes.collection.as_ref())
            .collect(),
        RoleCarrier::Unit | RoleCarrier::Element | RoleCarrier::Concat => {
            symbol.attributes.collection.iter().collect()
        }
    };
    candidates.into_iter().any(|metadata| {
        let roles = collection_roles(metadata);
        let carrier_matches = match carrier {
            RoleCarrier::Unit => symbol.name == roles.symbols.unit,
            RoleCarrier::Element => symbol.name == roles.symbols.element,
            RoleCarrier::Concat => symbol.name == roles.symbols.concat,
            RoleCarrier::AnySymbol => true,
        };
        let standard = match roles.namespace {
            "MAP" => "SortMap",
            "LIST" => "SortList",
            _ => "SortSet",
        };
        carrier_matches
            && roles.sort != standard
            && hook.starts_with(&format!("{}.", roles.namespace))
            && [
                &roles.symbols.unit,
                &roles.symbols.element,
                &roles.symbols.concat,
            ]
            .iter()
            .all(|n| {
                backend
                    .symbols()
                    .get(*n)
                    .is_some_and(|s| natural_role(s, metadata, backend))
            })
            && role_signature(symbol, positions, *result, &roles)
            // Require the closed table itself to agree with a standard prelude signature.
            && signatures.iter().any(|s| {
                let kitem = Sort::simple("SortKItem");
                let standard_roles = CollectionRoles {
                    sort: standard,
                    key: Some(&kitem),
                    value: Some(&kitem),
                    element: Some(&kitem),
                    ..roles
                };
                role_signature(s, positions, *result, &standard_roles)
            })
    })
}
fn role_expectation(metadata: &CollectionMetadata) -> String {
    let roles = collection_roles(metadata);
    format!(
        "{} roles with result {}, unit (), element metadata sorts, concat ({}, {})",
        roles.namespace, roles.sort, roles.sort, roles.sort
    )
}

fn symbol_finding(
    class: CensusClass,
    symbol: &Symbol,
    expected: Option<String>,
    attributes: &BTreeMap<String, Attributes>,
) -> Result<CensusFinding, CensusError> {
    let mut finding = CensusFinding {
        class,
        symbol: symbol.name.to_string(),
        hook: symbol.attributes.hook.as_ref().map(ToString::to_string),
        arguments: symbol.argument_sorts.iter().map(sort_text).collect(),
        result: sort_text(&symbol.result_sort),
        expected,
        source: None,
        location: None,
    };
    provenance(&mut finding, attributes.get(symbol.name.as_ref()))?;
    Ok(finding)
}
fn provenance(
    finding: &mut CensusFinding,
    attributes: Option<&Attributes>,
) -> Result<(), CensusError> {
    let Some(attributes) = attributes else {
        return Ok(());
    };
    finding.source = attributes
        .string(KoreAttribute::Source)
        .map_err(|e| CensusError::Backend(format!("{e:?}")))?
        .map(str::to_owned);
    if finding.source.as_deref().is_some_and(|s| {
        std::path::Path::new(
            s.strip_prefix("Source(")
                .and_then(|s| s.strip_suffix(')'))
                .unwrap_or(s),
        )
        .is_absolute()
    }) {
        return Err(CensusError::Backend(
            "absolute declaration source".to_owned(),
        ));
    }
    if let Some(location) = attributes
        .string(KoreAttribute::Location)
        .map_err(|e| CensusError::Backend(format!("{e:?}")))?
    {
        let values: Vec<u32> = location
            .strip_prefix("Location(")
            .and_then(|s| s.strip_suffix(')'))
            .unwrap_or(location)
            .split(',')
            .map(|s| s.trim().parse::<u32>())
            .collect::<Result<_, _>>()
            .map_err(|e| CensusError::Backend(e.to_string()))?;
        finding.location = Some(
            values
                .try_into()
                .map_err(|_| CensusError::Backend("location needs four coordinates".to_owned()))?,
        );
    }
    Ok(())
}

#[derive(Clone, Debug, Eq, PartialEq)]
/// Infrastructure failure; it never yields a natural census.
pub enum CensusError {
    Reference(String),
    Backend(String),
}

impl fmt::Display for CensusError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Reference(detail) => write!(f, "census reference: {detail}"),
            Self::Backend(detail) => write!(f, "census backend: {detail}"),
        }
    }
}
impl std::error::Error for CensusError {}

/// Every file of the pinned embedded builtin directory.
pub const REFERENCE_FILES: [&str; 9] = [
    "kast.md",
    "prelude.md",
    "domains.md",
    "ffi.md",
    "json.md",
    "rat.md",
    "substitution.md",
    "timer.md",
    "unification.k",
];

/// blockchain-k-plugin's `plugin/krypto.md` at 651a2db5afc1789c89553f9113c1afa39e391e35 (KEVM
/// 5dd05ea's plugin), copied unchanged under its NCSA licence (`reference/LICENSE-blockchain-k-plugin.txt`):
/// the text that documents the `KRYPTO` hooks by name. A hook attribute binds a symbol to the
/// operation its name documents, so the census reads this text as the reference for every
/// declaration of these hooks, whatever file or symbol declares them (rule H checks the sorts).
///
/// What admission establishes, and what it does not:
/// - Rule H compares sorts by name. A builtin sort's name is backed by its sort hook (rule N);
///   the point sorts `G1Point` and `G2Point` are not builtin, so any sort a definition names
///   `G1Point` passes, whatever its constructors or sort hook. The BN128 hooks' value on such a
///   sort is k-rust's reading, not this text's: the point constructor is the definition's only
///   constructor of result sort `G1Point` with two `Int` arguments (`G2Point`: four `Int`s),
///   `docs/compatibility.md` "Cryptographic hooks".
/// - A hook of this text declared with other sorts is rule H's finding, also where k-rust has no
///   evaluator for it (`KRYPTO.sha512`): a hook is inert only when the reference does not
///   declare it.
/// - Admission is not a verdict. Whether a comparison through these hooks counts is the
///   exclusions' question: since rtb2 RTB2-1 the hooks k-rust evaluates are no census hooks
///   (`exclusion::K_RUST_CRYPTO_CONTRACT_HOOKS`; until then they were
///   `exclusion::UNDOCUMENTED_EVALUATED_HOOKS`, and every kill and every `no` of a definition that
///   declared one was `implementation-chosen-hook`), and a run that reads a value k-rust's crypto
///   contract leaves open (`outside-domain`: an ECDSA failure value, a BN128 `\bottom` off the
///   points) is excluded by its `implementationChosenValues` list. So a kill, a `no` and a `hit`
///   through these hooks rest on k-rust's evaluation as its contract states it (compatibility.md
///   "Cryptographic hooks": the named hash functions, lowercase hex, alt_bn128, the point
///   constructor by signature). That contract names this revision; kink-native's test
///   `the_krypto_reference_is_k_rusts_crypto_contract` pins the passages.
pub const KRYPTO_REFERENCE_FILE: &str = "krypto.md";
pub const KRYPTO_REFERENCE_TEXT: &str = include_str!("../reference/krypto.md");
pub const KRYPTO_REFERENCE_SHA256: &str =
    "cca4e2eb6767cbab9829bdcdfa0488c643caba511a66657ba35218881bb6c9e3";

/// The source the census reference resolves `required` to: the pinned `krypto.md`, or the
/// k-rust builtin file of that name.
pub fn reference_source(required: &str) -> Option<ResolvedSource> {
    if required == KRYPTO_REFERENCE_FILE {
        return Some(ResolvedSource::new(
            "kink-reference://krypto.md",
            KRYPTO_REFERENCE_TEXT,
        ));
    }
    builtin::embedded(required)
}

struct Reference {
    side: ValidatedDefinition,
    hooks: BTreeMap<String, Vec<Symbol>>,
}

fn load_options() -> LoadOptions {
    LoadOptions {
        implicit_sources: vec![
            builtin::embedded("kast.md").expect("embedded kast"),
            builtin::embedded("prelude.md").expect("embedded prelude"),
        ],
        excluded_module_attributes: vec![
            CompilationBackend::Rust
                .excluded_module_attribute()
                .to_owned(),
        ],
        ..LoadOptions::default()
    }
}

fn load_reference_source(text: String) -> Result<Baseline, String> {
    let mut resolver = |_: &str, required: &str| {
        reference_source(required).ok_or_else(|| format!("{required} is not a reference text"))
    };
    Baseline::load(
        ResolvedSource::new("census-reference.k", text),
        "CENSUS-REFERENCE",
        None,
        &mut resolver,
        &load_options(),
    )
    .map_err(|error| error.to_string())
}

fn reference_text(files: &[String], modules: &[String]) -> String {
    let mut text = String::new();
    for file in files {
        text.push_str(&format!("requires \"{file}\"\n"));
    }
    text.push_str("module CENSUS-REFERENCE\n");
    for module in modules {
        text.push_str(&format!("  imports {module}\n"));
    }
    text.push_str("endmodule\n");
    text
}

/// Modules that fail a standalone default compilation at k-rust 501f18b9 (re-measured by the
/// re-pin, finding E-16: at 927b9ce6 KAST, KSEQ, KSEQ-SYMBOLIC, K, K-TERM,
/// ID-SYNTAX-PROGRAM-PARSING and KVAR-SYNTAX-PROGRAM-PARSING failed too; at 501f18b9 they compile
/// alone and are reference census inputs). DEFAULT-LAYOUT failed too until k-rust 49b42e2ee, which
/// gives a `#Layout` production no generated symbol where it gave each of the module's three the
/// one label `_MOD_#Layout` (DuplicateKLabel); it compiles alone since and is a reference census
/// input, declaring no hooked symbol, so no hook's reference signatures change.
/// The census tests also check that none declares a hooked symbol.
pub const EXCLUDED_REFERENCE_MODULES: &[&str] = &["KCELLS", "RULE-CELLS", "CONFIG-CELLS"];

fn build_reference() -> Result<Reference, CensusError> {
    let files: Vec<String> = REFERENCE_FILES
        .iter()
        .chain([&KRYPTO_REFERENCE_FILE])
        .map(|f| (*f).to_owned())
        .collect();
    let mut modules = Vec::new();
    for file in &files {
        let source = reference_source(file)
            .ok_or_else(|| CensusError::Reference(format!("missing {file}")))?;
        let code = if file.ends_with(".md") {
            k_rust::outer::extract_fenced_k_code(&source.text, "k")
                .map_err(|e| CensusError::Reference(e.to_string()))?
        } else {
            source.text.clone()
        };
        let parsed = k_rust::outer::parse(source.source, &code)
            .map_err(|e| CensusError::Reference(e.to_string()))?;
        modules.extend(
            parsed
                .modules
                .into_iter()
                .filter(|m| {
                    !m.attributes
                        .iter()
                        .any(|a| a.key == CompilationBackend::Rust.excluded_module_attribute())
                        && !EXCLUDED_REFERENCE_MODULES.contains(&m.name.as_str())
                })
                .map(|m| m.name),
        );
    }
    modules.sort();
    modules.dedup();
    let loaded =
        load_reference_source(reference_text(&files, &modules)).map_err(CensusError::Reference)?;
    let side = NativeValidator::bind(loaded, CompileOptions::default())
        .compile_baseline()
        .map_err(|e| CensusError::Reference(e.to_string()))?;
    let backend = internalize(&side).map_err(|e| CensusError::Reference(e.to_string()))?;
    let mut hooks: BTreeMap<String, Vec<Symbol>> = BTreeMap::new();
    for symbol in backend.symbols().values() {
        if let Some(hook) = &symbol.attributes.hook {
            hooks
                .entry(hook.to_string())
                .or_default()
                .push((**symbol).clone());
        }
    }
    // Multiple declarations of one hook must yield the same expected-signature text
    // regardless of the backend symbol map's iteration order.
    for signatures in hooks.values_mut() {
        signatures.sort_by_cached_key(signature_text);
    }
    Ok(Reference { side, hooks })
}

/// The pinned reference compiled once per process; available for census audits.
pub fn reference_prelude() -> Result<&'static ValidatedDefinition, CensusError> {
    reference().map(|reference| &reference.side)
}

fn reference() -> Result<&'static Reference, CensusError> {
    static REFERENCE: OnceLock<Result<Reference, CensusError>> = OnceLock::new();
    REFERENCE
        .get_or_init(build_reference)
        .as_ref()
        .map_err(Clone::clone)
}

/// Internalizes the compiled execution definition with kompile's encoded module identity, with
/// the side's hook table (`ValidatedDefinition::internalize_for_source_execution`: the default
/// table followed by the side's hook modules), so a hook a module serves is provided here as in
/// every run. Census audits use this same path for standalone reference modules.
pub fn internalize(side: &ValidatedDefinition) -> Result<BackendDefinition, CensusError> {
    let parsed = parse_definition(&side.artifacts().definition_kore)
        .map_err(|e| CensusError::Backend(e.to_string()))?;
    side.internalize_for_source_execution(&parsed)
        .map_err(CensusError::Backend)
}

// Retain the compiled declaration attributes for finding provenance.
fn declaration_attributes(
    side: &ValidatedDefinition,
) -> Result<BTreeMap<String, Attributes>, CensusError> {
    let parsed = parse_definition(&side.artifacts().definition_kore)
        .map_err(|e| CensusError::Backend(e.to_string()))?;
    let mut declarations = BTreeMap::new();
    for module in parsed.modules {
        for sentence in module.sentences {
            match sentence {
                Sentence::SortDeclaration {
                    name, attributes, ..
                } => {
                    declarations.insert(name, attributes);
                }
                Sentence::SymbolDeclaration {
                    symbol, attributes, ..
                } => {
                    declarations.insert(symbol.name, attributes);
                }
                _ => {}
            }
        }
    }
    Ok(declarations)
}
