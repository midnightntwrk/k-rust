//! What a definition states about the totality of each of its functions, and the list of the
//! totalities it takes on the author's word.
//!
//! A function declared `total` is stated to have a value at every argument, and every reader of
//! the definition uses that statement: a prover asks no definedness of an application of the
//! function, and a solver is told the application is some value of its sort.
//! How far the statement was established differs from function to function, and the emitted K
//! does not say: `[function, total]` is the same text in each case.
//! [`Totality`] is that missing fact, read from the production the Definition IR holds:
//!
//! - `checked`: the function is declared `total` and the definition's equations define it.
//!   The definition was compiled, so each of its equations' results was shown to have a value
//!   wherever the equation applies (`krs::analysis::total-without-value` otherwise).
//!   The check takes each function a result applies at its own declaration and does not judge
//!   recursion, so `checked` is totality given the callees' declarations and termination.
//!   A function with no equation is `checked` too: no equation contradicts the declaration, and
//!   each application has a value the definition does not name;
//! - `assumed`: the function is declared `total, assumed = "reason"`.
//!   Its equations' results were not judged, and its totality is a premise of everything that
//!   uses it;
//! - `hooked`: the function is declared `total` and a hook or an SMT hook defines it, so its
//!   totality is a statement about the operation the hook names, which KRS does not check here;
//! - `partial`: the function is not declared `total`, and an application of it may have no value.
//!
//! [`assumed_totals`] lists the `assumed` functions of a definition, which are its unchecked
//! premises of this kind.
//! The list is of the definition, not of one proof: it names every such premise the definition
//! holds, whichever of them a given proof uses.
//!
//! `symbols.json` carries the same fact on each function's row ([`crate::SymbolMapEntry::totality`]),
//! so the list and the rows are two readings of one attribute of the production and cannot
//! disagree.

use krs_ir::ProductionAttribute;
use krs_ir_levels::{DefinitionIr, DefinitionSentence, ProductionSentence};
use serde::{Deserialize, Serialize};

/// What a definition states about the totality of one function (the module documentation).
///
/// Its JSON is an object whose `state` is the variant's name in lower case; `assumed` carries
/// the `reason` as written.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(tag = "state", rename_all = "snake_case", deny_unknown_fields)]
pub enum Totality {
    /// Declared `total` and defined by the definition's equations, whose results were checked.
    Checked,
    /// Declared `total, assumed = ".."`: total on the author's word, and not checked.
    Assumed {
        /// Why the function is total, as written.
        reason: String,
    },
    /// Declared `total` and defined by a hook or an SMT hook, which KRS does not check here.
    Hooked,
    /// Not declared `total`.
    Partial,
}

impl Totality {
    /// The totality `production` states, or `None` where it is no function.
    #[must_use]
    pub fn of(production: &ProductionSentence) -> Option<Self> {
        let attributes = production.attributes();
        let has = |test: fn(&krs_ir_levels::DefinitionProductionAttribute) -> bool| {
            attributes.iter().any(test)
        };
        if !has(|attribute| matches!(attribute, ProductionAttribute::Function { .. })) {
            return None;
        }
        if !has(|attribute| matches!(attribute, ProductionAttribute::Total { .. })) {
            return Some(Self::Partial);
        }
        if let Some(reason) = attributes.iter().find_map(|attribute| match attribute {
            ProductionAttribute::Assumed { reason, .. } => Some(reason),
            _ => None,
        }) {
            return Some(Self::Assumed {
                reason: reason.clone(),
            });
        }
        // The same three attributes exclude a function from the check of its equations' results
        // (`crate::coverage::checked`): nothing in the definition defines such a function.
        Some(
            if has(|attribute| {
                matches!(
                    attribute,
                    ProductionAttribute::Hook { .. }
                        | ProductionAttribute::TokenHook { .. }
                        | ProductionAttribute::RawHook { .. }
                        | ProductionAttribute::ProjectHook { .. }
                        | ProductionAttribute::SmtHook { .. }
                )
            }) {
                Self::Hooked
            } else {
                Self::Checked
            },
        )
    }

    /// The state's name, as `symbols.json` writes it.
    #[must_use]
    pub const fn state(&self) -> &'static str {
        match self {
            Self::Checked => "checked",
            Self::Assumed { .. } => "assumed",
            Self::Hooked => "hooked",
            Self::Partial => "partial",
        }
    }
}

/// One function whose totality a definition takes on the author's word.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AssumedTotal {
    /// The function's item path as a KRS document names it: `crate`, or the crate name of
    /// another package's library, then the modules and the item (`crate::memory::At9`).
    pub item: String,
    /// The Cargo name of the package that declares the function.
    pub package: String,
    /// The modules below the package's root that hold the function.
    pub module: Vec<String>,
    /// The function's name; a variant's is qualified by its enum (`Reads::At9`).
    pub name: String,
    /// The Definition IR identity of the function's production, which is the `identity` of its
    /// row in `symbols.json`.
    pub production: String,
    /// The function's K symbol.
    pub label: String,
    /// Why the function is total, as written.
    pub reason: String,
    /// The package-relative file and the byte range in it of the function's name in its
    /// declaration, which is the authored range of its production, where the definition records
    /// one.
    pub origin: Option<(String, u32, u32)>,
    /// Whether the function is reachable from the active definition's executable roots (program
    /// syntax, configuration initializers/defaults, rewrite rules, desugars, aliases, contexts,
    /// and declared ends; conservatively `true` when the definition contains `k::raw_k!`).
    pub reachable: bool,
    /// Exact authored source range of the production's declaration (with verified `PackageId` and
    /// content digest), when recorded.
    source_range: Option<krs_ir::SourceRange>,
}

impl AssumedTotal {
    /// Returns the exact authored [`krs_ir::SourceRange`] of this function's declaration, when
    /// recorded, for digest-verified line lookup.
    #[must_use]
    pub const fn source_range(&self) -> Option<&krs_ir::SourceRange> {
        self.source_range.as_ref()
    }
}

/// One function explicitly marked `#[k::function(total, ..., underspecified = "reason")]` in a
/// definition: a declared equation-coverage gap, kept distinct from [`AssumedTotal`] (an
/// unchecked totality trust boundary).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnderspecifiedFunction {
    /// The function's item path (`crate::...` or `<crate>::...`).
    pub item: String,
    /// The Cargo name of the package that declares the function.
    pub package: String,
    /// The modules below the package's root that hold the function.
    pub module: Vec<String>,
    /// The function's name.
    pub name: String,
    /// The Definition IR identity of the function's production (`symbols.json` `identity`).
    pub production: String,
    /// The function's K symbol.
    pub label: String,
    /// Why the function is intentionally underspecified, as written.
    pub reason: String,
    /// The package-relative file and byte range of the function's declaration, when recorded.
    pub origin: Option<(String, u32, u32)>,
    /// Whether the function is reachable from the active definition's executable roots.
    pub reachable: bool,
    /// Exact authored source range of the production's declaration, when recorded.
    source_range: Option<krs_ir::SourceRange>,
}

impl UnderspecifiedFunction {
    /// Returns the exact authored [`krs_ir::SourceRange`] of this function's declaration, when
    /// recorded, for digest-verified line lookup.
    #[must_use]
    pub const fn source_range(&self) -> Option<&krs_ir::SourceRange> {
        self.source_range.as_ref()
    }
}

/// Returns the `underspecified = "reason"` string of `production`, or `None` when it is not an
/// underspecified total function (`ir_validation` permits `underspecified` only on `total`
/// functions).
#[must_use]
pub fn underspecified_reason(production: &ProductionSentence) -> Option<&str> {
    let attributes = production.attributes();
    let is_total_function = attributes
        .iter()
        .any(|attribute| matches!(attribute, ProductionAttribute::Function { .. }))
        && attributes
            .iter()
            .any(|attribute| matches!(attribute, ProductionAttribute::Total { .. }));
    if !is_total_function {
        return None;
    }
    attributes.iter().find_map(|attribute| match attribute {
        ProductionAttribute::Underspecified { reason, .. } => Some(reason.as_str()),
        _ => None,
    })
}

/// The functions whose totality `definition` takes on the author's word, ordered by declaring
/// package, module, name and production identity.
#[must_use]
pub fn assumed_totals(definition: &DefinitionIr) -> Vec<AssumedTotal> {
    let reachable = crate::emit::reachable_symbols(definition, true);
    let mut assumed = definition
        .modules()
        .iter()
        .flat_map(krs_ir_levels::DefinitionModule::sentences)
        .filter_map(|sentence| {
            let DefinitionSentence::Production(production) = sentence else {
                return None;
            };
            let Some(Totality::Assumed { reason }) = Totality::of(production) else {
                return None;
            };
            // `assumed` is written on an authored function, whose production names its item.
            let item = sentence.item()?;
            let name = crate::coverage::display_name(item);
            let root = if item.package().k_namespace() == definition.main_module().as_str() {
                "crate".to_owned()
            } else {
                definition.crate_name(item.package())
            };
            let is_reachable = reachable
                .as_ref()
                .is_none_or(|symbols| symbols.contains(production.symbol().id()));
            let source_range = production.origin().origin().exact_authored_range();
            let origin = source_range.as_ref().map(|range| {
                (
                    range.file.package_relative_path().to_owned(),
                    range.start_byte,
                    range.end_byte,
                )
            });
            Some(AssumedTotal {
                item: std::iter::once(root)
                    .chain(item.module_path().iter().cloned())
                    .chain([name.clone()])
                    .collect::<Vec<_>>()
                    .join("::"),
                package: item.package().cargo_name().to_owned(),
                module: item.module_path().to_vec(),
                name,
                production: production.symbol().id().as_str().to_owned(),
                label: production.symbol().emitted_name().to_owned(),
                reason,
                origin,
                reachable: is_reachable,
                source_range,
            })
        })
        .collect::<Vec<_>>();
    assumed.sort_by(|left, right| {
        (&left.package, &left.module, &left.name, &left.production).cmp(&(
            &right.package,
            &right.module,
            &right.name,
            &right.production,
        ))
    });
    assumed
}

/// The functions explicitly marked `underspecified = "reason"` in `definition`, ordered by
/// declaring package, module, name and production identity.
#[must_use]
pub fn underspecified_functions(definition: &DefinitionIr) -> Vec<UnderspecifiedFunction> {
    let reachable = crate::emit::reachable_symbols(definition, true);
    let mut entries = definition
        .modules()
        .iter()
        .flat_map(krs_ir_levels::DefinitionModule::sentences)
        .filter_map(|sentence| {
            let DefinitionSentence::Production(production) = sentence else {
                return None;
            };
            let reason = underspecified_reason(production)?.to_owned();
            let item = sentence.item()?;
            let name = crate::coverage::display_name(item);
            let root = if item.package().k_namespace() == definition.main_module().as_str() {
                "crate".to_owned()
            } else {
                definition.crate_name(item.package())
            };
            let is_reachable = reachable
                .as_ref()
                .is_none_or(|symbols| symbols.contains(production.symbol().id()));
            let source_range = production.origin().origin().exact_authored_range();
            let origin = source_range.as_ref().map(|range| {
                (
                    range.file.package_relative_path().to_owned(),
                    range.start_byte,
                    range.end_byte,
                )
            });
            Some(UnderspecifiedFunction {
                item: std::iter::once(root)
                    .chain(item.module_path().iter().cloned())
                    .chain([name.clone()])
                    .collect::<Vec<_>>()
                    .join("::"),
                package: item.package().cargo_name().to_owned(),
                module: item.module_path().to_vec(),
                name,
                production: production.symbol().id().as_str().to_owned(),
                label: production.symbol().emitted_name().to_owned(),
                reason,
                origin,
                reachable: is_reachable,
                source_range,
            })
        })
        .collect::<Vec<_>>();
    entries.sort_by(|left, right| {
        (&left.package, &left.module, &left.name, &left.production).cmp(&(
            &right.package,
            &right.module,
            &right.name,
            &right.production,
        ))
    });
    entries
}

#[cfg(test)]
mod tests {
    use krs_ir::testing::origin;
    use krs_ir_levels::{
        DefinitionProductionAttribute, DefinitionSortRef, ProductionItem, SymbolId, SymbolIdentity,
        SymbolKind,
    };

    use super::*;

    /// A production `name()` of sort `Int` with `attributes`.
    fn production(attributes: Vec<DefinitionProductionAttribute>) -> ProductionSentence {
        ProductionSentence::new(
            origin("production"),
            SymbolIdentity::new(
                SymbolId::new("production.f").unwrap(),
                "f",
                SymbolKind::Production,
            )
            .unwrap(),
            DefinitionSortRef::Builtin(krs_ir::BuiltinSort::Int),
            vec![ProductionItem::terminal(origin("terminal"), "f()").unwrap()],
            attributes,
        )
        .unwrap()
    }

    fn function() -> DefinitionProductionAttribute {
        ProductionAttribute::Function {
            origin: origin("function"),
        }
    }

    fn total() -> DefinitionProductionAttribute {
        ProductionAttribute::Total {
            origin: origin("total"),
        }
    }

    fn assumed(reason: &str) -> DefinitionProductionAttribute {
        ProductionAttribute::Assumed {
            origin: origin("assumed"),
            reason: reason.to_owned(),
        }
    }

    fn raw_hook() -> DefinitionProductionAttribute {
        ProductionAttribute::RawHook {
            origin: origin("hook"),
            namespace: "INT".to_owned(),
            name: "zero".to_owned(),
        }
    }

    fn project_hook() -> DefinitionProductionAttribute {
        ProductionAttribute::ProjectHook {
            origin: origin("hook"),
            package: krs_ir::HookPackageName {
                cargo_name: "language-hooks".to_owned(),
                cargo_version: "0.1.0".to_owned(),
            },
            rust_path: "language_hooks::digest".to_owned(),
            namespace: "LANGHOOKS".to_owned(),
            name: "digest".to_owned(),
            signature: krs_ir::HookFunctionSignature {
                requirements: Vec::new(),
                // `f()` of sort Int, as `production` builds it.
                parameters: Vec::new(),
                result: krs_ir::HookKind::Sort(krs_ir::HookSort::Int),
                definedness: krs_ir::HookDefinedness::OnEveryArgument,
                chosen_classes: Vec::new(),
            },
        }
    }

    #[test]
    fn a_production_states_its_totality_by_its_attributes() {
        // A constructor is no function, so it states none.
        assert_eq!(Totality::of(&production(vec![])), None);
        assert_eq!(
            Totality::of(&production(vec![function()])),
            Some(Totality::Partial)
        );
        assert_eq!(
            Totality::of(&production(vec![function(), total()])),
            Some(Totality::Checked)
        );
        assert_eq!(
            Totality::of(&production(vec![function(), total(), assumed("by range")])),
            Some(Totality::Assumed {
                reason: "by range".to_owned()
            })
        );
        // A hook defines the function, so no equation's result was there to check.
        assert_eq!(
            Totality::of(&production(vec![function(), total(), raw_hook()])),
            Some(Totality::Hooked)
        );
        // So does a function of the package's hooks crate; a partial one states no totality.
        assert_eq!(
            Totality::of(&production(vec![function(), total(), project_hook()])),
            Some(Totality::Hooked)
        );
        assert_eq!(
            Totality::of(&production(vec![function(), project_hook()])),
            Some(Totality::Partial)
        );
        // The author's word is what an assumed function rests on, a hook or not.
        assert_eq!(
            Totality::of(&production(vec![
                function(),
                total(),
                raw_hook(),
                assumed("the hook is total")
            ])),
            Some(Totality::Assumed {
                reason: "the hook is total".to_owned()
            })
        );
    }

    #[test]
    fn a_totality_is_written_as_its_state_and_an_assumed_one_with_its_reason() {
        for (totality, json) in [
            (Totality::Checked, serde_json::json!({"state": "checked"})),
            (Totality::Hooked, serde_json::json!({"state": "hooked"})),
            (Totality::Partial, serde_json::json!({"state": "partial"})),
            (
                Totality::Assumed {
                    reason: "by range".to_owned(),
                },
                serde_json::json!({"state": "assumed", "reason": "by range"}),
            ),
        ] {
            assert_eq!(serde_json::to_value(&totality).unwrap(), json);
            assert_eq!(json["state"], totality.state());
            assert_eq!(serde_json::from_value::<Totality>(json).unwrap(), totality);
        }
        // An assumed totality without its reason, and a state this version does not know, are
        // no totality.
        for refused in [
            serde_json::json!({"state": "assumed"}),
            serde_json::json!({"state": "underspecified"}),
            serde_json::json!("checked"),
        ] {
            assert!(serde_json::from_value::<Totality>(refused).is_err());
        }
    }

    #[test]
    fn underspecified_reason_is_distinct_from_totality() {
        let underspec = ProductionAttribute::Underspecified {
            origin: origin("underspecified"),
            reason: "only valid opcodes".to_owned(),
        };
        assert_eq!(underspecified_reason(&production(vec![])), None);
        assert_eq!(underspecified_reason(&production(vec![function()])), None);
        assert_eq!(
            underspecified_reason(&production(vec![function(), total()])),
            None
        );
        // `ProductionSentence::new` rejects `underspecified` unless `function` and `total` are
        // both present.
        for invalid in [vec![underspec.clone()], vec![function(), underspec.clone()]] {
            assert!(
                ProductionSentence::new(
                    origin("production"),
                    SymbolIdentity::new(
                        SymbolId::new("production.f").unwrap(),
                        "f",
                        SymbolKind::Production,
                    )
                    .unwrap(),
                    DefinitionSortRef::Builtin(krs_ir::BuiltinSort::Int),
                    vec![ProductionItem::terminal(origin("terminal"), "f()").unwrap()],
                    invalid,
                )
                .is_err()
            );
        }
        let checked_underspec = production(vec![function(), total(), underspec.clone()]);
        assert_eq!(Totality::of(&checked_underspec), Some(Totality::Checked));
        assert_eq!(
            underspecified_reason(&checked_underspec),
            Some("only valid opcodes")
        );
        let assumed_and_underspec = production(vec![
            function(),
            total(),
            assumed("precondition"),
            underspec,
        ]);
        assert_eq!(
            Totality::of(&assumed_and_underspec),
            Some(Totality::Assumed {
                reason: "precondition".to_owned()
            })
        );
        assert_eq!(
            underspecified_reason(&assumed_and_underspec),
            Some("only valid opcodes")
        );
    }
}
