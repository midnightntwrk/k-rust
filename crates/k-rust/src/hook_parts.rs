//! A hook attribute's value read as krust reads it: its namespace and name, split where the
//! backend's dispatch splits it (`k_rust_backend::term::names::HookName`), and whether the
//! dispatch evaluates it. The export `hookParts` of the napi binding is this function.

use k_rust_backend::{
    builtin::dispatches_by_default,
    term::names::{HookName, HookNamespace},
};

use crate::kompile::BUILTIN_HOOK_NAMESPACES;

/// A hook string's namespace and name, where krust's own hook code names its namespace.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HookParts<'a> {
    /// Everything before the first `.`, as the dispatch reads it.
    pub namespace: &'a str,
    /// Everything after the first `.`.
    pub name: &'a str,
    /// Whether the backend's dispatch evaluates the hook under the default hook table
    /// ([`k_rust_backend::builtin::dispatches_by_default`]): false for a sort's hook
    /// (`INT.Int`) and for a name the dispatch refuses by name.
    pub dispatched: bool,
}

/// The namespace and name of `hook`, a hook attribute's whole value (`INT.add`), or `None` where
/// krust's code names no namespace for it.
///
/// The split is the dispatch's own ([`HookName::parse`], at the first `.`). The namespace is
/// named where the backend classifies it ([`HookName::kind`]: a host namespace, or one a provider
/// of the default hook table serves) or where the frontend counts it among K's builtin hook
/// namespaces (`BUILTIN_HOOK_NAMESPACES`, which decides whether a hooked symbol is emitted). A
/// namespace in neither is no family krust knows, and a split at the first `.` would only guess
/// one, so the answer is `None` there, as it is for a string with no `.`, and for an empty name,
/// which names no hook of the namespace.
#[must_use]
pub fn hook_parts(hook: &str) -> Option<HookParts<'_>> {
    let parsed = HookName::parse(hook)?;
    if parsed.operation.is_empty() {
        return None;
    }
    let known = parsed.kind() != HookNamespace::Other
        || BUILTIN_HOOK_NAMESPACES.contains(&parsed.namespace);
    known.then(|| HookParts {
        namespace: parsed.namespace,
        name: parsed.operation,
        dispatched: dispatches_by_default(hook),
    })
}

#[cfg(test)]
mod tests {
    use super::{HookParts, hook_parts};

    fn parts(namespace: &'static str, name: &'static str, dispatched: bool) -> HookParts<'static> {
        HookParts {
            namespace,
            name,
            dispatched,
        }
    }

    #[test]
    fn evaluated_hooks_give_their_parts_and_are_dispatched() {
        assert_eq!(hook_parts("INT.add"), Some(parts("INT", "add", true)));
        assert_eq!(
            hook_parts("SET.set2list"),
            Some(parts("SET", "set2list", true))
        );
        assert_eq!(
            hook_parts("STRING.token2string"),
            Some(parts("STRING", "token2string", true))
        );
    }

    #[test]
    fn a_known_family_the_dispatch_does_not_evaluate_gives_its_parts_undispatched() {
        // A host namespace's hook the dispatch refuses by name, beside one of the same family
        // it evaluates: the family is named either way, and only `dispatched` differs.
        assert_eq!(hook_parts("IO.system"), Some(parts("IO", "system", false)));
        assert_eq!(hook_parts("IO.getc"), Some(parts("IO", "getc", true)));
        // A builtin namespace of K the backend has no dispatch for: named by the frontend's
        // list, never dispatched.
        assert_eq!(
            hook_parts("KREFLECTION.sort"),
            Some(parts("KREFLECTION", "sort", false))
        );
        assert_eq!(
            hook_parts("BUFFER.empty"),
            Some(parts("BUFFER", "empty", false))
        );
    }

    #[test]
    fn a_sorts_hook_names_its_family_and_is_not_dispatched() {
        // The dispatch has no builtin at a sort's hook; contrast a function of the same family.
        assert_eq!(hook_parts("INT.Int"), Some(parts("INT", "Int", false)));
        assert_eq!(hook_parts("SET.Set"), Some(parts("SET", "Set", false)));
        assert_eq!(hook_parts("INT.add"), Some(parts("INT", "add", true)));
        // Nor at a name of a dispatched family that no builtin gives.
        assert_eq!(
            hook_parts("INT.noSuchOperation"),
            Some(parts("INT", "noSuchOperation", false))
        );
    }

    #[test]
    fn the_name_is_everything_after_the_first_dot() {
        assert_eq!(
            hook_parts("BUFFER.a.b"),
            Some(parts("BUFFER", "a.b", false))
        );
    }

    #[test]
    fn a_string_with_no_namespace_krust_names_has_no_parts() {
        // No `.`: nothing to split. Contrast: the same name under a namespace has parts.
        assert_eq!(hook_parts("add"), None);
        assert!(hook_parts("INT.add").is_some());
        // A `.` but a namespace neither the dispatch nor the frontend names: a split would be
        // a guess. Contrast: one letter more makes it a namespace krust names.
        assert_eq!(hook_parts("FOO.bar"), None);
        assert_eq!(hook_parts("IN.add"), None);
        // An empty namespace or an empty name names no hook.
        assert_eq!(hook_parts(".add"), None);
        assert_eq!(hook_parts("INT."), None);
    }
}
