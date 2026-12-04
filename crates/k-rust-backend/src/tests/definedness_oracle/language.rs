//! The oracle's definition language: patterns, symbols, equations, and their KORE text.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
};

use k_rust_kore::kore::ast as kore;

/// A pattern of the oracle's language. Sorts and symbols are named as in the KORE the definition
/// is written to (without the `Sort` prefix for sorts).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) enum Pat {
    /// A variable: name, sort.
    Var(String, String),
    App(String, Vec<Pat>),
    Int(i64),
    /// `inj{from, to}(pattern)`.
    Inj(String, String, Box<Pat>),
    /// `\and(pattern, X:S)`: an alias of the pattern's instance (left-hand sides only).
    As(Box<Pat>, String, String),
    /// A list of `Int` elements: the elements before the rest variable, the rest variable (of
    /// sort `List`) if any, and the elements after it.
    List(Vec<Pat>, Option<String>, Vec<Pat>),
}

impl Pat {
    /// Whether the pattern applies, anywhere in it, a symbol `symbol` holds of.
    pub(super) fn applies(&self, symbol: &impl Fn(&str) -> bool) -> bool {
        match self {
            Pat::App(name, arguments) => {
                symbol(name) || arguments.iter().any(|argument| argument.applies(symbol))
            }
            Pat::Inj(_, _, inner) | Pat::As(inner, _, _) => inner.applies(symbol),
            Pat::List(before, _, after) => before
                .iter()
                .chain(after)
                .any(|element| element.applies(symbol)),
            Pat::Var(..) | Pat::Int(_) => false,
        }
    }
}

pub(super) fn var(name: &str, sort: &str) -> Pat {
    Pat::Var(name.into(), sort.into())
}

pub(super) fn int_var(name: &str) -> Pat {
    var(name, "Int")
}

pub(super) fn app(name: &str, arguments: Vec<Pat>) -> Pat {
    Pat::App(name.into(), arguments)
}

pub(super) fn cons(name: &str) -> Pat {
    app(name, Vec::new())
}

pub(super) fn int(value: i64) -> Pat {
    Pat::Int(value)
}

pub(super) fn inj(from: &str, to: &str, pattern: Pat) -> Pat {
    Pat::Inj(from.into(), to.into(), Box::new(pattern))
}

/// The map item `key |-> value` of [`Definition::with_collections`], the `Int` key and the `Mv`
/// value injected into the library Map's `KItem`.
pub(super) fn map_item(key: Pat, value: Pat) -> Pat {
    app("mapItem", vec![kitem("Int", key), kitem("Mv", value)])
}

/// `pattern` of `sort` injected into `KItem`, a key or value of [`Definition::with_collections`]'s
/// map.
pub(super) fn kitem(sort: &str, pattern: Pat) -> Pat {
    inj(sort, "KItem", pattern)
}

/// The list pattern `prefix rest suffix`.
pub(super) fn list(prefix: Vec<Pat>, rest: Option<&str>, suffix: Vec<Pat>) -> Pat {
    Pat::List(prefix, rest.map(Into::into), suffix)
}

/// `left /Int right` (`INT.tdiv`, partial: undefined where `right` is zero).
pub(super) fn div(left: Pat, right: Pat) -> Pat {
    app("divInt", vec![left, right])
}

/// `mk(1 /Int 0)`: undefined.
pub(super) fn undefined() -> Pat {
    app("mk", vec![div(int(1), int(0))])
}

/// `left ==Int right` as a condition.
pub(super) fn int_equals(left: Pat, right: Pat) -> Pat {
    app("eqInt", vec![left, right])
}

/// `variable ==Int value` as a `requires`.
pub(super) fn requires_eq(variable: &str, value: i64) -> Option<Pat> {
    Some(int_equals(int_var(variable), int(value)))
}

/// How a symbol is declared.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Kind {
    /// `constructor, functional, injective`.
    Constructor,
    /// `anywhere` (an equation head); `value-production` when `value_production`, `total` when
    /// `total`.
    Head { value_production: bool, total: bool },
    /// `function`, `total` when `total`.
    Function { total: bool },
    /// `functional` and nothing else: a total symbol that is neither a constructor nor a function
    /// (an uninterpreted symbol), whose applications are normal forms.
    Functional,
    /// A hooked `Int` or `Bool` operation of the prelude.
    Hook,
}

#[derive(Clone, Debug)]
pub(super) struct Symbol {
    pub(super) name: String,
    pub(super) arguments: Vec<String>,
    pub(super) result: String,
    pub(super) kind: Kind,
}

impl Symbol {
    /// Whether the symbol is defined on defined arguments: a constructor, or declared total.
    pub(super) fn total(&self) -> bool {
        match self.kind {
            Kind::Constructor | Kind::Functional => true,
            Kind::Head { total, .. } | Kind::Function { total } => total,
            Kind::Hook => !matches!(self.name.as_str(), "divInt" | "hf"),
        }
    }

    pub(super) fn is_head(&self) -> bool {
        matches!(self.kind, Kind::Head { .. })
    }

    pub(super) fn is_function(&self) -> bool {
        matches!(self.kind, Kind::Function { .. } | Kind::Hook)
    }
}

/// The priority of an equation: lower applies first. `owise` is 200, the default 50.
pub(super) const DEFAULT_PRIORITY: u64 = 50;
pub(super) const OWISE_PRIORITY: u64 = 200;

#[derive(Clone, Debug)]
pub(super) struct Equation {
    pub(super) lhs: Pat,
    pub(super) rhs: Pat,
    /// A Boolean term the equation requires true.
    pub(super) requires: Option<Pat>,
    /// A Boolean term the equation ensures true: where it is false the instance is `\bottom`.
    pub(super) ensures: Option<Pat>,
    pub(super) priority: u64,
    /// `Some((greater, lesser))` for an overload equation.
    pub(super) overload: Option<(String, String)>,
    /// `symbolic`: an axiom the evaluator never applies to a ground term (precondition P4).
    pub(super) symbolic: bool,
    /// Constructed valuations ([`Definition::valuation`]): each binds every variable of the
    /// left-hand side, by name, to a ground value. The axiom-instance harness judges each beside
    /// the valuations it draws, so that an instance a template is about is reached whatever the
    /// draw; the oracle's other checks do not read them.
    pub(super) valuations: Vec<Vec<(String, Pat)>>,
}

impl Equation {
    pub(super) fn root(&self) -> &str {
        match &self.lhs {
            Pat::App(name, _) => name,
            _ => panic!("a left-hand side is an application"),
        }
    }
}

/// A definition over the hooked `Int` and `Bool`: sorts, subsorts (the order is the closure of
/// the pairs given), symbols, equations and overloads. `mk : Int -> S` is always declared.
#[derive(Clone, Debug, Default)]
pub(super) struct Definition {
    pub(super) sorts: Vec<String>,
    pub(super) subsorts: Vec<(String, String)>,
    pub(super) symbols: Vec<Symbol>,
    pub(super) equations: Vec<Equation>,
    /// Whether the hooked sort `List` of `Int` elements is declared.
    pub(super) lists: bool,
    /// Whether the hooked sorts `Map` (from `Int` to `Mv`) and `Set` (of `Mv`) are declared, with
    /// the sort `Mv` they hold (the constructor `mv0` and the value production `mv`) and the
    /// constructor `wrap : Mv -> S`. The oracle's engine has no maps or sets: such a definition
    /// is for the axiom-instance harness only (`axioms`).
    pub(super) collections: bool,
    /// Whether the hooked sort `MvMap` is declared ([`Definition::with_own_map`]), a `MAP.Map`
    /// sort of the text's own from `Int` to `Mv`, beside the collections.
    pub(super) own_map: bool,
    /// Whether the hooked function `hf : A -> S` is declared, with a hook no evaluator implements
    /// ([`OPAQUE_FUNCTION_HOOK`]): the evaluator never applies a builtin at it, so its value is
    /// given by its equations alone, which are its meaning (an equation at a hook the evaluator
    /// applies is paired with the hook's written meaning instead, `confluence/hooks.rs`). For the
    /// axiom-instance harness only (`axioms`).
    pub(super) opaque_hook: bool,
    /// The equation heads written as hooked symbols, with a hook ([`HEAD_HOOK`]) no evaluator
    /// implements: the hook never computes a value, so such a head is interpreted by its
    /// equations as an unhooked one is, and the oracle reads it as one. The backend must
    /// withdraw its claims by the same rules as an unhooked head's (a hook fixes the
    /// interpretation of a function, not of an equation head).
    pub(super) hooked_heads: Vec<String>,
    /// The equation heads written `anywhere{}(), functional{}()` ([`Definition::rigid_head`]):
    /// `functional{}()`, with the one-value sentence kompile writes beside it, gives every
    /// application exactly one value, so the head is no plain
    /// symbol and its normal forms are rigid. Only the contrasts of the tests that need a rigid
    /// head declare one; the random generation path never does.
    pub(super) rigid_heads: Vec<String>,
    /// Whether the hooked function `selA : Bool A A -> A` is declared, hooked to `KEQUAL.ite`,
    /// whose builtin the evaluator applies before any equation and which has a written meaning
    /// (`confluence/hooks.rs`). For the axiom-instance harness only (`axioms`).
    pub(super) table_hooks: bool,
}

/// The hook of [`Definition::opaque_hook`]'s function: a name in no namespace the backend
/// evaluates.
pub(super) const OPAQUE_FUNCTION_HOOK: &str = "ORACLE.function";

/// The hook of [`Definition::hooked_heads`]: a name in no namespace the backend evaluates.
pub(super) const HEAD_HOOK: &str = "ORACLE.opaque";

/// A hooked symbol of [`Definition::with_collections`]: name, arguments, result, hook,
/// whether the symbol is total (written `total{}()` with its one-value sentence), and the
/// laws written besides `function` and `hook` (a concatenation's, which is not total).
type CollectionHook = (
    &'static str,
    &'static [&'static str],
    &'static str,
    &'static str,
    bool,
    &'static str,
);

/// The hooked symbols of [`Definition::with_collections`]. The map's keys and values are at
/// `KItem`, the library's Map (kk:t405-hook-attribute [ruling.kore] (2)), whose concatenation K's
/// text states (kk:t36-map-concat); at a Map sort of the text's own its value would rest on the
/// reading `hook-carries` of hook-at-declared-sort (kk:t207-hook-result-sort (6), (7)), which the
/// harness does not judge. Keys are injected `Int`s and values injected `Mv`s ([`map_item`]).
/// A template whose pair needs the map's values to be `Mv`s writes the map of [`OWN_MAP_HOOKS`].
const COLLECTION_HOOKS: [CollectionHook; 10] = [
    ("mapUnit", &[], "Map", "MAP.unit", true, ""),
    (
        "mapItem",
        &["KItem", "KItem"],
        "Map",
        "MAP.element",
        true,
        "",
    ),
    (
        "mapInKeys",
        &["KItem", "Map"],
        "Bool",
        "MAP.in_keys",
        true,
        "",
    ),
    (
        "mapUpdate",
        &["Map", "KItem", "KItem"],
        "Map",
        "MAP.update",
        true,
        "",
    ),
    (
        "mapConcat",
        &["Map", "Map"],
        "Map",
        "MAP.concat",
        false,
        "assoc{}(), comm{}(), unit{}(mapUnit{}())",
    ),
    ("mapSize", &["Map"], "Int", "MAP.size", true, ""),
    ("setUnit", &[], "Set", "SET.unit", true, ""),
    ("setItem", &["Mv"], "Set", "SET.element", true, ""),
    (
        "setConcat",
        &["Set", "Set"],
        "Set",
        "SET.concat",
        false,
        "assoc{}(), comm{}(), idem{}(), unit{}(setUnit{}())",
    ),
    ("setSize", &["Set"], "Int", "SET.size", true, ""),
];

/// The hooked symbols of [`Definition::with_own_map`]: a `MAP.Map` sort of the text's own,
/// `MvMap`, whose keys are `Int`s and whose values are `Mv`s, written without injections. It is
/// no library sort (kk:t405-hook-attribute [ruling.kore] (2) asks for the element at `KItem,
/// KItem`), so K's text states neither its element nor its concatenation
/// (kk:t207-hook-result-sort (7)); the element's value is stated by its written F1 sentence
/// (kk:t397 reason (2)), and a map with two entries or more rests on the reading `hook-carries`
/// of hook-at-declared-sort.
const OWN_MAP_HOOKS: [CollectionHook; 5] = [
    ("mvmUnit", &[], "MvMap", "MAP.unit", true, ""),
    ("mvmItem", &["Int", "Mv"], "MvMap", "MAP.element", true, ""),
    (
        "mvmInKeys",
        &["Int", "MvMap"],
        "Bool",
        "MAP.in_keys",
        true,
        "",
    ),
    (
        "mvmUpdate",
        &["MvMap", "Int", "Mv"],
        "MvMap",
        "MAP.update",
        true,
        "",
    ),
    (
        "mvmConcat",
        &["MvMap", "MvMap"],
        "MvMap",
        "MAP.concat",
        false,
        "assoc{}(), comm{}(), unit{}(mvmUnit{}())",
    ),
];

/// The prelude's hooked operations: `divInt` (`INT.tdiv`), `addInt`, the six comparisons of
/// `Int`, and `notBool`.
pub(super) const HOOKS: [(&str, &[&str], &str, &str); 9] = [
    ("divInt", &["Int", "Int"], "Int", "INT.tdiv"),
    ("addInt", &["Int", "Int"], "Int", "INT.add"),
    ("eqInt", &["Int", "Int"], "Bool", "INT.eq"),
    ("ltInt", &["Int", "Int"], "Bool", "INT.lt"),
    ("leInt", &["Int", "Int"], "Bool", "INT.le"),
    ("gtInt", &["Int", "Int"], "Bool", "INT.gt"),
    ("geInt", &["Int", "Int"], "Bool", "INT.ge"),
    ("neInt", &["Int", "Int"], "Bool", "INT.ne"),
    ("notBool", &["Bool"], "Bool", "BOOL.not"),
];

impl Definition {
    pub(super) fn new(sorts: &[&str]) -> Self {
        let mut definition = Self::default();
        definition.sorts.push("S".into());
        for sort in sorts {
            if *sort != "S" {
                definition.sorts.push((*sort).into());
            }
        }
        if sorts.contains(&"A") {
            definition.symbols.push(Symbol {
                name: "eqA".into(),
                arguments: vec!["A".into(), "A".into()],
                result: "Bool".into(),
                kind: Kind::Hook,
            });
        }
        for (name, arguments, result, _) in HOOKS {
            definition.symbols.push(Symbol {
                name: name.into(),
                arguments: arguments.iter().map(|sort| (*sort).into()).collect(),
                result: result.into(),
                kind: Kind::Hook,
            });
        }
        definition.constructor("mk", &["Int"], "S")
    }

    /// Declares the hooked sort `List` of `Int` elements.
    pub(super) fn with_lists(mut self) -> Self {
        self.lists = true;
        self
    }

    /// Declares the hooked function `hf` (see [`Definition::opaque_hook`]) and the sort `A`.
    pub(super) fn with_opaque_hook(mut self) -> Self {
        if self.opaque_hook {
            return self;
        }
        self.opaque_hook = true;
        if !self.sorts.iter().any(|sort| sort == "A") {
            self.sorts.push("A".into());
        }
        self.symbols.push(Symbol {
            name: "hf".into(),
            arguments: vec!["A".into()],
            result: "S".into(),
            kind: Kind::Hook,
        });
        self
    }

    /// Declares the hooked function `selA` (see [`Definition::table_hooks`]) and the sort `A`.
    pub(super) fn with_table_hooks(mut self) -> Self {
        if self.table_hooks {
            return self;
        }
        self.table_hooks = true;
        if !self.sorts.iter().any(|sort| sort == "A") {
            self.sorts.push("A".into());
        }
        self.symbols.push(Symbol {
            name: "selA".into(),
            arguments: vec!["Bool".into(), "A".into(), "A".into()],
            result: "A".into(),
            kind: Kind::Hook,
        });
        self
    }

    /// Declares the hooked sorts `Map` and `Set` (see [`Definition::collections`]).
    pub(super) fn with_collections(mut self) -> Self {
        if self.collections {
            return self;
        }
        self.collections = true;
        for (name, arguments, result, _, _, _) in COLLECTION_HOOKS {
            self.symbols.push(Symbol {
                name: name.into(),
                arguments: arguments.iter().map(|sort| (*sort).into()).collect(),
                result: result.into(),
                kind: Kind::Hook,
            });
        }
        self.sorts.push("Mv".into());
        self.sorts.push("KItem".into());
        self.subsort("Int", "KItem")
            .subsort("Mv", "KItem")
            .constructor("mv0", &[], "Mv")
            .head("mv", &["Int"], "Mv")
            .constructor("wrap", &["Mv"], "S")
    }

    /// Declares the collections ([`Self::with_collections`]) and the hooked sort `MvMap` of
    /// [`OWN_MAP_HOOKS`], a map of `Mv` values at a sort of the text's own.
    pub(super) fn with_own_map(self) -> Self {
        let mut definition = self.with_collections();
        if definition.own_map {
            return definition;
        }
        definition.own_map = true;
        for (name, arguments, result, _, _, _) in OWN_MAP_HOOKS {
            definition.symbols.push(Symbol {
                name: name.into(),
                arguments: arguments.iter().map(|sort| (*sort).into()).collect(),
                result: result.into(),
                kind: Kind::Hook,
            });
        }
        definition
    }

    /// Whether the definition's meaning rests on a collection hook at a sort where K's text
    /// does not state it, whose value is the reading `hook-carries` of hook-at-declared-sort
    /// (kk:t207-hook-result-sort (7)): it declares `MvMap` ([`Self::with_own_map`]), or an
    /// equation applies a hook of the set of `Mv` elements ([`Self::with_collections`]), whose
    /// element is at `Mv`, not `KItem`, so that it is no library sort
    /// (kk:t405-hook-attribute [ruling.kore] (2)). The library `Map`, at `KItem, KItem`, rests
    /// on no reading.
    pub(super) fn rests_on_hook_carries(&self) -> bool {
        let at_set = |name: &str| {
            COLLECTION_HOOKS
                .iter()
                .any(|(symbol, arguments, result, _, _, _)| {
                    *symbol == name && (*result == "Set" || arguments.contains(&"Set"))
                })
        };
        self.own_map
            || (self.collections
                && self.equations.iter().any(|equation| {
                    [
                        Some(&equation.lhs),
                        Some(&equation.rhs),
                        equation.requires.as_ref(),
                        equation.ensures.as_ref(),
                    ]
                    .into_iter()
                    .flatten()
                    .any(|pattern| pattern.applies(&at_set))
                }))
    }

    pub(super) fn symbol(
        mut self,
        name: &str,
        arguments: &[&str],
        result: &str,
        kind: Kind,
    ) -> Self {
        self.symbols.push(Symbol {
            name: name.into(),
            arguments: arguments.iter().map(|sort| (*sort).into()).collect(),
            result: result.into(),
            kind,
        });
        self
    }

    pub(super) fn constructor(self, name: &str, arguments: &[&str], result: &str) -> Self {
        self.symbol(name, arguments, result, Kind::Constructor)
    }

    /// A value production: an equation head whose irreducible applications are values.
    pub(super) fn head(self, name: &str, arguments: &[&str], result: &str) -> Self {
        self.symbol(
            name,
            arguments,
            result,
            Kind::Head {
                value_production: true,
                total: false,
            },
        )
    }

    /// An equation head declared `total`.
    pub(super) fn total_head(self, name: &str, arguments: &[&str], result: &str) -> Self {
        self.symbol(
            name,
            arguments,
            result,
            Kind::Head {
                value_production: false,
                total: true,
            },
        )
    }

    /// An equation head written `anywhere{}(), functional{}()`: total, and not plain, so its
    /// normal forms are rigid, unlike those of [`Self::head`] and [`Self::total_head`], whose
    /// `anywhere{}()` adds no sentence (kk:t490-anywhere-symbol-attribute). For the contrasts
    /// that keep a verdict resting on rigidity; the random generation path never calls it.
    pub(super) fn rigid_head(mut self, name: &str, arguments: &[&str], result: &str) -> Self {
        self.rigid_heads.push(name.into());
        self.symbol(
            name,
            arguments,
            result,
            Kind::Head {
                value_production: false,
                total: true,
            },
        )
    }

    /// The equation heads `names`, already declared, redeclared as [`Self::rigid_head`] declares
    /// them: for a contrast of a template whose verdict rests on one head's rigidity, built by
    /// the template's own builder.
    pub(super) fn with_rigid_heads(mut self, names: &[&str]) -> Self {
        for name in names {
            let symbol = self
                .symbols
                .iter_mut()
                .find(|symbol| symbol.name == *name)
                .unwrap_or_else(|| panic!("{name} is declared"));
            assert!(symbol.is_head(), "{name} is an equation head");
            symbol.kind = Kind::Head {
                value_production: false,
                total: true,
            };
            if !self.rigid_heads.iter().any(|rigid| rigid == name) {
                self.rigid_heads.push((*name).into());
            }
        }
        self
    }

    pub(super) fn function(self, name: &str, arguments: &[&str], result: &str) -> Self {
        self.symbol(name, arguments, result, Kind::Function { total: false })
    }

    /// A `functional` symbol that is neither a constructor nor a function.
    pub(super) fn functional(self, name: &str, arguments: &[&str], result: &str) -> Self {
        self.symbol(name, arguments, result, Kind::Functional)
    }

    /// A function declared `total`.
    pub(super) fn total_function(self, name: &str, arguments: &[&str], result: &str) -> Self {
        self.symbol(name, arguments, result, Kind::Function { total: true })
    }

    /// `sub < sup`.
    pub(super) fn subsort(mut self, sub: &str, sup: &str) -> Self {
        self.subsorts.push((sub.into(), sup.into()));
        self
    }

    pub(super) fn equation(self, lhs: Pat, rhs: Pat) -> Self {
        self.conditional(lhs, rhs, None)
    }

    pub(super) fn conditional(self, lhs: Pat, rhs: Pat, requires: Option<Pat>) -> Self {
        self.full(lhs, rhs, requires, None, DEFAULT_PRIORITY)
    }

    pub(super) fn full(
        mut self,
        lhs: Pat,
        rhs: Pat,
        requires: Option<Pat>,
        ensures: Option<Pat>,
        priority: u64,
    ) -> Self {
        self.equations.push(Equation {
            lhs,
            rhs,
            requires,
            ensures,
            priority,
            overload: None,
            symbolic: false,
            valuations: Vec::new(),
        });
        self
    }

    /// Marks the last equation `symbolic`.
    pub(super) fn symbolic(mut self) -> Self {
        self.equations
            .last_mut()
            .expect("an equation to mark")
            .symbolic = true;
        self
    }

    /// Adds a constructed valuation ([`Equation::valuations`]) to the last equation.
    pub(super) fn valuation(mut self, bindings: &[(&str, Pat)]) -> Self {
        self.equations
            .last_mut()
            .expect("an equation to give a valuation")
            .valuations
            .push(
                bindings
                    .iter()
                    .map(|(name, value)| ((*name).to_owned(), value.clone()))
                    .collect(),
            );
        self
    }

    /// The overload equation of `greater` over `lesser`:
    /// `greater(inj(X1), ..., inj(Xn)) = inj(lesser(X1, ..., Xn))`, an injection omitted where
    /// the two sorts are equal.
    pub(super) fn overload(mut self, greater: &str, lesser: &str) -> Self {
        let (greater_symbol, lesser_symbol) = (
            self.symbol_named(greater).clone(),
            self.symbol_named(lesser).clone(),
        );
        let variables = lesser_symbol
            .arguments
            .iter()
            .enumerate()
            .map(|(index, sort)| var(&format!("K{index}"), sort))
            .collect::<Vec<_>>();
        let lhs = app(
            greater,
            variables
                .iter()
                .zip(&greater_symbol.arguments)
                .zip(&lesser_symbol.arguments)
                .map(|((variable, big), small)| {
                    if big == small {
                        variable.clone()
                    } else {
                        inj(small, big, variable.clone())
                    }
                })
                .collect(),
        );
        let lowered = app(lesser, variables);
        let rhs = if greater_symbol.result == lesser_symbol.result {
            lowered
        } else {
            inj(&lesser_symbol.result, &greater_symbol.result, lowered)
        };
        self.equations.push(Equation {
            lhs,
            rhs,
            requires: None,
            ensures: None,
            priority: DEFAULT_PRIORITY,
            overload: Some((greater.into(), lesser.into())),
            symbolic: false,
            valuations: Vec::new(),
        });
        self
    }

    pub(super) fn symbol_named(&self, name: &str) -> &Symbol {
        self.symbols
            .iter()
            .find(|symbol| symbol.name == name)
            .unwrap_or_else(|| panic!("undeclared symbol {name}"))
    }

    /// The pairs `(greater, lesser)` of the overload equations, transitively closed.
    pub(super) fn overloads(&self) -> Vec<(String, String)> {
        let mut pairs = self
            .equations
            .iter()
            .filter_map(|equation| equation.overload.clone())
            .collect::<Vec<_>>();
        loop {
            let mut added = Vec::new();
            for (greater, middle) in &pairs {
                for (other, lesser) in &pairs {
                    if other == middle && !pairs.contains(&(greater.clone(), lesser.clone())) {
                        added.push((greater.clone(), lesser.clone()));
                    }
                }
            }
            if added.is_empty() {
                return pairs;
            }
            pairs.extend(added);
            pairs.sort();
            pairs.dedup();
        }
    }

    /// The reflexive-transitive closure of the subsort pairs, over the declared sorts and
    /// `Int`, `Bool`.
    pub(super) fn sort_order(&self) -> BTreeMap<String, Vec<String>> {
        let mut sorts = self.sorts.clone();
        sorts.push("Int".into());
        sorts.push("Bool".into());
        if self.lists {
            sorts.push("List".into());
        }
        let mut below = sorts
            .iter()
            .map(|sort| (sort.clone(), vec![sort.clone()]))
            .collect::<BTreeMap<_, _>>();
        loop {
            let mut changed = false;
            for (sub, sup) in &self.subsorts {
                let under = below[sub].clone();
                let entry = below.get_mut(sup).expect("a declared sort");
                for sort in under {
                    if !entry.contains(&sort) {
                        entry.push(sort);
                        changed = true;
                    }
                }
            }
            if !changed {
                return below;
            }
        }
    }

    /// Every sort of the definition: the declared ones, `Int` and `Bool`, and the hooked `List`,
    /// `Map` and `Set` when declared.
    pub(super) fn all_sorts(&self) -> Vec<String> {
        let mut sorts = self.sort_order().into_keys().collect::<Vec<_>>();
        if self.collections {
            sorts.extend(["Map".to_owned(), "Set".to_owned()]);
        }
        if self.own_map {
            sorts.push("MvMap".to_owned());
        }
        sorts
    }

    /// The sorts that have an element in every model of the definition, computed in the
    /// oracle's own language: the least set that holds the hooked sorts (`Int` and `Bool`, whose
    /// literals are elements, and the collection sorts `List`, `Map`, `Set` and `MvMap`, whose
    /// units are),
    /// the result sort of every constructor and every symbol declared total
    /// ([`Symbol::total`]) whose argument sorts it holds, and every supersort of a sort it holds.
    /// A symbol's application to elements is an element in every model when it is a free
    /// constructor or declared total (its functional axiom); an equation head that is not
    /// declared total, and a partial function, may be undefined on every argument, so neither
    /// builds an element.
    pub(super) fn surely_inhabited(&self) -> BTreeSet<String> {
        let known = self.all_sorts();
        let mut inhabited = ["Int", "Bool", "List", "Map", "Set", "MvMap"]
            .into_iter()
            .filter(|sort| known.iter().any(|name| name == sort))
            .map(str::to_owned)
            .collect::<BTreeSet<_>>();
        let order = self.sort_order();
        loop {
            let before = inhabited.len();
            for symbol in &self.symbols {
                if symbol.total()
                    && symbol
                        .arguments
                        .iter()
                        .all(|argument| inhabited.contains(argument))
                {
                    inhabited.insert(symbol.result.clone());
                }
            }
            for (sup, below) in &order {
                if below.iter().any(|sub| inhabited.contains(sub)) {
                    inhabited.insert(sup.clone());
                }
            }
            if inhabited.len() == before {
                return inhabited;
            }
        }
    }

    /// The sorts of the definition outside [`Self::surely_inhabited`]: the set `J` of the
    /// design's model `M+` (P7-EMPTYJOIN 4.1), each of which gets a free constant in `D+`.
    pub(super) fn junk_sorts(&self) -> BTreeSet<String> {
        let inhabited = self.surely_inhabited();
        self.all_sorts()
            .into_iter()
            .filter(|sort| !inhabited.contains(sort))
            .collect()
    }

    /// `D+`: the definition with one fresh free constant [`junk_constant`] of each sort of
    /// `sorts`, declared before the other symbols, so that the oracle's values of every sort
    /// are built from it first. No equation mentions a constant, so only a variable matches one,
    /// and a term free of constants evaluates in `D+` as in the definition.
    pub(super) fn with_junk_constants(&self, sorts: &BTreeSet<String>) -> Self {
        let mut extended = self.clone();
        let constants = sorts
            .iter()
            .map(|sort| {
                let name = junk_constant(sort);
                assert!(
                    self.symbols.iter().all(|symbol| symbol.name != name),
                    "the constant {name} is fresh"
                );
                Symbol {
                    name,
                    arguments: Vec::new(),
                    result: sort.clone(),
                    kind: Kind::Constructor,
                }
            })
            .collect::<Vec<_>>();
        extended.symbols.splice(0..0, constants);
        extended
    }

    /// The KORE text of the definition, each equation labelled `eq{index}`.
    pub(super) fn kore(&self) -> String {
        let mut source = String::from(
            "[]\nmodule MAIN\nhooked-sort SortInt{} [hook{}(\"INT.Int\"), hasDomainValues{}()]\nhooked-sort SortBool{} [hook{}(\"BOOL.Bool\"), hasDomainValues{}()]\n",
        );
        for (name, arguments, result, hook) in HOOKS {
            let total = if name == "divInt" { "" } else { "total{}(), " };
            writeln!(
                source,
                "hooked-symbol {name}{{}}({}) : {} [function{{}}(), {total}hook{{}}(\"{hook}\")]",
                arguments
                    .iter()
                    .map(|sort| sort_kore(sort))
                    .collect::<Vec<_>>()
                    .join(", "),
                sort_kore(result)
            )
            .unwrap();
        }
        if self.lists {
            source.push_str(concat!(
                "hooked-sort SortList{} [hook{}(\"LIST.List\"), unit{}(listUnit{}()), element{}(listItem{}()), concat{}(listConcat{}())]\n",
                "hooked-symbol listUnit{}() : SortList{} [function{}(), functional{}(), total{}(), hook{}(\"LIST.unit\")]\n",
                "hooked-symbol listItem{}(SortInt{}) : SortList{} [function{}(), functional{}(), total{}(), hook{}(\"LIST.element\")]\n",
                "hooked-symbol listConcat{}(SortList{}, SortList{}) : SortList{} [function{}(), functional{}(), total{}(), hook{}(\"LIST.concat\"), assoc{}(), unit{}(listUnit{}())]\n",
            ));
        }
        for sort in &self.sorts {
            writeln!(source, "sort Sort{sort}{{}} []").unwrap();
        }
        if self.collections {
            source.push_str(concat!(
                "hooked-sort SortMap{} [hook{}(\"MAP.Map\"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]\n",
                "hooked-sort SortSet{} [hook{}(\"SET.Set\"), unit{}(setUnit{}()), element{}(setItem{}()), concat{}(setConcat{}())]\n",
            ));
            let own: &[CollectionHook] = if self.own_map {
                source.push_str(
                    "hooked-sort SortMvMap{} [hook{}(\"MAP.Map\"), unit{}(mvmUnit{}()), element{}(mvmItem{}()), concat{}(mvmConcat{}())]\n",
                );
                &OWN_MAP_HOOKS
            } else {
                &[]
            };
            for &(name, arguments, result, hook, total, laws) in COLLECTION_HOOKS.iter().chain(own)
            {
                let attributes = if total { "total{}()" } else { laws };
                let result = sort_kore(result);
                writeln!(
                    source,
                    "hooked-symbol {name}{{}}({}) : {result} [function{{}}(), {attributes}, hook{{}}(\"{hook}\")]",
                    arguments
                        .iter()
                        .map(|sort| sort_kore(sort))
                        .collect::<Vec<_>>()
                        .join(", "),
                )
                .unwrap();
                if total {
                    // A total production's one-value sentence (form F1), as kompile writes it
                    // beside `total`. At `Set`, which is not the library's `SET.Set` sort, it is
                    // the only basis on which a set holding an element has a value other than
                    // the reading hook-carries (kk:t397 reason (2)); with the attribute alone
                    // such a set is one opaque `\ceil` and the harness skips its instances.
                    writeln!(
                        source,
                        "axiom{{R}} \\exists{{R}}(Val:{result}, \\equals{{{result}, R}}({name}{{}}({}), Val:{result})) []",
                        arguments
                            .iter()
                            .enumerate()
                            .map(|(index, sort)| format!("X{index}:{}", sort_kore(sort)))
                            .collect::<Vec<_>>()
                            .join(", "),
                    )
                    .unwrap();
                }
            }
        }
        if !self.subsorts.is_empty() {
            source.push_str("symbol inj{From, To}(From) : To [sortInjection{}()]\n");
        }
        for (sup, below) in self.sort_order() {
            for sub in below.iter().filter(|sub| **sub != sup) {
                let (sub, sup) = (sort_kore(sub), sort_kore(&sup));
                writeln!(
                    source,
                    r"axiom{{R}} \exists{{R}}(Value:{sup}, \equals{{{sup}, R}}(Value:{sup}, inj{{{sub}, {sup}}}(From:{sub}))) [subsort{{{sub}, {sup}}}()]"
                )
                .unwrap();
            }
        }
        if self.sorts.iter().any(|sort| sort == "A") {
            source.push_str(
                "hooked-symbol eqA{}(SortA{}, SortA{}) : SortBool{} [function{}(), total{}(), hook{}(\"KEQUAL.eq\")]\n",
            );
        }
        if self.opaque_hook {
            writeln!(
                source,
                "hooked-symbol hf{{}}(SortA{{}}) : SortS{{}} [function{{}}(), hook{{}}(\"{OPAQUE_FUNCTION_HOOK}\")]"
            )
            .unwrap();
        }
        if self.table_hooks {
            source.push_str(
                "hooked-symbol selA{}(SortBool{}, SortA{}, SortA{}) : SortA{} [function{}(), total{}(), hook{}(\"KEQUAL.ite\")]\n",
            );
        }
        for symbol in self
            .symbols
            .iter()
            .filter(|symbol| symbol.kind != Kind::Hook)
        {
            let attributes = match symbol.kind {
                Kind::Constructor => "constructor{}(), functional{}(), injective{}()".to_owned(),
                Kind::Head {
                    value_production, ..
                } => {
                    // `anywhere{}()` states no fact: a total head's one value is the written
                    // sentence emitted after its declaration.
                    let mut attributes = "anywhere{}()".to_owned();
                    if value_production {
                        attributes.push_str(", value-production{}()");
                    }
                    if self.rigid_heads.contains(&symbol.name) {
                        attributes.push_str(", functional{}()");
                    }
                    attributes
                }
                Kind::Function { total } => {
                    if total {
                        "function{}(), total{}()".to_owned()
                    } else {
                        "function{}()".to_owned()
                    }
                }
                Kind::Functional => "functional{}()".to_owned(),
                Kind::Hook => unreachable!("hooks are in the prelude"),
            };
            let (keyword, attributes) = if self.hooked_heads.contains(&symbol.name) {
                assert!(symbol.is_head(), "only an equation head is written hooked");
                (
                    "hooked-symbol",
                    format!("{attributes}, hook{{}}(\"{HEAD_HOOK}\")"),
                )
            } else {
                ("symbol", attributes)
            };
            writeln!(
                source,
                "{keyword} {}{{}}({}) : {} [{attributes}]",
                symbol.name,
                symbol
                    .arguments
                    .iter()
                    .map(|sort| sort_kore(sort))
                    .collect::<Vec<_>>()
                    .join(", "),
                sort_kore(&symbol.result)
            )
            .unwrap();
            if matches!(
                symbol.kind,
                Kind::Head { total: true, .. } | Kind::Functional
            ) {
                // Every application of a total head, and of a `functional{}()` symbol, has
                // exactly one value: the one-value sentence at the symbol's sorts. A rigid head
                // or a functional symbol gets it beside `functional{}()`, as kompile writes it
                // for a `functional` production: with the attribute alone the one value would
                // rest on kk:t397's reading `functional-axiom`, which the oracle's model does
                // not distinguish and these checks, outside every run, do not take.
                let result = sort_kore(&symbol.result);
                writeln!(
                    source,
                    "axiom{{R}} \\exists{{R}}(Val:{result}, \\equals{{{result}, R}}({}{{}}({}), Val:{result})) []",
                    symbol.name,
                    symbol
                        .arguments
                        .iter()
                        .enumerate()
                        .map(|(index, sort)| format!("X{index}:{}", sort_kore(sort)))
                        .collect::<Vec<_>>()
                        .join(", "),
                )
                .unwrap();
            }
        }
        // What a constructor is, written as kompile writes it for a constructor production
        // (forms F2 and F3): two constructors of one sort have no element in common, and one with
        // arguments is injective. With the attribute alone, telling two constructors apart or
        // decomposing one would rest on kk:t396's reading `constructor-attribute-meaning`, which
        // the oracle's model does not distinguish and these checks, outside every run, do not
        // take.
        for sentence in self.constructor_sentences() {
            writeln!(source, "{sentence}").unwrap();
        }
        for (index, equation) in self.equations.iter().enumerate() {
            source.push_str(&self.equation_kore(index, equation));
            source.push('\n');
        }
        source.push_str("endmodule []\n");
        source
    }

    /// The written no-confusion sentences of the constructors: form F2 for each pair of distinct
    /// constructors of one sort, `\not(\and(c(X̄), d(Ȳ)))`, and form F3 for each constructor with
    /// arguments, `\implies(\and(c(X̄), c(Ȳ)), c(\and(X1, Y1), ..., \and(Xn, Yn)))`.
    fn constructor_sentences(&self) -> Vec<kore::Sentence> {
        fn sort(name: &str) -> kore::Sort {
            kore::Sort::Application {
                name: format!("Sort{name}"),
                arguments: Vec::new(),
            }
        }
        fn symbol(name: &str) -> kore::Symbol {
            kore::Symbol {
                name: name.to_owned(),
                sort_parameters: Vec::new(),
            }
        }
        fn variable(prefix: &str, index: usize, name: &str) -> kore::Pattern {
            kore::Pattern::Variable(kore::Variable {
                kind: kore::VariableKind::Element,
                name: format!("{prefix}{index}"),
                sort: sort(name),
            })
        }
        fn application(constructor: &Symbol, prefix: &str) -> kore::Pattern {
            kore::Pattern::Application {
                symbol: symbol(&constructor.name),
                arguments: constructor
                    .arguments
                    .iter()
                    .enumerate()
                    .map(|(index, name)| variable(prefix, index, name))
                    .collect(),
            }
        }
        fn axiom(pattern: kore::Pattern) -> kore::Sentence {
            kore::Sentence::Axiom {
                parameters: Vec::new(),
                pattern: Box::new(pattern),
                attributes: kore::Attributes(vec![kore::Pattern::Application {
                    symbol: symbol("constructor"),
                    arguments: Vec::new(),
                }]),
            }
        }
        // Two constructors an overload equation relates are not apart: one is the other's greater,
        // or both are lessers of one greater, whose applications at an argument of a common
        // subsort are equal (`g2(inj(c1)) = l1(inj(c1)) = l2(inj(c1))`). F2 is written for neither.
        let overloads = self.overloads();
        let related = |left: &str, right: &str| {
            overloads.iter().any(|(greater, lesser)| {
                (greater == left && lesser == right)
                    || (greater == right && lesser == left)
                    || (lesser == left && overloads.contains(&(greater.clone(), right.to_owned())))
            })
        };
        let constructors = self
            .symbols
            .iter()
            .filter(|symbol| symbol.kind == Kind::Constructor)
            .collect::<Vec<_>>();
        let mut sentences = Vec::new();
        for (position, constructor) in constructors.iter().enumerate() {
            for other in constructors[position + 1..].iter().filter(|other| {
                other.result == constructor.result && !related(&constructor.name, &other.name)
            }) {
                sentences.push(axiom(kore::Pattern::Not {
                    sort: sort(&constructor.result),
                    argument: Box::new(kore::Pattern::And {
                        sort: sort(&constructor.result),
                        arguments: vec![application(constructor, "X"), application(other, "Y")],
                    }),
                }));
            }
            if !constructor.arguments.is_empty() {
                let merged = kore::Pattern::Application {
                    symbol: symbol(&constructor.name),
                    arguments: constructor
                        .arguments
                        .iter()
                        .enumerate()
                        .map(|(index, name)| kore::Pattern::And {
                            sort: sort(name),
                            arguments: vec![variable("X", index, name), variable("Y", index, name)],
                        })
                        .collect(),
                };
                sentences.push(axiom(kore::Pattern::Implies {
                    sort: sort(&constructor.result),
                    left: Box::new(kore::Pattern::And {
                        sort: sort(&constructor.result),
                        arguments: vec![
                            application(constructor, "X"),
                            application(constructor, "Y"),
                        ],
                    }),
                    right: Box::new(merged),
                }));
            }
        }
        sentences
    }

    fn equation_kore(&self, index: usize, equation: &Equation) -> String {
        let Pat::App(head, arguments) = &equation.lhs else {
            panic!("a left-hand side is a head application")
        };
        let symbol = self.symbol_named(head);
        let result = sort_kore(&symbol.result);
        if let Some((greater, lesser)) = &equation.overload {
            return format!(
                r"axiom{{R}} \equals{{{result}, R}}({}, {}) [symbol-overload{{}}({greater}{{}}(), {lesser}{{}}()), label{{}}({})]",
                pattern_kore(&equation.lhs),
                pattern_kore(&equation.rhs),
                quoted_label(index)
            );
        }
        let memberships = arguments
            .iter()
            .zip(&symbol.arguments)
            .enumerate()
            .rev()
            .fold(
                r"\top{R}()".to_string(),
                |rest, (position, (argument, sort))| {
                    let sort = sort_kore(sort);
                    format!(
                        r"\and{{R}}(\in{{{sort}, R}}(X{position}:{sort}, {}), {rest})",
                        pattern_kore(argument)
                    )
                },
            );
        let requires = match &equation.requires {
            None => r"\top{R}()".to_string(),
            Some(requires) => format!(
                r#"\equals{{SortBool{{}}, R}}({}, \dv{{SortBool{{}}}}("true"))"#,
                pattern_kore(requires)
            ),
        };
        let ensures = match &equation.ensures {
            None => format!(r"\top{{{result}}}()"),
            Some(ensures) => format!(
                r#"\equals{{SortBool{{}}, {result}}}({}, \dv{{SortBool{{}}}}("true"))"#,
                pattern_kore(ensures)
            ),
        };
        let parameters = symbol
            .arguments
            .iter()
            .enumerate()
            .map(|(position, sort)| format!("X{position}:{}", sort_kore(sort)))
            .collect::<Vec<_>>()
            .join(", ");
        let mut attributes = format!("label{{}}({})", quoted_label(index));
        if symbol.is_head() {
            attributes.push_str(", anywhere{}()");
        }
        if equation.symbolic {
            attributes.push_str(", symbolic{}()");
        }
        if equation.priority == OWISE_PRIORITY {
            attributes.push_str(", owise{}()");
        } else if equation.priority != DEFAULT_PRIORITY {
            write!(attributes, ", priority{{}}(\"{}\")", equation.priority).unwrap();
        }
        format!(
            r"axiom{{R}} \implies{{R}}(\and{{R}}({requires}, {memberships}), \equals{{{result}, R}}({head}{{}}({parameters}), \and{{{result}}}({}, {ensures}))) [{attributes}]",
            pattern_kore(&equation.rhs)
        )
    }
}

/// The free constant `*_S` that `D+` adds to the sort `sort`
/// ([`Definition::with_junk_constants`]): `junk` followed by the sort's name.
pub(super) fn junk_constant(sort: &str) -> String {
    format!("{JUNK_PREFIX}{sort}")
}

/// The prefix of the names of `D+`'s constants; no other symbol of the oracle's language has it.
pub(super) const JUNK_PREFIX: &str = "junk";

/// The label of equation `index` (`eq{index}`), quoted for KORE.
fn quoted_label(index: usize) -> String {
    format!("\"eq{index}\"")
}

/// The index of the equation a backend rule was internalized from, by its label.
pub(super) fn equation_index(label: Option<&str>) -> Option<usize> {
    label?.strip_prefix("eq")?.parse().ok()
}

pub(super) fn sort_kore(sort: &str) -> String {
    format!("Sort{sort}{{}}")
}

pub(super) fn pattern_kore(pattern: &Pat) -> String {
    match pattern {
        Pat::Var(name, sort) => format!("{name}:{}", sort_kore(sort)),
        Pat::App(name, arguments) => format!(
            "{name}{{}}({})",
            arguments
                .iter()
                .map(pattern_kore)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Pat::Int(value) => format!(r#"\dv{{SortInt{{}}}}("{value}")"#),
        Pat::Inj(from, to, pattern) => format!(
            "inj{{{}, {}}}({})",
            sort_kore(from),
            sort_kore(to),
            pattern_kore(pattern)
        ),
        Pat::As(pattern, name, sort) => format!(
            r"\and{{{0}}}({1}, {name}:{0})",
            sort_kore(sort),
            pattern_kore(pattern)
        ),
        Pat::List(prefix, rest, suffix) => {
            let mut parts = prefix
                .iter()
                .map(|element| format!("listItem{{}}({})", pattern_kore(element)))
                .collect::<Vec<_>>();
            if let Some(rest) = rest {
                parts.push(format!("{rest}:SortList{{}}"));
            }
            parts.extend(
                suffix
                    .iter()
                    .map(|element| format!("listItem{{}}({})", pattern_kore(element))),
            );
            list_kore(parts)
        }
    }
}

/// The concatenation of `parts` (each a `List` pattern), right-nested; the unit when empty.
pub(super) fn list_kore(mut parts: Vec<String>) -> String {
    let Some(mut list) = parts.pop() else {
        return "listUnit{}()".to_owned();
    };
    while let Some(part) = parts.pop() {
        list = format!("listConcat{{}}({part}, {list})");
    }
    list
}

/// The variables of `pattern` with their sorts.
pub(super) fn pattern_variables(pattern: &Pat, into: &mut BTreeMap<String, String>) {
    match pattern {
        Pat::Var(name, sort) => {
            into.insert(name.clone(), sort.clone());
        }
        Pat::App(_, arguments) => {
            for argument in arguments {
                pattern_variables(argument, into);
            }
        }
        Pat::Int(_) => {}
        Pat::Inj(_, _, pattern) => pattern_variables(pattern, into),
        Pat::As(pattern, name, sort) => {
            pattern_variables(pattern, into);
            into.insert(name.clone(), sort.clone());
        }
        Pat::List(prefix, rest, suffix) => {
            for element in prefix.iter().chain(suffix) {
                pattern_variables(element, into);
            }
            if let Some(rest) = rest {
                into.insert(rest.clone(), "List".into());
            }
        }
    }
}

/// `pattern` with its variables renamed by `renaming` (unlisted ones kept).
pub(super) fn renamed(pattern: &Pat, renaming: &BTreeMap<String, String>) -> Pat {
    let name = |name: &String| renaming.get(name).cloned().unwrap_or_else(|| name.clone());
    match pattern {
        Pat::Var(variable, sort) => Pat::Var(name(variable), sort.clone()),
        Pat::App(symbol, arguments) => Pat::App(
            symbol.clone(),
            arguments
                .iter()
                .map(|argument| renamed(argument, renaming))
                .collect(),
        ),
        Pat::Int(value) => Pat::Int(*value),
        Pat::Inj(from, to, inner) => {
            Pat::Inj(from.clone(), to.clone(), Box::new(renamed(inner, renaming)))
        }
        Pat::As(inner, variable, sort) => Pat::As(
            Box::new(renamed(inner, renaming)),
            name(variable),
            sort.clone(),
        ),
        Pat::List(prefix, rest, suffix) => Pat::List(
            prefix
                .iter()
                .map(|element| renamed(element, renaming))
                .collect(),
            rest.as_ref().map(name),
            suffix
                .iter()
                .map(|element| renamed(element, renaming))
                .collect(),
        ),
    }
}
