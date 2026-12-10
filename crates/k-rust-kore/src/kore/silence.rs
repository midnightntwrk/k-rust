//! Named silences: the places where a KORE text's theory states nothing an implementation could
//! read, each named by the catalogue entry that rules on it and a point within that entry.
//!
//! A silence is no open point: it has no readings to choose among. A reader that meets a
//! sentence at a silence registers that it passed it, and neither reads it as what it would
//! state nor leaves it out of the theory. A step whose answer depends on a silence answers
//! unsupported, naming it. [`SILENCES`] lists every silence an implementation may name, and
//! names none but those.

use std::fmt::{self, Display};

/// A named silence: the entry that rules on it (`kk:<dir>`) and the point within that entry.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Silence {
    /// The catalogue entry that rules on the silence, `kk:<dir>`.
    pub entry: &'static str,
    /// The point within the entry, a stable descriptive name.
    pub point: &'static str,
}

impl Silence {
    /// kk:t100-ctor-unit, [ruling.kore] (4): a sentence of that erratum's form at a symbol
    /// carrying `unit{}(e())`, written as an axiom with sort parameters. The erratum's form
    /// writes `axiom{}`, so the sentence is not the erratum. kk:t833-erratum-parametric-variant
    /// (settled since 5da939ca94) now rules what it states: its pattern, a fact of the text read
    /// as written ((2), (3)), which beside the unit law leaves the text no model where (5)'s steps
    /// have an element. So it is no longer a point whose statement no ruling gives: the boundary
    /// checker reads its fact ([`super::stated_facts::variant_fact`]). The backend's load still
    /// passes it here, and its run answers unsupported at it, a limit of the run that keeps this
    /// name until the load reads the fact (DEEPREVIEW K035, its krust side).
    pub const UNIT_NO_CONFUSION_UNDER_SORT_PARAMETERS: Self = Self {
        entry: "kk:t100-ctor-unit",
        point: "sort-parameter-variant",
    };

    /// kk:t423-unstated-fact-conditional-end: a step needs a fact of a symbol (one value,
    /// apartness, one way) that no sentence states. The theory does not decide it, and no
    /// reading adds the sentence that would.
    pub const UNSTATED_SYMBOL_FACT: Self = Self {
        entry: "kk:t423-unstated-fact-conditional-end",
        point: "unstated-symbol-fact",
    };
}

/// Every named silence.
pub const SILENCES: &[Silence] = &[
    Silence::UNIT_NO_CONFUSION_UNDER_SORT_PARAMETERS,
    Silence::UNSTATED_SYMBOL_FACT,
];

impl Display for Silence {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{} ({})", self.point, self.entry)
    }
}
