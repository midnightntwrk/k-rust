// The frontend rows: `registry_rows` includes this file, and so does the crate's build script,
// which leaves these rows out of `open_point::PARAMETERS`. Items only, no inner attributes.

/// A registry row whose point is met in krust's K frontend (`crates/k-rust`: the loader, the
/// token grammar, kompile) and nowhere in the backend's steps, so it is no
/// [`Parameter`]: no step reads it, no [`crate::open_point::ReadingScope`] records it, and
/// [`crate::open_point::PARAMETERS`], generated from the registry, leaves it out.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FrontendRow {
    /// The row's registry name.
    pub name: &'static str,
    /// The row's catalogue entry, `kk:<dir>`, as the registry states it.
    pub entry: &'static str,
}

/// The registry row of `kk:t434-literal-equal-prec-regex`: a literal token production and a
/// regex matching it at its whole length, both at one written precedence.
pub const LITERAL_EQUAL_PREC_REGEX: &str = "literal-equal-prec-regex";

/// The registry row of `kk:t430-literal-two-prec`: one literal in two token productions at two
/// precedences.
pub const LITERAL_TWO_TOKEN_PRODUCTIONS: &str = "literal-two-token-productions";

/// The registry row of `kk:t431-literal-keyword-and-token`: one literal as a keyword and in a
/// token production.
pub const LITERAL_KEYWORD_AND_TOKEN_PRODUCTION: &str = "literal-keyword-and-token-production";

/// The registry row of `kk:t433-literal-own-prec-before-regex`: a literal token production and
/// a regex matching it at its whole length at a higher precedence.
pub const LITERAL_OWN_PREC_BELOW_REGEX: &str = "literal-own-prec-below-regex";

/// The registry row of `kk:t435-literal-rule-view`: a literal token production beside a regex
/// matching it, in the view of a rule, a context, a claim or a configuration.
pub const LITERAL_OWN_PREC_IN_RULE_VIEW: &str = "literal-own-prec-in-rule-view";

/// The registry row of `kk:t230-claim-reading`, point claim-modality: the claim type of a claim
/// written with neither one-path nor all-path. The frontend writes the claim's KORE, its type
/// included, so no backend step reads the point.
pub const CLAIM_WITHOUT_PATH_ATTRIBUTE: &str = "claim-without-path-attribute";

/// The registry row of `kk:t230-claim-reading`, point unmentioned-counter: a cell a claim does
/// not mention, the generated counter, on the claim's right side. The frontend writes the
/// claim's KORE, the right side's cells included, so no backend step reads the point.
pub const CLAIM_UNMENTIONED_COUNTER: &str = "claim-unmentioned-counter";

/// The registry rows krust's frontend answers ([`FrontendRow`]), in the registry's order: an
/// explicit list, never a name pattern. Its source is KRS's frontend index,
/// `krs/semantics/kore/FRONTEND-TESTS.toml` (branch `kdfrontcov`, not on main yet), whose
/// entries are the lexer points kompile rejects the texts of, which have no KORE (the two claim
/// rows of `kk:t230-claim-reading` join them: kompile rejects that text, and the claim's KORE is
/// the frontend's writing); the
/// cross-check of this list against that index waits until the index is on main. Until then
/// `tests/backend/open_points.rs` checks each row here against the registry file and the
/// catalogue: a registry row with this entry, whose text kompile rejects (`[text] kompile =
/// "rejects"`, so no KORE of kompile's reaches a backend at the point), and no parameter of
/// [`crate::open_point::PARAMETERS`] shares its entry.
pub const FRONTEND_ROWS: &[FrontendRow] = &[
    FrontendRow {
        name: LITERAL_EQUAL_PREC_REGEX,
        entry: "kk:t434-literal-equal-prec-regex",
    },
    FrontendRow {
        name: LITERAL_TWO_TOKEN_PRODUCTIONS,
        entry: "kk:t430-literal-two-prec",
    },
    FrontendRow {
        name: LITERAL_KEYWORD_AND_TOKEN_PRODUCTION,
        entry: "kk:t431-literal-keyword-and-token",
    },
    FrontendRow {
        name: LITERAL_OWN_PREC_BELOW_REGEX,
        entry: "kk:t433-literal-own-prec-before-regex",
    },
    FrontendRow {
        name: LITERAL_OWN_PREC_IN_RULE_VIEW,
        entry: "kk:t435-literal-rule-view",
    },
    FrontendRow {
        name: CLAIM_WITHOUT_PATH_ATTRIBUTE,
        entry: "kk:t230-claim-reading",
    },
    FrontendRow {
        name: CLAIM_UNMENTIONED_COUNTER,
        entry: "kk:t230-claim-reading",
    },
];
