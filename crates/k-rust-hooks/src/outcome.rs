//! What an evaluation gives.

use crate::value::Value;

/// A class of values the definition leaves to the implementation, which an outcome may carry.
///
/// The host maps each class to its own classification of implementation-chosen values (k-rust's
/// `ChosenClass`, named in `docs/compatibility.md`, "Implementation-chosen hook values"), which an
/// execution marks and a proof withholds.
///
/// Closed on purpose (not `#[non_exhaustive]`): a new class is a new ABI tag and a new kink
/// judgement, so every match on it, the krs-hooks mirror included, must fail to compile until it
/// handles the class.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ChosenClass {
    /// An outcome where the hook's description gives none and excludes no value: `\bottom` and
    /// every value of the result sort are models. Every [`Undefinedness::Undescribed`] outcome is
    /// of this class.
    OutsideDomain,
}

impl ChosenClass {
    /// The class's name in `docs/compatibility.md`.
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Self::OutsideDomain => "outside-domain",
        }
    }
}

/// Another outcome some model gives an application whose outcome the description leaves open.
///
/// The host chooses among the provider's own pick and its alternatives under a test-only
/// sampling seed (k-rust's `choice_sampling`), so a provider holds no state and reads no seed.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Alternative {
    /// This value.
    Value(Value),
    /// The application's argument at this index (from 0), as the host received it: the term
    /// itself, whatever its reading was. A description that says nothing of a non-point says
    /// nothing against the argument being the result either, and the provider never sees a
    /// `Mismatch` argument's term, so it cannot name it as a value.
    Argument(usize),
}

/// What makes an application `\bottom`.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Undefinedness {
    /// `\bottom` in every model: the text states the undefinedness, or characterises the value
    /// so that no element satisfies it on these arguments.
    Stated,
    /// `\bottom` is one model's answer, beside every value of the result sort: the description
    /// covers only some arguments and says nothing of these. Class
    /// [`ChosenClass::OutsideDomain`].
    Undescribed {
        /// Values some other model gives, which the host may take instead of `\bottom` under a
        /// sampling seed that says so. Empty when the arguments give none (the host then
        /// samples nothing).
        alternatives: Vec<Alternative>,
    },
}

/// The outcome of an evaluation.
///
/// A stop (interrupt, deadline, poll bound, wasm fuel) is not an outcome: it is the `Err` of
/// [`HookProvider::evaluate`](crate::HookProvider::evaluate).
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Outcome {
    /// The application's value, in every model the provider is.
    Value(Value),
    /// The application is `\bottom`.
    Undefined(Undefinedness),
    /// A value the definition leaves to the implementation: `value` is the provider's pick, of
    /// class `class`; each of `alternatives` is another model's. An execution takes `value` and
    /// marks it; a proof withholds it.
    Chosen {
        /// The provider's pick.
        value: Value,
        /// Why it is open.
        class: ChosenClass,
        /// Other models' values, which the host may take instead under a sampling seed.
        alternatives: Vec<Alternative>,
    },
    /// The provider gives no outcome on these readings (an argument it needs is `Opaque`): the
    /// application stays unevaluated.
    NotApplicable,
    /// The evaluation failed (a trap, a panic, a broken invariant): a hook failure on the run,
    /// never `\bottom`, since `\bottom` would be a claim about the hook's meaning.
    Failed(String),
}

impl Outcome {
    /// The class the outcome carries: a chosen value's, and `outside-domain` for an undescribed
    /// `\bottom`.
    #[must_use]
    pub fn chosen_class(&self) -> Option<ChosenClass> {
        match self {
            Self::Chosen { class, .. } => Some(*class),
            Self::Undefined(Undefinedness::Undescribed { .. }) => Some(ChosenClass::OutsideDomain),
            Self::Value(_)
            | Self::Undefined(Undefinedness::Stated)
            | Self::NotApplicable
            | Self::Failed(_) => None,
        }
    }

    /// The outcome's alternatives (empty for an outcome that has none).
    #[must_use]
    pub fn alternatives(&self) -> &[Alternative] {
        match self {
            Self::Chosen { alternatives, .. }
            | Self::Undefined(Undefinedness::Undescribed { alternatives }) => alternatives,
            Self::Value(_)
            | Self::Undefined(Undefinedness::Stated)
            | Self::NotApplicable
            | Self::Failed(_) => &[],
        }
    }
}
