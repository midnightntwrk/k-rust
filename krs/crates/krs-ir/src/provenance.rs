//! Source ranges and layered provenance.

use std::error::Error;
use std::fmt;

use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::{ByteRange, Position, SourceFileId, StableItemId};

/// A half-open byte range in one exact source-file revision.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct SourceRange {
    /// Source file containing the range.
    pub file: SourceFileId,
    /// Inclusive UTF-8 byte offset.
    pub start_byte: u32,
    /// Exclusive UTF-8 byte offset.
    pub end_byte: u32,
}

impl SourceRange {
    /// Creates a source range from checked in-memory byte offsets.
    ///
    /// # Errors
    ///
    /// Returns an error when either offset exceeds the `u32` wire limit.
    pub fn from_byte_range(
        file: SourceFileId,
        range: ByteRange,
    ) -> Result<Self, SourceRangeOverflow> {
        let start_byte = u32::try_from(range.start()).map_err(|_| SourceRangeOverflow)?;
        let end_byte = u32::try_from(range.end()).map_err(|_| SourceRangeOverflow)?;
        Ok(Self {
            file,
            start_byte,
            end_byte,
        })
    }

    /// Returns the checked in-memory byte range.
    ///
    /// # Errors
    ///
    /// Returns an error if wire data contains reversed offsets.
    pub fn byte_range(&self) -> Result<ByteRange, crate::CoordinateError> {
        ByteRange::new(self.start_byte as usize, self.end_byte as usize)
    }

    /// Creates a half-open range, rejecting reversed offsets.
    ///
    /// # Errors
    ///
    /// Returns [`SourceRangeError`] when `start_byte` is after `end_byte`.
    pub fn new(
        file: SourceFileId,
        start_byte: u32,
        end_byte: u32,
    ) -> Result<Self, SourceRangeError> {
        if ByteRange::new(start_byte as usize, end_byte as usize).is_err() {
            return Err(SourceRangeError {
                start_byte,
                end_byte,
            });
        }
        Ok(Self {
            file,
            start_byte,
            end_byte,
        })
    }
}

/// A source byte offset exceeds the `u32` wire limit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SourceRangeOverflow;

impl fmt::Display for SourceRangeOverflow {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("source byte offset exceeds protocol limits")
    }
}

impl Error for SourceRangeOverflow {}

/// A reversed source range.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SourceRangeError {
    /// Supplied inclusive start.
    pub start_byte: u32,
    /// Supplied exclusive end.
    pub end_byte: u32,
}

impl fmt::Display for SourceRangeError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "source range starts at {} but ends at {}",
            self.start_byte, self.end_byte
        )
    }
}

impl Error for SourceRangeError {}

/// Kind of frame backed by a concrete source or generated-output range.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RangedOriginKind {
    /// Tokens written directly by the author.
    Authored,
    /// Attribute or function-like macro invocation containing authored tokens.
    MacroInvocation,
    /// A range in emitted K or another generated artifact.
    GeneratedArtifact,
    /// A diagnostic range reported by a downstream frontend.
    FrontendDiagnostic,
}

impl RangedOriginKind {
    pub(crate) const fn code(self) -> u8 {
        match self {
            Self::Authored => 0,
            Self::MacroInvocation => 1,
            Self::GeneratedArtifact => 2,
            Self::FrontendDiagnostic => 3,
        }
    }

    pub(crate) fn from_code(code: u8) -> Option<Self> {
        match code {
            0 => Some(Self::Authored),
            1 => Some(Self::MacroInvocation),
            2 => Some(Self::GeneratedArtifact),
            3 => Some(Self::FrontendDiagnostic),
            _ => None,
        }
    }
}

/// Kind of logical transformation that has no honest source range of its own.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TransformationOriginKind {
    /// A field in the descriptor generated from the invocation.
    GeneratedDescriptor,
    /// A node produced by KRS semantic analysis.
    SemanticIr,
    /// A sentence or term in backend-independent Definition IR.
    DefinitionIr,
}

impl TransformationOriginKind {
    pub(crate) const fn code(self) -> u8 {
        match self {
            Self::GeneratedDescriptor => 4,
            Self::SemanticIr => 5,
            Self::DefinitionIr => 6,
        }
    }

    pub(crate) fn from_code(code: u8) -> Option<Self> {
        match code {
            4 => Some(Self::GeneratedDescriptor),
            5 => Some(Self::SemanticIr),
            6 => Some(Self::DefinitionIr),
            _ => None,
        }
    }
}

/// The kind code of an inserted frame, which only an artifact's frame table
/// writes ([`crate::provenance_table`]); the collector wire has no inserted
/// frames. It shares the code space of [`RangedOriginKind::code`] and
/// [`TransformationOriginKind::code`], so no other kind may take it.
pub(crate) const INSERTED_FRAME_CODE: u8 = 7;

/// The kind code of an [`OriginFrame::AuthoredItem`] frame, in the code space of
/// [`INSERTED_FRAME_CODE`]: the collector wire and every frame table write the frame as
/// `[8, file, start, end, start_line, start_column, end_line, end_column]`.
pub(crate) const AUTHORED_ITEM_FRAME_CODE: u8 = 8;

/// Collector frame shape and its kind, derived from its wire code.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum FrameKind {
    Ranged(RangedOriginKind),
    Transformation(TransformationOriginKind),
}

impl FrameKind {
    pub(crate) fn from_code(code: u8) -> Option<Self> {
        RangedOriginKind::from_code(code)
            .map(Self::Ranged)
            .or_else(|| TransformationOriginKind::from_code(code).map(Self::Transformation))
    }
}

/// A node KRS adds to a definition that no authored token denotes: a
/// function of other syntax, which no edit of authored tokens changes on
/// its own. A rendering of authored syntax, once or many times (a
/// `k::bits!` long form, an `else`'s negations, a constant at each use), is
/// authored and carries no such frame.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
#[non_exhaustive]
pub enum InsertedNode {
    /// The test of a partial construct a condition evaluates, stated before
    /// it, every node of the test, and the `andThenBool` that joins it.
    DefinednessTest,
    /// A guard of a looked-up Set-collection instance or computed key, its
    /// fresh name in the pattern, and the conjunctions joining guards.
    LookupGuard,
    /// An occurrence of a variable KRS named for no token, or an alias KRS
    /// adds under such a name: a `k::bits!` binder, the hidden binder of a
    /// field a record update takes from its base, a lookup's fresh name. A
    /// rest KRS names for an authored `..` is authored.
    GeneratedBinder,
    /// A cell frame the language adds, which no `..` denotes: a block-form
    /// rule's computation tail or `have` read's map remainder, the stdin
    /// list's remainder.
    CellFrame,
    /// The scaffolding of a function lifted out of a `let` block or a
    /// `k::matches!`: its production, heads, calls, results and wrappers.
    LocalFunction,
}

impl InsertedNode {
    /// The kind's stable spelling, as serialized.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::DefinednessTest => "definedness_test",
            Self::LookupGuard => "lookup_guard",
            Self::GeneratedBinder => "generated_binder",
            Self::CellFrame => "cell_frame",
            Self::LocalFunction => "local_function",
        }
    }
}

/// One link in a source-to-generated provenance chain.
///
/// The wire representation explicitly distinguishes locations that have real
/// byte ranges from logical transforms. Semantic and Definition IR frames can
/// therefore never acquire a fabricated source range merely to satisfy the
/// data model.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(tag = "frame_type", rename_all = "snake_case")]
pub enum OriginFrame {
    /// Authored source, macro invocation, artifact, or diagnostic location.
    Ranged {
        /// Role of the concrete range.
        kind: RangedOriginKind,
        /// Content-addressed source or generated-artifact byte range.
        range: SourceRange,
        /// Stable item associated with the frame, when applicable.
        #[serde(skip_serializing_if = "Option::is_none")]
        item: Option<StableItemId>,
        /// Stable explanatory label, artifact name, or diagnostic code.
        #[serde(skip_serializing_if = "Option::is_none")]
        label: Option<String>,
    },
    /// Descriptor, semantic IR, or Definition IR transform metadata.
    Transformation {
        /// Logical transformation performed at this layer.
        kind: TransformationOriginKind,
        /// Stable item associated with the transform, when applicable.
        #[serde(skip_serializing_if = "Option::is_none")]
        item: Option<StableItemId>,
        /// Stable field or node identifier, not a rendered diagnostic.
        #[serde(skip_serializing_if = "Option::is_none")]
        label: Option<String>,
    },
    /// The authored item the stack's authored token was written in: the innermost
    /// Rust item, enum variant, or impl or trait item (each with its outer attributes),
    /// or entry of a KRS declaration macro (a `rules!` clause, an `equations!` row, a
    /// `sorts!` entry, ..) whose tokens contain it, with the line and column of its two ends. The
    /// collector, which alone reads the file's text, pushes it right after the
    /// authored frame; a token in no item has none.
    AuthoredItem {
        /// The item's byte range: its first token's start to its last token's end.
        range: SourceRange,
        /// The item's first character: one-based line and Unicode-scalar column.
        start: Position,
        /// The position just after the item's last character (end exclusive, as the
        /// range's end byte is).
        end: Position,
    },
    /// The insertion that produced this node, pushed by the pass that
    /// inserted it. The node keeps the authored frame it had, so its exact
    /// authored range is unchanged.
    Inserted {
        /// What KRS inserted.
        kind: InsertedNode,
        /// The exact authored range of the construct the node serves, when
        /// that is not the stack's own authored frame: a definedness test
        /// serves the construct it tests, while its stack is the copied
        /// operand's.
        #[serde(skip_serializing_if = "Option::is_none")]
        anchor: Option<SourceRange>,
    },
}

impl OriginFrame {
    /// Creates the frame of a node KRS inserted.
    #[must_use]
    pub const fn inserted(kind: InsertedNode, anchor: Option<SourceRange>) -> Self {
        Self::Inserted { kind, anchor }
    }

    /// Creates an authored frame for the first position in an origin stack.
    #[must_use]
    pub fn authored(range: SourceRange) -> Self {
        Self::Ranged {
            kind: RangedOriginKind::Authored,
            range,
            item: None,
            label: None,
        }
    }

    /// Returns whether this is a ranged authored-source frame.
    #[must_use]
    pub const fn is_authored(&self) -> bool {
        matches!(
            self,
            Self::Ranged {
                kind: RangedOriginKind::Authored,
                ..
            }
        )
    }
}

/// Ordered provenance from the authored token toward later representations.
///
/// Inside an artifact root a stack is written as the indexes of its frames in
/// the root's frame table ([`crate::provenance_table`]); on its own, as the
/// array of its frames.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct OriginStack(Vec<OriginFrame>);

impl Serialize for OriginStack {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        crate::provenance_table::serialize_stack(&self.0, serializer)
    }
}

impl OriginStack {
    /// Starts a non-empty origin stack at an authored frame.
    #[must_use]
    pub fn authored(range: SourceRange) -> Self {
        Self(vec![OriginFrame::authored(range)])
    }

    /// Validates frames received across the collector protocol.
    ///
    /// # Errors
    ///
    /// Returns [`OriginStackError`] when the stack is empty or does not begin
    /// with the authored token from which later frames were derived.
    pub fn try_from_frames(frames: Vec<OriginFrame>) -> Result<Self, OriginStackError> {
        match frames.first() {
            None => Err(OriginStackError::Empty),
            Some(frame) if !frame.is_authored() => Err(OriginStackError::FirstFrameNotAuthored),
            Some(_)
                if frames.iter().any(|frame| match frame {
                    OriginFrame::AuthoredItem { start, end, .. } => {
                        start.line() == 0
                            || start.scalar_column() == 0
                            || end.line() == 0
                            || end.scalar_column() == 0
                            || start > end
                    }
                    _ => false,
                }) =>
            {
                Err(OriginStackError::InvalidAuthoredItem)
            }
            Some(_) => Ok(Self(frames)),
        }
    }

    /// Appends a transformation toward the generated representation.
    pub fn push(&mut self, frame: OriginFrame) {
        self.0.push(frame);
    }

    /// Returns the sole exact authored range in this origin stack.
    /// Multiple authored frames must not be resolved by proximity.
    #[must_use]
    pub fn exact_authored_range(&self) -> Option<SourceRange> {
        let mut authored = self.frames().iter().filter_map(|frame| match frame {
            OriginFrame::Ranged {
                kind: RangedOriginKind::Authored,
                range,
                ..
            } => Some(range),
            _ => None,
        });
        let range = authored.next()?.clone();
        if authored.next().is_some() {
            return None;
        }
        Some(range)
    }

    /// Returns frames in authored-to-generated order.
    #[must_use]
    pub fn frames(&self) -> &[OriginFrame] {
        &self.0
    }

    /// The authored item of the stack's authored token ([`OriginFrame::AuthoredItem`]): its
    /// range and the line and column of its two ends; `None` when the token is in no item.
    #[must_use]
    pub fn authored_item(&self) -> Option<(&SourceRange, Position, Position)> {
        self.0.iter().find_map(|frame| match frame {
            OriginFrame::AuthoredItem { range, start, end } => Some((range, *start, *end)),
            _ => None,
        })
    }

    /// The last inserted frame of the stack, the insertion that produced
    /// this node, with its anchor; `None` for a node that renders authored
    /// syntax.
    #[must_use]
    pub fn inserted(&self) -> Option<(InsertedNode, Option<&SourceRange>)> {
        self.0.iter().rev().find_map(|frame| match frame {
            OriginFrame::Inserted { kind, anchor } => Some((*kind, anchor.as_ref())),
            _ => None,
        })
    }
}

impl<'de> Deserialize<'de> for OriginStack {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let frames = crate::provenance_table::deserialize_stack(deserializer)?;
        Self::try_from_frames(frames).map_err(serde::de::Error::custom)
    }
}

/// A provenance chain that cannot trace back to an authored token.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OriginStackError {
    /// The chain had no frames.
    Empty,
    /// The first frame described a later transformation.
    FirstFrameNotAuthored,
    /// An authored item has a zero coordinate or ends before it starts.
    InvalidAuthoredItem,
}

impl fmt::Display for OriginStackError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => formatter.write_str("origin stack must not be empty"),
            Self::FirstFrameNotAuthored => {
                formatter.write_str("origin stack must begin with an authored frame")
            }
            Self::InvalidAuthoredItem => formatter.write_str(
                "an authored item's line and column are one-based and its end is not before its start",
            ),
        }
    }
}

impl Error for OriginStackError {}

#[cfg(test)]
mod tests {
    use super::{FrameKind, OriginFrame, OriginStack, RangedOriginKind, TransformationOriginKind};

    #[test]
    fn exact_authored_range_rejects_missing_and_ambiguous_origins() {
        let origin = crate::testing::authored(3, 8);
        let expected = origin.exact_authored_range().unwrap();
        let mut transformed = origin;
        transformed.push(OriginFrame::Transformation {
            kind: TransformationOriginKind::DefinitionIr,
            item: None,
            label: None,
        });
        transformed.push(OriginFrame::Ranged {
            kind: RangedOriginKind::GeneratedArtifact,
            range: expected.clone(),
            item: None,
            label: None,
        });
        assert_eq!(transformed.exact_authored_range(), Some(expected.clone()));
        transformed.push(OriginFrame::authored(expected));
        assert_eq!(transformed.exact_authored_range(), None);
        assert_eq!(OriginStack(Vec::new()).exact_authored_range(), None);
    }

    /// An inserted frame is typed, serializes under its own frame type, and
    /// leaves the node's authored range as it was; the last one names the
    /// insertion that produced the node.
    #[test]
    fn inserted_frames_are_typed_and_keep_the_authored_range() {
        use super::InsertedNode;
        let mut origin = crate::testing::authored(3, 8);
        let authored = origin.exact_authored_range().unwrap();
        assert_eq!(origin.inserted(), None);
        let anchor = crate::testing::authored(10, 14)
            .exact_authored_range()
            .unwrap();
        origin.push(OriginFrame::inserted(
            InsertedNode::DefinednessTest,
            Some(anchor.clone()),
        ));
        assert_eq!(origin.exact_authored_range(), Some(authored));
        assert_eq!(
            origin.inserted(),
            Some((InsertedNode::DefinednessTest, Some(&anchor)))
        );
        let frame = serde_json::to_value(&origin.frames()[1]).unwrap();
        assert_eq!(frame["frame_type"], "inserted");
        assert_eq!(frame["kind"], "definedness_test");
        assert!(frame.get("anchor").is_some());
        origin.push(OriginFrame::Transformation {
            kind: TransformationOriginKind::DefinitionIr,
            item: None,
            label: None,
        });
        origin.push(OriginFrame::inserted(InsertedNode::GeneratedBinder, None));
        assert_eq!(
            origin.inserted(),
            Some((InsertedNode::GeneratedBinder, None))
        );
        let frame = serde_json::to_value(&origin.frames()[3]).unwrap();
        assert!(frame.get("anchor").is_none());
        let text = serde_json::to_string(&origin).unwrap();
        assert_eq!(serde_json::from_str::<OriginStack>(&text).unwrap(), origin);
        for kind in [
            InsertedNode::DefinednessTest,
            InsertedNode::LookupGuard,
            InsertedNode::GeneratedBinder,
            InsertedNode::CellFrame,
            InsertedNode::LocalFunction,
        ] {
            assert_eq!(
                serde_json::to_value(kind).unwrap(),
                serde_json::Value::from(kind.as_str())
            );
        }
    }

    /// Descriptor provenance records parser nodes, which exist before any
    /// pass inserts a node: a table holding an inserted frame is refused,
    /// built or read.
    #[test]
    fn descriptor_provenance_refuses_inserted_frames() {
        use crate::{
            DescriptorNodeOrigin, DescriptorProvenance, DescriptorProvenanceError, InsertedNode,
            ProvenanceKey, ProvenanceRole,
        };
        let key = ProvenanceKey::new(ProvenanceRole::RuleDeclaration, 0);
        let mut origin = crate::testing::authored(3, 8);
        let authored = DescriptorProvenance::new(
            key.clone(),
            vec![DescriptorNodeOrigin {
                key: key.clone(),
                origin: origin.clone(),
            }],
        )
        .unwrap();
        let text = serde_json::to_string(&authored).unwrap();
        origin.push(OriginFrame::inserted(InsertedNode::CellFrame, None));
        assert_eq!(
            DescriptorProvenance::new(
                key.clone(),
                vec![DescriptorNodeOrigin {
                    key: key.clone(),
                    origin: origin.clone(),
                }],
            ),
            Err(DescriptorProvenanceError::InsertedFrame(key))
        );
        let stack = serde_json::to_string(&origin).unwrap();
        let authored_stack = serde_json::to_string(&crate::testing::authored(3, 8)).unwrap();
        let inserted = text.replace(&authored_stack, &stack);
        assert_ne!(inserted, text);
        let error = serde_json::from_str::<DescriptorProvenance>(&inserted).unwrap_err();
        assert!(error.to_string().contains("inserted frame"), "{error}");
    }

    /// The collector wire and every artifact's frame table write a frame's
    /// kind as these codes, and both decode it through [`FrameKind::from_code`].
    /// Changing a frame code requires advancing `collector::VERSION` and the
    /// schema versions of the artifacts.
    #[test]
    fn collector_frame_codes() {
        let ranged = [
            RangedOriginKind::Authored,
            RangedOriginKind::MacroInvocation,
            RangedOriginKind::GeneratedArtifact,
            RangedOriginKind::FrontendDiagnostic,
        ];
        let transformations = [
            TransformationOriginKind::GeneratedDescriptor,
            TransformationOriginKind::SemanticIr,
            TransformationOriginKind::DefinitionIr,
        ];
        for kind in ranged {
            let expected = match kind {
                RangedOriginKind::Authored => 0,
                RangedOriginKind::MacroInvocation => 1,
                RangedOriginKind::GeneratedArtifact => 2,
                RangedOriginKind::FrontendDiagnostic => 3,
            };
            assert_eq!(kind.code(), expected);
            assert_eq!(RangedOriginKind::from_code(kind.code()), Some(kind));
            assert_eq!(
                FrameKind::from_code(kind.code()),
                Some(FrameKind::Ranged(kind))
            );
            assert_eq!(TransformationOriginKind::from_code(kind.code()), None);
        }
        for kind in transformations {
            let expected = match kind {
                TransformationOriginKind::GeneratedDescriptor => 4,
                TransformationOriginKind::SemanticIr => 5,
                TransformationOriginKind::DefinitionIr => 6,
            };
            assert_eq!(kind.code(), expected);
            assert_eq!(TransformationOriginKind::from_code(kind.code()), Some(kind));
            assert_eq!(
                FrameKind::from_code(kind.code()),
                Some(FrameKind::Transformation(kind))
            );
            assert_eq!(RangedOriginKind::from_code(kind.code()), None);
        }
        assert_eq!(super::INSERTED_FRAME_CODE, 7);
        assert_eq!(super::AUTHORED_ITEM_FRAME_CODE, 8);
        for code in [
            super::INSERTED_FRAME_CODE,
            super::AUTHORED_ITEM_FRAME_CODE,
            u8::MAX,
        ] {
            assert_eq!(RangedOriginKind::from_code(code), None);
            assert_eq!(TransformationOriginKind::from_code(code), None);
            assert_eq!(FrameKind::from_code(code), None);
        }
    }
}
