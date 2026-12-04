//! The section headers of a K text: the line comments, by the outer parser's reading of its
//! layout (`parse_with_comments`), whose body is a rule of dashes and a name, such as
//!
//! ```text
//!   // ---------------------------------------------------------------- answers
//! ```
//!
//! A header is a `//` comment that begins its line; its body (the text after `//`) is
//! whitespace, a run of at least [`MIN_RULE_DASHES`] `-`, whitespace, and the name, which runs
//! to the end of the comment less its trailing whitespace and any trailing whitespace-led run of
//! at least three `-`. Only a comment's own text is read, never the K around it: a `//` inside a
//! string literal or a bubble is no comment of the outer reading, so it is no header.
//!
//! Each header is found once per comment the parse reports, so the scan is linear in the
//! comments' total length after the parse.

use std::path::Path;

use sha1::{Digest, Sha1};

use super::{CommentKind, ParseError, parse_with_comments};

/// The fewest dashes of a header's rule. A comment with a shorter rule, such as `// ---- name`,
/// is a sub-heading inside a section, not a section (KRS's ruling on kore.k's sections,
/// 2026-12-04): kore.k writes its sections with a rule of 64 dashes.
pub const MIN_RULE_DASHES: usize = 32;

/// One section header: its name, the 1-based line its comment starts on, and the number of
/// dashes of its leading rule.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SectionHeader {
    pub name: String,
    pub first_line: u32,
    pub rule_dashes: usize,
}

/// The section headers of one K file, with the identity of what was read.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceSections {
    /// The path as given.
    pub path: String,
    /// The git blob id of the content read ([`git_blob_id`]).
    pub blob: String,
    pub sections: Vec<SectionHeader>,
}

/// The section headers of the K text `input` (named `source` in a parse error), in source
/// order. A text the outer parser refuses has none: the error is returned.
pub fn section_headers(source: &str, input: &str) -> Result<Vec<SectionHeader>, ParseError> {
    let (_, comments) = parse_with_comments(source, input)?;
    Ok(comments
        .iter()
        .filter(|comment| comment.kind == CommentKind::Line && comment.begins_line)
        .filter_map(|comment| {
            let text = &input[comment.span.start.offset..comment.span.end.offset];
            header_name(text.strip_prefix("//")?).map(|(name, rule_dashes)| SectionHeader {
                name: name.to_owned(),
                first_line: comment.span.start.line,
                rule_dashes,
            })
        })
        .collect())
}

/// The section headers of the K file at `path`, read from disk, with its path and blob id.
pub fn source_sections(path: &Path) -> Result<SourceSections, String> {
    let bytes =
        std::fs::read(path).map_err(|error| format!("cannot read {}: {error}", path.display()))?;
    let input = std::str::from_utf8(&bytes)
        .map_err(|error| format!("{} is not UTF-8: {error}", path.display()))?;
    let label = path.display().to_string();
    let sections = section_headers(&label, input)
        .map_err(|error| format!("{label} does not parse as K: {error}"))?;
    Ok(SourceSections {
        path: label,
        blob: git_blob_id(&bytes),
        sections,
    })
}

/// The git blob id of `content`: the lowercase hex SHA-1 of `blob <len>\0` followed by it.
pub fn git_blob_id(content: &[u8]) -> String {
    let mut hasher = Sha1::new();
    hasher.update(format!("blob {}\0", content.len()).as_bytes());
    hasher.update(content);
    hasher
        .finalize()
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

/// The name and rule length of a header whose comment body (after `//`) is `body`, or none when
/// `body` is not a header's.
fn header_name(body: &str) -> Option<(&str, usize)> {
    let after_space = body.trim_start_matches(is_space);
    if after_space.len() == body.len() {
        return None;
    }
    let after_rule = after_space.trim_start_matches('-');
    let rule_dashes = after_space.len() - after_rule.len();
    if rule_dashes < MIN_RULE_DASHES {
        return None;
    }
    let name = after_rule.trim_start_matches(is_space);
    if name.len() == after_rule.len() {
        return None;
    }
    let name = name.trim_end_matches(is_space);
    let before_dashes = name.trim_end_matches('-');
    let before_space = before_dashes.trim_end_matches(is_space);
    let name = if name.len() - before_dashes.len() >= 3 && before_space.len() < before_dashes.len()
    {
        before_space
    } else {
        name
    };
    // A second rule where the name would be names nothing: the comment is a bare rule.
    (!name.chars().all(|character| character == '-')).then_some((name, rule_dashes))
}

fn is_space(character: char) -> bool {
    matches!(character, ' ' | '\t')
}
