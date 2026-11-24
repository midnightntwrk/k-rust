//! K3's comparison: a case's own K sentences, as its source emits them and as the source
//! `krs expand` prints for it emits them, compared raw and after the normalization that equates
//! spellings with one meaning in K:
//!
//! - alpha-renaming: variables are renamed `V0`, `V1`, ... in order of first appearance;
//! - `<k> A => B ... </k>` ≡ `<k> A ~> T:K => B ~> T:K </k>`, and `<k> A ... </k>` ≡
//!   `<k> A ~> T:K </k>`, when `T` occurs nowhere else in the sentence;
//! - an anonymous frame `...` ≡ a named frame variable that occurs once, at the end of its cell,
//!   and ≡ the anonymous variable `_` there, which is such a variable;
//! - a generated sentence label, the item path `label(<namespace>--…--<item>)` or the digest
//!   `label(krsRule_<digest>)`, is `label(krsRule_DIGEST)`, and a lifted local function's symbol,
//!   `krsLocal_<digest>`, is `krsLocal_DIGEST`: both name the sentence's source, not its
//!   meaning;
//! - a variable that occurs once in its sentence is the anonymous variable: `X:Int` ≡ `_:Int`
//!   ([`once_used_as_anonymous`]).
//!
//! [`case_k`], the K the table records, is the emitted K under every rule but the last: it keeps
//! each variable the emitter names, so a table entry shows the K as written.

use std::collections::{BTreeMap, BTreeSet};

/// What K3 found for one case.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Closure {
    /// The printed source emits the case's sentences byte for byte.
    Identical,
    /// The sentences are equal after normalization.
    Normalized,
    /// The sentences differ after normalization: the original and the printed ones, normalized.
    Different {
        /// The case's own sentences, normalized.
        original: Vec<String>,
        /// The printed source's sentences for the case, normalized.
        printed: Vec<String>,
    },
    /// The printed source, or `krs expand` itself, refuses the case: what it reported.
    Refused(String),
}

impl Closure {
    /// The form's column in K3's counts.
    #[must_use]
    pub const fn column(&self) -> &'static str {
        match self {
            Self::Identical => "byte-identical",
            Self::Normalized => "equal after normalization",
            Self::Different { .. } => "different",
            Self::Refused(_) => "printed surface refused",
        }
    }

    /// Whether the case meets K3.
    #[must_use]
    pub const fn conforms(&self) -> bool {
        matches!(self, Self::Identical | Self::Normalized)
    }

    /// The signature `pending.toml` records for a deviation.
    #[must_use]
    pub fn signature(&self) -> String {
        match self {
            Self::Refused(reported) => format!("printed surface refused: {reported}"),
            other => other.column().to_owned(),
        }
    }
}

/// The sentences of emitted K text: each line indented at most two spaces starts one, and the
/// more deeply indented lines after it continue it. Module headers, imports, and `endmodule`
/// are left out, and so are the comments that name the Rust source rather than the K
/// ([`krs_test_support::without_source_comments`]): the artifact's header (the comment lines
/// that open it), the `// KRS` line above a sentence, which a case and its printed source
/// spell differently for one sentence (a shorthand branch and the equation fn `krs expand`
/// prints for it), and the ` /* NAME */` after a constant's literal. Rustdoc, capability lines
/// and any other comment stay sentences.
#[must_use]
pub fn sentences(text: &str) -> Vec<String> {
    let mut sentences = Vec::<String>::new();
    let mut open = false;
    for line in krs_test_support::without_source_comments(text).lines() {
        let indent = line.len() - line.trim_start().len();
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if indent <= 2 {
            open = !(trimmed.starts_with("module ")
                || trimmed == "endmodule"
                || trimmed.starts_with("imports ")
                || trimmed.starts_with("requires "));
            if open {
                sentences.push(trimmed.to_owned());
            }
        } else if open && let Some(last) = sentences.last_mut() {
            last.push('\n');
            last.push_str(trimmed);
        }
    }
    sentences
}

/// The sentences of `definition` that `base` lacks, counted as a multiset, in order.
#[must_use]
pub fn additions(definition: &[String], base: &[String]) -> Vec<String> {
    let mut remaining = BTreeMap::<&str, usize>::new();
    for sentence in base {
        *remaining.entry(sentence.as_str()).or_default() += 1;
    }
    definition
        .iter()
        .filter(|sentence| match remaining.get_mut(sentence.as_str()) {
            Some(count) if *count > 0 => {
                *count -= 1;
                false
            }
            _ => true,
        })
        .cloned()
        .collect()
}

/// Compare a case's own sentences with the printed source's.
#[must_use]
pub fn compare(original: &[String], printed: &[String]) -> Closure {
    let sorted = |sentences: &[String]| {
        let mut sentences = sentences.to_vec();
        sentences.sort();
        sentences
    };
    if sorted(original) == sorted(printed) {
        return Closure::Identical;
    }
    let normalized = |sentences: &[String]| {
        let mut sentences = sentences
            .iter()
            .map(|text| normalize(text))
            .collect::<Vec<_>>();
        sentences.sort();
        sentences
    };
    let (original, printed) = (normalized(original), normalized(printed));
    if original == printed {
        Closure::Normalized
    } else {
        Closure::Different { original, printed }
    }
}

/// A case's K as `expected.toml` records it: the sentences it adds to its base, each
/// normalized, with the case's tag (which names its command, its label, and its other items)
/// written `TAG`, in sorted order, one sentence per paragraph. The tag is spelled as written, in
/// upper case, and capitalized, as a label derived from a fn `case_<tag>` writes it
/// (`caseD3ff6113` for the tag `d3ff6113`).
#[must_use]
pub fn case_k(additions: &[String], tag: &str) -> String {
    let upper = tag.to_uppercase();
    let mut characters = tag.chars();
    let capitalized = characters
        .next()
        .map(|first| first.to_uppercase().chain(characters).collect::<String>())
        .unwrap_or_default();
    let mut sentences = additions
        .iter()
        .map(|sentence| {
            recorded(sentence)
                .replace(tag, "TAG")
                .replace(&upper, "TAG")
                .replace(&capitalized, "TAG")
        })
        .collect::<Vec<_>>();
    sentences.sort();
    let mut text = sentences.join("\n\n");
    text.push('\n');
    text
}

/// Whether two recorded K texts ([`case_k`]), a child twin's read at its twin's place and its
/// twin's, are one K ([`krs_test_support::class_matrix::child_twins`]): equal as recorded, or
/// after the rules below, each applied to both sides, then K3's reading of a variable used once
/// as `_` ([`once_used_as_anonymous`]) and the renaming:
///
/// - a computation cell's explicit rest, `<c> A ~> T:K => B ~> T:K </c>`, is its frame, `<c> A
///   => B ... </c>`, where `T` occurs nowhere else, and `<c> A ~> T:K </c>` is `<c> A ... </c>`
///   where it occurs once, at any computation cell, as K3's own normalization reads `k`'s: a
///   readable record writes a computation child's kept rest as the rest variable, a `cells!`
///   record as the frame, and both say that the rest is kept unchanged;
/// - a map of one entry built over the empty map, `.Map [ K <- V ]`, is `K |-> V` (the language
///   reference: "one entry is `K |-> V`, which is `.Map [ K <- V ]` whatever `K` is");
/// - a map written over the rest `R` its subject binds beside the same key, `K |-> A R => R [ K
///   <- B ]`, is `K |-> A R => K |-> B R`: `R` holds no entry of `K`, which the subject's join
///   took out, so the update is the join;
/// - a cell's unit beside its frame, `<c> .Map ... </c>` (`.K`, `.List`, `.Set` alike), and its
///   frame alone, `<c> ... </c>`, match every content of the cell, as `_` does;
/// - an anonymous variable of a list, map or set cell's own sort at its content's edge, `<c>
///   _:List ..`, constrains nothing `_` does not: the cell's content has that sort; nor does the
///   wildcard that is a cell's whole content, `<c> _:Int </c>`, which KRS writes with its sort;
/// - a cell whose whole content is one parenthesized rewrite, `<c> (A => B) </c>`, is `<c> A => B
///   </c>`, only where the parentheses hold the whole content and a rewrite at their top level:
///   parentheses group and denote nothing, so both are the rewrite of the cell's content (a
///   single-body rule's `k::rewrite!` in a group's record is printed in them, at a top-level
///   cell without).
#[must_use]
pub fn twin_equal(child: &str, twin: &str) -> bool {
    child == twin || twin_normal(child) == twin_normal(twin)
}

/// A recorded K text under [`twin_equal`]'s rules, renamed again.
fn twin_normal(text: &str) -> String {
    let original = text;
    let mut text = original.to_owned();
    let all = tokens(original);
    let occurrences = |name: &str| all.iter().filter(|token| **token == name).count();
    for variable in variables(&all) {
        let rest = format!(" ~> {variable}:K");
        if occurrences(variable) == 2 && text.matches(&rest).count() == 2 {
            if let Some(at) = text.find(&format!("{rest} => ")) {
                text.replace_range(at..at + rest.len(), "");
                if let Some(close) = text.find(&format!("{rest} </")) {
                    text.replace_range(close..close + rest.len(), " ...");
                }
            }
        } else if occurrences(variable) == 1
            && let Some(close) = text.find(&format!("{rest} </"))
        {
            text.replace_range(close..close + rest.len(), " ...");
        }
    }
    let mut text = map_updates(&content_rewrites(&text));
    for unit in [".K", ".Map", ".List", ".Set"] {
        text = text.replace(&format!("> {unit} ... </"), "> _ </");
    }
    let mut text = once_used_as_anonymous(&text.replace("> ... </", "> _ </"));
    for sort in ["List", "Map", "Set"] {
        text = text
            .replace(&format!("> _:{sort} "), "> _ ")
            .replace(&format!(" _:{sort} </"), " _ </");
    }
    renamed(&whole_content_wildcards(&text))
}

/// `text` with each cell whose whole content is a wildcard, `<c> _:S </c>`, written `<c> _ </c>`:
/// the content of a cell has the cell's sort, so the wildcard of that sort matches every content,
/// as the frame alone does ([`twin_equal`]).
fn whole_content_wildcards(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(found) = rest.find("> _:") {
        let sort_start = found + "> _:".len();
        let sort_len = rest[sort_start..]
            .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .unwrap_or(rest.len() - sort_start);
        let after = sort_start + sort_len;
        if sort_len > 0 && rest[after..].starts_with(" </") {
            out.push_str(&rest[..found]);
            out.push_str("> _");
        } else {
            out.push_str(&rest[..after]);
        }
        rest = &rest[after..];
    }
    out.push_str(rest);
    out
}

/// `text` with the parentheses of each cell's whole content that is one rewrite taken away, as
/// [`twin_equal`] says: `<c> (A => B) </c>` is `<c> A => B </c>`.
fn content_rewrites(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(found) = rest.find("> (") {
        let open = found + 2;
        out.push_str(&rest[..open]);
        let after = &rest[open..];
        // The tag the parenthesis follows opens a cell: `<name>`, no closing tag.
        let tag_start = rest[..=found].rfind('<');
        let opens_cell = tag_start.is_some_and(|start| {
            let name = &rest[start + 1..found];
            !name.is_empty()
                && name
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
        });
        let mut depth = 0usize;
        let mut close = None;
        let mut rewrite = false;
        for (index, character) in after.char_indices() {
            match character {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 {
                        close = Some(index);
                        break;
                    }
                }
                '=' if depth == 1 && after[index..].starts_with("=> ") => rewrite = true,
                _ => {}
            }
        }
        match close {
            Some(close) if opens_cell && rewrite && after[close + 1..].starts_with(" </") => {
                out.push_str(&after[1..close]);
                rest = &after[close + 1..];
            }
            _ => {
                out.push('(');
                rest = &after[1..];
            }
        }
    }
    out.push_str(rest);
    out
}

/// `text` with each one-entry update `M [ K <- V ]` read as a join where [`twin_equal`] says it
/// is one: over `.Map`, and over a rest `R` written beside `K |-> ` on the rewrite's left.
fn map_updates(text: &str) -> String {
    let mut out = text.to_owned();
    let mut from = 0;
    while let Some(found) = out[from..].find(" [ ") {
        let open = from + found;
        let base_start = out[..open].rfind(' ').map_or(0, |space| space + 1);
        let base = out[base_start..open].to_owned();
        let Some(close) = out[open..].find(" ]").map(|close| open + close) else {
            break;
        };
        let inner = out[open + 3..close].to_owned();
        let Some((key, value)) = inner.split_once(" <- ") else {
            from = close;
            continue;
        };
        let joined = if base == ".Map" {
            Some(format!("{key} |-> {value}"))
        } else if out[..base_start].contains(&format!("{key} |-> ")) && base.ends_with(":Map") {
            let rest = base.split(':').next().unwrap_or_default();
            out[..base_start]
                .contains(&format!(" {rest}:Map"))
                .then(|| format!("{key} |-> {value} {base}"))
        } else {
            None
        };
        match joined {
            Some(joined) => {
                out.replace_range(base_start..close + 2, &joined);
                from = base_start + joined.len();
            }
            None => from = close,
        }
    }
    out
}

/// The tokens of a sentence: runs of identifier characters, and every other character alone.
fn tokens(text: &str) -> Vec<&str> {
    let mut tokens = Vec::new();
    let mut start = None;
    for (index, character) in text.char_indices() {
        let word = character.is_alphanumeric() || character == '_' || character == '\'';
        match (word, start) {
            (true, None) => start = Some(index),
            (false, Some(begin)) => {
                tokens.push(&text[begin..index]);
                start = None;
            }
            _ => {}
        }
        if !word {
            tokens.push(&text[index..index + character.len_utf8()]);
        }
    }
    if let Some(begin) = start {
        tokens.push(&text[begin..]);
    }
    tokens
}

/// The variables of a sentence: every name written `Name:Sort`, capitalized or starting with `_`.
/// A configuration variable, `$PGM:Stmt`, is named by the program's input and keeps its name, and
/// the anonymous variable `_`, written with its sort or without, names none: each occurrence is
/// a variable of its own, which one name for all of them would equate.
fn variables<'a>(tokens: &[&'a str]) -> Vec<&'a str> {
    let mut found = Vec::new();
    for (index, window) in tokens.windows(2).enumerate() {
        let (name, colon) = (window[0], window[1]);
        if index > 0 && tokens[index - 1] == "$" {
            continue;
        }
        let starts = name
            .chars()
            .next()
            .is_some_and(|first| first.is_uppercase() || first == '_');
        if colon == ":" && starts && name != "_" && !found.contains(&name) {
            found.push(name);
        }
    }
    found
}

/// One sentence normalized as the module documentation says.
#[must_use]
pub fn normalize(sentence: &str) -> String {
    renamed(&once_used_as_anonymous(&spelled(sentence)))
}

/// One sentence as [`case_k`] records it: [`normalize`] without its reading of a variable used
/// once as `_`.
fn recorded(sentence: &str) -> String {
    renamed(&spelled(sentence))
}

/// The sentence with its frames and generated labels normalized, its variables as written.
fn spelled(sentence: &str) -> String {
    let mut text = sentence.to_owned();
    let all = tokens(sentence);
    let occurrences = |name: &str| all.iter().filter(|token| **token == name).count();
    for variable in variables(&all) {
        let annotated = |sort: &str| format!(" ~> {variable}:{sort}");
        // An explicit computation rest on both sides of `k`'s rewrite, or alone: both rewritten
        // or neither, so another cell's rest (an instance's computation child) stays as written.
        let rest = annotated("K");
        if occurrences(variable) == 2
            && text.matches(&rest).count() == 2
            && text.contains(&format!("{rest} </k>"))
        {
            text = text.replacen(&format!("{rest} => "), " => ", 1);
            text = text.replacen(&format!("{rest} </k>"), " ... </k>", 1);
        } else if occurrences(variable) == 1 && text.contains(&format!("{rest} </k>")) {
            text = text.replacen(&format!("{rest} </k>"), " ... </k>", 1);
        }
        // A named frame used once, at the end of its cell.
        if occurrences(variable) == 1 {
            for sort in ["Map", "List", "Set", "Bag"] {
                let frame = format!(" {variable}:{sort} </");
                if text.contains(&frame) {
                    text = text.replacen(&frame, " ... </", 1);
                }
            }
        }
    }
    // The anonymous variable as a frame: after an item, at the end of its cell, of a sort a
    // named frame above has (KRS writes it with its sort, `_:Map`) or without one.
    for frame in [" _ </", " _:Map </", " _:List </", " _:Set </", " _:Bag </"] {
        let mut framed = String::with_capacity(text.len());
        let mut rest = text.as_str();
        while let Some(index) = rest.find(frame) {
            let before = &rest[..index];
            framed.push_str(before);
            framed.push_str(if before.ends_with('>') {
                frame
            } else {
                " ... </"
            });
            rest = &rest[index + frame.len()..];
        }
        framed.push_str(rest);
        text = framed;
    }
    generated_labels(&text)
}

/// The variables K reserves, whose name is their meaning: a context's hole and a context alias's
/// place.
const RESERVED_VARIABLES: &[&str] = &["HOLE", "HERE"];

/// `text` with each variable that occurs once in it written `_`, its sort kept: `X:Int` is
/// `_:Int`.
///
/// A rule's variable that occurs once is matched and never used: no other occurrence equates it
/// with another part of the subject, and nothing on the right-hand side or in a condition reads
/// it. It constrains the match by its sort only, which is what the anonymous variable of that
/// sort does, so the two spell one rule. A claim's or an equation's left-hand variable is the
/// same: it is quantified over every term of its sort, as `_` is. The emitted K has no other
/// once-used variable that this would change:
/// - an existential `?X` (`#[k::exists]`, a claim's) and a fresh `!X` are no anonymous
///   variables, so a variable written after `?` or `!` is kept, and so is a configuration
///   variable `$X` ([`variables`]);
/// - a context's `HOLE` and an alias's `HERE` name the hole by their name, and are kept;
/// - a variable written only on a rule's right-hand side, which `_` would not mean, is refused
///   before any K is emitted, and a claim's right-hand side writes its unknowns `?X`; a desugar
///   clause's right-hand variable (KF-046) is listed again in its `unboundVariables(X)`, so it
///   occurs twice, and a `_` there means what a variable used once there does.
///
/// A variable's occurrences are the tokens that spell it outside a sort position (after `:` or
/// `:>`), where a sort of the same name is written, so the count does not change when the
/// variables are renamed.
fn once_used_as_anonymous(text: &str) -> String {
    let all = tokens(text);
    let sort_position = |index: usize| {
        (index > 0 && all[index - 1] == ":")
            || (index > 1 && all[index - 1] == ">" && all[index - 2] == ":")
    };
    let once = variables(&all)
        .into_iter()
        .filter(|name| !RESERVED_VARIABLES.contains(name))
        .filter(|name| {
            let mut at = all
                .iter()
                .enumerate()
                .filter(|(index, token)| *token == name && !sort_position(*index))
                .map(|(index, _)| index);
            match (at.next(), at.next()) {
                (Some(index), None) => index == 0 || !matches!(all[index - 1], "?" | "!" | "$"),
                _ => false,
            }
        })
        .collect::<BTreeSet<_>>();
    all.iter()
        .enumerate()
        .map(|(index, token)| {
            if once.contains(token) && !sort_position(index) {
                "_"
            } else {
                token
            }
        })
        .collect()
}

/// `text` with its variables renamed `V0`, `V1`, .. in order of first appearance.
fn renamed(text: &str) -> String {
    let all = tokens(text);
    let renamed = variables(&all)
        .into_iter()
        .enumerate()
        .map(|(index, name)| (name, format!("V{index}")))
        .collect::<BTreeMap<_, _>>();
    all.iter()
        .map(|token| renamed.get(token).map_or(*token, String::as_str))
        .collect()
}

/// `text` with the digest of every generated sentence label, `krsRule_<hex>`, and of every lifted
/// local function's symbol, `krsLocal_<hex>`, written `DIGEST`, and every item-path label,
/// `<namespace>--…--<item>`, written `krsRule_DIGEST`.
fn generated_labels(text: &str) -> String {
    // The digests first: `digests` would read the `D` of a written `krsRule_DIGEST` as a digit.
    let text = ["krsRule_", "krsLocal_"]
        .into_iter()
        .fold(text.to_owned(), |text, prefix| digests(&text, prefix));
    item_path_labels(&text)
}

/// `text` with every item-path label written `krsRule_DIGEST`: a maximal run of label characters
/// (ASCII letters, digits, `_`, `-`) that is a lowercase namespace and one or more identifiers,
/// each after `--`. K syntax writes no such run otherwise: its operators are spaced from their
/// operands, and a variable or a sort starts with an uppercase letter.
fn item_path_labels(text: &str) -> String {
    let label_character =
        |character: char| character.is_ascii_alphanumeric() || "_-".contains(character);
    let identifier = |part: &str| {
        part.chars()
            .next()
            .is_some_and(|first| first.is_ascii_alphabetic() || first == '_')
            && part
                .chars()
                .all(|character| character.is_ascii_alphanumeric() || character == '_')
    };
    let item_path = |run: &str| {
        let mut parts = run.split("--");
        let namespace = parts.next().unwrap_or_default();
        namespace
            .chars()
            .next()
            .is_some_and(|first| first.is_ascii_lowercase())
            && namespace.chars().all(|character| {
                character.is_ascii_lowercase() || character.is_ascii_digit() || character == '_'
            })
            && run.contains("--")
            && parts.all(identifier)
    };
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(start) = rest.find(label_character) {
        let (before, from) = rest.split_at(start);
        out.push_str(before);
        let end = from
            .find(|character| !label_character(character))
            .unwrap_or(from.len());
        let (run, after) = from.split_at(end);
        out.push_str(if item_path(run) {
            "krsRule_DIGEST"
        } else {
            run
        });
        rest = after;
    }
    out.push_str(rest);
    out
}

/// `text` with the hex digits after each `prefix` written `DIGEST`.
fn digests(text: &str, prefix: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(index) = rest.find(prefix) {
        let (before, after) = rest.split_at(index + prefix.len());
        out.push_str(before);
        let digits = after
            .find(|character: char| !character.is_ascii_hexdigit())
            .unwrap_or(after.len());
        out.push_str(if digits > 0 { "DIGEST" } else { "" });
        rest = &after[digits..];
    }
    out.push_str(rest);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Only `k`'s rest is read as its `...`: another cell's computation rest, an instance's
    /// computation child's, keeps both its occurrences.
    #[test]
    fn another_cell_s_computation_rest_is_kept_on_both_sides() {
        assert_eq!(
            normalize("<k> c ( X:Int ) => .K ... </k> <tk> Y:KItem ~> T:K => X:Int ~> T:K </tk>"),
            "<k> c ( V0:Int ) => .K ... </k> <tk> _:KItem ~> V1:K => V0:Int ~> V1:K </tk>"
        );
    }

    /// A cell's whole content that is one parenthesized rewrite is that rewrite; parentheses
    /// that hold part of the content, or no rewrite at their top level, are kept.
    #[test]
    fn a_whole_content_rewrite_in_parentheses_is_the_rewrite() {
        assert!(twin_equal(
            "<k> c </k>\n<tn> (V1:Int => V0:Int) </tn>",
            "<k> c </k>\n<tn> V1:Int => V0:Int </tn>"
        ));
        // A cell's frame alone and the wildcard of its sort as its whole content match alike.
        for (frame, wildcard) in [
            ("<tn> ... </tn>", "<tn> _:Int </tn>"),
            ("<tk> .K ... </tk>", "<tk> _:K </tk>"),
            ("<tl> ... </tl>", "<tl> _:List </tl>"),
        ] {
            assert!(
                twin_equal(
                    &format!("<k> c </k>\n{frame}"),
                    &format!("<k> c </k>\n{wildcard}")
                ),
                "{frame} {wildcard}"
            );
        }
        assert!(!twin_equal(
            "<k> c </k>\n<tn> _:Int => 1 </tn>",
            "<k> c </k>\n<tn> 2 => 1 </tn>"
        ));
        assert_eq!(
            content_rewrites("<tl> (_ => ListItem(V0:Int)) </tl> <k> (c => .K) ... </k>"),
            "<tl> _ => ListItem(V0:Int) </tl> <k> (c => .K) ... </k>"
        );
        assert_eq!(
            content_rewrites("<tn> (f ( X => Y )) </tn> <tm> (A) => B </tm>"),
            "<tn> (f ( X => Y )) </tn> <tm> (A) => B </tm>"
        );
    }

    #[test]
    fn the_anonymous_variable_keeps_its_name_at_every_occurrence() {
        assert_eq!(
            normalize("<k> _:KItem ~> c ( X:KItem , _ ) => X:KItem ... </k>"),
            "<k> _:KItem ~> c ( V0:KItem , _ ) => V0:KItem ... </k>"
        );
    }

    #[test]
    fn a_variable_used_once_is_the_anonymous_variable() {
        // A head `_` of a `for Stmt` clause and the binder of its sort its print writes.
        assert_eq!(
            normalize("rule [drop]:\n<k> _Stmt:Stmt => .K ... </k>"),
            normalize("rule [drop]:\n<k> _:Stmt => .K ... </k>")
        );
        assert_eq!(
            normalize("rule f ( X:Int , Y:Int ) => Y:Int"),
            "rule f ( _:Int , V0:Int ) => V0:Int"
        );
        // A claim's left-hand variable is quantified over its sort, as `_` is.
        assert_eq!(
            normalize("claim <k> run ( N:Int ) => .K ... </k>"),
            normalize("claim <k> run ( _:Int ) => .K ... </k>")
        );
        // A variable named as its sort is counted where it is written, not where its sort is.
        assert_eq!(
            normalize("rule <k> Stmt:Stmt => .K ... </k>"),
            normalize("rule <k> X:Stmt => .K ... </k>")
        );
        assert_eq!(
            normalize("rule <k> Stmt:Stmt => .K ... </k>"),
            "rule <k> _:Stmt => .K ... </k>"
        );
        // Kept: an existential, a fresh variable, a configuration variable, the hole of a
        // context, and a variable used twice.
        for kept in [
            "rule <k> a => ?X:Int ... </k>",
            "claim <k> a => b ... </k> ensures ?X:Int ==Int 1",
            "rule <k> a => !X:Int ... </k>",
            "configuration <k> $PGM:Stmt </k>",
            "context f ( HOLE:Exp , _:Exp )",
            "rule <k> X:Int => X:Int ... </k>",
        ] {
            assert!(!normalize(kept).contains("_:Int"), "{kept}");
            assert!(!normalize(kept).contains("_:Stmt"), "{kept}");
            assert!(!normalize(kept).contains("( _:Exp , _:Exp )"), "{kept}");
        }
        // The table records each variable as the emitter names it.
        assert_eq!(
            case_k(&["rule f ( X:Int ) => 0".to_owned()], "d3ff6113"),
            "rule f ( V0:Int ) => 0\n"
        );
    }

    #[test]
    fn the_computation_rest_and_alpha_renaming_are_normalized() {
        let original = "rule [case-2]:\n<k> c2 => .K ... </k>\n<stack> ListItem(X:KItem) Krs_RestStack:List </stack>";
        let printed = "rule [case-2]:\n<k> c2 ~> Tail:K => .K ~> Tail:K </k>\n<stack> ListItem(X:KItem) Rest:List </stack>";
        assert_eq!(normalize(original), normalize(printed));
        assert_eq!(
            compare(&[original.to_owned()], &[printed.to_owned()]),
            Closure::Normalized
        );
    }

    #[test]
    fn a_frame_used_twice_is_kept() {
        let used = "rule [r]:\n<env> M:Map </env>\n<pc> 0 => size(M:Map) </pc>";
        assert!(normalize(used).contains("V0:Map </env>"));
        let once = "rule [r]:\n<env> (K:Int |-> V:Int) M:Map </env>";
        assert_eq!(
            normalize(once),
            normalize("rule [r]:\n<env> (A:Int |-> B:Int) ... </env>")
        );
    }

    #[test]
    fn an_anonymous_frame_and_a_generated_label_are_normalized() {
        assert_eq!(
            normalize("rule [r]:\n<stack> ListItem(X:KItem) _ </stack>\n<pc> _ </pc>"),
            normalize("rule [r]:\n<stack> ListItem(Y:KItem) ... </stack>\n<pc> _ </pc>")
        );
        // KRS writes the anonymous frame with its sort; a cell's whole content keeps it.
        assert_eq!(
            normalize("rule [r]:\n<stack> ListItem(X:KItem) _:List </stack>\n<pc> _:Int </pc>"),
            normalize("rule [r]:\n<stack> ListItem(Y:KItem) ... </stack>\n<pc> _:Int </pc>")
        );
        assert_eq!(
            normalize("rule [r]:\n<env> 0 |-> V:KItem _:Map </env>"),
            normalize("rule [r]:\n<env> 0 |-> V:KItem ... </env>")
        );
        assert!(normalize("rule [r]:\n<env> _:Map </env>").contains("<env> _:Map </env>"));
        assert_eq!(
            normalize("rule f ( 1 ) => 0 [label(krsRule_0123abcd)]"),
            normalize("rule f ( 1 ) => 0 [label(krsRule_ffff0000)]")
        );
        assert_eq!(
            normalize("rule f ( 1 ) => 0 [label(nat--case_x)]"),
            "rule f ( 1 ) => 0 [label(krsRule_DIGEST)]"
        );
        assert_eq!(
            normalize("rule f ( 1 ) => 0 [label(org_krs_class_9--cases--case_x_2)]"),
            normalize("rule f ( 1 ) => 0 [label(krsRule_0123abcd)]")
        );
        assert_eq!(
            normalize(
                "// krs-capability: AnywhereRule nat--case_x\nrule f ( 1 ) => 0 [anywhere, label(nat--case_x)]"
            ),
            "// krs-capability: AnywhereRule krsRule_DIGEST\nrule f ( 1 ) => 0 [anywhere, label(krsRule_DIGEST)]"
        );
        // An authored label, a K operator, and a variable keep their spelling.
        for kept in [
            "rule [case-TAG]:\n<k> a => b ... </k>",
            "rule f ( X:Int ) => X:Int -Int 1 [label(go-on)]",
            "rule f ( X:Int ) => --X:Int [label(case_x)]",
        ] {
            assert!(!normalize(kept).contains("krsRule_DIGEST"), "{kept}");
        }
        assert!(normalize("rule [r]:\n<pc> _ </pc>").contains("<pc> _ </pc>"));
    }

    #[test]
    fn sentences_skip_the_header_and_source_lines_and_keep_other_comments() {
        let text = "// Generated by `krs emit-k` from p. Do not edit; edit the Rust sources and emit again.\n\
            // The `// KRS <package>/<file>: <item>` line above a sentence names the Rust item it comes from.\n\n\
            module M\n  // KRS p/src/lib.rs: Machine\n  configuration\n    <k> $PGM:K </k>\n\n\
            \x20 // KRS p/src/lib.rs: F, branch 2\n  // krs-capability: AnywhereRule m--f_2\n\
            \x20 rule f ( 2 ) => 0 [anywhere, label(m--f_2)]\n  // Rustdoc of a production.\n\
            \x20 syntax A ::= \"a\"\n// An unindented comment after the header.\nendmodule\n";
        assert_eq!(
            sentences(text),
            [
                "configuration\n<k> $PGM:K </k>",
                "// krs-capability: AnywhereRule m--f_2",
                "rule f ( 2 ) => 0 [anywhere, label(m--f_2)]",
                "// Rustdoc of a production.",
                "syntax A ::= \"a\"",
                "// An unindented comment after the header.",
            ]
        );
    }

    #[test]
    fn sentences_split_at_shallow_lines_and_additions_subtract_the_base() {
        let text =
            "module M\n  imports N\n  syntax A ::= \"a\"\n  rule [x]:\n    <k> a </k>\nendmodule\n";
        let all = sentences(text);
        assert_eq!(all, ["syntax A ::= \"a\"", "rule [x]:\n<k> a </k>"]);
        assert_eq!(additions(&all, &all[..1]), ["rule [x]:\n<k> a </k>"]);
    }
}
