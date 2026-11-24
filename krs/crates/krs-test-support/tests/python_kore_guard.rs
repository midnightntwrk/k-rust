//! The guard against Python that handles KORE or K text (owner rule, 2026-11-24).
//!
//! The test reads every tracked `.py` file of the repository (`git ls-files -z -- '*.py'`) as raw
//! bytes, comments and strings included, and flags the file when one of [`MARKERS`] occurs in it.
//! A flagged file passes only when `python_kore_guard.allowlist` lists it with the git blob id of
//! its exact bytes. The list is debt, not permission: a listed file that changes in any way fails
//! the test, so a listed file is never edited or grown, only ported (deleted, or rid of every
//! marker, which makes its entry stale). A listed file that is no longer flagged, or no longer
//! tracked, fails the test as stale, so the list only shrinks.
//!
//! The markers are KORE syntax that ordinary Python plumbing has no reason to spell:
//! - `sentence`: a KORE sentence keyword at a token boundary: `axiom{` or `claim{` (the brace
//!   right after the keyword, so prose such as `f"claim {label}"` is not one), `symbol NAME{` or
//!   `sort NAME{` (a name before the brace, so `f"symbol {name}"` is not one), and `hooked-symbol`
//!   or `hooked-sort`;
//! - `domain-value`: `\dv{`;
//! - `injection`: `inj{` at a token boundary;
//! - `label-mangling`: `Lbl` at a token boundary followed by a letter, `'`, `#` or `{`
//!   (`Lbl'Unds'`, `LblfooBar`, `f"Lbl{name}"`);
//! - `sort-mangling`: `Sort` at a token boundary, an optional capitalized name, then `{`
//!   (`SortInt{}`, `f"Sort{name}{{}}"`);
//! - `connective`: a matching-logic connective applied to its sort parameters: `\and{`, `\or{`,
//!   `\not{`, `\implies{`, `\iff{`, `\rewrites{`, `\equals{`, `\ceil{`, `\floor{`, `\in{`,
//!   `\top{`, `\bottom{`, `\exists{`, `\forall{`, `\next{`, `\mu{`, `\nu{`;
//! - `attribute`: a KORE attribute opening an attribute list, `[name{}(`.
//!
//! A brace (or parenthesis) may be written regex-escaped (`\{`, `\}`, `\(`), so a Python regex
//! that matches KORE text is flagged as KORE text is. K surface syntax that holds none of these
//! (a K module written as a test fixture, `endmodule` alone) is not detected.
//!
//! A file can also handle KORE text without spelling a marker, by calling a KORE function of a
//! listed module. The test resolves the imports of every tracked `.py` file to repository paths
//! ([`imports`], over Python syntax only), and each importer of a listed module must be listed
//! itself or appear in the allowlist's importer inventory (`importer PATH LISTED-PATH`), which only
//! shrinks: an importer missing from it fails, and so does a line whose import is gone. An entry
//! by measurement (`via=LISTED-PATH`) lists a file that calls such a function; it is pinned like
//! any entry and is stale once the file no longer imports that module. An inventoried importer is
//! not pinned, so it could start calling the listed module's KORE functions undetected; only
//! porting the listed module closes that gap. An entry by measurement of K text
//! (`PATH TICKET BLOB k-text`, owner-added) lists a file that handles K or KORE text that no marker
//! spells (a regex over K tokens, a parse of krun's `<k>` cell); it is pinned like any entry and is
//! stale only once the file is no longer tracked, since no marker can tell that its port is done:
//! its port removes the entry. A load whose path or module name is not a string
//! literal is not resolved (`crates/k-rust/tests/fixtures/conformance/expected_errors.py` imports
//! `scripts/conformance/run.py` through an argv `sys.path` entry, undetected).
//!
//! A separate detector, `k-syntax` ([`k_syntax`]), flags a file that spells K or KORE syntax in
//! a Python string literal: one of [`K_SYNTAX`] (`#token(`, `~>`, `<k>`, `</k>`, `// claim`)
//! inside a plain, raw, f-, bytes, single-, double- or triple-quoted literal, regex strings
//! included. It lexes the file with the import resolver's tokenizer ([`statements`]), so a
//! comment is never flagged, and neither is a docstring: a literal (no `f` or `b` prefix) that
//! is the whole first statement of the module or of a `class` or `def` body. It does not change
//! what [`MARKERS`] mean: an entry without `via=` or `k-text` is still stale once no marker flags
//! it. A flagged file passes when it is an allowlist entry (any form) or on the allowlist's
//! k-syntax inventory (`k-syntax PATH OWNER [TICKET]`, after the importer inventory). That
//! inventory only shrinks: a flagged file on neither fails as new Python that spells K/KORE
//! syntax in a string, an inventory line whose file is no longer flagged (or no longer tracked)
//! fails as stale, and so does a line for a file that is also an allowlist entry. Inventory lines
//! are not blob-pinned, so an inventoried file stays editable until its port removes the line.
//! The lexer is line-based: it reads escapes without decoding them (`"\x7e>"` is not `~>`), and
//! a quote of the same kind nested in an f-string's replacement field (Python 3.12) ends the
//! literal early.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The allowlist's file name, next to this test.
const ALLOWLIST: &str = "python_kore_guard.allowlist";

/// The rule and the Rust alternative, which every failure states.
const RULE: &str = "\
Rule (owner, 2026-11-24): no Python parses, prints, encodes, decodes, compares, normalizes or interprets KORE or K text; Python may only plumb the JSON or TOML that the Rust tools emit.
Use the Rust surface instead: crates/k-rust-kore (KORE parse, print, normalize, compare) or the krs crates; only the owner may add an allowlist entry or an importer inventory line.
An inventoried importer of a listed module is not pinned and could start calling the module's KORE functions undetected; only porting the listed module closes that gap.
A load whose path or module name is not a string literal (a variable, an argv path) is not resolved, so its importer is not detected.
A file that spells K/KORE syntax (#token(, ~>, <k>, </k>, // claim) in a string literal other than a docstring must be an allowlist entry or on the shrink-only k-syntax inventory (`k-syntax PATH OWNER [TICKET]`); inventoried files are not pinned, and only the owner adds a line.";

/// A marker: whether it occurs at a position of the bytes.
type Matcher = fn(&[u8], usize) -> bool;

/// The markers, by name, each a matcher over the bytes at one position.
const MARKERS: [(&str, Matcher); 7] = [
    ("sentence", sentence),
    ("domain-value", domain_value),
    ("injection", injection),
    ("label-mangling", label_mangling),
    ("sort-mangling", sort_mangling),
    ("connective", connective),
    ("attribute", attribute),
];

/// The matching-logic connectives the `connective` marker names.
const CONNECTIVES: [&str; 17] = [
    "and", "or", "not", "implies", "iff", "rewrites", "equals", "ceil", "floor", "in", "top",
    "bottom", "exists", "forall", "next", "mu", "nu",
];

fn is_word(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

/// Whether `at` begins a token: no word byte (nor `-`, with `dash`) precedes it.
fn boundary(text: &[u8], at: usize, dash: bool) -> bool {
    at == 0 || {
        let before = text[at - 1];
        !(is_word(before) || dash && before == b'-')
    }
}

/// The position after `word` when it occurs at `at`.
fn literal(text: &[u8], at: usize, word: &str) -> Option<usize> {
    text[at..]
        .starts_with(word.as_bytes())
        .then_some(at + word.len())
}

/// The position after `byte`, optionally regex-escaped, when it occurs at `at`.
fn delimiter(text: &[u8], at: usize, byte: u8) -> Option<usize> {
    let at = if text.get(at) == Some(&b'\\') {
        at + 1
    } else {
        at
    };
    (text.get(at) == Some(&byte)).then_some(at + 1)
}

fn skip(text: &[u8], mut at: usize, class: fn(u8) -> bool) -> usize {
    while text.get(at).is_some_and(|&byte| class(byte)) {
        at += 1;
    }
    at
}

fn blank(byte: u8) -> bool {
    byte == b' ' || byte == b'\t'
}

fn name_byte(byte: u8) -> bool {
    is_word(byte) || byte == b'\'' || byte == b'-'
}

fn sentence(text: &[u8], at: usize) -> bool {
    if !boundary(text, at, true) {
        return false;
    }
    let braced = ["axiom", "claim"].iter().any(|word| {
        literal(text, at, word).is_some_and(|end| delimiter(text, end, b'{').is_some())
    });
    let named = ["symbol", "sort"].iter().any(|word| {
        literal(text, at, word).is_some_and(|end| {
            let start = skip(text, end, blank);
            let after = skip(text, start, name_byte);
            start > end
                && text.get(start).is_some_and(u8::is_ascii_alphabetic)
                && delimiter(text, after, b'{').is_some()
        })
    });
    let hooked = ["hooked-symbol", "hooked-sort"].iter().any(|word| {
        literal(text, at, word).is_some_and(|end| text.get(end).is_none_or(|&byte| !is_word(byte)))
    });
    braced || named || hooked
}

fn domain_value(text: &[u8], at: usize) -> bool {
    literal(text, at, "\\dv").is_some_and(|end| delimiter(text, end, b'{').is_some())
}

fn injection(text: &[u8], at: usize) -> bool {
    boundary(text, at, false)
        && literal(text, at, "inj").is_some_and(|end| delimiter(text, end, b'{').is_some())
}

fn label_mangling(text: &[u8], at: usize) -> bool {
    boundary(text, at, false)
        && literal(text, at, "Lbl")
            .and_then(|end| text.get(end))
            .is_some_and(|&byte| byte.is_ascii_alphabetic() || matches!(byte, b'\'' | b'#' | b'{'))
}

fn sort_mangling(text: &[u8], at: usize) -> bool {
    boundary(text, at, false)
        && literal(text, at, "Sort").is_some_and(|end| {
            let after = if text.get(end).is_some_and(u8::is_ascii_uppercase) {
                skip(text, end, |byte| {
                    byte.is_ascii_alphanumeric() || byte == b'\''
                })
            } else {
                end
            };
            delimiter(text, after, b'{').is_some()
        })
}

fn connective(text: &[u8], at: usize) -> bool {
    text[at] == b'\\'
        && CONNECTIVES.iter().any(|word| {
            literal(text, at + 1, word).is_some_and(|end| delimiter(text, end, b'{').is_some())
        })
}

fn attribute(text: &[u8], at: usize) -> bool {
    if text[at] != b'[' {
        return false;
    }
    let start = skip(text, at + 1, blank);
    if !text.get(start).is_some_and(u8::is_ascii_lowercase) {
        return false;
    }
    let after = skip(text, start, name_byte);
    delimiter(text, after, b'{')
        .and_then(|at| delimiter(text, at, b'}'))
        .and_then(|at| delimiter(text, at, b'('))
        .is_some()
}

/// The first occurrence of each marker in `text`, as the marker's name and a 1-based line.
fn hits(text: &[u8]) -> Vec<(&'static str, usize)> {
    MARKERS
        .iter()
        .filter_map(|&(name, matcher)| {
            let at = (0..text.len()).find(|&at| matcher(text, at))?;
            Some((name, text[..at].split(|&byte| byte == b'\n').count()))
        })
        .collect()
}

/// The repository root: `krs/crates/krs-test-support` is three levels below it.
fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

/// The tracked `.py` paths; the test fails closed when git fails or lists none.
fn tracked_python(root: &Path) -> Vec<String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["ls-files", "-z", "--", "*.py"])
        .output()
        .unwrap_or_else(|error| panic!("cannot run git ls-files in {}: {error}", root.display()));
    assert!(
        output.status.success(),
        "git ls-files failed in {}: {}",
        root.display(),
        String::from_utf8_lossy(&output.stderr)
    );
    let paths: Vec<String> = String::from_utf8(output.stdout)
        .expect("git ls-files prints UTF-8 paths")
        .split('\0')
        .filter(|path| !path.is_empty())
        .map(str::to_owned)
        .collect();
    assert!(
        !paths.is_empty(),
        "git ls-files lists no .py file in {}",
        root.display()
    );
    paths
}

/// An allowlist entry: its port ticket or owner, the git blob id of the file's bytes, for an
/// entry by measurement the listed module through which the file handles KORE text (`via=`), and
/// whether it is an entry by measurement of K text no marker spells (`k-text`).
#[derive(Debug)]
struct Entry {
    ticket: String,
    blob: String,
    via: Option<String>,
    k_text: bool,
}

/// The allowlist: the entries by path, the importer inventory, each line an importer and the
/// listed module it imports, and the k-syntax inventory, each line a file that spells K/KORE
/// syntax in a string, with its owner and optional port ticket.
#[derive(Debug, Default)]
struct Allowlist {
    entries: BTreeMap<String, Entry>,
    importers: BTreeSet<(String, String)>,
    k_syntax: BTreeMap<String, (String, Option<String>)>,
}

/// The owners a k-syntax inventory line may name.
const OWNERS: [&str; 3] = ["krs", "kcore", "k-rust"];

/// The path, owner and optional ticket of the k-syntax inventory line `line` (number `number`,
/// split into `fields`), which must sort after the `previous` line's path and becomes the new
/// `previous`; a missing or extra field, or an owner other than [`OWNERS`], is an error.
fn k_syntax_line(
    number: usize,
    line: &str,
    fields: &[&str],
    previous: &mut Option<String>,
) -> Result<(String, String, Option<String>), String> {
    let (path, owner, ticket) = match *fields {
        [_, path, owner] => (path, owner, None),
        [_, path, owner, ticket] => (path, owner, Some(ticket.to_owned())),
        _ => {
            return Err(format!(
                "line {number}: expected `k-syntax PATH OWNER [TICKET]`, found {line:?}"
            ));
        }
    };
    if !OWNERS.contains(&owner) {
        return Err(format!(
            "line {number}: `k-syntax {path}` names owner {owner:?}; the owner is krs, kcore or \
             k-rust"
        ));
    }
    if previous.as_deref().is_some_and(|previous| previous >= path) {
        return Err(format!(
            "line {number}: `k-syntax {path}` is out of order or repeated; keep the k-syntax \
             inventory sorted"
        ));
    }
    *previous = Some(path.to_owned());
    Ok((path.to_owned(), owner.to_owned(), ticket))
}

/// The allowlist's entries and inventories; a malformed, duplicate or unsorted line is an error,
/// and so is a line out of section order (entries, then the importer inventory, then the
/// k-syntax inventory).
fn parse_allowlist(text: &str) -> Result<Allowlist, String> {
    let mut allowlist = Allowlist::default();
    let mut previous: Option<String> = None;
    let mut previous_importer: Option<(String, String)> = None;
    let mut previous_k_syntax: Option<String> = None;
    for (index, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let number = index + 1;
        let fields: Vec<&str> = line.split_whitespace().collect();
        if fields.first() == Some(&"k-syntax") {
            let (path, owner, ticket) =
                k_syntax_line(number, line, &fields, &mut previous_k_syntax)?;
            allowlist.k_syntax.insert(path, (owner, ticket));
            continue;
        }
        if previous_k_syntax.is_some() {
            return Err(format!(
                "line {number}: {line:?} follows the k-syntax inventory, which comes last"
            ));
        }
        if fields.first() == Some(&"importer") {
            let [_, importer, listed] = fields[..] else {
                return Err(format!(
                    "line {number}: expected `importer PATH LISTED-PATH`, found {line:?}"
                ));
            };
            let pair = (importer.to_owned(), listed.to_owned());
            if previous_importer
                .as_ref()
                .is_some_and(|previous| *previous >= pair)
            {
                return Err(format!(
                    "line {number}: `importer {importer} {listed}` is out of order or repeated; \
                     keep the inventory sorted"
                ));
            }
            previous_importer = Some(pair.clone());
            allowlist.importers.insert(pair);
            continue;
        }
        if previous_importer.is_some() {
            return Err(format!(
                "line {number}: {line:?} follows the importer inventory; the entries come first"
            ));
        }
        let (path, ticket, blob, via, k_text) = match fields[..] {
            [path, ticket, blob] => (path, ticket, blob, None, false),
            [path, ticket, blob, "k-text"] => (path, ticket, blob, None, true),
            [path, ticket, blob, via] => {
                let Some(via) = via.strip_prefix("via=").filter(|via| !via.is_empty()) else {
                    return Err(format!(
                        "line {number}: the fourth field of {path} must be `via=LISTED-PATH` or \
                         `k-text`, found {via:?}"
                    ));
                };
                (path, ticket, blob, Some(via.to_owned()), false)
            }
            _ => {
                return Err(format!(
                    "line {number}: expected `PATH TICKET BLOB`, `PATH TICKET BLOB \
                     via=LISTED-PATH` or `PATH TICKET BLOB k-text`, found {line:?}"
                ));
            }
        };
        if ticket == "unassigned" {
            return Err(format!(
                "line {number}: {path} names no owner; give its port ticket, or the session that \
                 owns it (kcore, k-rust or krs)"
            ));
        }
        if blob.len() != 40 || !blob.bytes().all(|byte| byte.is_ascii_hexdigit()) {
            return Err(format!(
                "line {number}: {blob:?} is not a git blob id (40 hex digits)"
            ));
        }
        if previous.as_deref().is_some_and(|previous| previous >= path) {
            return Err(format!(
                "line {number}: {path} is out of order or repeated; keep the paths sorted"
            ));
        }
        previous = Some(path.to_owned());
        allowlist.entries.insert(
            path.to_owned(),
            Entry {
                ticket: ticket.to_owned(),
                blob: blob.to_ascii_lowercase(),
                via,
                k_text,
            },
        );
    }
    Ok(allowlist)
}

/// The listed modules whose importers the guard inventories: every entry, an entry by measurement
/// included, since a file that imports one may handle KORE text through it as through any other.
fn import_targets(allowlist: &Allowlist) -> BTreeSet<String> {
    allowlist.entries.keys().cloned().collect()
}

/// A token of Python source: a name (or number), the body of a string literal, or another byte.
#[derive(Debug, PartialEq)]
enum Token<'a> {
    Name(&'a [u8]),
    Str(&'a [u8]),
    Punct(u8),
}

fn is_name(token: Option<&Token>, word: &str) -> bool {
    matches!(token, Some(Token::Name(name)) if *name == word.as_bytes())
}

/// The body of the string literal whose quote is at `at`, and the position after it. Escapes are
/// skipped, not decoded: a path literal has none to decode.
fn string(text: &[u8], at: usize) -> (&[u8], usize) {
    let quote = text[at];
    let triple = text[at..].starts_with(&[quote; 3]);
    let open = at + if triple { 3 } else { 1 };
    let mut end = open;
    while end < text.len() {
        if text[end] == b'\\' {
            end += 2;
        } else if triple && text[end..].starts_with(&[quote; 3]) {
            return (&text[open..end], end + 3);
        } else if !triple && text[end] == quote {
            return (&text[open..end], end + 1);
        } else if !triple && text[end] == b'\n' {
            return (&text[open..end], end);
        } else {
            end += 1;
        }
    }
    let end = end.min(text.len());
    (&text[open..end], end)
}

/// The statements of Python source, each its tokens. A newline outside brackets ends one, and so
/// do `;` and `:` outside brackets (so `if x: import y` holds the statement `import y`); a comment
/// is dropped, a backslash before a newline joins the lines, and a string literal, a docstring
/// included, is one token.
fn statements(text: &[u8]) -> Vec<Vec<Token<'_>>> {
    let mut statements = Vec::new();
    let mut current = Vec::new();
    let mut depth = 0_usize;
    let mut at = 0;
    while at < text.len() {
        let byte = text[at];
        match byte {
            b'#' => at = skip(text, at, |byte| byte != b'\n'),
            b'\\' if text.get(at + 1) == Some(&b'\n') => at += 2,
            b'\\' if text[at + 1..].starts_with(b"\r\n") => at += 3,
            b'\n' | b';' | b':' if depth == 0 => {
                if !current.is_empty() {
                    statements.push(std::mem::take(&mut current));
                }
                at += 1;
            }
            b'\'' | b'"' => {
                let (body, end) = string(text, at);
                current.push(Token::Str(body));
                at = end;
            }
            _ if is_word(byte) || !byte.is_ascii() => {
                let end = skip(text, at, |byte| is_word(byte) || !byte.is_ascii());
                let name = &text[at..end];
                // A string prefix (`r`, `f`, `rb`, ...) is part of the literal that follows it.
                let prefix = name.len() <= 2 && name.iter().all(|byte| b"rRbBuUfF".contains(byte));
                if !(prefix && matches!(text.get(end), Some(b'\'' | b'"'))) {
                    current.push(Token::Name(name));
                }
                at = end;
            }
            _ => {
                match byte {
                    b'(' | b'[' | b'{' => depth += 1,
                    b')' | b']' | b'}' => depth = depth.saturating_sub(1),
                    _ => {}
                }
                if !byte.is_ascii_whitespace() {
                    current.push(Token::Punct(byte));
                }
                at += 1;
            }
        }
    }
    if !current.is_empty() {
        statements.push(current);
    }
    statements
}

/// The K and KORE syntax the `k-syntax` detector looks for inside a Python string literal: a
/// token literal, the K sequence arrow, the `<k>` cell's tags, and a commented-out claim.
const K_SYNTAX: [&str; 5] = ["#token(", "~>", "<k>", "</k>", "// claim"];

/// The offset in `text` of `body`, a slice of it.
fn offset(text: &[u8], body: &[u8]) -> usize {
    body.as_ptr() as usize - text.as_ptr() as usize
}

/// Whether the string literal of body `body` in `text` has a prefix (`f`, `b`) that makes it no
/// docstring: an f-string or a bytes literal is an expression, never a docstring.
fn formatted_or_bytes(text: &[u8], body: &[u8]) -> bool {
    let mut at = offset(text, body);
    while at > 0 && matches!(text[at - 1], b'\'' | b'"') {
        at -= 1;
    }
    let start = text[..at]
        .iter()
        .rposition(|&byte| !is_word(byte))
        .map_or(0, |before| before + 1);
    text[start..at].iter().any(|byte| b"fFbB".contains(byte))
}

/// Whether a statement opens a body whose first statement may be a docstring: a `class` or
/// `def` (or `async def`) header.
fn opens_body(tokens: &[Token]) -> bool {
    is_name(tokens.first(), "class")
        || is_name(tokens.first(), "def")
        || is_name(tokens.first(), "async") && is_name(tokens.get(1), "def")
}

/// The first occurrence of each of [`K_SYNTAX`] inside a string literal of the Python source
/// `text`, as the syntax and a 1-based line, in line order. A comment is not read, and a
/// docstring (a statement of string literals only, none an f-string or bytes, that is the
/// module's first statement or the first of a `class` or `def` body) is skipped.
fn k_syntax(text: &[u8]) -> Vec<(&'static str, usize)> {
    let mut found: Vec<(&'static str, usize)> = Vec::new();
    let mut first = true;
    for statement in statements(text) {
        let docstring = first
            && statement.iter().all(|token| match token {
                Token::Str(body) => !formatted_or_bytes(text, body),
                _ => false,
            });
        first = opens_body(&statement);
        if docstring {
            continue;
        }
        for token in &statement {
            let Token::Str(body) = token else { continue };
            for syntax in K_SYNTAX {
                if found.iter().any(|(seen, _)| *seen == syntax) {
                    continue;
                }
                let Some(at) = body
                    .windows(syntax.len())
                    .position(|window| window == syntax.as_bytes())
                else {
                    continue;
                };
                let at = offset(text, body) + at;
                found.push((syntax, text[..at].split(|&byte| byte == b'\n').count()));
            }
        }
    }
    found.sort_by_key(|&(syntax, line)| (line, K_SYNTAX.iter().position(|known| *known == syntax)));
    found
}

/// A module an import statement names: its relative level (the leading dots) and its segments.
type Module = (usize, Vec<String>);

/// The dotted name at `tokens[*at..]`, advancing past it.
fn dotted(tokens: &[Token], at: &mut usize) -> Vec<String> {
    let mut segments = Vec::new();
    while let Some(Token::Name(name)) = tokens.get(*at) {
        segments.push(String::from_utf8_lossy(name).into_owned());
        *at += 1;
        if tokens.get(*at) != Some(&Token::Punct(b'.')) {
            break;
        }
        *at += 1;
    }
    segments
}

/// The modules an `import` or `from` statement names. `from M import a, b` names `M` and, since
/// an imported name may be a submodule, `M.a` and `M.b`.
fn statement_modules(tokens: &[Token]) -> Vec<Module> {
    let mut modules = Vec::new();
    let mut at = 1;
    if is_name(tokens.first(), "import") {
        loop {
            let segments = dotted(tokens, &mut at);
            if segments.is_empty() {
                break;
            }
            modules.push((0, segments));
            if is_name(tokens.get(at), "as") {
                at += 2;
            }
            if tokens.get(at) != Some(&Token::Punct(b',')) {
                break;
            }
            at += 1;
        }
    } else if is_name(tokens.first(), "from") {
        let mut level = 0;
        while tokens.get(at) == Some(&Token::Punct(b'.')) {
            level += 1;
            at += 1;
        }
        let module = if is_name(tokens.get(at), "import") {
            Vec::new()
        } else {
            dotted(tokens, &mut at)
        };
        if !is_name(tokens.get(at), "import") {
            return modules;
        }
        if !module.is_empty() {
            modules.push((level, module.clone()));
        }
        let mut renamed = false;
        for token in &tokens[at + 1..] {
            match token {
                Token::Name(name) if !renamed && *name != b"as" => {
                    let mut segments = module.clone();
                    segments.push(String::from_utf8_lossy(name).into_owned());
                    modules.push((level, segments));
                }
                Token::Name(name) => renamed = *name == b"as",
                _ => renamed = false,
            }
        }
    }
    modules
}

/// What a call loads: a dotted module name (`importlib.import_module`, `runpy.run_module`), a file
/// (`spec_from_file_location`, `SourceFileLoader`, `runpy.run_path`), or a `sys.path` directory
/// (`sys.path.insert`, `sys.path.append`).
#[derive(Clone, Copy, PartialEq)]
enum Load {
    Module,
    File,
    SearchPath,
}

/// The loading calls of a statement, each with its arguments' string literals: the literals of one
/// argument are joined by `/`, as `os.path.join(ROOT, "a", "b.py")` and `ROOT / "a" / "b.py"`
/// join them; an argument without a literal is left out.
fn loads(tokens: &[Token]) -> Vec<(Load, Vec<String>)> {
    let mut loads = Vec::new();
    for (at, token) in tokens.iter().enumerate() {
        let Token::Name(name) = token else { continue };
        if tokens.get(at + 1) != Some(&Token::Punct(b'(')) {
            continue;
        }
        let load = match *name {
            b"import_module" | b"run_module" => Load::Module,
            b"spec_from_file_location" | b"SourceFileLoader" | b"run_path" => Load::File,
            b"insert" | b"append"
                if at >= 4
                    && tokens[at - 1] == Token::Punct(b'.')
                    && is_name(tokens.get(at - 2), "path")
                    && tokens[at - 3] == Token::Punct(b'.')
                    && is_name(tokens.get(at - 4), "sys") =>
            {
                Load::SearchPath
            }
            _ => continue,
        };
        let mut arguments = vec![String::new()];
        let mut depth = 0_usize;
        for token in &tokens[at + 1..] {
            match token {
                Token::Punct(b'(' | b'[' | b'{') => depth += 1,
                Token::Punct(b')' | b']' | b'}') => {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
                Token::Punct(b',') if depth == 1 => arguments.push(String::new()),
                Token::Str(body) => {
                    let argument = arguments.last_mut().expect("one argument at least");
                    if !argument.is_empty() {
                        argument.push('/');
                    }
                    argument.push_str(&String::from_utf8_lossy(body));
                }
                _ => {}
            }
        }
        arguments.retain(|argument| !argument.is_empty());
        loads.push((load, arguments));
    }
    loads
}

fn parent(path: &str) -> &str {
    path.rsplit_once('/').map_or("", |(directory, _)| directory)
}

fn join(directory: &str, path: &str) -> String {
    if directory.is_empty() {
        path.to_owned()
    } else {
        format!("{directory}/{path}")
    }
}

/// Whether `candidate` is `path` or ends with it after a `/` (a tail of path segments).
fn tail(candidate: &str, path: &str) -> bool {
    candidate
        .strip_suffix(path)
        .is_some_and(|rest| rest.is_empty() || rest.ends_with('/'))
}

/// What a path literal names, as the listed files and the directories (each an ancestor of a
/// listed file) it names. One segment, or a literal that starts with `..`, is relative to the
/// importer's `directory`; two segments or more name every listed path they are a tail of
/// (`tools/korek.py`, `test/constructs`). Leading segments that interpolate (`{ROOT}`) are
/// dropped, and a literal that interpolates further on names nothing.
fn named_paths(
    literal: &str,
    directory: &str,
    targets: &BTreeSet<String>,
) -> (Vec<String>, Vec<String>) {
    let mut segments: Vec<&str> = literal
        .split('/')
        .filter(|segment| !segment.is_empty() && *segment != ".")
        .collect();
    while segments
        .first()
        .is_some_and(|segment| segment.contains('{'))
    {
        segments.remove(0);
    }
    if segments.is_empty() || segments.iter().any(|segment| segment.contains(['{', '}'])) {
        return (Vec::new(), Vec::new());
    }
    let relative = segments.len() == 1 || segments[0] == "..";
    let path = if relative {
        let mut joined: Vec<&str> = directory.split('/').filter(|s| !s.is_empty()).collect();
        for segment in segments {
            if segment == ".." {
                joined.pop();
            } else {
                joined.push(segment);
            }
        }
        joined.join("/")
    } else {
        segments.join("/")
    };
    let names = |candidate: &str| {
        if relative {
            candidate == path
        } else {
            tail(candidate, &path)
        }
    };
    let files = targets.iter().filter(|target| names(target)).cloned();
    let mut directories = BTreeSet::new();
    for target in targets {
        let mut directory = parent(target);
        while !directory.is_empty() {
            if names(directory) {
                directories.insert(directory.to_owned());
            }
            directory = parent(directory);
        }
    }
    (files.collect(), directories.into_iter().collect())
}

/// The listed modules (`targets`) that the tracked Python file `importer`, of bytes `text`,
/// imports. A dotted module `a.b` is the listed file `<dir>/a/b.py` for the importer's own
/// directory and each `sys.path` directory a literal of the file names; a module of two segments
/// or more is also every listed file it is a tail of (`support.reference` is
/// `krs/tests/support/reference.py`), but a module of one segment is only the importer's sibling
/// or a file of a named `sys.path` directory, so `import verify` is never another directory's
/// `verify.py`. A relative module resolves from the importer's directory alone.
fn imports(importer: &str, text: &[u8], targets: &BTreeSet<String>) -> BTreeSet<String> {
    let directory = parent(importer);
    let mut found = BTreeSet::new();
    let mut search = BTreeSet::from([directory.to_owned()]);
    let mut modules = Vec::new();
    for statement in statements(text) {
        modules.extend(statement_modules(&statement));
        for (load, arguments) in loads(&statement) {
            for argument in arguments {
                if load == Load::Module {
                    let level = argument.bytes().take_while(|&byte| byte == b'.').count();
                    let segments = argument[level..]
                        .split('.')
                        .filter(|segment| !segment.is_empty())
                        .map(str::to_owned)
                        .collect();
                    modules.push((level, segments));
                    continue;
                }
                let (files, directories) = named_paths(&argument, directory, targets);
                found.extend(files);
                if load == Load::SearchPath {
                    search.extend(directories);
                } else {
                    found.extend(
                        targets
                            .iter()
                            .filter(|target| directories.iter().any(|dir| parent(target) == dir))
                            .cloned(),
                    );
                }
            }
        }
    }
    for (level, segments) in modules {
        if segments.is_empty() {
            continue;
        }
        let file = format!("{}.py", segments.join("/"));
        if level > 0 {
            let mut base = directory;
            for _ in 1..level {
                base = parent(base);
            }
            let candidate = join(base, &file);
            found.extend(
                targets
                    .iter()
                    .filter(|target| **target == candidate)
                    .cloned(),
            );
            continue;
        }
        for target in targets {
            if search.iter().any(|dir| *target == join(dir, &file))
                || segments.len() > 1 && tail(target, &file)
            {
                found.insert(target.clone());
            }
        }
    }
    found.remove(importer);
    found
}

/// The listed modules each of `paths` under `root` imports, by importer; a file that imports none
/// is left out.
fn imported(
    root: &Path,
    paths: &[String],
    targets: &BTreeSet<String>,
) -> BTreeMap<String, BTreeSet<String>> {
    paths
        .iter()
        .filter_map(|path| {
            let text = std::fs::read(root.join(path)).ok()?;
            let found = imports(path, &text, targets);
            (!found.is_empty()).then(|| (path.clone(), found))
        })
        .collect()
}

/// The git blob ids of the working-tree bytes of `paths` under `root` (no filters, so the id is
/// that of the exact bytes the guard read).
fn blob_ids(root: &Path, paths: &[&String]) -> BTreeMap<String, String> {
    if paths.is_empty() {
        return BTreeMap::new();
    }
    let output = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["hash-object", "--no-filters", "--"])
        .args(paths.iter().map(|path| path.as_str()))
        .output()
        .unwrap_or_else(|error| {
            panic!("cannot run git hash-object in {}: {error}", root.display())
        });
    assert!(
        output.status.success(),
        "git hash-object failed in {}: {}",
        root.display(),
        String::from_utf8_lossy(&output.stderr)
    );
    let ids: Vec<String> = String::from_utf8(output.stdout)
        .expect("git hash-object prints hex")
        .lines()
        .map(str::to_owned)
        .collect();
    assert_eq!(
        ids.len(),
        paths.len(),
        "git hash-object printed one id per path"
    );
    paths.iter().map(|path| (*path).clone()).zip(ids).collect()
}

/// The problems of the tracked files against the allowlist, one line each. `imports` holds the
/// listed modules each tracked file imports, and `blobs` the blob id of every listed file the
/// working tree holds.
fn problems(
    flagged: &BTreeMap<String, Vec<(&'static str, usize)>>,
    imports: &BTreeMap<String, BTreeSet<String>>,
    allowlist: &Allowlist,
    blobs: &BTreeMap<String, String>,
) -> Vec<String> {
    let entries = &allowlist.entries;
    let mut problems = Vec::new();
    for (path, hits) in flagged {
        if !entries.contains_key(path) {
            let markers: Vec<String> = hits
                .iter()
                .map(|(name, line)| format!("{name} at line {line}"))
                .collect();
            problems.push(format!(
                "{path}: handles KORE or K text ({}) and is not on the allowlist",
                markers.join(", ")
            ));
        }
    }
    for (path, entry) in entries {
        let ticket = &entry.ticket;
        let imports_of =
            |listed: &String| imports.get(path).is_some_and(|set| set.contains(listed));
        if let Some(via) = &entry.via {
            if entries.get(via).is_none_or(|target| target.via.is_some()) {
                problems.push(format!(
                    "{path}: via={via} names no listed module; an entry by measurement names a \
                     listed module without via="
                ));
                continue;
            }
            if !imports_of(via) {
                problems.push(format!(
                    "{path}: on the allowlist ({ticket}) because it imports {via}, which it no \
                     longer does (or the file is no longer tracked); remove its entry"
                ));
                continue;
            }
        } else if entry.k_text {
            if !blobs.contains_key(path) {
                problems.push(format!(
                    "{path}: on the allowlist ({ticket}) as K text no marker spells, but no longer \
                     tracked; remove its entry"
                ));
                continue;
            }
        } else if !flagged.contains_key(path) {
            problems.push(format!(
                "{path}: on the allowlist ({ticket}) but no longer flagged or no longer tracked; remove its entry"
            ));
            continue;
        }
        if blobs.get(path).is_some_and(|blob| *blob != entry.blob) {
            problems.push(format!(
                "{path}: changed since it was listed (blob {}, listed {}); a listed file is debt, \
                 never edited or grown: revert the change, or port the file ({ticket}) and remove its entry",
                blobs[path], entry.blob
            ));
        }
    }
    for (importer, listed) in imports {
        if entries.contains_key(importer) {
            continue;
        }
        for listed in listed {
            if !allowlist
                .importers
                .contains(&(importer.clone(), listed.clone()))
            {
                problems.push(format!(
                    "{importer}: imports {listed}, a listed module, and is not in the importer \
                     inventory; reach KORE through the Rust surface instead"
                ));
            }
        }
    }
    for (importer, listed) in &allowlist.importers {
        if entries.contains_key(importer) {
            problems.push(format!(
                "importer {importer} {listed}: {importer} is on the allowlist, so it needs no \
                 inventory line; remove the line"
            ));
        } else if !imports
            .get(importer)
            .is_some_and(|set| set.contains(listed))
        {
            problems.push(format!(
                "importer {importer} {listed}: {importer} no longer imports {listed} as a listed \
                 module (or is no longer tracked); remove the line"
            ));
        }
    }
    problems
}

/// The problems of the files the `k-syntax` detector flags (`spelled`) against the allowlist's
/// entries and k-syntax inventory, one line each.
fn k_syntax_problems(
    spelled: &BTreeMap<String, Vec<(&'static str, usize)>>,
    allowlist: &Allowlist,
) -> Vec<String> {
    let mut problems = Vec::new();
    for (path, found) in spelled {
        if !allowlist.entries.contains_key(path) && !allowlist.k_syntax.contains_key(path) {
            let found: Vec<String> = found
                .iter()
                .map(|(syntax, line)| format!("`{syntax}` at line {line}"))
                .collect();
            problems.push(format!(
                "{path}: new Python that spells K/KORE syntax in a string ({}); build or check the \
                 K text with the Rust surface instead",
                found.join(", ")
            ));
        }
    }
    for path in allowlist.k_syntax.keys() {
        if allowlist.entries.contains_key(path) {
            problems.push(format!(
                "k-syntax {path}: {path} is on the allowlist, so it needs no k-syntax inventory \
                 line; remove the inventory line"
            ));
        } else if !spelled.contains_key(path) {
            problems.push(format!(
                "k-syntax {path}: {path} no longer spells K/KORE syntax in a string (or is no \
                 longer tracked); remove the inventory line"
            ));
        }
    }
    problems
}

/// The files among `paths` under `root` that one of `detector`'s findings flags; a tracked file
/// absent from the working tree is not flagged (so its allowlist entry or inventory line is
/// stale).
fn flagged_by(
    root: &Path,
    paths: &[String],
    detector: fn(&[u8]) -> Vec<(&'static str, usize)>,
) -> BTreeMap<String, Vec<(&'static str, usize)>> {
    paths
        .iter()
        .filter_map(|path| {
            let text = std::fs::read(root.join(path)).ok()?;
            let found = detector(&text);
            (!found.is_empty()).then(|| (path.clone(), found))
        })
        .collect()
}

/// The files among `paths` under `root` that a marker flags.
fn flagged(root: &Path, paths: &[String]) -> BTreeMap<String, Vec<(&'static str, usize)>> {
    flagged_by(root, paths, hits)
}

#[test]
fn tracked_python_holds_no_kore_or_k_text_handling_beyond_the_allowlist() {
    let root = repository();
    let list_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join(ALLOWLIST);
    let list = std::fs::read_to_string(&list_path)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", list_path.display()));
    let allowlist =
        parse_allowlist(&list).unwrap_or_else(|error| panic!("{}: {error}", list_path.display()));
    let tracked = tracked_python(&root);
    let flagged = flagged(&root, &tracked);
    let imports = imported(&root, &tracked, &import_targets(&allowlist));
    let listed: Vec<&String> = tracked
        .iter()
        .filter(|path| allowlist.entries.contains_key(*path) && root.join(path).is_file())
        .collect();
    let blobs = blob_ids(&root, &listed);
    let mut problems = problems(&flagged, &imports, &allowlist, &blobs);
    problems.extend(k_syntax_problems(
        &flagged_by(&root, &tracked, k_syntax),
        &allowlist,
    ));
    if !problems.is_empty() {
        let mut message = format!("{RULE}\n\n");
        for problem in &problems {
            writeln!(message, "- {problem}").expect("a String takes writes");
        }
        write!(message, "\nallowlist: {}", list_path.display()).expect("a String takes writes");
        panic!("{message}");
    }
}

fn marker_names(text: &str) -> Vec<&'static str> {
    hits(text.as_bytes())
        .into_iter()
        .map(|(name, _)| name)
        .collect()
}

#[test]
fn each_marker_matches_kore_and_not_plumbing() {
    let cases: [(&str, &str, &str); 8] = [
        (
            "sentence",
            "out.append(f'  axiom{{}} {body}')",
            "raise Refused(f\"symbol {name}: no row\")",
        ),
        (
            "sentence",
            "rule = \"  claim{} \\\\implies(b)\"",
            "raise GateError(f\"claim {label} reported\")",
        ),
        (
            "domain-value",
            "pattern = '\\\\dv{SortInt{}}(\"0\")'",
            "help = 'divides: dv {x}'",
        ),
        ("injection", "f'inj{{{a}, {b}}}({x})'", "self.maxinj{x}"),
        (
            "label-mangling",
            "name = \"Lbl'Unds'Map\"",
            "label = 'Lbl: counted'",
        ),
        (
            "sort-mangling",
            "f\"Sort{name}{{}}\"",
            "SortKey = sorted(rows)",
        ),
        (
            "connective",
            "r'\\rewrites\\{[^(]*\\('",
            "print('\\n and {x}')",
        ),
        (
            "attribute",
            "'[functional{}(), total{}()]'",
            "rows = [row for row in table]",
        ),
    ];
    for (name, positive, negative) in cases {
        assert!(
            marker_names(positive).contains(&name),
            "{name} misses {positive:?}"
        );
        assert!(
            marker_names(negative).is_empty(),
            "{negative:?} is flagged: {:?}",
            marker_names(negative)
        );
    }
    assert_eq!(
        marker_names("sort SortInt{} []"),
        ["sentence", "sort-mangling"]
    );
    assert_eq!(
        marker_names("  hooked-symbol Lblfoo{}()"),
        ["sentence", "label-mangling"]
    );
    assert!(marker_names("unhooked-symbolic").is_empty());
    assert!(marker_names("the sort of a term, the symbol table").is_empty());
    assert_eq!(hits(b"a\nb\n  axiom{}"), [("sentence", 3)]);
}

fn spelled(text: &str) -> Vec<&'static str> {
    k_syntax(text.as_bytes())
        .into_iter()
        .map(|(syntax, _)| syntax)
        .collect()
}

#[test]
fn k_syntax_is_flagged_in_strings_and_not_in_comments_or_docstrings() {
    let flagged: [(&str, &[&str]); 9] = [
        ("expected = '<k> 1 ~> 2 </k>'\n", &["~>", "<k>", "</k>"]),
        (
            "CELL = re.compile(r'<k>\\s*(.*?)\\s*</k>', re.S)\n",
            &["<k>", "</k>"],
        ),
        (
            "line = f\"  #token(\\\"{value}\\\", \\\"{sort}\\\")\"\n",
            &["#token("],
        ),
        ("out = b'trap ~> .Instrs'\n", &["~>"]),
        (
            "TEMPLATE = \"\"\"\nmodule M\n  // claim <k> X </k>\n\"\"\"\n",
            &["<k>", "</k>", "// claim"],
        ),
        // Not a docstring: a string statement after other code, an f-string first statement, a
        // string first in an `if` body, and a default argument.
        ("import re\n'~>'\n", &["~>"]),
        ("f'~> {x}'\n", &["~>"]),
        ("if x:\n    '~>'\n", &["~>"]),
        ("def f(x='~>'):\n    pass\n", &["~>"]),
    ];
    for (text, expected) in flagged {
        assert_eq!(spelled(text), expected.to_vec(), "{text:?}");
    }
    let quiet = [
        "# rewrites <k> X ~> Y </k>\nx = 1  # #token(\"1\", \"Int\")\n",
        "#!/usr/bin/env python3\n\"\"\"Checks that <k> X ~> Y </k> holds.\"\"\"\nimport os\n",
        "def check(out):\n    \"\"\"The `<k>` cell must hold `#token(`.\"\"\"\n    return out\n",
        "async def check(out):\n    r'''A `// claim` ~> line.'''\n",
        "class Gate:\n    'The <k> cell.'\n\n    def run(self): 'Runs ~> stops.'\n",
        "@cache\ndef f(\n    a,\n) -> int:\n    \"<k>\" \"</k>\"\n",
        "text = 'k ~ > x'  # ~>\n",
    ];
    for text in quiet {
        assert!(spelled(text).is_empty(), "{text:?}: {:?}", spelled(text));
    }
    assert_eq!(
        k_syntax(b"\"\"\"Doc ~>.\"\"\"\nx = 1\ny = \"\"\"\n\n<k>\"\"\"\n"),
        [("<k>", 5)]
    );
}

#[test]
fn the_k_syntax_inventory_only_shrinks() {
    let id = "0123456789abcdef0123456789abcdef01234567";
    let spelled: BTreeMap<String, Vec<(&'static str, usize)>> = [
        ("both.py".to_owned(), vec![("~>", 1)]),
        ("edited.py".to_owned(), vec![("<k>", 9)]),
        ("listed.py".to_owned(), vec![("~>", 2)]),
        ("new.py".to_owned(), vec![("#token(", 3), ("~>", 4)]),
    ]
    .into();
    let allowlist = parse_allowlist(&format!(
        "both.py krs {id}\nlisted.py PY.port-kk {id} k-text\n\
         importer user.py listed.py\n\
         k-syntax both.py krs\nk-syntax edited.py kcore\n\
         k-syntax ported.py krs PY.residual-k-text\n"
    ))
    .unwrap();
    assert_eq!(
        allowlist.k_syntax["ported.py"],
        ("krs".to_owned(), Some("PY.residual-k-text".to_owned()))
    );
    let found = k_syntax_problems(&spelled, &allowlist);
    assert_eq!(found.len(), 3, "{found:?}");
    assert!(found[0].starts_with(
        "new.py: new Python that spells K/KORE syntax in a string (`#token(` at line 3, `~>` at \
         line 4)"
    ));
    assert!(found[1].starts_with("k-syntax both.py: both.py is on the allowlist"));
    assert!(found[1].ends_with("remove the inventory line"));
    assert!(found[2].starts_with("k-syntax ported.py: ported.py no longer spells"));

    // An inventoried file may change bytes: no check reads its blob, and it passes for as long
    // as it still spells K syntax.
    let allowlist = parse_allowlist("k-syntax edited.py kcore\n").unwrap();
    let edited: BTreeMap<String, String> = [("edited.py".to_owned(), "f".repeat(40))].into();
    assert!(problems(&BTreeMap::new(), &BTreeMap::new(), &allowlist, &edited).is_empty());
    assert!(
        k_syntax_problems(&spelled, &allowlist)
            .iter()
            .all(
                |problem| !problem.starts_with("edited.py") && !problem.contains("k-syntax edited")
            )
    );

    // Malformed, unowned, unsorted or misplaced lines are refused.
    assert!(parse_allowlist("k-syntax a.py\n").is_err());
    assert!(parse_allowlist("k-syntax a.py unassigned\n").is_err());
    assert!(parse_allowlist("k-syntax a.py krs T extra\n").is_err());
    assert!(parse_allowlist("k-syntax b.py krs\nk-syntax a.py krs\n").is_err());
    assert!(parse_allowlist("k-syntax a.py krs\nk-syntax a.py krs\n").is_err());
    assert!(parse_allowlist(&format!("k-syntax a.py krs\nb.py T {id}\n")).is_err());
    assert!(parse_allowlist("k-syntax a.py krs\nimporter b.py c.py\n").is_err());
    assert!(parse_allowlist("k-syntax a.py k-rust\n").is_ok());
}

#[test]
fn the_allowlist_only_shrinks() {
    let flagged: BTreeMap<String, Vec<(&'static str, usize)>> = [
        ("listed.py".to_owned(), vec![("injection", 1)]),
        ("new.py".to_owned(), vec![("connective", 4)]),
    ]
    .into_iter()
    .collect();
    let id = "0123456789abcdef0123456789abcdef01234567";
    let allowlist = parse_allowlist(&format!(
        "# header\n\nlisted.py PY.port-kk {id}\nported.py PY.port-kk {id}\n"
    ))
    .unwrap();
    let same: BTreeMap<String, String> = [("listed.py".to_owned(), id.to_owned())].into();
    let problems = problems(&flagged, &BTreeMap::new(), &allowlist, &same);
    assert_eq!(problems.len(), 2, "{problems:?}");
    assert!(problems[0].starts_with("new.py: handles KORE or K text (connective at line 4)"));
    assert!(
        problems[1].starts_with("ported.py: on the allowlist (PY.port-kk) but no longer flagged")
    );
    assert!(parse_allowlist(&format!("b.py T {id}\na.py T {id}\n")).is_err());
    assert!(parse_allowlist(&format!("a.py T {id}\na.py T {id}\n")).is_err());
    assert!(parse_allowlist("a.py T\n").is_err());
    assert!(parse_allowlist("a.py T 1234\n").is_err());
}

#[test]
fn every_entry_names_an_owner() {
    let id = "0123456789abcdef0123456789abcdef01234567";
    let error = parse_allowlist(&format!("a.py unassigned {id}\n")).unwrap_err();
    assert!(error.starts_with("line 1: a.py names no owner"), "{error}");
    for owner in ["kcore", "k-rust", "krs", "PY.port-kk"] {
        assert_eq!(
            parse_allowlist(&format!("a.py {owner} {id}\n"))
                .unwrap()
                .entries["a.py"]
                .ticket,
            owner
        );
    }
}

#[test]
fn a_listed_file_that_changes_fails() {
    let id = "0123456789abcdef0123456789abcdef01234567";
    let flagged: BTreeMap<String, Vec<(&'static str, usize)>> =
        [("listed.py".to_owned(), vec![("injection", 1)])].into();
    let allowlist = parse_allowlist(&format!("listed.py PY.port-kk {id}\n")).unwrap();
    let grown: BTreeMap<String, String> = [("listed.py".to_owned(), "f".repeat(40))].into();
    let problems = problems(&flagged, &BTreeMap::new(), &allowlist, &grown);
    assert_eq!(problems.len(), 1, "{problems:?}");
    assert!(problems[0].starts_with("listed.py: changed since it was listed"));
}

#[test]
fn blob_ids_are_git_blob_ids_of_the_bytes() {
    let dir = tempfile::tempdir().unwrap();
    assert!(
        Command::new("git")
            .arg("-C")
            .arg(dir.path())
            .arg("init")
            .arg("-q")
            .status()
            .unwrap()
            .success()
    );
    std::fs::write(dir.path().join("a.py"), b"hello\n").unwrap();
    let path = "a.py".to_owned();
    // git's blob id of b"hello\n" (`printf 'hello\n' | git hash-object --stdin`).
    assert_eq!(
        blob_ids(dir.path(), &[&path])["a.py"],
        "ce013625030ba8dba906f756967f9e9ca394464a"
    );
}

#[test]
fn a_missing_tracked_file_is_not_flagged() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    assert!(flagged(root, &["no-such-file.py".to_owned()]).is_empty());
}

fn targets(paths: &[&str]) -> BTreeSet<String> {
    paths.iter().map(|path| (*path).to_owned()).collect()
}

fn imported_by(importer: &str, text: &str, listed: &BTreeSet<String>) -> Vec<String> {
    imports(importer, text.as_bytes(), listed)
        .into_iter()
        .collect()
}

#[test]
fn each_import_form_is_detected() {
    let listed = targets(&[
        "k/support/reference.py",
        "k/tools/korek.py",
        "k/kk/agree-kore-in-k.py",
    ]);
    let reference = ["k/support/reference.py"];
    let korek = ["k/tools/korek.py"];
    let cases: [(&str, &str, &[&str]); 18] = [
        ("k/tools/case.py", "import korek\n", &korek),
        ("k/tools/case.py", "import os, korek as k\n", &korek),
        ("x/gate.py", "import support.reference as r\n", &reference),
        (
            "x/gate.py",
            "from support.reference import (  # noqa: E402\n    Key,\n    Pin,\n)\n",
            &reference,
        ),
        (
            "x/gate.py",
            "from support import ROOT, reference\n",
            &reference,
        ),
        (
            "x/gate.py",
            "def f():\n    import support.reference\n",
            &reference,
        ),
        (
            "x/gate.py",
            "try: from support.reference import Key\nexcept: pass\n",
            &reference,
        ),
        ("k/support/gate.py", "from . import reference\n", &reference),
        (
            "k/support/sub/gate.py",
            "from ..reference import Key\n",
            &reference,
        ),
        (
            "x/gate.py",
            "module = importlib.import_module(\"support.reference\")\n",
            &reference,
        ),
        (
            "x/gate.py",
            "runpy.run_module('support.reference')\n",
            &reference,
        ),
        (
            "k/kk/compare.py",
            "spec = importlib.util.spec_from_file_location(\n    'agree', os.path.join(HERE, 'agree-kore-in-k.py'))\n",
            &["k/kk/agree-kore-in-k.py"],
        ),
        (
            "x/gate.py",
            "loader = SourceFileLoader('korek', str(ROOT / 'k' / 'tools' / 'korek.py'))\n",
            &korek,
        ),
        (
            "x/gate.py",
            "runpy.run_path(f\"{ROOT}/tools/korek.py\")\n",
            &korek,
        ),
        (
            "x/gate.py",
            "sys.path.insert(0, os.path.join(ROOT, 'k/tools'))\nimport korek\n",
            &korek,
        ),
        (
            "x/gate.py",
            "sys.path.append('../k/tools')\nfrom korek import parse\n",
            &korek,
        ),
        (
            "x/gate.py",
            "sys.path.insert(0, 'k/support/reference.py')\n",
            &reference,
        ),
        (
            "k/tools/x.py",
            "# import korek\ntext = 'import korek'\n\"\"\"\nimport korek\n\"\"\"\nkorek = 1\n",
            &[],
        ),
    ];
    for (importer, text, expected) in cases {
        assert_eq!(
            imported_by(importer, text, &listed),
            expected.to_vec(),
            "{importer}: {text:?}"
        );
    }
    // Without the `sys.path` directory, a bare module is only the importer's sibling.
    assert!(imported_by("x/gate.py", "import korek\n", &listed).is_empty());
}

#[test]
fn a_shared_stem_is_not_the_listed_module() {
    let listed = targets(&["k/kk/compare.py", "k/builtin-domains/verify.py"]);
    for (importer, text) in [
        (
            "k/perf/growth.py",
            "import compare\nfrom compare import table\n",
        ),
        (
            "k/imp/test_gate.py",
            "import verify\nfrom verify import main\n",
        ),
        (
            "k/imp/test_gate.py",
            "spec_from_file_location('verify', HERE / 'verify.py')\n",
        ),
        (
            "k/imp/test_gate.py",
            "sys.path.insert(0, os.path.join(ROOT, 'kk'))\n",
        ),
    ] {
        assert!(
            imported_by(importer, text, &listed).is_empty(),
            "{importer}: {text:?}"
        );
    }
    assert_eq!(
        imported_by("k/kk/coverage.py", "import compare\n", &listed),
        ["k/kk/compare.py"]
    );
}

#[test]
fn the_importer_inventory_only_shrinks() {
    let id = "0123456789abcdef0123456789abcdef01234567";
    let flagged: BTreeMap<String, Vec<(&'static str, usize)>> =
        [("lib.py".to_owned(), vec![("injection", 1)])].into();
    let allowlist = parse_allowlist(&format!(
        "lib.py krs {id}\nuser.py krs {id} via=lib.py\n\
         importer gone.py lib.py\nimporter kept.py lib.py\nimporter lib.py lib.py\n"
    ))
    .unwrap();
    assert_eq!(import_targets(&allowlist), targets(&["lib.py", "user.py"]));
    let imports: BTreeMap<String, BTreeSet<String>> = [
        ("kept.py".to_owned(), targets(&["lib.py"])),
        ("new.py".to_owned(), targets(&["lib.py"])),
        ("user.py".to_owned(), targets(&["lib.py"])),
    ]
    .into();
    let found = problems(&flagged, &imports, &allowlist, &BTreeMap::new());
    assert_eq!(found.len(), 3, "{found:?}");
    assert!(found[0].starts_with("new.py: imports lib.py, a listed module, and is not in"));
    assert!(found[1].starts_with("importer gone.py lib.py: gone.py no longer imports lib.py"));
    assert!(found[2].starts_with("importer lib.py lib.py: lib.py is on the allowlist"));

    // An entry by measurement is stale when its import is gone, not when no marker flags it.
    let without: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let allowlist =
        parse_allowlist(&format!("lib.py krs {id}\nuser.py krs {id} via=lib.py\n")).unwrap();
    let found = problems(&flagged, &without, &allowlist, &BTreeMap::new());
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(found[0].starts_with("user.py: on the allowlist (krs) because it imports lib.py"));
    let grown: BTreeMap<String, String> = [("user.py".to_owned(), "f".repeat(40))].into();
    let found = problems(&flagged, &imports, &allowlist, &grown);
    assert!(
        found
            .iter()
            .any(|problem| problem.starts_with("user.py: changed since"))
    );

    // via= names a listed module that is itself flagged.
    let allowlist = parse_allowlist(&format!("user.py krs {id} via=other.py\n")).unwrap();
    let found = problems(&BTreeMap::new(), &imports, &allowlist, &BTreeMap::new());
    assert!(found[0].starts_with("user.py: via=other.py names no listed module"));

    // A k-text entry is pinned, and stale only once its file is gone, flagged or not.
    let allowlist = parse_allowlist(&format!("k.py krs {id} k-text\n")).unwrap();
    let here: BTreeMap<String, String> = [("k.py".to_owned(), id.to_owned())].into();
    assert!(problems(&BTreeMap::new(), &BTreeMap::new(), &allowlist, &here).is_empty());
    let found = problems(
        &BTreeMap::new(),
        &BTreeMap::new(),
        &allowlist,
        &BTreeMap::new(),
    );
    assert!(found[0].starts_with("k.py: on the allowlist (krs) as K text no marker spells"));
    let grown: BTreeMap<String, String> = [("k.py".to_owned(), "f".repeat(40))].into();
    let found = problems(&BTreeMap::new(), &BTreeMap::new(), &allowlist, &grown);
    assert!(found[0].starts_with("k.py: changed since"), "{found:?}");

    assert!(parse_allowlist(&format!("a.py T {id} lib.py\n")).is_err());
    assert!(parse_allowlist("importer a.py\n").is_err());
    assert!(parse_allowlist("importer b.py lib.py\nimporter a.py lib.py\n").is_err());
    assert!(parse_allowlist(&format!("importer a.py lib.py\nb.py T {id}\n")).is_err());
}
