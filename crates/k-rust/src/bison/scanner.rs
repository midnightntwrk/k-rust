use std::collections::BTreeMap;
use std::fmt::Write;

use crate::definition::AttributeKey;
use crate::definition::{ProductionItem, Sentence, parse_regex};
use crate::kast::FrontendSort;

use super::{Error, quote_c_string};
use crate::inner::LiteralMention;

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum TokenKey {
    Literal(String),
    /// A regex token, identified and ordered by its canonical form
    /// ([`crate::definition::Regex::to_canonical_string`]), as the in-process scanner identifies
    /// and orders its regex lexemes: regexes with the same canonical form have the same syntax
    /// tree, so at one precedence they are one token whatever their spelling (at two, two
    /// tokens, see [`TokenIdentity`]), and two different regex tokens of
    /// equal precedence that match equal-length text are tried in the same order by both
    /// scanners (the token order is the Flex rule order, see [`Scanner::new`]).
    ///
    /// A regex token's text is a match of its regex, whatever text surrounds it: a regex terminal
    /// holds no restriction on its neighbours (the KAST JSON reader refuses a document that states
    /// a precede or follow restriction), so the canonical form is the whole token language.
    Regex(String),
}

/// What makes two mentions one token of the export, as the in-process scanner makes them one
/// lexeme (`inner::parser::scanner::LexemeIdentity`): a literal by its text, a regex by its
/// canonical form and the precedence of the production that mentions it. A regex at two
/// precedences is two tokens; the Flex rule of the higher precedence comes first and takes every
/// text both match, so the other is never produced (`kk:t429-token-two-prec-int-syntax`).
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct TokenIdentity {
    key: TokenKey,
    /// The precedence of a regex token; `None` for a literal.
    regex_precedence: Option<i32>,
}

impl TokenIdentity {
    fn new(key: TokenKey, precedence: i32) -> Self {
        let regex_precedence = matches!(key, TokenKey::Regex(_)).then_some(precedence);
        Self {
            key,
            regex_precedence,
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Token {
    pub key: TokenKey,
    pub kind: usize,
    pub precedence: i32,
}

#[derive(Clone, Debug)]
pub(super) struct Scanner {
    tokens: Vec<Token>,
    kinds: BTreeMap<TokenIdentity, usize>,
    lexical: Vec<(String, String)>,
    layout: Vec<FlexRule>,
    /// The literals at which the generated scanner halts ([`halting_literals`]).
    halts: BTreeMap<String, Halt>,
}

/// A literal at which the generated scanner halts: the message it reports, and whether its rule
/// comes before the layout rules, so that it halts where a layout regex matches the same text at
/// the same length too, as the in-process scanner does (`Scanner::halt_at_layout`): for a literal
/// whose competitor is a layout regex, and for a literal at two precedences, which halts at every
/// token it spells.
#[derive(Clone, Debug)]
struct Halt {
    message: String,
    before_layout: bool,
}

/// One Flex rule's regex: its Flex body and its anchors (`^`, `\A`, `$`).
///
/// The anchors are checked by the rule's action, not printed as Flex's `^` and `$` (and Flex has
/// no `\A` syntax at all): Flex's `^`/`$` see only `\n` as a line end, where a K line anchor sees
/// every line terminator a location counts (`crate::lines`), and `\A` holds only at byte offset 0.
/// Flex's `$` is also trailing context, whose length Flex adds to the match it compares, while a
/// `$`-anchored token (or layout) competes in the longest-match rule with the length of its token,
/// which does not include the line terminator `$` requires (K user manual, "`prec` attribute":
/// longer tokens win, and precedence orders tokens of equal length). So the rule is printed as its
/// body, and its action rejects the match where an anchor does not hold (see [`Scanner::render`]).
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct FlexRule {
    start_line: bool,
    start_of_input: bool,
    body: String,
    end_line: bool,
}

impl Scanner {
    #[cfg(test)]
    pub fn new(sentences: &[Sentence]) -> Result<Self, Error> {
        Self::new_in_view(sentences, crate::inner::LexingView::Program, &[])
    }

    /// [`Self::new`] for a program grammar whose halts are judged in `view`, and whose view may
    /// not hold the regex tokens of the `unruled` sorts, on which no halting rule rests
    /// ([`halting_literals`]).
    pub fn new_in_view(
        sentences: &[Sentence],
        view: crate::inner::LexingView,
        unruled: &[&str],
    ) -> Result<Self, Error> {
        let mut precedences = BTreeMap::<TokenIdentity, (i32, LiteralMention)>::new();
        // For the halting rules of literal token productions that write their own precedence
        // beside a regex ([`halting_literals`]): each literal a token production writes `prec`
        // for, each regex token's source as first mentioned, whether a production of it writes
        // `prec` and whether one of its productions is of a sort the view holds, and the layout
        // regexes' sources.
        let mut literal_token_precedences = BTreeMap::<String, i32>::new();
        // Each literal two productions give two precedences, with the first two such mentions.
        let mut conflicts = BTreeMap::<String, [LiteralMention; 2]>::new();
        let mut regex_sources = BTreeMap::<TokenIdentity, (String, bool, bool)>::new();
        let mut layout_sources = Vec::<String>::new();
        let mut lexical_regexes = BTreeMap::<String, crate::definition::Regex>::new();
        let mut lexical = BTreeMap::<String, String>::new();
        let mut layout = Vec::new();
        let mut layout_declared = false;

        for sentence in sentences {
            match sentence {
                Sentence::SyntaxLexical { name, regex, .. } => {
                    let parsed = parse_regex(regex).map_err(|error| {
                        Error::render(format!("invalid lexical {name}: {error}"))
                    })?;
                    if parsed.start_line || parsed.start_of_input || parsed.end_line {
                        return Err(Error::render(format!(
                            "invalid lexical {name}: named lexical syntax cannot contain anchors"
                        )));
                    }
                    let rendered = parsed.body.to_flex_string();
                    lexical_regexes.entry(name.clone()).or_insert(parsed);
                    if let Some(existing) = lexical.get(name) {
                        if existing != &rendered {
                            return Err(Error::render(format!(
                                "conflicting definitions for lexical identifier {name}"
                            )));
                        }
                    } else {
                        lexical.insert(name.clone(), rendered);
                    }
                }
                Sentence::Production {
                    sort,
                    items,
                    attributes,
                    ..
                } => {
                    if sort.is_frontend(FrontendSort::Layout) {
                        let [ProductionItem::RegexTerminal { regex, .. }] = items.as_slice() else {
                            return Err(Error::render(format!(
                                "productions of sort `{}` must contain exactly one regex terminal",
                                sort.name
                            )));
                        };
                        layout_declared = true;
                        layout.push(render_rule(regex)?);
                        layout_sources.push(regex.clone());
                    }

                    // `prec` on an ordinary production is ignored, so its keywords are literals
                    // that write none (`kk:t436-nontoken-prec`, settled).
                    let declared = declared_precedence(attributes.token_precedence())?;
                    let mention = LiteralMention {
                        precedence: declared,
                        token: attributes.has(AttributeKey::Token),
                    };
                    for item in items {
                        let Some(key) = TokenKey::from_item(item)? else {
                            continue;
                        };
                        // A regex at another precedence is another token (`TokenIdentity`). A
                        // literal is keyed by its text alone. A literal two productions give two
                        // precedences lexes as the token written at the highest
                        // (`kk:t430-literal-two-prec`, `kk:t431-literal-keyword-and-token`,
                        // decided per-production and per-production-token), which the in-process
                        // scanner computes by letting only that token's productions take it. A
                        // generated scanner gives each literal one token kind, so the export
                        // keeps the first precedence and its scanner halts at the literal's
                        // tokens (`HaltReason::TwoPrecedences`), the default not computed there
                        // (docs/compatibility.md).
                        let precedence = token_precedence(&key, declared);
                        // The in-process program grammar reads no `#Layout` production as a
                        // token, so the check does not count one either.
                        let layout_production = sort.is_frontend(FrontendSort::Layout);
                        match (&key, item) {
                            _ if layout_production => {}
                            (TokenKey::Literal(text), _) if mention.token && declared.is_some() => {
                                literal_token_precedences
                                    .entry(text.clone())
                                    .or_insert(precedence);
                            }
                            (TokenKey::Regex(_), ProductionItem::RegexTerminal { regex, .. }) => {
                                let (_, written, in_view) = regex_sources
                                    .entry(TokenIdentity::new(key.clone(), precedence))
                                    .or_insert_with(|| (regex.clone(), false, false));
                                *written |= declared.is_some();
                                *in_view |= !unruled.contains(&sort.name.as_str());
                            }
                            _ => {}
                        }
                        let key = TokenIdentity::new(key, precedence);
                        match precedences.get(&key) {
                            Some((existing, first)) if *existing != precedence => {
                                if let TokenKey::Literal(text) = &key.key {
                                    conflicts.entry(text.clone()).or_insert([*first, mention]);
                                }
                            }
                            Some(_) => {}
                            None => {
                                precedences.insert(key, (precedence, mention));
                            }
                        }
                    }
                }
                Sentence::SyntaxSort { sort, .. } if sort.is_frontend(FrontendSort::Layout) => {
                    layout_declared = true;
                }
                Sentence::SyntaxSort { .. }
                | Sentence::SortSynonym { .. }
                | Sentence::SyntaxAssociativity { .. }
                | Sentence::SyntaxPriority { .. }
                | Sentence::ContextAlias { .. }
                | Sentence::Context { .. }
                | Sentence::Rule { .. }
                | Sentence::Claim { .. }
                | Sentence::Configuration { .. }
                | Sentence::Bubble { .. } => {}
            }
        }

        if !layout_declared {
            layout.extend(
                crate::inner::DEFAULT_LAYOUT
                    .into_iter()
                    .map(render_rule)
                    .collect::<Result<Vec<_>, _>>()?,
            );
            layout_sources.extend(crate::inner::DEFAULT_LAYOUT.map(str::to_owned));
        }
        let mut halts = halting_literals(
            &literal_token_precedences,
            &regex_sources,
            &layout_sources,
            &lexical_regexes,
            view,
        );
        // A literal at two precedences halts at every token it spells, whatever competes there,
        // a layout regex of the same length included, so its rule comes before the layout rules.
        for (literal, mentions) in conflicts {
            let message = crate::inner::two_precedences_halt_message(
                &literal,
                None,
                &TokenKey::Literal(literal.clone()).description(),
                mentions,
            );
            halts.insert(
                literal,
                Halt {
                    message,
                    before_layout: true,
                },
            );
        }

        let kinds = precedences
            .keys()
            .cloned()
            .enumerate()
            .map(|(index, key)| (key, index + 1))
            .collect::<BTreeMap<_, _>>();
        let mut tokens = precedences
            .into_iter()
            .map(|(identity, (precedence, _))| Token {
                kind: kinds[&identity],
                key: identity.key,
                precedence,
            })
            .collect::<Vec<_>>();
        tokens.sort_by(|left, right| {
            right
                .precedence
                .cmp(&left.precedence)
                .then_with(|| left.key.cmp(&right.key))
        });
        layout.sort();
        layout.dedup();

        Ok(Self {
            tokens,
            kinds,
            lexical: lexical.into_iter().collect(),
            layout,
            halts,
        })
    }

    /// The token kind of terminal or regex `item` as a production whose `prec` attribute is
    /// `declared` mentions it.
    pub fn kind(&self, item: &ProductionItem, declared: Option<&str>) -> Result<usize, Error> {
        let key = TokenKey::from_item(item)?
            .ok_or_else(|| Error::render("a nonterminal has no scanner token"))?;
        let precedence = token_precedence(&key, declared_precedence(declared)?);
        let identity = TokenIdentity::new(key, precedence);
        self.kinds.get(&identity).copied().ok_or_else(|| {
            Error::render(format!(
                "missing scanner token for {}",
                identity.key.description()
            ))
        })
    }

    pub fn tokens_by_kind(&self) -> Vec<&Token> {
        let mut tokens = self.tokens.iter().collect::<Vec<_>>();
        tokens.sort_by_key(|token| token.kind);
        tokens
    }

    /// Render the Flex scanner.
    ///
    /// Every action starts with `KRUST_LOCATE`, which sets the token's location and moves the
    /// line and column past the matched text (see [`LOCATE`]); the default rule's `ECHO` runs it
    /// as well (see [`UNEXPECTED`]). The location is
    /// set in the action rather than by `YY_USER_ACTION` and `%option yylineno`, which Flex runs
    /// before the action, because an anchored rule's action may still reject its match, and a
    /// rejected match must not move the line or column.
    ///
    /// An anchored rule `^R`, `R$` or `^R$` is printed as `R` with an action that executes
    /// `REJECT` unless the match starts a line (`KRUST_AT_LINE_START`) or ends one
    /// (`KRUST_AT_LINE_END`), as [`LINE_ANCHORS`] decides; `REJECT` makes Flex take its next
    /// candidate (the same length later in the rule order, then shorter matches, of any rule), so
    /// the winner is the longest token among the candidates whose anchors hold, then the first in
    /// rule order.
    ///
    /// Only a scanner with an anchored rule contains `REJECT`. Such a scanner keeps one DFA
    /// state per character scanned for the current match, in a state buffer Flex sizes for its
    /// input buffer; Flex therefore cannot enlarge that input buffer, and a scanner reading its
    /// input in chunks stops ("input buffer overflow, can't enlarge buffer because scanner uses
    /// REJECT") as soon as the text scanned for one match, which includes the lookahead for a
    /// longer candidate that then fails, outgrows the buffer. So this scanner reads its whole
    /// input into one buffer before scanning (`YY_USER_INIT`) and sizes the state buffer for it:
    /// no match can scan past that buffer, and the characters around every match, the ones the
    /// anchor checks read, are in it.
    /// It only stops on input that does not fit in memory or in Flex's `int` buffer sizes, with
    /// an error. `REJECT` also slows all of that scanner's matching.
    pub fn render(&self) -> Result<String, Error> {
        let rules = self
            .tokens
            .iter()
            .map(|token| token.key.rule())
            .collect::<Result<Vec<_>, _>>()?;
        let uses_start_of_input = self
            .layout
            .iter()
            .chain(&rules)
            .any(|rule| rule.start_of_input);
        let uses_start_line = self.layout.iter().chain(&rules).any(|rule| rule.start_line);
        let uses_end_line = self.layout.iter().chain(&rules).any(|rule| rule.end_line);
        let uses_line_anchors = uses_start_line || uses_end_line;
        let uses_reject = uses_start_of_input || uses_line_anchors;
        let mut output = String::from(
            "%{\n\
#include \"node.h\"\n\
#include \"parser.tab.h\"\n\
char *filename;\n\
static void krust_locate(yyscan_t yyscanner, YYLTYPE *location);\n\
#define KRUST_LOCATE krust_locate(yyscanner, yylloc)\n\
static void krust_unexpected(yyscan_t yyscanner, YYLTYPE *location);\n\
#define ECHO krust_unexpected(yyscanner, yylloc)\n\
void yyerror(YYLTYPE *, void *, const char *);\n",
        );
        if uses_reject {
            output.push_str(
                "#include <limits.h>\n\
static void krust_scan_whole_input(yyscan_t yyscanner);\n\
#define YY_USER_INIT krust_scan_whole_input(yyscanner);\n",
            );
            if uses_start_of_input {
                output.push_str(
                    "static int krust_at_input_start(yyscan_t yyscanner);\n\
#define KRUST_AT_INPUT_START krust_at_input_start(yyscanner)\n",
                );
            }
            if uses_start_line {
                output.push_str(
                    "static int krust_at_line_start(yyscan_t yyscanner);\n\
#define KRUST_AT_LINE_START krust_at_line_start(yyscanner)\n",
                );
            }
            if uses_end_line {
                output.push_str(
                    "static int krust_at_line_end(yyscan_t yyscanner);\n\
#define KRUST_AT_LINE_END krust_at_line_end(yyscanner)\n",
                );
            }
        }
        output.push_str(
            "%}\n\n\
%option reentrant bison-bridge\n\
%option bison-locations\n\
%option noyywrap\n\
%option 8bit\n\
%option extra-type=\"const char *\"\n",
        );
        for (name, regex) in &self.lexical {
            writeln!(
                output,
                "{} {regex}",
                crate::definition::regex::mangle_flex_identifier(name)
            )
            .expect("writing to a string cannot fail");
        }
        output.push_str("%%\n\n");
        // A halting literal's rule comes before every rule its competitor could take the text
        // with: the layout rules where a layout regex competes or the literal is at two
        // precedences ([`Halt`]), the token rules otherwise (a layout rule that matches it as
        // well takes it there, as the in-process scanner gives layout the texts no token
        // outmatches). Its action reports the halt and stops.
        let halt = |token: &Token| match &token.key {
            TokenKey::Literal(text) => self.halts.get(text),
            TokenKey::Regex(_) => None,
        };
        let halting = |before_layout: bool| {
            self.tokens
                .iter()
                .zip(&rules)
                .filter_map(move |(token, rule)| {
                    halt(token)
                        .filter(|halt| halt.before_layout == before_layout)
                        .map(|halt| (rule, halt))
                })
        };
        let halt_action = |halt: &Halt| {
            format!(
                "  yyerror(yylloc, yyscanner, {});\n  exit(1);\n",
                quote_c_string(&halt.message)
            )
        };
        for (rule, halt) in halting(true) {
            rule.render(&mut output, &halt_action(halt));
        }
        for rule in &self.layout {
            rule.render(&mut output, "");
        }
        for (rule, halt) in halting(false) {
            rule.render(&mut output, &halt_action(halt));
        }
        for (token, rule) in self.tokens.iter().zip(&rules) {
            if halt(token).is_none() {
                rule.render(&mut output, &format!("  return {};\n", token.kind + 1));
            }
        }
        output.push_str("%%\n\n");
        output.push_str(&line_terminator_table());
        output.push_str(LOCATE);
        output.push_str(UNEXPECTED);
        if uses_reject {
            output.push_str(SCAN_WHOLE_INPUT);
            if uses_start_of_input {
                output.push_str(INPUT_START_ANCHOR);
            }
            if uses_line_anchors {
                output.push_str(LINE_ANCHORS);
                if uses_start_line {
                    output.push_str(LINE_START_ANCHOR);
                }
                if uses_end_line {
                    output.push_str(LINE_END_ANCHOR);
                }
            }
        }
        Ok(output)
    }
}

/// The line terminators of `crate::lines`, in its order, as a C array of byte strings, and
/// `krust_terminator_at`, the length of the first of them in that order (so the longest) that a
/// NUL-terminated text starts with, or 0, and `krust_terminator_rest`, the rest of the first
/// terminator strictly longer than the `length` bytes at `text` that starts with them, or `NULL`.
/// No terminator holds a NUL byte, so a comparison stops at the end of `yytext` or of a buffer.
fn line_terminator_table() -> String {
    let terminators = crate::lines::LINE_TERMINATORS
        .into_iter()
        .map(|terminator| {
            let escaped = terminator
                .bytes()
                .map(|byte| format!("\\x{byte:02X}"))
                .collect::<String>();
            format!("\"{escaped}\"")
        })
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        "static const char *const krust_line_terminators[] = {{{terminators}}};\n\
#define KRUST_LINE_TERMINATORS (sizeof krust_line_terminators / sizeof *krust_line_terminators)\n\
static size_t krust_terminator_at(const unsigned char *text) {{\n\
  for (size_t index = 0; index < KRUST_LINE_TERMINATORS; ++index) {{\n\
    size_t length = strlen(krust_line_terminators[index]);\n\
    if (strncmp((const char *)text, krust_line_terminators[index], length) == 0)\n\
      return length;\n\
  }}\n\
  return 0;\n\
}}\n\
static const char *krust_terminator_rest(const unsigned char *text, size_t length) {{\n\
  for (size_t index = 0; index < KRUST_LINE_TERMINATORS; ++index) {{\n\
    const char *terminator = krust_line_terminators[index];\n\
    if (strlen(terminator) > length && strncmp(terminator, (const char *)text, length) == 0)\n\
      return terminator + length;\n\
  }}\n\
  return NULL;\n\
}}\n"
    )
}

/// The user-code function behind `KRUST_LOCATE` (see [`Scanner::render`]): set the location of
/// the matched text and move the line and column past it. Every byte of the input is matched by
/// exactly one action that runs it (a rejected match does not run it), so `krust_read` keeps the
/// input in order and gives the location its byte span there.
///
/// A location numbers lines and columns from 1, counts a column per Unicode scalar value (per
/// UTF-8 byte that does not continue a sequence), and ends at the column after the last character,
/// so an empty span starts where it ends and a one-line token's width is its end column minus its
/// start column; these are the locations the in-process parser gives (`inner::location`), on every
/// line alike. Each line terminator of `crate::lines` ends a line (see
/// [`line_terminator_table`]). `yycolumn` holds the number of columns already on the line, which
/// is where Flex starts it for a new buffer (0). A token that ends with a terminator that a
/// longer one extends (`\r`, which `\r\n` extends) leaves the rest of the longer one in
/// `yyextra`, so that rest at the start of the next token (the `\n` of a `\r\n` that two tokens
/// split, as the default layout matching one character at a time does) does not end a second
/// line.
const LOCATE: &str = "static void krust_locate(yyscan_t yyscanner, YYLTYPE *location) {\n\
  struct yyguts_t *yyg = (struct yyguts_t *)yyscanner;\n\
  const unsigned char *text = (const unsigned char *)yytext;\n\
  int index = 0;\n\
  location->first_line = yylineno;\n\
  location->first_column = yycolumn + 1;\n\
  krust_read(location, yytext, (size_t)yyleng);\n\
  if (yyextra) {\n\
    size_t rest = strlen(yyextra);\n\
    if (strncmp(yytext, yyextra, rest) == 0)\n\
      index = (int)rest;\n\
    yyextra = NULL;\n\
  }\n\
  while (index < yyleng) {\n\
    size_t length = krust_terminator_at(text + index);\n\
    if (length) {\n\
      yylineno++;\n\
      yycolumn = 0;\n\
      if (index + (int)length == yyleng)\n\
        yyextra = krust_terminator_rest(text + index, length);\n\
      index += (int)length;\n\
    } else {\n\
      if ((text[index] & 0xC0) != 0x80)\n\
        yycolumn++;\n\
      index++;\n\
    }\n\
  }\n\
  location->last_line = yylineno;\n\
  location->last_column = yycolumn + 1;\n\
  location->filename = filename;\n\
}\n";

/// The user-code function behind the default rule's `ECHO` (see [`Scanner::render`]), which runs
/// on a byte that no rule matches: locate that byte, report it as unexpected and stop. The location
/// spans the byte's column, and a column holds a byte that does not continue a UTF-8 sequence and
/// the continuation bytes after it (see [`LOCATE`]), so the report writes the whole character in
/// that column: the matched byte and the continuation bytes that `input` reads after it, which
/// refills the buffer when the character continues past it. The bytes are written as they are, so
/// a NUL byte is written too.
const UNEXPECTED: &str = "static void krust_unexpected(yyscan_t yyscanner, YYLTYPE *location) {\n\
  struct yyguts_t *yyg = (struct yyguts_t *)yyscanner;\n\
  int byte;\n\
  krust_locate(yyscanner, location);\n\
  fprintf(stderr, \"%d:%d:%d:%d:syntax error: unexpected \", location->first_line,\n\
          location->first_column, location->last_line, location->last_column);\n\
  fwrite(yytext, 1, (size_t)yyleng, stderr);\n\
  while (((byte = input(yyscanner)) & 0xC0) == 0x80)\n\
    fputc(byte, stderr);\n\
  fputc('\\n', stderr);\n\
  exit(1);\n\
}\n";

/// The user-code function behind `KRUST_AT_INPUT_START` (see [`Scanner::render`]), which holds
/// strictly at byte offset 0 of the scanned input (`yytext == yy_ch_buf` in the single whole-input
/// buffer built by [`SCAN_WHOLE_INPUT`]).
const INPUT_START_ANCHOR: &str = "\n\
static int krust_at_input_start(yyscan_t yyscanner) {\n\
  struct yyguts_t *yyg = (struct yyguts_t *)yyscanner;\n\
  return (const unsigned char *)yytext == (const unsigned char *)YY_CURRENT_BUFFER_LVALUE->yy_ch_buf;\n\
}\n";

/// The user-code functions behind `KRUST_AT_LINE_START` and `KRUST_AT_LINE_END` (see
/// [`Scanner::render`]), which hold where `crate::lines::starts_line` and `ends_line` hold at the
/// start and the end of the match. Only a scanner that reads its whole input into one buffer uses
/// them, so the text around the match, before it included, is in that buffer, which ends with
/// Flex's NUL end-of-buffer characters. Flex puts a NUL after the match while its action runs;
/// the checks put the character back for their reading and the NUL again after it.
const LINE_ANCHORS: &str = "\n\
static int krust_inside_terminator(const unsigned char *start, const unsigned char *position) {\n\
  for (size_t index = 0; index < KRUST_LINE_TERMINATORS; ++index) {\n\
    const char *terminator = krust_line_terminators[index];\n\
    size_t length = strlen(terminator);\n\
    for (size_t offset = 1; offset < length; ++offset)\n\
      if ((size_t)(position - start) >= offset &&\n\
          strncmp((const char *)position - offset, terminator, length) == 0)\n\
        return 1;\n\
  }\n\
  return 0;\n\
}\n\
static int krust_starts_line(const unsigned char *start, const unsigned char *position) {\n\
  if (position == start)\n\
    return 1;\n\
  for (size_t index = 0; index < KRUST_LINE_TERMINATORS; ++index) {\n\
    const char *terminator = krust_line_terminators[index];\n\
    size_t length = strlen(terminator);\n\
    if ((size_t)(position - start) >= length &&\n\
        strncmp((const char *)position - length, terminator, length) == 0)\n\
      return !krust_inside_terminator(start, position);\n\
  }\n\
  return 0;\n\
}\n\
static int krust_at_line_boundary(yyscan_t yyscanner, int end) {\n\
  struct yyguts_t *yyg = (struct yyguts_t *)yyscanner;\n\
  const unsigned char *start = (const unsigned char *)YY_CURRENT_BUFFER_LVALUE->yy_ch_buf;\n\
  const unsigned char *position = (const unsigned char *)yytext + (end ? yyleng : 0);\n\
  int result;\n\
  yytext[yyleng] = yyg->yy_hold_char;\n\
  result = end ? krust_terminator_at(position) && !krust_inside_terminator(start, position)\n\
               : krust_starts_line(start, position);\n\
  yytext[yyleng] = '\\0';\n\
  return result;\n\
}\n";

const LINE_START_ANCHOR: &str =
    "static int krust_at_line_start(yyscan_t yyscanner) { return krust_at_line_boundary(yyscanner, 0); }\n";

const LINE_END_ANCHOR: &str =
    "static int krust_at_line_end(yyscan_t yyscanner) { return krust_at_line_boundary(yyscanner, 1); }\n";

/// The user-code section of a scanner that uses `REJECT` (see [`Scanner::render`]): read all of
/// `yyin` into one buffer that ends with Flex's two end-of-buffer characters, scan that buffer,
/// and give Flex a state buffer for it before `yylex` allocates its default one. One match pushes
/// a state for its start, one per character it reads, and one per end-of-buffer character it
/// reads (at most both), so `length + 3` states suffice; this is the bound Flex's own state buffer
/// keeps for its own buffers, which hold at most `YY_BUF_SIZE - 1` characters in
/// `YY_BUF_SIZE + 2` states. A buffer from `yy_scan_buffer` is never refilled, so Flex never has
/// to enlarge it; the buffer is marked as Flex's own so that `yylex_destroy` frees it, and the
/// line and column start where `yy_create_buffer` would start them.
const SCAN_WHOLE_INPUT: &str = "\n\
static void krust_scan_whole_input(yyscan_t yyscanner) {\n\
  struct yyguts_t *yyg = (struct yyguts_t *)yyscanner;\n\
  FILE *input = yyin ? yyin : stdin;\n\
  size_t capacity = 65536, length = 0;\n\
  char *buffer = (char *)yyalloc(capacity, yyscanner);\n\
  if (!buffer)\n\
    YY_FATAL_ERROR(\"out of dynamic memory in krust_scan_whole_input()\");\n\
  for (;;) {\n\
    if (capacity - length <= 2) {\n\
      if (capacity > (size_t)INT_MAX)\n\
        YY_FATAL_ERROR(\"input too large for the scanner\");\n\
      capacity *= 2;\n\
      buffer = (char *)yyrealloc(buffer, capacity, yyscanner);\n\
      if (!buffer)\n\
        YY_FATAL_ERROR(\"out of dynamic memory in krust_scan_whole_input()\");\n\
    }\n\
    size_t count = fread(buffer + length, 1, capacity - length - 2, input);\n\
    if (count == 0) {\n\
      if (ferror(input))\n\
        YY_FATAL_ERROR(\"input in flex scanner failed\");\n\
      break;\n\
    }\n\
    length += count;\n\
  }\n\
  if (length > (size_t)INT_MAX - 3)\n\
    YY_FATAL_ERROR(\"input too large for the scanner\");\n\
  buffer[length] = YY_END_OF_BUFFER_CHAR;\n\
  buffer[length + 1] = YY_END_OF_BUFFER_CHAR;\n\
  YY_BUFFER_STATE state = yy_scan_buffer(buffer, length + 2, yyscanner);\n\
  if (!state)\n\
    YY_FATAL_ERROR(\"could not scan the input buffer\");\n\
  state->yy_is_our_buffer = 1;\n\
  yyset_lineno(1, yyscanner);\n\
  yyset_column(0, yyscanner);\n\
  yyg->yy_state_buf =\n\
      (yy_state_type *)yyalloc((length + 3) * sizeof(yy_state_type), yyscanner);\n\
  if (!yyg->yy_state_buf)\n\
    YY_FATAL_ERROR(\"out of dynamic memory in krust_scan_whole_input()\");\n\
}\n";

impl FlexRule {
    /// Write this rule with `action` after the anchor check and the location bookkeeping.
    fn render(&self, output: &mut String, action: &str) {
        let body = &self.body;
        writeln!(output, "{body} {{").expect("writing to a string cannot fail");
        if self.start_of_input {
            output.push_str("  if (!KRUST_AT_INPUT_START) REJECT;\n");
        }
        if self.start_line {
            output.push_str("  if (!KRUST_AT_LINE_START) REJECT;\n");
        }
        if self.end_line {
            output.push_str("  if (!KRUST_AT_LINE_END) REJECT;\n");
        }
        output.push_str("  KRUST_LOCATE;\n");
        output.push_str(action);
        output.push_str(" }\n");
    }
}

/// The literals at which the generated scanner halts, as the in-process program parser halts at
/// them (`Scanner::halt_at`, `ParseError::LexingHalt`): a literal token production that writes
/// its own precedence `p`, where a regex token of the view at a precedence of `p` or more, or a
/// layout regex (at the default zero) where `p` is zero or less, can match the literal at its
/// whole length. K's text does not settle which of the two the lexer takes
/// (`kk:t433-literal-own-prec-before-regex`, a regex at a higher precedence, and
/// `kk:t434-literal-equal-prec-regex`, at the same one); the registry rows
/// `literal-own-prec-below-regex` and `literal-equal-prec-regex` decide literal-first, which the
/// generated scanner does not compute, and the Flex rule order would take another reading; the
/// literal's rule instead stops the scan where it matches, at the parse that meets the token,
/// naming the row, its default and its `krust-rel51-pending-*` ticket, and a program that holds
/// no such token is read as before.
///
/// The generated scanner decides which literals halt from the regexes alone, where the
/// in-process scanner decides at each token: a `$`-, `^`-, or `\A`-anchored competitor can match
/// the literal at a line end, line start, or input start only, and the generated scanner halts at
/// every occurrence of the literal then. `literals` maps each literal a token production writes `prec` for to its
/// precedence, `regexes` each regex token to its source, whether a production of it writes
/// `prec` and whether one of its productions is of a sort the view holds, `layout` the layout
/// regexes' sources, `lexical` the named lexical declarations the regexes refer to, and `view`
/// the view the halts are judged in, which their message names. The competing regex reported is
/// the one at the highest precedence, then the first canonical form.
fn halting_literals(
    literals: &BTreeMap<String, i32>,
    regexes: &BTreeMap<TokenIdentity, (String, bool, bool)>,
    layout: &[String],
    lexical: &BTreeMap<String, crate::definition::Regex>,
    view: crate::inner::LexingView,
) -> BTreeMap<String, Halt> {
    let compiled = regexes
        .iter()
        .filter(|(_, (_, _, in_view))| *in_view)
        .filter_map(|(identity, (source, written, _))| {
            let precedence = identity.regex_precedence?;
            let regex = crate::inner::TokenRegex::compile(source, lexical)?;
            Some((identity, precedence, *written, regex))
        })
        .collect::<Vec<_>>();
    let layout = layout
        .iter()
        .filter_map(|source| {
            let regex = crate::inner::TokenRegex::compile(source, lexical)?;
            let canonical = parse_regex(source).ok()?.to_canonical_string();
            Some((canonical, regex))
        })
        .collect::<Vec<_>>();
    let mut halts = BTreeMap::new();
    for (literal, &literal_precedence) in literals {
        let competing = compiled
            .iter()
            .filter(|(_, precedence, _, regex)| {
                *precedence >= literal_precedence && regex.matches_literal(literal)
            })
            .max_by(
                |(left, left_precedence, ..), (right, right_precedence, ..)| {
                    left_precedence
                        .cmp(right_precedence)
                        .then_with(|| right.key.cmp(&left.key))
                },
            );
        // A layout regex, at the default zero, competes with a literal at `prec(0)` or below; the
        // in-process scanner halts where it ties with the literal whatever else competes, so the
        // literal's rule then comes before the layout rules.
        let layout_competitor = (literal_precedence <= 0)
            .then(|| {
                layout
                    .iter()
                    .filter(|(_, regex)| regex.matches_literal(literal))
                    .min_by(|left, right| left.0.cmp(&right.0))
            })
            .flatten();
        let before_layout = layout_competitor.is_some();
        let (regex, regex_precedence) = if let Some((identity, precedence, written, _)) = competing
        {
            (identity.key.description(), written.then_some(*precedence))
        } else if let Some((canonical, _)) = layout_competitor {
            (format!("r{canonical:?}"), None)
        } else {
            continue;
        };
        halts.insert(
            literal.clone(),
            Halt {
                message: crate::inner::beside_regex_halt_message(
                    literal,
                    None,
                    literal_precedence,
                    &regex,
                    regex_precedence,
                    view,
                ),
                before_layout,
            },
        );
    }
    halts
}

/// A production's `prec` attribute, parsed.
fn declared_precedence(value: Option<&str>) -> Result<Option<i32>, Error> {
    value
        .map(|value| {
            value
                .parse::<i32>()
                .map_err(|_| Error::render(format!("invalid token precedence {value:?}")))
        })
        .transpose()
}

/// The in-process scanner's rule (`inner::parser::scanner::token_precedence`): the production's
/// `prec`, else the largest precedence for a literal and 0 for a regex. A literal whose
/// production writes no `prec` is so taken ahead of every regex that matches it at equal length,
/// whatever the regex's precedence (`kk:t432-literal-before-regex`, settled).
fn token_precedence(key: &TokenKey, declared: Option<i32>) -> i32 {
    declared.unwrap_or(match key {
        TokenKey::Literal(_) => i32::MAX,
        TokenKey::Regex(_) => 0,
    })
}

impl TokenKey {
    fn from_item(item: &ProductionItem) -> Result<Option<Self>, Error> {
        match item {
            ProductionItem::NonTerminal { .. } => Ok(None),
            ProductionItem::Terminal(value) => {
                Ok((!value.is_empty()).then(|| Self::Literal(value.clone())))
            }
            ProductionItem::RegexTerminal { regex, .. } => Ok(Some(Self::Regex(
                parse_flex_regex(regex)?.to_canonical_string(),
            ))),
        }
    }

    /// The token as Bison's diagnostics name it: the Flex form of the literal or regex, `$`
    /// included, with its classes as written (see `Regex::to_flex_name`).
    pub fn pattern(&self) -> Result<String, Error> {
        match self {
            Self::Literal(value) => Ok(quote_c_string(value)),
            Self::Regex(canonical) => Ok(parse_flex_regex(canonical)?.to_flex_name()),
        }
    }

    fn rule(&self) -> Result<FlexRule, Error> {
        match self {
            Self::Literal(value) => Ok(FlexRule {
                start_line: false,
                start_of_input: false,
                body: quote_c_string(value),
                end_line: false,
            }),
            Self::Regex(canonical) => render_rule(canonical),
        }
    }

    pub fn description(&self) -> String {
        match self {
            Self::Literal(value) => format!("{value:?}"),
            Self::Regex(canonical) => format!("r{canonical:?}"),
        }
    }
}

fn parse_flex_regex(source: &str) -> Result<crate::definition::Regex, Error> {
    parse_regex(source).map_err(|error| Error::render(format!("invalid regex {source:?}: {error}")))
}

fn render_rule(source: &str) -> Result<FlexRule, Error> {
    let regex = parse_flex_regex(source)?;
    Ok(FlexRule {
        start_line: regex.start_line,
        start_of_input: regex.start_of_input,
        body: regex.body.to_flex_string(),
        end_line: regex.end_line,
    })
}

#[cfg(test)]
mod tests {
    use crate::definition::{Attributes, ProductionItem, Sentence};
    use crate::kast::{Label, Sort};

    use super::Scanner;

    fn regex_production(label: &str, regex: &str) -> Sentence {
        Sentence::Production {
            label: Some(Label::new(label)),
            parameters: Vec::new(),
            sort: Sort::new("Token"),
            items: vec![ProductionItem::regex(regex)],
            attributes: Attributes::default(),
        }
    }

    #[test]
    fn regexes_with_one_canonical_form_are_one_token() {
        let left = regex_production("left", "[a-z]+");
        let right = regex_production("right", "([a-z]+)");
        let sentences = [left.clone(), right.clone()];

        let scanner = Scanner::new(&sentences).unwrap();

        assert_eq!(scanner.tokens_by_kind().len(), 1);
        let Sentence::Production {
            items: left_items, ..
        } = left
        else {
            unreachable!()
        };
        let Sentence::Production {
            items: right_items, ..
        } = right
        else {
            unreachable!()
        };
        assert_eq!(
            scanner.kind(&left_items[0], None).unwrap(),
            scanner.kind(&right_items[0], None).unwrap()
        );
        assert_eq!(
            scanner
                .render()
                .unwrap()
                .matches("KRUST_LOCATE;\n  return ")
                .count(),
            1
        );
    }

    fn token_production(regex: &str) -> Sentence {
        Sentence::Production {
            label: None,
            parameters: Vec::new(),
            sort: Sort::new("Token"),
            items: vec![ProductionItem::regex(regex)],
            attributes: Attributes::default(),
        }
    }

    /// Only a scanner with an anchored rule uses `REJECT`, and only such a scanner reads its
    /// whole input before scanning; any other scanner keeps Flex's chunked reading.
    #[test]
    fn only_a_scanner_with_an_anchored_rule_rejects_and_reads_its_whole_input() {
        for (regex, anchored) in [
            ("[a-z]+", false),
            ("^[a-z]+", true),
            (r"\A[a-z]+", true),
            ("[a-z]+$", true),
            ("^[a-z]+$", true),
            (r"\A[a-z]+$", true),
        ] {
            let rendered = Scanner::new(&[token_production(regex)])
                .unwrap()
                .render()
                .unwrap();
            assert_eq!(rendered.contains("REJECT"), anchored, "{regex}");
            assert_eq!(
                rendered.contains("#define YY_USER_INIT krust_scan_whole_input(yyscanner);"),
                anchored,
                "{regex}"
            );
            assert_eq!(
                rendered.contains("static void krust_scan_whole_input(yyscan_t yyscanner) {"),
                anchored,
                "{regex}"
            );
        }
    }

    #[test]
    fn start_of_input_anchor_is_distinct_from_start_of_line_and_unanchored() {
        let sentences = [
            token_production("a"),
            token_production("^a"),
            token_production(r"\Aa"),
        ];
        let scanner = Scanner::new(&sentences).unwrap();
        let tokens = scanner.tokens_by_kind();
        assert_eq!(tokens.len(), 3);
        let patterns: std::collections::BTreeSet<_> = tokens
            .iter()
            .map(|token| token.key.pattern().unwrap())
            .collect();
        assert_eq!(
            patterns,
            std::collections::BTreeSet::from([
                "a".to_owned(),
                "^a".to_owned(),
                r"\Aa".to_owned()
            ])
        );
        let rendered = scanner.render().unwrap();
        assert!(rendered.contains("if (!KRUST_AT_INPUT_START) REJECT;"));
        assert!(rendered.contains("if (!KRUST_AT_LINE_START) REJECT;"));
    }

    /// The export gives a literal the in-process scanner's precedence: its token production's
    /// `prec`, or the largest precedence, also for an ordinary production that writes `prec`,
    /// which is ignored there (`kk:t436-nontoken-prec`, settled). A literal two productions order
    /// differently is an open point of K's text, valid under each reading, of which the export
    /// takes no reading: it exports, and its scanner halts at the literal's tokens with the
    /// in-process scanner's headline (`HaltReason::TwoPrecedences`), the same in either order,
    /// which does not call the text invalid. The headline says when a production writes no
    /// `prec` rather than reporting krust's default as declared, and names the catalogue entry
    /// of the pairing: two token productions (`kk:t430-literal-two-prec`) or a keyword beside a
    /// token production (`kk:t431-literal-keyword-and-token`); two keywords write no `prec` and
    /// never meet here.
    #[test]
    fn literal_precedence_is_declared_or_largest_and_two_halt_the_generated_scanner() {
        let literal = |token: bool, prec: Option<&str>| {
            let mut attributes = Attributes::default();
            if token {
                attributes.insert("token", serde_json::json!(""));
            }
            if let Some(prec) = prec {
                attributes.insert("prec", serde_json::json!(prec));
            }
            Sentence::Production {
                label: None,
                parameters: Vec::new(),
                sort: Sort::new("Token"),
                items: vec![ProductionItem::Terminal("ab".into())],
                attributes,
            }
        };
        let precedence = |sentences: &[Sentence]| {
            Scanner::new(sentences)
                .map(|scanner| scanner.tokens_by_kind()[0].precedence)
                .map_err(|error| error.to_string())
        };

        // A `prec` on an ordinary production is ignored (`kk:t436-nontoken-prec`, settled): its
        // keyword is a literal without prec, at the largest precedence.
        for (token, declared) in [(false, i32::MAX), (true, -1)] {
            assert_eq!(precedence(&[literal(token, Some("-1"))]), Ok(declared));
            assert_eq!(precedence(&[literal(token, None)]), Ok(i32::MAX));
            assert_eq!(
                precedence(&[literal(token, Some("-1")), literal(token, Some("-1"))]),
                Ok(declared)
            );
        }
        assert_eq!(
            precedence(&[literal(false, Some("-1")), literal(false, None)]),
            Ok(i32::MAX)
        );

        let two_tokens = "literal-two-token-productions (kk:t430-literal-two-prec, default \
                          per-production; ticket \
                          krust-rel51-pending-literal-two-token-productions)";
        let keyword_and_token = "literal-keyword-and-token-production \
                                 (kk:t431-literal-keyword-and-token, default per-production-token, \
                                 which rests on kk:t430-literal-two-prec; ticket \
                                 krust-rel51-pending-literal-keyword-and-token-production)";
        let one_undeclared = format!(
            "one production gives the literal \"ab\" precedence -1 and another none (krust reads a \
             literal without prec at the largest precedence, {})",
            i32::MAX
        );
        let two_declared = "two productions give the literal \"ab\" two precedences, -1 and 2";
        for (first, second, given, entry) in [
            (
                literal(true, Some("-1")),
                literal(true, None),
                one_undeclared.as_str(),
                two_tokens,
            ),
            (
                literal(true, Some("-1")),
                literal(true, Some("2")),
                two_declared,
                two_tokens,
            ),
            (
                literal(true, Some("-1")),
                literal(false, None),
                one_undeclared.as_str(),
                keyword_and_token,
            ),
            // The keyword's `prec(2)` is ignored (`kk:t436-nontoken-prec`).
            (
                literal(true, Some("-1")),
                literal(false, Some("2")),
                one_undeclared.as_str(),
                keyword_and_token,
            ),
        ] {
            let expected = format!(
                "stopped at the token \"ab\", whose lexing may depend on {entry}: {given}; krust \
                 does not compute the default yet, and refuses rather than lex the token another \
                 way"
            );
            let halt_rule = format!(
                "\"ab\" {{\n  KRUST_LOCATE;\n  yyerror(yylloc, yyscanner, {});\n  exit(1);\n }}\n",
                super::quote_c_string(&expected)
            );
            for sentences in [
                [first.clone(), second.clone()],
                [second.clone(), first.clone()],
            ] {
                // The export succeeds; its scanner halts at the literal's tokens.
                let rendered = Scanner::new(&sentences).unwrap().render().unwrap();
                assert!(rendered.contains(&halt_rule), "{rendered}");
                assert!(!expected.to_lowercase().contains("invalid"), "{expected}");
                assert!(
                    !expected.to_lowercase().contains("inconsistent"),
                    "{expected}"
                );
            }
        }
    }

    /// A regex two productions write at two precedences is two tokens, one per precedence, and
    /// the Flex rule of the higher precedence comes first, so it takes every text both match
    /// (`kk:t429-token-two-prec-int-syntax`: `Int`'s `r"[0-9]+"` at `prec(2)` beside
    /// `syntax Foo ::= r"[0-9]+" [token]`). The same regex at the same precedence stays one token.
    #[test]
    fn a_regex_at_two_precedences_is_two_tokens_the_higher_first() {
        let digits = |sort: &str, prec: Option<&str>| {
            let mut attributes = Attributes::default();
            attributes.insert("token", serde_json::json!(""));
            if let Some(prec) = prec {
                attributes.insert("prec", serde_json::json!(prec));
            }
            Sentence::Production {
                label: None,
                parameters: Vec::new(),
                sort: Sort::new(sort),
                items: vec![ProductionItem::regex("[0-9]+")],
                attributes,
            }
        };
        let item = ProductionItem::regex("[0-9]+");
        for sentences in [
            [digits("Foo", None), digits("Int", Some("2"))],
            [digits("Int", Some("2")), digits("Foo", None)],
        ] {
            let scanner = Scanner::new(&sentences).unwrap();
            let precedences = scanner
                .tokens
                .iter()
                .map(|token| token.precedence)
                .collect::<Vec<_>>();
            assert_eq!(precedences, [2, 0]);
            let foo = scanner.kind(&item, None).unwrap();
            let int = scanner.kind(&item, Some("2")).unwrap();
            assert_ne!(foo, int);
            assert_eq!(scanner.tokens[0].kind, int);
        }
        let shared = Scanner::new(&[digits("Foo", None), digits("Bar", None)]).unwrap();
        assert_eq!(shared.tokens_by_kind().len(), 1);
    }

    /// The export renders a halting rule, in either order of the sentences, for a literal token
    /// production that writes its own precedence beside a regex at a higher
    /// (`kk:t433-literal-own-prec-before-regex`) or the same (`kk:t434-literal-equal-prec-regex`)
    /// precedence that matches the literal at its whole length: the literal's Flex rule reports
    /// the in-process program parser's headline through `yyerror` and stops, and returns no
    /// token; the export itself succeeds, the halt being the generated parser's at the token. A
    /// layout regex competes with a literal at `prec(0)` or below, and the literal's rule then
    /// comes before the layout rules. A regex at a lower precedence, one that matches only
    /// longer texts, one of an unruled sort, a literal token production without `prec`
    /// (`kk:t432-literal-before-regex`, settled) and a keyword of an ordinary production that
    /// writes `prec` (`kk:t436-nontoken-prec`) render no halting rule.
    #[test]
    fn a_literal_token_with_its_own_precedence_beside_a_regex_halts_the_generated_scanner() {
        let production = |sort: &str, item: ProductionItem, token: bool, prec: Option<&str>| {
            let mut attributes = Attributes::default();
            if token {
                attributes.insert("token", serde_json::json!(""));
            }
            if let Some(prec) = prec {
                attributes.insert("prec", serde_json::json!(prec));
            }
            Sentence::Production {
                label: None,
                parameters: Vec::new(),
                sort: Sort::new(sort),
                items: vec![item],
                attributes,
            }
        };
        let literal = |token: bool, prec: Option<&str>| {
            production("Kw", ProductionItem::Terminal("abc".into()), token, prec)
        };
        let regex = |source: &str, prec: Option<&str>| {
            production("Name", ProductionItem::regex(source), true, prec)
        };
        let render = |sentences: &[Sentence], unruled: &[&str]| {
            Scanner::new_in_view(sentences, crate::inner::LexingView::Program, unruled)
                .and_then(|scanner| scanner.render())
                .unwrap()
        };
        let halt_rule = |message: &str| {
            format!(
                "\"abc\" {{\n  KRUST_LOCATE;\n  yyerror(yylloc, yyscanner, {});\n  exit(1);\n }}\n",
                super::quote_c_string(message)
            )
        };

        for (literal_prec, regex_prec, entry) in [
            (
                1,
                "2",
                "literal-own-prec-below-regex (kk:t433-literal-own-prec-before-regex, default \
                 literal-first; ticket krust-rel51-pending-literal-own-prec-below-regex)",
            ),
            (
                2,
                "2",
                "literal-equal-prec-regex (kk:t434-literal-equal-prec-regex, default \
                 literal-first; ticket krust-rel51-pending-literal-equal-prec-regex)",
            ),
        ] {
            let message = crate::inner::beside_regex_halt_message(
                "abc",
                None,
                literal_prec,
                "r\"[a-c]+\"",
                Some(2),
                crate::inner::LexingView::Program,
            );
            assert!(message.contains(entry), "{message}");
            assert!(!message.to_lowercase().contains("invalid"), "{message}");
            let first = literal(true, Some(&literal_prec.to_string()));
            let second = regex("[a-c]+", Some(regex_prec));
            for sentences in [
                [first.clone(), second.clone()],
                [second.clone(), first.clone()],
            ] {
                let rendered = render(&sentences, &[]);
                assert!(rendered.contains(&halt_rule(&message)), "{rendered}");
                // The halting rule comes after the layout rules and before every token rule.
                let halt = rendered.find(&halt_rule(&message)).unwrap();
                assert!(rendered[..halt].contains("KRUST_LOCATE;\n }"), "{rendered}");
                assert!(!rendered[..halt].contains("return "), "{rendered}");
            }
        }

        // A layout regex at the default zero competes with a literal at `prec(0)` or below.
        let message = crate::inner::beside_regex_halt_message(
            "abc",
            None,
            -1,
            "r\"[a-z]+\"",
            None,
            crate::inner::LexingView::Program,
        );
        let layout = Sentence::Production {
            label: None,
            parameters: Vec::new(),
            sort: Sort::new("#Layout"),
            items: vec![ProductionItem::regex("[a-z]+")],
            attributes: Attributes::default(),
        };
        let rendered = render(&[literal(true, Some("-1")), layout], &[]);
        let halt = rendered.find(&halt_rule(&message)).expect(&rendered);
        assert!(
            !rendered[..halt].contains("KRUST_LOCATE;\n }"),
            "{rendered}"
        );

        for (sentences, unruled) in [
            (
                [literal(true, Some("2")), regex("[a-c]+", Some("1"))],
                &[][..],
            ),
            (
                [literal(true, Some("1")), regex("abc[a-c]+", Some("2"))],
                &[][..],
            ),
            ([literal(true, None), regex("[a-c]+", Some("2"))], &[][..]),
            (
                [literal(false, Some("1")), regex("[a-c]+", Some("2"))],
                &[][..],
            ),
            (
                [literal(true, Some("1")), regex("[a-c]+", Some("2"))],
                &["Name"][..],
            ),
        ] {
            let rendered = render(&sentences, unruled);
            assert!(
                !rendered.contains("yyerror(yylloc"),
                "{sentences:?}: {rendered}"
            );
        }
    }

    /// A literal two token productions give two precedences halts at every token it spells, a
    /// layout regex that matches it at the same length included, as the in-process scanner halts
    /// there (`Scanner::halt_at_layout`): its halting rule comes before the layout rules, so Flex
    /// takes it over the layout at equal length, in either order of the sentences; a longer layout
    /// match still wins by length.
    #[test]
    fn a_literal_at_two_precedences_halts_the_generated_scanner_before_the_layout() {
        let literal = |prec: &str| {
            let mut attributes = Attributes::default();
            attributes.insert("token", serde_json::json!(""));
            attributes.insert("prec", serde_json::json!(prec));
            Sentence::Production {
                label: None,
                parameters: Vec::new(),
                sort: Sort::new(if prec == "1" { "Foo" } else { "Bar" }),
                items: vec![ProductionItem::Terminal("ab".into())],
                attributes,
            }
        };
        let layout = Sentence::Production {
            label: None,
            parameters: Vec::new(),
            sort: Sort::new("#Layout"),
            items: vec![ProductionItem::regex("[a-z]+")],
            attributes: Attributes::default(),
        };
        let message = crate::inner::two_precedences_halt_message(
            "ab",
            None,
            "\"ab\"",
            [
                crate::inner::LiteralMention {
                    precedence: Some(1),
                    token: true,
                },
                crate::inner::LiteralMention {
                    precedence: Some(2),
                    token: true,
                },
            ],
        );
        let halt_rule = format!(
            "\"ab\" {{\n  KRUST_LOCATE;\n  yyerror(yylloc, yyscanner, {});\n  exit(1);\n }}\n",
            super::quote_c_string(&message)
        );
        for sentences in [
            [literal("1"), literal("2"), layout.clone()],
            [layout.clone(), literal("2"), literal("1")],
        ] {
            let rendered = Scanner::new(&sentences).unwrap().render().unwrap();
            let halt = rendered.find(&halt_rule).expect(&rendered);
            let layout_rule = rendered.find("KRUST_LOCATE;\n }").expect("a layout rule");
            assert!(halt < layout_rule, "{rendered}");
        }
    }

    #[test]
    fn conflicting_lexical_definitions_fail_in_every_order() {
        let first = Sentence::SyntaxLexical {
            name: "#word".into(),
            regex: "[a-z]+".into(),
            attributes: Attributes::default(),
        };
        let second = Sentence::SyntaxLexical {
            name: "#word".into(),
            regex: "[A-Z]+".into(),
            attributes: Attributes::default(),
        };

        for sentences in [
            [first.clone(), second.clone()],
            [second.clone(), first.clone()],
        ] {
            let error = Scanner::new(&sentences).unwrap_err();
            assert_eq!(
                error.to_string(),
                "conflicting definitions for lexical identifier #word"
            );
        }
    }
}
