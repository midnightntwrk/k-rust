//! `JSON.isValid`: whether a String is written in valid JSON, the domain of `String2JSON`
//! (json.md:34-35), decided for every String.
//!
//! A String is a finite sequence of code points (kk:t405-hook-attribute D), and it is written in
//! valid JSON exactly when that sequence is one JSON text of RFC 8259 and ECMA-404's 2nd edition,
//! the versions kk:t475-json-string-conversions (4) reads; kk:t838-string2json-valid-text-grammar
//! states the grammar at the points t475 and kk:t805-json-valid-text-edges leave unnamed:
//!
//! - a text is whitespace, one value, whitespace; nothing stands before or after it (t838 (2)), a
//!   value alone of any kind included (t475 (4));
//! - whitespace is U+0020, U+0009, U+000A and U+000D only, at the text's two ends and on either
//!   side of `[ { ] } : ,` (t838 (3), (4)): no other code point, U+FEFF and U+00A0 included;
//! - an object is braces around members, a member a string, a colon and a value; an array is
//!   brackets around values; the members or values are separated by single commas, none before
//!   the first or after the last (t838 (5)); repeated names are valid (t805 (2));
//! - a number is `-?(0|[1-9][0-9]*)(\.[0-9]+)?([eE][+-]?[0-9]+)?`, its digits unbounded
//!   (t838 (6), t805 (3)); `Infinity` and `NaN` are no value at any depth (t838 (9));
//! - a string is quotation marks around code points other than U+0022, U+005C and U+0000 to
//!   U+001F, and the escapes `\"` `\\` `\/` `\b` `\f` `\n` `\r` `\t` and `\u` with four
//!   hexadecimal digits of either case (t838 (7)); an escaped lone surrogate is valid (t805 (4)),
//!   and so is a surrogate code point standing unescaped, under each reading of
//!   kk:t802-string-surrogate-characters (t838 (8));
//! - the literal names are `true`, `false` and `null`, lowercase (t838 (10)).
//!
//! No limit is set on nesting, length or magnitude (t838 (5)). The check reads the code points
//! once, left to right, holding the open objects and arrays on a stack of its own, so a text of
//! any depth is decided without recursion.

/// Whether `code_points` are one JSON text (the module's grammar). A code point is any `u32`;
/// one above U+10FFFF stands where any code point other than the grammar's ASCII may, inside a
/// string, as no String holds it.
pub(crate) fn is_json_text(code_points: impl IntoIterator<Item = u32>) -> bool {
    let mut text = Scanner::new(code_points.into_iter());
    let mut open = Vec::new();
    text.skip_whitespace();
    loop {
        // A value starts here, whitespace before it already read.
        match text.next() {
            Some(LEFT_BRACKET) => {
                text.skip_whitespace();
                if !text.eat(RIGHT_BRACKET) {
                    open.push(Container::Array);
                    continue;
                }
            }
            Some(LEFT_BRACE) => {
                text.skip_whitespace();
                if !text.eat(RIGHT_BRACE) {
                    open.push(Container::Object);
                    if !text.member_name() {
                        return false;
                    }
                    continue;
                }
            }
            Some(QUOTATION_MARK) => {
                if !text.string_rest() {
                    return false;
                }
            }
            Some(first @ (MINUS | 0x30..=0x39)) => {
                if !text.number_rest(first) {
                    return false;
                }
            }
            Some(0x74) => {
                if !text.literal_rest("rue") {
                    return false;
                }
            }
            Some(0x66) => {
                if !text.literal_rest("alse") {
                    return false;
                }
            }
            Some(0x6E) => {
                if !text.literal_rest("ull") {
                    return false;
                }
            }
            _ => return false,
        }
        // A value has ended: close the containers it ends, until one takes a further item, or the
        // text ends.
        loop {
            text.skip_whitespace();
            let Some(&container) = open.last() else {
                return text.next().is_none();
            };
            match (container, text.next()) {
                (_, Some(COMMA)) => {
                    text.skip_whitespace();
                    if container == Container::Object && !text.member_name() {
                        return false;
                    }
                    break;
                }
                (Container::Array, Some(RIGHT_BRACKET))
                | (Container::Object, Some(RIGHT_BRACE)) => {
                    open.pop();
                }
                _ => return false,
            }
        }
    }
}

const QUOTATION_MARK: u32 = 0x22;
const REVERSE_SOLIDUS: u32 = 0x5C;
const COMMA: u32 = 0x2C;
const COLON: u32 = 0x3A;
const MINUS: u32 = 0x2D;
const LEFT_BRACKET: u32 = 0x5B;
const RIGHT_BRACKET: u32 = 0x5D;
const LEFT_BRACE: u32 = 0x7B;
const RIGHT_BRACE: u32 = 0x7D;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Container {
    Array,
    Object,
}

struct Scanner<I: Iterator<Item = u32>> {
    rest: std::iter::Peekable<I>,
}

impl<I: Iterator<Item = u32>> Scanner<I> {
    fn new(code_points: I) -> Self {
        Self {
            rest: code_points.peekable(),
        }
    }

    fn next(&mut self) -> Option<u32> {
        self.rest.next()
    }

    /// Reads `expected` if it is next.
    fn eat(&mut self, expected: u32) -> bool {
        self.rest.next_if_eq(&expected).is_some()
    }

    /// Reads the four whitespace code points, U+0020, U+0009, U+000A and U+000D, and no other.
    fn skip_whitespace(&mut self) {
        while self
            .rest
            .next_if(|&c| matches!(c, 0x20 | 0x09 | 0x0A | 0x0D))
            .is_some()
        {}
    }

    /// Reads digits, returning how many.
    fn digits(&mut self) -> usize {
        let mut count = 0;
        while self.rest.next_if(|c| (0x30..=0x39).contains(c)).is_some() {
            count += 1;
        }
        count
    }

    /// Reads a member's name, its colon and the whitespace after it, at the member's first code
    /// point.
    fn member_name(&mut self) -> bool {
        if !(self.eat(QUOTATION_MARK) && self.string_rest()) {
            return false;
        }
        self.skip_whitespace();
        if !self.eat(COLON) {
            return false;
        }
        self.skip_whitespace();
        true
    }

    /// Reads a string after its opening quotation mark, through its closing one.
    fn string_rest(&mut self) -> bool {
        loop {
            match self.next() {
                None | Some(0x00..=0x1F) => return false,
                Some(QUOTATION_MARK) => return true,
                Some(REVERSE_SOLIDUS) => match self.next() {
                    Some(0x22 | 0x5C | 0x2F | 0x62 | 0x66 | 0x6E | 0x72 | 0x74) => {}
                    Some(0x75) => {
                        for _ in 0..4 {
                            if self
                                .rest
                                .next_if(|&c| {
                                    char::from_u32(c).is_some_and(|c| c.is_ascii_hexdigit())
                                })
                                .is_none()
                            {
                                return false;
                            }
                        }
                    }
                    _ => return false,
                },
                Some(_) => {}
            }
        }
    }

    /// Reads a number after its first code point, a minus or a digit. What follows the number is
    /// read by the value's context: a digit after a leading `0` is no comma, bracket, brace,
    /// whitespace or end, so `01` is refused there.
    fn number_rest(&mut self, first: u32) -> bool {
        let leading = if first == MINUS {
            self.next()
        } else {
            Some(first)
        };
        match leading {
            Some(0x30) => {}
            Some(0x31..=0x39) => {
                self.digits();
            }
            _ => return false,
        }
        if self.eat(0x2E) && self.digits() == 0 {
            return false;
        }
        if self.rest.next_if(|&c| matches!(c, 0x65 | 0x45)).is_some() {
            self.rest.next_if(|&c| matches!(c, 0x2B | MINUS));
            if self.digits() == 0 {
                return false;
            }
        }
        true
    }

    /// Reads the rest of a literal name, `rest`, after its first letter.
    fn literal_rest(&mut self, rest: &str) -> bool {
        rest.chars().all(|expected| self.eat(u32::from(expected)))
    }
}

#[cfg(test)]
mod tests {
    use super::is_json_text;

    fn valid(text: &str) -> bool {
        is_json_text(text.chars().map(u32::from))
    }

    /// Each pair differs only in the cause named: the first is a JSON text, the second is not.
    fn contrast(cases: &[(&str, &str)]) {
        for &(good, bad) in cases {
            assert!(valid(good), "valid: {good:?}");
            assert!(!valid(bad), "invalid: {bad:?}");
        }
    }

    /// t475 (4): a value of any kind alone is a JSON text, with whitespace around it; t475 (4)
    /// and t838 (2): nothing, or whitespace alone, is not.
    #[test]
    fn json_valid_top_level_scalars_are_texts() {
        for text in [
            "null",
            "true",
            "false",
            "0",
            "-0",
            "1.5e3",
            "\"\"",
            "\"a\"",
            "[]",
            "{}",
            " null ",
            "\t\r\n42\n",
        ] {
            assert!(valid(text), "{text:?}");
        }
        contrast(&[("null", ""), ("null", " \t\r\n"), ("[]", "[")]);
    }

    /// t805 (2): an object whose names repeat is a JSON text.
    #[test]
    fn json_valid_duplicate_keys() {
        assert!(valid(r#"{"a":1,"a":2}"#));
        assert!(valid(r#"{"a":{"b":1,"b":[]},"a":null}"#));
    }

    /// t805 (4): a string escaping a surrogate, lone or paired, either case, is a JSON text;
    /// t838 (7): an escape needs all four hexadecimal digits.
    #[test]
    fn json_valid_escaped_lone_surrogates() {
        for text in [
            r#""\ud800""#,
            r#""\uDFFF""#,
            r#""\ud83d\ude00""#,
            r#"["\uDc00x"]"#,
        ] {
            assert!(valid(text), "{text:?}");
        }
        contrast(&[
            (r#""\ud800""#, r#""\ud80""#),
            (r#""\u00e9""#, r#""\u00g9""#),
        ]);
    }

    /// t838 (8): a surrogate code point standing unescaped inside a string is a JSON text if the
    /// rest is (no K String of k-rust holds one, its payload being UTF-8; the grammar is read at
    /// the code points). Outside a string it begins no token.
    #[test]
    fn json_valid_unescaped_surrogate_code_points() {
        for surrogate in [0xD800, 0xDBFF, 0xDC00, 0xDFFF] {
            assert!(is_json_text([0x22, surrogate, 0x22]), "{surrogate:X}");
            assert!(is_json_text([0x5B, 0x22, 0x61, surrogate, 0x22, 0x5D]));
            assert!(!is_json_text([surrogate]), "{surrogate:X}");
            assert!(!is_json_text([0x22, surrogate]), "{surrogate:X}: unclosed");
        }
    }

    /// t805 (3), t838 (6) and (9): a number of any magnitude and any number of digits is a JSON
    /// text, at the top level and nested.
    #[test]
    fn json_valid_any_number_magnitude() {
        let long = format!(
            "-{}.{}e-{}",
            "9".repeat(5000),
            "1".repeat(5000),
            "7".repeat(400)
        );
        for text in [
            "1e400",
            "1E400",
            "-1e400",
            "1e-400",
            "[1e400]",
            r#"{"a":-1e400}"#,
            "123456789012345678901234567890",
            "0.000000000000000000000000000001",
            "-1.25e+3",
            long.as_str(),
        ] {
            assert!(valid(text), "{text:?}");
        }
    }

    /// t838 (6) and (9), t475 (4): `NaN` and `Infinity` are no value, at any depth.
    #[test]
    fn json_valid_refuses_nan_and_infinity_at_any_depth() {
        contrast(&[
            ("0", "NaN"),
            ("0", "Infinity"),
            ("-0", "-Infinity"),
            ("[0]", "[NaN]"),
            ("[0]", "[-Infinity]"),
            (r#"{"a":0}"#, r#"{"a":Infinity}"#),
            (r#"[[{"a":[0]}]]"#, r#"[[{"a":[NaN]}]]"#),
        ]);
    }

    /// t838 (5): single commas between items, none before the first or after the last.
    #[test]
    fn json_valid_refuses_stray_commas() {
        contrast(&[
            ("[1]", "[1,]"),
            (r#"{"a":1}"#, r#"{"a":1,}"#),
            ("[1]", "[,1]"),
            ("[1,2]", "[1,,2]"),
            (r#"{"a":1,"b":2}"#, r#"{"a":1,,"b":2}"#),
            ("[]", "[,]"),
            ("{}", "{,}"),
            ("[1,2]", "[1 2]"),
            (r#"{"a":1}"#, r#"{"a"}"#),
            (r#"{"a":1}"#, r#"{"a":}"#),
            (r#"{"a":1}"#, "{a:1}"),
            ("[1]", "[1}"),
        ]);
    }

    /// t838 (6): a leading zero, a plus, a bare fraction, a point or exponent with no digit,
    /// and a minus alone are no number.
    #[test]
    fn json_valid_refuses_malformed_numbers() {
        contrast(&[
            ("0", "01"),
            ("-0", "-01"),
            ("0", "00"),
            ("-0.5", "-00.5"),
            ("1", "+1"),
            ("0.5", "-.5"),
            ("0.5", ".5"),
            ("1.0", "1."),
            ("1.0e5", "1.e5"),
            ("1e5", "1e"),
            ("1e+5", "1e+"),
            ("-1", "-"),
            ("16", "0x10"),
            ("1000", "1_000"),
        ]);
    }

    /// t838 (3) and (4): whitespace is the four code points, and nothing else stands for it,
    /// U+FEFF and U+00A0 included; inside a string, either may stand unescaped.
    #[test]
    fn json_valid_refuses_other_whitespace() {
        contrast(&[
            (" null", "\u{FEFF}null"),
            (" null", "\u{A0}null"),
            ("null ", "null\u{FEFF}"),
            ("[ 1 ]", "[\u{B}1]"),
            ("[ 1 ]", "[\u{C}1]"),
            ("[1,\n2]", "[1,\u{2028}2]"),
            ("[-1]", "[- 1]"),
            ("[1.5]", "[1 .5]"),
            ("[true]", "[tr ue]"),
        ]);
        for text in [
            "\"\u{FEFF}\"",
            "\"\u{A0}\"",
            "\"\u{2028}\u{2029}\u{7F}\u{9F}\"",
            "\" \"",
        ] {
            assert!(valid(text), "{text:?}");
        }
    }

    /// t838 (2): nothing but whitespace after the value, U+0000 included, which ends nothing.
    #[test]
    fn json_valid_refuses_anything_after_the_value() {
        contrast(&[
            ("null", "null\u{0}"),
            ("null", "null\u{0}x"),
            ("null ", "null x"),
            ("1", "1 2"),
            ("{}", "{}{}"),
            ("[1]", "[1]]"),
            ("null", "nullx"),
            ("\"a\"", "\"a\"\""),
        ]);
    }

    /// t838 (10): comments are no token.
    #[test]
    fn json_valid_refuses_comments() {
        contrast(&[
            ("1", "/* x */ 1"),
            ("1", "1 // x"),
            ("[1]", "[1 /* x */]"),
            ("null", "// x"),
        ]);
    }

    /// t838 (10): the literal names are lowercase `true`, `false`, `null`, and no other.
    #[test]
    fn json_valid_refuses_other_literal_names() {
        contrast(&[
            ("true", "True"),
            ("null", "NULL"),
            ("false", "FALSE"),
            ("null", "nil"),
            ("null", "undefined"),
            ("true", "tru"),
        ]);
    }

    /// t838 (7): control characters stand only escaped, and only the listed escapes exist.
    #[test]
    fn json_valid_refuses_raw_controls_and_unlisted_escapes() {
        contrast(&[
            ("\"a\\tb\"", "\"a\tb\""),
            ("\"a\\nb\"", "\"a\nb\""),
            ("\"a\\u0000b\"", "\"a\u{0}b\""),
            ("\"\\/\"", "\"\\a\""),
            ("\"\\\\x41\"", "\"\\x41\""),
            ("\"'\"", "\"\\'\""),
            ("\"\\u0001F600\"", "\"\\U0001F600\""),
            ("\"a\"", "'a'"),
            ("\"\\\"\"", "\"\\\""),
        ]);
        assert!(valid(r#""\"\\\/\b\f\n\r\t\u00E9\u00e9""#));
    }

    /// t838 (5): no limit on nesting. 100000 nested arrays, and objects, are decided without
    /// recursion; the same left open is no text.
    #[test]
    fn json_valid_deep_nesting() {
        let depth = 100_000;
        let closed = format!("{}{}", "[".repeat(depth), "]".repeat(depth));
        let open = "[".repeat(depth);
        assert!(valid(&closed));
        assert!(!valid(&open));
        let objects = format!("{}0{}", r#"{"a":["#.repeat(depth), "]}".repeat(depth));
        assert!(valid(&objects));
        let unbalanced = format!("{}0{}", r#"{"a":["#.repeat(depth), "}]".repeat(depth));
        assert!(!valid(&unbalanced));
    }

    /// t838's valid examples, and a mix of every construct.
    #[test]
    fn json_valid_texts_of_every_construct() {
        for text in [
            " [1, {\"a\": null}]\r\n",
            "\"\u{7F}\\u00E9\\/\"",
            " \t[ 1 ,\n2 ]\r\n",
            "[1,[2,{}]]",
            r#"{ "k" : [ true , false , null , -0.5E-2 , "\u0041" , { } , [ ] ] }"#,
        ] {
            assert!(valid(text), "{text:?}");
        }
    }
}
