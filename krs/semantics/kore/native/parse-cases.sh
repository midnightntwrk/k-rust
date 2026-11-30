#!/usr/bin/env bash
# Parse cases of kore-syntax.k with k-rust's frontend.
#
#   KRUST=…/krust ./parse-cases.sh
#
# Two `krust kast` runs, one frontend session each, at module KORE-NATIVE-SYNTAX:
# 1. one-construct KORE texts, each of which must parse (`--batch-case`);
# 2. texts KORE does not admit, each of which must be refused (`--batch-reject-case`).
# krust exits nonzero at the first accept case that does not parse, or the first reject case that
# parses; a parse krust finds ambiguous is an error, so an accept case parses unambiguously. The
# script exits 0 only if every accept case parses and every reject case is refused.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
krust=${KRUST:?set KRUST to a krust binary}
cd "$here"
syn=(kore-syntax.k --module KORE-NATIVE-SYNTAX --output json)

"$krust" kast "${syn[@]}" \
  --batch-case elem-var KorePattern 'X:SortInt{}' \
  --batch-case set-var KorePattern '@X:SortInt{}' \
  --batch-case sort-var KorePattern 'X:S' \
  --batch-case app KorePattern "Lbl'UndsPlus'Int'Unds'{}(X:SortInt{}, \\dv{SortInt{}}(\"1\"))" \
  --batch-case slash-app KorePattern '\foo{}()' \
  --batch-case longer-than-keyword KorePattern '\andy{}(sorts{}())' \
  --batch-case top KorePattern '\top{S}()' \
  --batch-case bottom KorePattern '\bottom{S}()' \
  --batch-case not KorePattern '\not{S}(X:S)' \
  --batch-case and-0 KorePattern '\and{S}()' \
  --batch-case and-3 KorePattern '\and{S}(X:S, Y:S, \top{S}())' \
  --batch-case or KorePattern '\or{S}(X:S, Y:S)' \
  --batch-case implies KorePattern '\implies{S}(X:S, Y:S)' \
  --batch-case iff KorePattern '\iff{S}(X:S, Y:S)' \
  --batch-case exists KorePattern '\exists{S}(X:S, X:S)' \
  --batch-case forall KorePattern '\forall{S}(X:S, X:S)' \
  --batch-case mu KorePattern '\mu{}(@X:S, @X:S)' \
  --batch-case nu KorePattern '\nu{}(@X:S, @X:S)' \
  --batch-case ceil KorePattern '\ceil{S1, S2}(X:S1)' \
  --batch-case floor KorePattern '\floor{S1,S2}(X:S1)' \
  --batch-case equals KorePattern '\equals{S1,S2}(X:S1, Y:S1)' \
  --batch-case in KorePattern '\in{S1,S2}(X:S1, Y:S1)' \
  --batch-case next KorePattern '\next{S}(X:S)' \
  --batch-case rewrites KorePattern '\rewrites{S}(X:S, Y:S)' \
  --batch-case dv-escapes KorePattern '\dv{SortString{}}("a\t\n\f\r\"\\\x41\u0041\U00000041 ~!#[]")' \
  --batch-case left-assoc KorePattern '\left-assoc{}(f{}(a{}(), b{}(), c{}()))' \
  --batch-case right-assoc KorePattern '\right-assoc{}(f{}(a{}(), b{}(), c{}()))' \
  --batch-case string KorePattern '"plain"' \
  --batch-case non-ascii-in-string KorePattern '"é"' \
  --batch-case c1-in-string KorePattern "$(printf '"\xc2\x80"')" \
  --batch-case max-in-string KorePattern "$(printf '"\xf4\x8f\xbf\xbf"')" \
  --batch-case raw-tab-in-string KorePattern "$(printf '"a\tb"')" \
  --batch-case raw-lf-in-string KorePattern "$(printf '"a\nb"')" \
  --batch-case raw-cr-in-string KorePattern "$(printf '"a\rb"')" \
  --batch-case raw-us-in-string KorePattern "$(printf '"a\x1fb"')" \
  --batch-case raw-del-in-string KorePattern "$(printf '"a\x7fb"')" \
  --batch-case escape-limits KorePattern "\"\\uD7FF\\uE000\\uFFFF\\U0000D7FF\\U0000E000\\U00010000\\U0010FFFF\"" \
  --batch-case comments KorePattern '/* c */ f{} // line
 ( /* x */ )' \
  --batch-case vt-ff-layout KorePattern "$(printf 'f{}\v\f()')" \
  --batch-case import KoreSentence 'import BASIC-K []' \
  --batch-case sort KoreSentence 'sort SortMap{} [hook{}("MAP.Map")]' \
  --batch-case sort-params KoreSentence 'sort SortList{A, B} []' \
  --batch-case hooked-sort KoreSentence 'hooked-sort SortInt{} [hasDomainValues{}(), hook{}("INT.Int")]' \
  --batch-case symbol KoreSentence 'symbol kseq{}(SortKItem{}, SortK{}) : SortK{} [constructor{}(), functional{}()]' \
  --batch-case symbol-poly KoreSentence 'symbol inj{From, To}(From) : To [sortInjection{}()]' \
  --batch-case hooked-symbol KoreSentence "hooked-symbol Lbl'UndsPlus'Int'Unds'{}(SortInt{}, SortInt{}) : SortInt{} [hook{}(\"INT.add\"), left{}(Lbl'UndsPlus'Int'Unds'{}())]" \
  --batch-case alias KoreSentence 'alias rewrites{}(SortK{}, SortK{}) : SortK{} where rewrites{}(X:SortK{}, Y:SortK{}) := \rewrites{SortK{}}(X:SortK{}, Y:SortK{}) []' \
  --batch-case axiom KoreSentence 'axiom{R} \exists{R}(Val:SortK{}, \equals{SortK{}, R}(Val:SortK{}, dotk{}())) [functional{}()]' \
  --batch-case claim KoreSentence 'claim{} \implies{SortK{}}(X:SortK{}, X:SortK{}) []' \
  --batch-case slash-symbol KoreSentence 'symbol \foo{}() : SortK{} []' \
  --batch-case module-empty KoreModule 'module M endmodule []' \
  --batch-case module KoreModule 'module M import A [] sort S{} [] endmodule [a{}()]' \
  --batch-case definition KoreDefinition '[] module A endmodule [] module B import A [] endmodule []' \
  > /dev/null
echo "accept: every case parsed"

# A raw character other than '"' and '\' in a string literal parses (the accept cases above):
# KoreString admits it so that kore.k refuses the text naming its entry, at or above U+0080
# (non-ascii-in-string, c1-in-string, max-in-string) kk:t492-raw-non-ascii-literal (kore.k check 0;
# malformed/n33-raw-non-ascii-literal), a C0 control or DEL (raw-tab-, raw-lf-, raw-cr-, raw-us-,
# raw-del-in-string) kk:t807-string-literal-control-character (check 0b; its malformed program is
# held, native/TICKETS.toml, KK-READER-RAW-LITERAL). A raw NUL has no case: an argument cannot
# carry it.
# A '"' still ends a literal and a '\' still begins an escape (unknown-escape, raw-quote-in-string).
"$krust" kast "${syn[@]}" \
  --batch-reject-case plus-in-identifier KorePattern "Lbl'Unds'+Int'Unds'{}()" \
  --batch-reject-case keyword-as-variable KorePattern 'module:S' \
  --batch-reject-case keyword-as-sort KorePattern 'X:sort' \
  --batch-reject-case unknown-escape KorePattern '"\q"' \
  --batch-reject-case raw-quote-in-string KorePattern '"a"b"' \
  --batch-reject-case short-hex KorePattern '"\x4"' \
  --batch-reject-case surrogate-u KorePattern '"\uD800"' \
  --batch-reject-case surrogate-u-high KorePattern '"\udfff"' \
  --batch-reject-case surrogate-U KorePattern '"\U0000DBFF"' \
  --batch-reject-case above-10FFFF KorePattern '"\U00110000"' \
  --batch-reject-case digit-first KorePattern '1a{}()' \
  --batch-reject-case quote-first KorePattern "'a{}()" \
  --batch-reject-case backslash-at KorePattern '\@X:S' \
  --batch-reject-case top-with-argument KorePattern '\top{S}(X:S)' \
  --batch-reject-case mu-with-sort KorePattern '\mu{S}(@X:S, @X:S)' \
  --batch-reject-case exists-set-var KorePattern '\exists{S}(@X:S, X:S)' \
  --batch-reject-case dv-of-app KorePattern '\dv{S}(f{}())' \
  --batch-reject-case left-assoc-of-var KorePattern '\left-assoc{}(X:S)' \
  --batch-reject-case nested-comment KorePattern '/* a /* b */ c */ f{}()' \
  --batch-reject-case unterminated-comment KorePattern '/* a f{}()' \
  --batch-reject-case u2028-layout KorePattern "$(printf 'f{}\u2028()')" \
  --batch-reject-case attribute-variable KoreAttrs '[X:S]' \
  --batch-reject-case attribute-string KoreAttrs '["s"]' \
  --batch-reject-case import-without-attributes KoreSentence 'import A' \
  --batch-reject-case symbol-sort-param-not-variable KoreSentence 'symbol f{S{}}() : S []' \
  --batch-reject-case alias-left-not-app KoreSentence 'alias a{}() : S{} where X:S := X:S []' \
  --batch-reject-case no-module KoreDefinition '[]' \
  --batch-reject-case no-definition-attributes KoreDefinition 'module A endmodule []' \
  > /dev/null
echo "reject: every case refused"
