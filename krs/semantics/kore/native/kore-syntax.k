// kore-syntax.k: the grammar of KORE as a K syntax module.
//
// Source: haskell-backend/docs/kore-syntax.md ("Syntax of the Kore language"), every production.
// A program of this module is a KORE text: a definition, with its modules and sentences, parsed by
// k-rust's frontend (`krust kast --module KORE-NATIVE-SYNTAX --sort KoreDefinition FILE`).
//
// Lexical syntax. k-rust's scanner picks one lexeme per position whatever the parser expects there
// (longest match, then precedence; a literal terminal has the largest precedence). So KORE's
// <identifier>, which is the lexical class of sort, symbol, alias, element-variable and module
// names alike, is the one token sort KoreId, and the grammatical classes are built from it by
// position. A keyword (`module`, `sort`, ...) and an ML connective (`\and`, `\left-assoc`, ...)
// is a literal terminal, which wins over KoreId and KoreSlashId on a tie of length; a longer
// identifier (`sorts`, `\andy`) wins by length.
//
// The module imports nothing: a builtin syntax module would add terminals of its own (`true`,
// `false`, ...) to the scanner, which KORE does not reserve.
//
// Comments and whitespace are KORE's own #Layout, declared below, which replaces K's
// DEFAULT-LAYOUT for programs of this module: the default also admits U+0085, U+2028 and U+2029
// as whitespace and ends a line comment at any of them (scanner.rs DEFAULT_LAYOUT).

module KORE-NATIVE-SYNTAX

  // Comments are whitespace: a non-nested block comment, a line comment to the next line feed,
  // and one of space, tab, line feed, vertical tab, form feed, carriage return (`\n-\r`). One
  // regex, written when k-rust refused three `|`-separated #Layout productions of a user module
  // with Error[DuplicateKLabel]; since k-rust 49b42e2ee a layout production has no generated
  // symbol, so three no longer share one label, and the one regex is kept. `\f` in a k-rust
  // regex is the letter f, not a form feed, hence the range.
  syntax #Layout ::= r"(\\/\\*([^\\*]|(\\*+([^\\*\\/])))*\\*+\\/)|(\\/\\/[^\\n]*)|([\\ \\t\\n-\\r])"

  // <identifier> ::= ['A'..'Z','a'..'z'] (['A'..'Z','a'..'z','0'..'9','\'','-'])*
  syntax KoreId       ::= r"[A-Za-z][A-Za-z0-9'\\-]*"          [token]
  // <symbol-identifier> ::= ['\']? <identifier>; the backslash form as a token of its own.
  syntax KoreSlashId  ::= r"[\\\\][A-Za-z][A-Za-z0-9'\\-]*"    [token]
  // <set-variable-identifier> ::= ['@'] <identifier>
  syntax KoreSetVarId ::= r"[@][A-Za-z][A-Za-z0-9'\\-]*"       [token]
  // <string-literal>: printable ASCII (U+0020..U+007E) except '"' and '\', or an escape
  // \t \n \f \r \" \\ \xhh \uhhhh \Uhhhhhhhh, where \u and \U denote no surrogate
  // (U+D800..U+DFFF) and \U nothing above U+10FFFF (kore-syntax.md:17-77).
  // The token admits more: between the quotes, one of those escapes or any character other than
  // '"' and '\' written as itself (`[^\\\"\\\\]`, which holds printable ASCII). So it also admits,
  // written as itself, a C0 control U+0000..U+001F (TAB, LF and CR included), DEL U+007F and any
  // character at or above U+0080. None of these is a <char> (kore-syntax.md:17-29), so a literal
  // holding one is no <string-literal> and the text is invalid; the token admits them so that
  // kore.k reads such a text and refuses it naming the entry (section 0 of kore.k:
  // kk:t492-raw-non-ascii-literal at or above U+0080, kk:t807-string-literal-control-character for
  // a C0 control or DEL), rather than the text failing to parse with no cause named. A '"' still
  // ends the literal and a '\' still begins an escape, so every literal of a valid text is the
  // same token as before and no valid text reads otherwise.
  // prec(-1): in the rules of a module that also imports K's String, a quoted literal is K's
  // String, which matches the same texts; with equal precedence the scanner would read every
  // "..." of a rule as a KoreString. A program of this module has no other string token.
  syntax KoreString   ::= r"[\\\"](([^\\\"\\\\])|([\\\\][tnfr\\\"\\\\])|([\\\\][x][0-9a-fA-F]{2})|([\\\\][u]([0-9a-cA-C][0-9a-fA-F]{3}|[dD][0-7][0-9a-fA-F]{2}|[eEfF][0-9a-fA-F]{3}))|([\\\\][U][0][0]([1][0][0-9a-fA-F]{4}|[0][1-9a-fA-F][0-9a-fA-F]{4}|[0][0]([0-9a-cA-C][0-9a-fA-F]{3}|[dD][0-7][0-9a-fA-F]{2}|[eEfF][0-9a-fA-F]{3}))))*[\\\"]" [token, prec(-1)]

  // Names, by grammatical class.
  syntax KoreSymbolId ::= KoreId | KoreSlashId

  // Sorts.
  syntax KoreSort     ::= KoreId                                    // <sort-variable>
                        | KoreId "{" KoreSorts "}"   [symbol(kore'Sort'App)]
  syntax KoreSorts    ::= List{KoreSort, ","}        [symbol(kore'Sorts)]
  syntax KoreSortVars ::= List{KoreId, ","}          [symbol(kore'SortVars)]

  // Patterns.
  syntax KoreElemVar  ::= KoreId ":" KoreSort        [symbol(kore'ElemVar)]
  syntax KoreSetVar   ::= KoreSetVarId ":" KoreSort  [symbol(kore'SetVar)]
  syntax KoreApp      ::= KoreSymbolId "{" KoreSorts "}" "(" KorePatterns ")" [symbol(kore'App)]
  syntax KorePatterns ::= List{KorePattern, ","}     [symbol(kore'Patterns)]

  syntax KorePattern  ::= KoreElemVar
                        | KoreSetVar
                        | KoreApp
                        | KoreString
    // Connectives
    | "\\top"     "{" KoreSort "}" "(" ")"                              [symbol(kore'Top)]
    | "\\bottom"  "{" KoreSort "}" "(" ")"                              [symbol(kore'Bottom)]
    | "\\not"     "{" KoreSort "}" "(" KorePattern ")"                  [symbol(kore'Not)]
    | "\\and"     "{" KoreSort "}" "(" KorePatterns ")"                 [symbol(kore'And)]
    | "\\or"      "{" KoreSort "}" "(" KorePatterns ")"                 [symbol(kore'Or)]
    | "\\implies" "{" KoreSort "}" "(" KorePattern "," KorePattern ")"  [symbol(kore'Implies)]
    | "\\iff"     "{" KoreSort "}" "(" KorePattern "," KorePattern ")"  [symbol(kore'Iff)]
    // Quantifiers
    | "\\exists"  "{" KoreSort "}" "(" KoreElemVar "," KorePattern ")"  [symbol(kore'Exists)]
    | "\\forall"  "{" KoreSort "}" "(" KoreElemVar "," KorePattern ")"  [symbol(kore'Forall)]
    // Fixpoints
    | "\\mu"      "{" "}" "(" KoreSetVar "," KorePattern ")"            [symbol(kore'Mu)]
    | "\\nu"      "{" "}" "(" KoreSetVar "," KorePattern ")"            [symbol(kore'Nu)]
    // Predicates
    | "\\ceil"    "{" KoreSort "," KoreSort "}" "(" KorePattern ")"     [symbol(kore'Ceil)]
    | "\\floor"   "{" KoreSort "," KoreSort "}" "(" KorePattern ")"     [symbol(kore'Floor)]
    | "\\equals"  "{" KoreSort "," KoreSort "}" "(" KorePattern "," KorePattern ")" [symbol(kore'Equals)]
    | "\\in"      "{" KoreSort "," KoreSort "}" "(" KorePattern "," KorePattern ")" [symbol(kore'In)]
    // Rewriting
    | "\\next"     "{" KoreSort "}" "(" KorePattern ")"                 [symbol(kore'Next)]
    | "\\rewrites" "{" KoreSort "}" "(" KorePattern "," KorePattern ")" [symbol(kore'Rewrites)]
    // Domain values
    | "\\dv"       "{" KoreSort "}" "(" KoreString ")"                  [symbol(kore'Dv)]
    // Syntactic sugar
    | "\\left-assoc"  "{" "}" "(" KoreApp ")"                           [symbol(kore'LeftAssoc)]
    | "\\right-assoc" "{" "}" "(" KoreApp ")"                           [symbol(kore'RightAssoc)]

  // Attributes: <attribute> ::= <application-pattern>, in brackets.
  syntax KoreAttrs    ::= "[" KoreAppList "]"        [symbol(kore'Attrs)]
  syntax KoreAppList  ::= List{KoreApp, ","}         [symbol(kore'AppList)]

  // Sentences.
  syntax KoreHead     ::= KoreSymbolId "{" KoreSortVars "}"  [symbol(kore'Head)]  // <symbol-or-alias>
  syntax KoreSentence ::=
      "import" KoreId KoreAttrs                                                [symbol(kore'Import)]
    | "sort" KoreId "{" KoreSortVars "}" KoreAttrs                             [symbol(kore'SortDecl)]
    | "hooked-sort" KoreId "{" KoreSortVars "}" KoreAttrs                      [symbol(kore'HookedSortDecl)]
    | "symbol" KoreHead "(" KoreSorts ")" ":" KoreSort KoreAttrs               [symbol(kore'SymbolDecl)]
    | "hooked-symbol" KoreHead "(" KoreSorts ")" ":" KoreSort KoreAttrs        [symbol(kore'HookedSymbolDecl)]
    | "alias" KoreHead "(" KoreSorts ")" ":" KoreSort
        "where" KoreApp ":=" KorePattern KoreAttrs                             [symbol(kore'AliasDecl)]
    | "axiom" "{" KoreSortVars "}" KorePattern KoreAttrs                       [symbol(kore'Axiom)]
    | "claim" "{" KoreSortVars "}" KorePattern KoreAttrs                       [symbol(kore'Claim)]
  syntax KoreSentences ::= List{KoreSentence, ""}    [symbol(kore'Sentences)]

  // Definition, modules: a definition is a non-empty sequence of modules.
  syntax KoreModule   ::= "module" KoreId KoreSentences "endmodule" KoreAttrs  [symbol(kore'Module)]
  syntax KoreModules  ::= NeList{KoreModule, ""}     [symbol(kore'Modules)]
  syntax KoreDefinition ::= KoreAttrs KoreModules   [symbol(kore'Definition)]

endmodule
