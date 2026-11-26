// N1's universe text (n1/README.md): one module importing every module that the builtin files of
// K 7.1.337 (include/kframework/builtin/: kast.md, domains.md, ffi.md, json.md, rat.md,
// substitution.md, timer.md, unification.k; prelude.md declares none) declare, except the 32 below.
// kast.md and domains.md come with the prelude (prelude.md:18-21); the others are required here.
//
// Left out, with the builtin text's reason:
//  - kast.md's 23 implementation modules (kast.md:15-18: "The remaining modules should not be
//    imported by the user; they are used implicitly by the implementation of K"): KSTRING,
//    BUILTIN-ID-TOKENS, SORT-KBOTT, KAST, KSEQ, KVARIABLE-SYNTAX, KSEQ-SYMBOLIC, KCELLS,
//    RULE-CELLS, CONFIG-CELLS, REQUIRES-ENSURES, K-TOP-SORT, K-BOTTOM-SORT, K-SORT-LATTICE,
//    AUTO-CASTS, AUTO-FOLLOW, PROGRAM-LISTS, RULE-LISTS, RECORD-PRODUCTIONS, SORT-PREDICATES,
//    KREWRITE, K, K-TERM. Every compiled text holds what K imports of them implicitly.
//  - DEFAULT-LAYOUT, a parsing module (kast.md:503-507: implicitly imported where no #Layout
//    production is declared, and used for parsing K rules). Its three #Layout productions are
//    regular expressions with neither `token` nor `symbol` (kast.md:511-513), so in a semantic
//    module they are three symbols of one sort with one generated name, against kore-syntax.md:309
//    (unique names); an earlier kompile of this text failed on exactly that (n1/README.md).
//  - K-AMBIGUITIES and K-LOCATIONS, modules of parser features (kast.md:539-544: `amb` is what
//    ambiguities become under kast's --gen-glr-parser or kompile's --gen-glr-bison-parser;
//    kast.md:553-560: `#location` is the syntax of the annotations K's Bison parser generates).
//    Each declares a constructor whose result sort is a sort variable (kast.md:548, :568), which
//    the haskell backend's check of the compiled text refused in an earlier kompile (n1/README.md).
//  - STDIN-STREAM and STDOUT-STREAM (domains.md:2709-2713: "DO NOT DIRECTLY IMPORT *-STREAM
//    MODULES"; each declares a configuration, and a definition has at most one, kast.md:299-302).
//  - ID-SYNTAX-PROGRAM-PARSING and KVAR-SYNTAX-PROGRAM-PARSING (domains.md:2280-2285,
//    substitution.md:35-41): the lexical syntax a language's program parser imports; both declare
//    a prec(1) token production over the same identifier lexemes, for Id and for KVar, which one
//    module cannot hold without every identifier token being ambiguous between the two sorts.
//    They declare no hook.
//  - STRING-BUFFER-HOOKED and BYTES-CONCRETE, tagged [concrete] (user_manual.md:3098: included
//    only in concrete backends): reached through STRING-BUFFER and BYTES, as K's own modules reach
//    them. This text is kompiled for the haskell backend, which leaves every [concrete] module out,
//    so the BUFFER hooks are absent from its compiled text.
requires "ffi.md"
requires "json.md"
requires "rat.md"
requires "substitution.md"
requires "timer.md"
requires "unification.k"

module UNIVERSE
  // kast.md (4 of 30)
  imports SORT-K
  imports BASIC-K
  imports ML-SYNTAX
  imports DEFAULT-CONFIGURATION
  // domains.md (52 of 57)
  imports DOMAINS-SYNTAX
  imports DOMAINS
  imports ARRAY-SYNTAX
  imports ARRAY-IN-K
  imports ARRAY-SYMBOLIC
  imports ARRAY-KORE
  imports ARRAY
  imports MAP
  imports MAP-KORE-SYMBOLIC
  imports MAP-SYMBOLIC
  imports RANGEMAP
  imports SET
  imports SET-KORE-SYMBOLIC
  imports SET-SYMBOLIC
  imports LIST
  imports COLLECTIONS
  imports SORT-BOOL
  imports BOOL-SYNTAX
  imports BOOL-COMMON
  imports BOOL-KORE
  imports BOOL
  imports UNSIGNED-INT-SYNTAX
  imports INT-SYNTAX
  imports INT-COMMON
  imports INT-SYMBOLIC
  imports INT-SYMBOLIC-KORE
  imports INT-KORE
  imports INT
  imports FLOAT-SYNTAX
  imports FLOAT
  imports STRING-SYNTAX
  imports STRING-COMMON
  imports STRING-KORE
  imports STRING
  imports STRING-BUFFER-IN-K
  imports STRING-BUFFER
  imports BYTES-SYNTAX
  imports BYTES-STRING-ENCODE
  imports BYTES-HOOKED
  imports BYTES-KORE
  imports BYTES-SYMBOLIC-CEIL
  imports BYTES
  imports ID-SYNTAX
  imports ID-COMMON
  imports ID
  imports K-EQUAL-SYNTAX
  imports K-EQUAL-KORE
  imports K-EQUAL
  imports K-REFLECTION
  imports K-IO
  imports MINT-SYNTAX
  imports MINT
  // ffi.md (2 of 2)
  imports FFI-SYNTAX
  imports FFI
  // json.md (2 of 2)
  imports JSON-SYNTAX
  imports JSON
  // rat.md (5 of 5)
  imports RAT-SYNTAX
  imports RAT-COMMON
  imports RAT-SYMBOLIC
  imports RAT-KORE
  imports RAT
  // substitution.md (4 of 5)
  imports KVAR-SYNTAX
  imports KVAR-COMMON
  imports KVAR
  imports SUBSTITUTION
  // timer.md (1 of 1)
  imports TIMER
  // unification.k (1 of 1)
  imports UNIFICATION
endmodule
