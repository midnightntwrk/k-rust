// kore.k: KORE in K, read natively. Module KORE-NATIVE, over KORE's grammar (kore-syntax.k).
//
// The program is the real KORE text of a case, with no encoder. Three inputs:
//   $DEF    the text, a KoreDefinition;
//   $PGM    the start pattern, a KorePattern;
//   $MODULE the name of the module whose theory is read, a KoreId.
//
// This is the reader (WAVE0-PLAN lane L2): the theory's module scope, its signature by name, the
// validity conditions of a KORE pattern that the catalogue rules, and the kinds of its axioms. The
// step is lane L3's; until it lands, a valid text answers unsupported("KK-WAVE0-L3").
//
// The answer cell holds one of
//   done(Fs)        the final configurations from the start, a Set of KorePattern (lane L3);
//   open(Id)        a named silence: the catalogue entry Id leaves the point open (lane L3);
//   refused(Id)     the text has no meaning, by the catalogue entry Id;
//   unsupported(T)  a construct this definition does not read yet, with its ticket T.
// Every Id is a full catalogue id (`kk:<id>`), so answers compare by exact string.
//
// Rules write KORE's concrete syntax for its sentences and connectives. A module and a claim are
// written by their symbols (`kore'Module`(..), `kore'Claim`(..)): the outer parser ends a
// sentence's text at a whitespace-delimited `endmodule` or `claim`. Sorts, applications,
// attributes and lists are written by their symbols too, where KORE's braces, brackets and commas
// would read as K's own. Every KORE name in a rule is a variable cast at its sort; no KORE name is
// written as text in a rule.

requires "kore-syntax.k"

module KORE-NATIVE
  imports KORE-NATIVE-SYNTAX
  imports BOOL
  imports INT
  imports STRING
  imports MAP
  imports SET
  imports LIST
  imports K-EQUAL

  // ---------------------------------------------------------------- answers

  syntax Answer ::= done(Set)           [symbol(done), unused]  // lane L3: the step
                  | open(String)        [symbol(open), unused]  // lane L3: t409, t410, t411
                  | refused(String)     [symbol(refused)]
                  | unsupported(String) [symbol(unsupported)]

  syntax KItem ::= start(KoreDefinition, KorePattern, KoreId) [symbol(start)]

  configuration
    <kore>
      <k> start($DEF:KoreDefinition, $PGM:KorePattern, $MODULE:KoreId) </k>
      <start> .K </start>        // the start pattern, for the step
      <sorts> .Map </sorts>      // sort name |-> SortDecl
      <symbols> .Map </symbols>  // symbol name |-> SymDecl
      <rules> .List </rules>     // the rewrite axioms, held for the step: heldRule(..)
      <stated> .List </stated>   // the other axioms, stated, not executed: stated(..)
      <missing> .Set </missing>  // the module names in scope that no module of the text has
      <answer> .K </answer>
    </kore>

  // The tickets of an unsupported answer.
  //   KK-WAVE0-L3: a valid text; its successors are the step's, which lane L3 adds.
  //   KK-WAVE0-S2: a construct a later slice reads: \mu, \nu, \left-assoc, \right-assoc, a string
  //     literal as a pattern, an alias sentence, a claim sentence.
  //   KK-WAVE0-L2: no catalogue entry rules what the text means here: a module name in scope that
  //     no module has, or that two modules have; an application of a symbol the scope declares
  //     twice or does not declare; an application of a declaration whose sort parameters repeat
  //     a name. These are validity conditions of kore-syntax.md that no entry rules, so the text
  //     is neither refused nor read. A name declared twice and never applied, and a sort declared
  //     twice, change no answer: no check of slice 1 reads them.
  syntax String ::= ticketStep()    [function, total, symbol(ticketStep)]
                  | ticketSlice2()  [function, total, symbol(ticketSlice2)]
                  | ticketUnruled() [function, total, symbol(ticketUnruled)]
                  | invalidText()   [function, total, symbol(invalidText)]
  rule ticketStep()    => "KK-WAVE0-L3"
  rule ticketSlice2()  => "KK-WAVE0-S2"
  rule ticketUnruled() => "KK-WAVE0-L2"
  rule invalidText()   => "kk:t412-ill-sorted-application"

  // ---------------------------------------------------------------- verdicts
  //
  // A Check is the verdict on a part of the text: pass (valid, and every construct read), ill
  // (some pattern of the part fails a ruled validity condition), or partial(T) (no ruled condition
  // fails, but a construct of ticket T was not read). An ill part makes the whole text ill, whatever
  // else it holds (kk:t412-ill-sorted-application, [ruling] (2): the text has no meaning, not the
  // one sentence), so ill wins. Between two partial reasons KK-WAVE0-S2 wins: it names a
  // construct, the other a missing ruling. The verdict does not depend on the order of sentences.

  syntax Check ::= "pass"          [symbol(pass)]
                 | "ill"           [symbol(ill)]
                 | partial(String) [symbol(partial)]

  syntax Check ::= Check "&&C" Check [function, total, left, symbol(andCheck)]
  rule pass        &&C C           => C
  rule ill         &&C _           => ill
  rule partial(_)  &&C ill         => ill
  rule partial(T)  &&C pass        => partial(T)
  rule partial(T1) &&C partial(T2) => partial(T1)
    requires T1 ==String ticketSlice2() orBool T2 =/=String ticketSlice2()
  rule partial(T1) &&C partial(T2) => partial(T2)
    requires T1 =/=String ticketSlice2() andBool T2 ==String ticketSlice2()

  // ---------------------------------------------------------------- module scope
  //
  // The theory is the named module's and, transitively, that of each module it imports (a
  // declaration is in scope in a module if it appears there or is in scope in a module it
  // imports, kore-syntax.md:320). Each module is read once, however many paths import it. A name
  // no module of the text has is recorded in <missing>; the import order (kore-syntax.md:317) is
  // not checked, since no entry rules it.

  syntax ModEntry ::= mod(KoreSentences) [symbol(mod)]
                    | "dupModule"        [symbol(dupModule)]

  syntax Map ::= modulesOf(KoreModules)                [function, total, symbol(modulesOf)]
               | addModule(Map, KoreId, KoreSentences) [function, total, symbol(addModule)]
  rule modulesOf(.KoreModules) => .Map
  rule modulesOf(`kore'Module`(N:KoreId, Ss:KoreSentences, _:KoreAttrs) Ms:KoreModules)
    => addModule(modulesOf(Ms), N, Ss)
  rule addModule(M, N:KoreId, Ss) => M[N <- mod(Ss)]   requires notBool N in_keys(M)
  rule addModule(M, N:KoreId, _)  => M[N <- dupModule] requires N in_keys(M)

  // visited names, missing names, the verdict so far, the sentences in scope
  syntax Scope ::= scope(Set, Set, Check, List) [symbol(scope)]

  syntax Scope ::= visit(Map, List, Scope)                [function, symbol(visit)]  // a List of KoreId
                 | visitEntry(Map, List, ModEntry, Scope) [function, total, symbol(visitEntry)]
  rule visit(_, .List, Sc) => Sc
  rule visit(Ms, ListItem(N:KoreId) Q, scope(V, X, C, L)) => visit(Ms, Q, scope(V, X, C, L))
    requires N in V
  rule visit(Ms, ListItem(N:KoreId) Q, scope(V, X, C, L))
    => visit(Ms, Q, scope(V SetItem(N), X SetItem(N), C &&C partial(ticketUnruled()), L))
    requires notBool N in V andBool notBool N in_keys(Ms)
  rule visit(Ms, ListItem(N:KoreId) Q, scope(V, X, C, L))
    => visitEntry(Ms, Q, {Ms[N]}:>ModEntry, scope(V SetItem(N), X, C, L))
    requires notBool N in V andBool N in_keys(Ms)
  rule visitEntry(Ms, Q, dupModule, scope(V, X, C, L))
    => visit(Ms, Q, scope(V, X, C &&C partial(ticketUnruled()), L))
  rule visitEntry(Ms, Q, mod(Ss), scope(V, X, C, L))
    => visit(Ms, Q importsOf(Ss), scope(V, X, C, L sentenceList(Ss)))

  syntax List ::= importsOf(KoreSentences)    [function, total, symbol(importsOf)]
                | sentenceList(KoreSentences) [function, total, symbol(sentenceList)]
  rule importsOf(.KoreSentences) => .List
  rule importsOf(import N:KoreId _:KoreAttrs Ss:KoreSentences) => ListItem(N) importsOf(Ss)
  rule importsOf(_:KoreSentence Ss:KoreSentences) => importsOf(Ss) [owise]
  rule sentenceList(.KoreSentences) => .List
  rule sentenceList(S:KoreSentence Ss:KoreSentences) => ListItem(S) sentenceList(Ss)

  // ---------------------------------------------------------------- signature by name
  //
  // Sorts and symbols in scope, in Maps keyed by the name's token. A hooked-sort and a
  // hooked-symbol are declarations like the others, marked hooked. Two declarations of one name
  // (kore-syntax.md:309) are recorded as such: an application of a symbol so declared is not read
  // (KK-WAVE0-L2), since which declaration it names is what no entry rules.

  syntax SortDecl ::= srt(KoreSortVars, Bool)                      [symbol(srt)]  // parameters, hooked
                    | "dupSort"                                    [symbol(dupSort)]
  syntax SymDecl  ::= sym(KoreSortVars, KoreSorts, KoreSort, Bool) [symbol(sym)]  // parameters, arguments, result, hooked
                    | "dupSymbol"                                  [symbol(dupSymbol)]

  syntax Map ::= addSort(Map, KoreId, SortDecl)        [function, total, symbol(addSort)]
               | addSymbol(Map, KoreSymbolId, SymDecl) [function, total, symbol(addSymbol)]
  rule addSort(M, N:KoreId, D) => M[N <- D]       requires notBool N in_keys(M)
  rule addSort(M, N:KoreId, _) => M[N <- dupSort] requires N in_keys(M)
  rule addSymbol(M, F:KoreSymbolId, D) => M[F <- D]         requires notBool F in_keys(M)
  rule addSymbol(M, F:KoreSymbolId, _) => M[F <- dupSymbol] requires F in_keys(M)

  // sorts, symbols, axioms, the verdict on the sentence kinds
  syntax Sig ::= sig(Map, Map, List, Check) [symbol(sig)]

  syntax Sig ::= readSentences(List, Sig)        [function, symbol(readSentences)]  // a List of KoreSentence
               | readSentence(KoreSentence, Sig) [function, total, symbol(readSentence)]
  rule readSentences(.List, G) => G
  rule readSentences(ListItem(S:KoreSentence) L, G) => readSentences(L, readSentence(S, G))

  rule readSentence(import _:KoreId _:KoreAttrs, G) => G   // read by the scope
  rule readSentence(sort N:KoreId { Vs:KoreSortVars } _:KoreAttrs, sig(So, Sy, Ax, C))
    => sig(addSort(So, N, srt(Vs, false)), Sy, Ax, C)
  rule readSentence(hooked-sort N:KoreId { Vs:KoreSortVars } _:KoreAttrs, sig(So, Sy, Ax, C))
    => sig(addSort(So, N, srt(Vs, true)), Sy, Ax, C)
  rule readSentence(symbol `kore'Head`(F:KoreSymbolId, Vs:KoreSortVars) ( As:KoreSorts ) : R:KoreSort _:KoreAttrs,
                    sig(So, Sy, Ax, C))
    => sig(So, addSymbol(Sy, F, sym(Vs, As, R, false)), Ax, C)
  rule readSentence(hooked-symbol `kore'Head`(F:KoreSymbolId, Vs:KoreSortVars) ( As:KoreSorts ) : R:KoreSort _:KoreAttrs,
                    sig(So, Sy, Ax, C))
    => sig(So, addSymbol(Sy, F, sym(Vs, As, R, true)), Ax, C)
  rule readSentence(alias _:KoreHead ( _:KoreSorts ) : _:KoreSort where _:KoreApp := _:KorePattern _:KoreAttrs,
                    sig(So, Sy, Ax, C))
    => sig(So, Sy, Ax, C &&C partial(ticketSlice2()))
  rule readSentence(axiom { Vs:KoreSortVars } P:KorePattern As:KoreAttrs, sig(So, Sy, Ax, C))
    => sig(So, Sy, Ax ListItem(axiom { Vs } P As), C)
  rule readSentence(`kore'Claim`(_:KoreSortVars, _:KorePattern, _:KoreAttrs), sig(So, Sy, Ax, C))
    => sig(So, Sy, Ax, C &&C partial(ticketSlice2()))

  // ---------------------------------------------------------------- sort parameters
  //
  // An application f{S1, ..., Sn}(..) of f{V1, ..., Vn}(A1, ..., Am) : R is at the instance of the
  // declaration where each Vi is Si: its argument sorts are the Aj and its sort is R, each with
  // every Vi replaced by Si at once (kk:t413-inj-no-subsort-pair, reason (2)). The replacement is
  // made once, in the declaration's sorts only: a sort variable of the axiom (axiom{R}) stays free
  // and is never replaced, even where it has the name of a declaration's parameter.

  syntax Inst ::= theta(Map)      [symbol(theta)]
                | "paramCount"    [symbol(paramCount)]     // another number of sort parameters
                | "paramRepeated" [symbol(paramRepeated)]  // the declaration repeats a parameter

  syntax Inst ::= instOf(KoreSortVars, KoreSorts, Map) [function, total, symbol(instOf)]
  rule instOf(.KoreSortVars, .KoreSorts, Th) => theta(Th)
  rule instOf(`kore'SortVars`(V:KoreId, Vs:KoreSortVars), `kore'Sorts`(S:KoreSort, Ss:KoreSorts), Th)
    => instOf(Vs, Ss, Th[V <- S])
    requires notBool V in_keys(Th)
  rule instOf(`kore'SortVars`(V:KoreId, _:KoreSortVars), `kore'Sorts`(_:KoreSort, _:KoreSorts), Th)
    => paramRepeated
    requires V in_keys(Th)
  rule instOf(.KoreSortVars, `kore'Sorts`(_:KoreSort, _:KoreSorts), _) => paramCount
  rule instOf(`kore'SortVars`(_:KoreId, _:KoreSortVars), .KoreSorts, _) => paramCount

  syntax KoreSort  ::= substSort(Map, KoreSort)   [function, total, symbol(substSort)]
  syntax KoreSorts ::= substSorts(Map, KoreSorts) [function, total, symbol(substSorts)]
  rule substSort(Th, V:KoreId) => {Th[V]}:>KoreSort requires V in_keys(Th)
  rule substSort(Th, V:KoreId) => V requires notBool V in_keys(Th)
  rule substSort(Th, `kore'Sort'App`(N:KoreId, Ss:KoreSorts)) => `kore'Sort'App`(N, substSorts(Th, Ss))
  rule substSorts(_, .KoreSorts) => .KoreSorts
  rule substSorts(Th, `kore'Sorts`(S:KoreSort, Ss:KoreSorts))
    => `kore'Sorts`(substSort(Th, S), substSorts(Th, Ss))

  // ---------------------------------------------------------------- validity
  //
  // The conditions of a valid KORE pattern (kore-syntax.md:323-330) that
  // kk:t412-ill-sorted-application rules ([ruling] (3)), and no other:
  //   1a  an application has as many sort parameters as its symbol's declaration;
  //   1b  it has as many arguments as the declaration, each of the declared argument sort at the
  //       application's sort parameters (the number and the sorts are two tests below);
  //   4   an operand of a connective is of the connective's argument sort parameter: the one sort
  //       parameter of \not, \and, \or, \implies, \iff, \exists, \forall, \next and \rewrites,
  //       which is also the connective's sort; the first of the two of \ceil, \floor, \equals and
  //       \in, whose second is the sort of the pattern.
  // The sort of an application is its declaration's result sort at its sort parameters; of a
  // variable, its written sort; of \top, \bottom and \dv, their sort parameter. A pattern whose
  // sort this definition does not read is unsorted, and an operand that is unsorted is compared
  // with nothing. The other conditions (2, 3 and 5, and a definition's conditions,
  // kore-syntax.md:301-318) have no ruling and are not checked.
  //
  // sortOf(Sig, P) is sorted(S, C): P is of sort S, and C is the verdict on its parts; or
  // unsorted(C): P's sort is not read, C ill or partial.

  syntax SortOf ::= sorted(KoreSort, Check) [symbol(sorted)]
                  | unsorted(Check)         [symbol(unsorted)]

  syntax SortOf ::= sortOf(Map, KorePattern)                              [function, total, symbol(sortOf)]
                  | appSort(Map, KoreSymbolId, KoreSorts, KorePatterns)   [function, total, symbol(appSort)]
                  | declSort(Map, SymDecl, KoreSorts, KorePatterns)       [function, total, symbol(declSort)]
                  | instSort(Map, Inst, KoreSorts, KoreSort, KorePatterns) [function, total, symbol(instSort)]

  syntax Check ::= checkAt(Map, KorePattern, KoreSort)         [function, total, symbol(checkAt)]     // P at the sort E an operand must have
                 | checkAllAt(Map, KorePatterns, KoreSort)     [function, total, symbol(checkAllAt)]
                 | checkSorted(SortOf, KoreSort)               [function, total, symbol(checkSorted)]
                 | checkAny(Map, KorePattern)                  [function, total, symbol(checkAny)]    // P's parts, at no sort
                 | checkAll(Map, KorePatterns)                 [function, total, symbol(checkAll)]
                 | partsOf(SortOf)                             [function, total, symbol(partsOf)]
                 | argCount(KoreSorts, KorePatterns)           [function, total, symbol(argCount)]    // 1b, the number
                 | argSorts(Map, Map, KoreSorts, KorePatterns) [function, total, symbol(argSorts)]    // 1b, the sorts

  rule checkAt(Sig, P, E:KoreSort) => checkSorted(sortOf(Sig, P), E)
  rule checkSorted(sorted(S:KoreSort, C), E:KoreSort) => C   requires S ==K E
  rule checkSorted(sorted(S:KoreSort, _), E:KoreSort) => ill requires S =/=K E
  rule checkSorted(unsorted(C), _) => C
  rule checkAllAt(_, .KorePatterns, _) => pass
  rule checkAllAt(Sig, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), E:KoreSort)
    => checkAt(Sig, P, E) &&C checkAllAt(Sig, Ps, E)

  rule checkAny(Sig, P) => partsOf(sortOf(Sig, P))
  rule partsOf(sorted(_, C)) => C
  rule partsOf(unsorted(C)) => C
  rule checkAll(_, .KorePatterns) => pass
  rule checkAll(Sig, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => checkAny(Sig, P) &&C checkAll(Sig, Ps)

  // Variables.
  rule sortOf(_, `kore'ElemVar`(_:KoreId, S:KoreSort)) => sorted(S, pass)
  rule sortOf(_, `kore'SetVar`(_:KoreSetVarId, S:KoreSort)) => sorted(S, pass)
  // A string literal as a pattern (kore-syntax.md:166): its sort is not read.
  rule sortOf(_, _:KoreString) => unsorted(partial(ticketSlice2()))

  // Applications: 1a, then 1b.
  rule sortOf(Sig, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => appSort(Sig, F, Ss, Ps)
  rule appSort(Sig, F:KoreSymbolId, Ss:KoreSorts, Ps) => declSort(Sig, {Sig[F]}:>SymDecl, Ss, Ps)
    requires F in_keys(Sig)
  rule appSort(Sig, F:KoreSymbolId, _, Ps) => unsorted(partial(ticketUnruled()) &&C checkAll(Sig, Ps))
    requires notBool F in_keys(Sig)
  rule declSort(Sig, dupSymbol, _, Ps) => unsorted(partial(ticketUnruled()) &&C checkAll(Sig, Ps))
  rule declSort(Sig, sym(Vs:KoreSortVars, As:KoreSorts, R:KoreSort, _), Ss:KoreSorts, Ps)
    => instSort(Sig, instOf(Vs, Ss, .Map), As, R, Ps)
  rule instSort(_, paramCount, _, _, _) => unsorted(ill)                                      // 1a
  rule instSort(Sig, paramRepeated, _, _, Ps) => unsorted(partial(ticketUnruled()) &&C checkAll(Sig, Ps))
  rule instSort(Sig, theta(Th), As:KoreSorts, R:KoreSort, Ps)
    => sorted(substSort(Th, R), argCount(As, Ps) &&C argSorts(Sig, Th, As, Ps))

  rule argCount(.KoreSorts, .KorePatterns) => pass
  rule argCount(`kore'Sorts`(_:KoreSort, As:KoreSorts), `kore'Patterns`(_:KorePattern, Ps:KorePatterns))
    => argCount(As, Ps)
  rule argCount(.KoreSorts, `kore'Patterns`(_:KorePattern, _:KorePatterns)) => ill          // 1b, number
  rule argCount(`kore'Sorts`(_:KoreSort, _:KoreSorts), .KorePatterns) => ill                // 1b, number

  // The arguments the declaration and the application both have, each at its declared sort; an
  // argument beyond the declared number is read at no sort (the number is argCount's).
  rule argSorts(_, _, .KoreSorts, .KorePatterns) => pass
  rule argSorts(Sig, Th, `kore'Sorts`(A:KoreSort, As:KoreSorts), `kore'Patterns`(P:KorePattern, Ps:KorePatterns))
    => checkAt(Sig, P, substSort(Th, A)) &&C argSorts(Sig, Th, As, Ps)                      // 1b, sort
  rule argSorts(Sig, _, .KoreSorts, `kore'Patterns`(P:KorePattern, Ps:KorePatterns))
    => checkAll(Sig, `kore'Patterns`(P, Ps))
  rule argSorts(_, _, `kore'Sorts`(_:KoreSort, _:KoreSorts), .KorePatterns) => pass

  // Connectives: condition 4.
  rule sortOf(_, \top { S:KoreSort } ( ))    => sorted(S, pass)
  rule sortOf(_, \bottom { S:KoreSort } ( )) => sorted(S, pass)
  rule sortOf(Sig, \not { S:KoreSort } ( P:KorePattern )) => sorted(S, checkAt(Sig, P, S))
  rule sortOf(Sig, \and { S:KoreSort } ( Ps:KorePatterns )) => sorted(S, checkAllAt(Sig, Ps, S))
  rule sortOf(Sig, \or { S:KoreSort } ( Ps:KorePatterns ))  => sorted(S, checkAllAt(Sig, Ps, S))
  rule sortOf(Sig, \implies { S:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => sorted(S, checkAt(Sig, P, S) &&C checkAt(Sig, Q, S))
  rule sortOf(Sig, \iff { S:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => sorted(S, checkAt(Sig, P, S) &&C checkAt(Sig, Q, S))
  // Quantifiers: the bound variable's sort is not compared with its occurrences (condition 5 has
  // no ruling).
  rule sortOf(Sig, \exists { S:KoreSort } ( _:KoreElemVar , P:KorePattern )) => sorted(S, checkAt(Sig, P, S))
  rule sortOf(Sig, \forall { S:KoreSort } ( _:KoreElemVar , P:KorePattern )) => sorted(S, checkAt(Sig, P, S))
  // Fixpoints: not read in slice 1; their parts are still checked.
  rule sortOf(Sig, \mu { } ( _:KoreSetVar , P:KorePattern ))
    => unsorted(partial(ticketSlice2()) &&C checkAny(Sig, P))
  rule sortOf(Sig, \nu { } ( _:KoreSetVar , P:KorePattern ))
    => unsorted(partial(ticketSlice2()) &&C checkAny(Sig, P))
  // Predicates: the operand at the first sort parameter, the pattern at the second.
  rule sortOf(Sig, \ceil { S1:KoreSort , S2:KoreSort } ( P:KorePattern ))  => sorted(S2, checkAt(Sig, P, S1))
  rule sortOf(Sig, \floor { S1:KoreSort , S2:KoreSort } ( P:KorePattern )) => sorted(S2, checkAt(Sig, P, S1))
  rule sortOf(Sig, \equals { S1:KoreSort , S2:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => sorted(S2, checkAt(Sig, P, S1) &&C checkAt(Sig, Q, S1))
  rule sortOf(Sig, \in { S1:KoreSort , S2:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => sorted(S2, checkAt(Sig, P, S1) &&C checkAt(Sig, Q, S1))
  // Rewriting.
  rule sortOf(Sig, \next { S:KoreSort } ( P:KorePattern )) => sorted(S, checkAt(Sig, P, S))
  rule sortOf(Sig, \rewrites { S:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => sorted(S, checkAt(Sig, P, S) &&C checkAt(Sig, Q, S))
  // Domain values.
  rule sortOf(_, \dv { S:KoreSort } ( _:KoreString )) => sorted(S, pass)
  // Syntactic sugar: not read in slice 1. The chain's application is no application of its symbol
  // at its own arity, so only its arguments are checked.
  rule sortOf(Sig, \left-assoc { } ( `kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns) ))
    => unsorted(partial(ticketSlice2()) &&C checkAll(Sig, Ps))
  rule sortOf(Sig, \right-assoc { } ( `kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns) ))
    => unsorted(partial(ticketSlice2()) &&C checkAll(Sig, Ps))

  // Every axiom in scope, each at no sort. Attributes are not patterns of the theory and are not
  // checked: an attribute's symbol has no declaration (sortInjection{}() in kk:t413).
  syntax Check ::= checkAxioms(Map, List) [function, symbol(checkAxioms)]  // a List of axiom sentences
  rule checkAxioms(_, .List) => pass
  rule checkAxioms(Sy, ListItem(axiom { _:KoreSortVars } P:KorePattern _:KoreAttrs) L)
    => checkAny(Sy, P) &&C checkAxioms(Sy, L)

  // ---------------------------------------------------------------- axiom kinds
  //
  // A rewrite axiom is a rule of the step (kk:t02-step-successors, [ruling.kore] (2): only rewrite
  // axioms step), held for it with its attributes, which the step reads (priority, t02 (1)). Any
  // other axiom is stated, not executed: closure (2) takes only rewrite axioms, so no other axiom
  // bears on the successors the step computes from them.

  syntax Held ::= heldRule(KoreSortVars, KoreSort, KorePattern, KorePattern, List) [symbol(heldRule)]
                | stated(KoreSortVars, KorePattern, List)                          [symbol(stated)]

  syntax Held ::= classify(KoreSentence) [function, symbol(classify)]
  rule classify(axiom { Vs:KoreSortVars } \rewrites { S:KoreSort } ( L:KorePattern , R:KorePattern ) `kore'Attrs`(As:KoreAppList))
    => heldRule(Vs, S, L, R, attrList(As))
  rule classify(axiom { Vs:KoreSortVars } P:KorePattern `kore'Attrs`(As:KoreAppList))
    => stated(Vs, P, attrList(As))
    [owise]

  syntax List ::= attrList(KoreAppList) [function, total, symbol(attrList)]
                | rulesOf(List)         [function, symbol(rulesOf)]   // a List of axiom sentences
                | statedOf(List)        [function, symbol(statedOf)]
                | heldOf(Held)          [function, total, symbol(heldOf)]
                | notHeldOf(Held)       [function, total, symbol(notHeldOf)]
  rule attrList(.KoreAppList) => .List
  rule attrList(`kore'AppList`(A:KoreApp, As:KoreAppList)) => ListItem(A) attrList(As)
  rule rulesOf(.List) => .List
  rule rulesOf(ListItem(S:KoreSentence) L) => heldOf(classify(S)) rulesOf(L)
  rule statedOf(.List) => .List
  rule statedOf(ListItem(S:KoreSentence) L) => notHeldOf(classify(S)) statedOf(L)
  rule heldOf(H:Held) => ListItem(H) requires isRule(H)
  rule heldOf(H:Held) => .List       requires notBool isRule(H)
  rule notHeldOf(H:Held) => .List       requires isRule(H)
  rule notHeldOf(H:Held) => ListItem(H) requires notBool isRule(H)

  syntax Bool ::= isRule(Held) [function, total, symbol(isRule)]
  rule isRule(heldRule(_, _, _, _, _)) => true
  rule isRule(stated(_, _, _)) => false

  // ---------------------------------------------------------------- the run

  syntax KItem ::= read(Scope)          [symbol(read)]
                 | judge(Sig)           [symbol(judge)]
                 | verdict(Check, List) [symbol(verdict)]

  rule <k> start(_:KoreAttrs Ms:KoreModules, P:KorePattern, M:KoreId)
        => read(visit(modulesOf(Ms), ListItem(M), scope(.Set, .Set, pass, .List))) </k>
       <start> _ => P </start>

  rule <k> read(scope(_, X, C, L)) => judge(readSentences(L, sig(.Map, .Map, .List, C))) </k>
       <missing> _ => X </missing>

  rule <k> judge(sig(So, Sy, Ax, C)) => verdict(C &&C checkAxioms(Sy, Ax), Ax) </k>
       <sorts> _ => So </sorts>
       <symbols> _ => Sy </symbols>

  // An ill text has no meaning (kk:t412-ill-sorted-application, [ruling] (4)): refused by name.
  rule <k> verdict(ill, _) => .K </k>
       <answer> _ => refused(invalidText()) </answer>
  rule <k> verdict(partial(T), _) => .K </k>
       <answer> _ => unsupported(T) </answer>
  // A valid text: its axioms by kind, and the step, lane L3's.
  rule <k> verdict(pass, Ax) => .K </k>
       <rules> _ => rulesOf(Ax) </rules>
       <stated> _ => statedOf(Ax) </stated>
       <answer> _ => unsupported(ticketStep()) </answer>

endmodule
