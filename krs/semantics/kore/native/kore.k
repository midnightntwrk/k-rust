// kore.k: KORE in K, read natively. Module KORE-NATIVE, over KORE's grammar (kore-syntax.k).
//
// The program is the real KORE text of a case, with no encoder. Three inputs:
//   $DEF    the text, a KoreDefinition;
//   $PGM    the start pattern, a KorePattern;
//   $MODULE the name of the module whose theory is read, a KoreId.
//
// This is the reader (WAVE0-PLAN lanes L2 and L2b): the validity of the whole text, every module
// in its own scope, as far as the catalogue rules it; the theory of $MODULE, its module scope and
// its signature by name; and the kinds of its axioms. The step is lane L3's; until it lands, a
// valid text answers unsupported("KK-WAVE0-L3").
//
// The answer cell holds one of
//   done(Fs)        the final configurations from the start, a Set of KorePattern (lane L3);
//   open(Id)        a named silence: the catalogue entry Id leaves the point open (lane L3);
//   refused(Id)     the text is not a valid KORE definition, by the catalogue entry Id;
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
      <missing> .Set </missing>  // the module names in $MODULE's scope that no module of the text has
      <answer> .K </answer>
    </kore>

  // The tickets of an unsupported answer.
  //   KK-WAVE0-L3: a valid text; its successors are the step's, which lane L3 adds.
  //   KK-WAVE0-S2: a construct a later slice reads: \mu, \nu, \left-assoc, \right-assoc, a string
  //     literal as a pattern, an alias sentence, a claim sentence.
  //   KK-WAVE0-L2: $MODULE names no module of the text. Every validity condition of
  //     kore-syntax.md has its entry; which theory a valid text has under a name it does not
  //     give a module is what no entry rules.
  syntax String ::= ticketStep()    [function, total, symbol(ticketStep)]
                  | ticketSlice2()  [function, total, symbol(ticketSlice2)]
                  | ticketUnruled() [function, total, symbol(ticketUnruled)]
  rule ticketStep()    => "KK-WAVE0-L3"
  rule ticketSlice2()  => "KK-WAVE0-S2"
  rule ticketUnruled() => "KK-WAVE0-L2"

  // The entries whose rulings refuse a text, one per class of validity condition.
  syntax String ::= duplicateDeclaration() [function, total, symbol(duplicateDeclaration)]
                  | variableBinding()      [function, total, symbol(variableBinding)]
                  | importOrder()          [function, total, symbol(importOrder)]
                  | undeclaredInScope()    [function, total, symbol(undeclaredInScope)]
                  | undeclaredUse()        [function, total, symbol(undeclaredUse)]
                  | illSorted()            [function, total, symbol(illSorted)]
                  | aliasSentence()        [function, total, symbol(aliasSentence)]
  rule duplicateDeclaration() => "kk:t414-duplicate-declaration"
  rule variableBinding()      => "kk:t418-variable-binding"
  rule importOrder()          => "kk:t415-import-order"
  rule undeclaredInScope()    => "kk:t416-undeclared-in-scope"
  rule undeclaredUse()        => "kk:t417-undeclared-use"
  rule illSorted()            => "kk:t412-ill-sorted-application"
  rule aliasSentence()        => "kk:t419-alias-sentence"

  // ---------------------------------------------------------------- the order of the checks
  //
  // A text that fails a validity condition of kore-syntax.md:299-331 is not a valid KORE
  // definition and is refused, naming the entry that rules the condition, whichever module holds
  // the fault and whatever $MODULE names: the conditions are on the definition, and a pattern is
  // valid or not in its own module's scope. Whether the text would otherwise have a meaning is
  // each entry's statement, case by case; the refusal is the same either way and carries only the
  // id. Where a text fails several, the answer names the first of
  //   1. kk:t414-duplicate-declaration: a name given twice where the text asks for one: a sort
  //      variable twice in a sentence's list (definition condition 1b, and 2a for a symbol or
  //      alias), a sort, symbol or alias declared twice or a name shared between categories (3),
  //      two modules of one name (5);
  //   2. kk:t418-variable-binding: a sort variable used in a sentence and not in its list (1a), a
  //      binder's variable at another sort than one of its free occurrences (pattern condition 5);
  //   3. kk:t415-import-order: an import of a module that does not appear earlier in the text
  //      (none, a later one, the module itself), or an import after another sentence (6a, 6b);
  //   4. kk:t416-undeclared-in-scope: a symbol or alias sentence whose argument or result sort has
  //      no declaration in its module's scope (2b);
  //   5. kk:t417-undeclared-use: a symbol or alias applied, or a sort named, in a pattern with no
  //      declaration in its module's scope (pattern condition 3);
  //   6. kk:t412-ill-sorted-application: a pattern failing condition 1a, 1b, 2 or 4 in its
  //      module's scope (an axiom's, a claim's, an alias's right side);
  //   7. kk:t419-alias-sentence: an alias sentence whose left side is not of distinct variables of
  //      the declared number and sorts, whose right side is not of the declared result sort, or
  //      holds a free variable the left side does not (4a to 4d).
  // Each condition is decided only on a text that meets those it presupposes. Every later one
  // reads a name's declaration or a variable's binding, each of which is one only when names are
  // unique (1). Neither 1 nor 2 reads a declaration or a scope; 2 is a property of one sentence and
  // comes after the definition-wide 1. A module's scope is computed through its imports, and it is
  // determined only when each import names an earlier module of the text (3). 4 and 5 read the
  // declarations in scope; 5 reads the declarations of the symbols a pattern applies, whose sorts
  // 4 checks. A pattern's conditions 1, 2 and 4 read "its declaration" (6 needs 5). An alias's
  // right side has a sort to compare with the declared one only when it is a valid pattern (7
  // needs 5 and 6). Within one entry the cases its statement argues to have no meaning come
  // before those that would have a definite theory (in 2, condition 1a before 5), so that within
  // an entry a fault of form only never stands in place of one of meaning; the answer is the
  // entry's id either way.

  syntax KItem ::= namesChecked(Bool, KoreModules, KoreId)    [symbol(namesChecked)]
                 | bindingsChecked(Bool, KoreModules, KoreId) [symbol(bindingsChecked)]
                 | importsChecked(Bool, KoreModules, KoreId)  [symbol(importsChecked)]
                 | modulesChecked(ModCheck, KoreModules, KoreId) [symbol(modulesChecked)]

  rule <k> start(_:KoreAttrs Ms:KoreModules, P:KorePattern, M:KoreId)
        => namesChecked(declaredTwice(Ms, .Set, .Set), Ms, M) </k>
       <start> _ => P </start>

  rule <k> namesChecked(true, _, _) => .K </k>
       <answer> _ => refused(duplicateDeclaration()) </answer>
  rule <k> namesChecked(false, Ms:KoreModules, M:KoreId)
        => bindingsChecked(bindingsFail(Ms), Ms, M) </k>

  rule <k> bindingsChecked(true, _, _) => .K </k>
       <answer> _ => refused(variableBinding()) </answer>
  rule <k> bindingsChecked(false, Ms:KoreModules, M:KoreId)
        => importsChecked(importsMisordered(Ms, .Set), Ms, M) </k>

  rule <k> importsChecked(true, _, _) => .K </k>
       <answer> _ => refused(importOrder()) </answer>
  rule <k> importsChecked(false, Ms:KoreModules, M:KoreId)
        => modulesChecked(checkModules(modulesOf(Ms), Ms), Ms, M) </k>

  rule <k> modulesChecked(modCheck(true, _, _), _, _) => .K </k>
       <answer> _ => refused(undeclaredInScope()) </answer>
  rule <k> modulesChecked(modCheck(false, undeclared, _), _, _) => .K </k>
       <answer> _ => refused(undeclaredUse()) </answer>
  rule <k> modulesChecked(modCheck(false, ill, _), _, _) => .K </k>
       <answer> _ => refused(illSorted()) </answer>
  rule <k> modulesChecked(modCheck(false, C, true), _, _) => .K </k>
       <answer> _ => refused(aliasSentence()) </answer>
    requires C =/=K undeclared andBool C =/=K ill
  rule <k> modulesChecked(modCheck(false, C, false), Ms:KoreModules, M:KoreId)
        => read(visit(modulesOf(Ms), ListItem(M), scope(.Set, .Set, pass, .List)), C) </k>
    requires C =/=K undeclared andBool C =/=K ill

  // ---------------------------------------------------------------- verdicts
  //
  // A Check is the verdict on the patterns of a part of the text: pass (valid, and every construct
  // read), undeclared (a pattern uses a name with no declaration in scope, kk:t417), ill (a pattern
  // fails condition 1a, 1b, 2 or 4, kk:t412), or partial(T) (no condition fails, but a construct of
  // ticket T was not read). A failing part makes the whole text fail, whatever else it holds
  // (kk:t412-ill-sorted-application, [ruling] (2): the text has no meaning, not the one sentence),
  // and undeclared comes before ill ("the order of the checks", 5 and 6). Between two partial
  // reasons KK-WAVE0-S2 wins: it names a construct, the other a name. The verdict does not depend
  // on the order of sentences.

  syntax Check ::= "pass"          [symbol(pass)]
                 | "undeclared"    [symbol(undeclared)]
                 | "ill"           [symbol(ill)]
                 | partial(String) [symbol(partial)]

  syntax Check ::= Check "&&C" Check [function, total, left, symbol(andCheck)]
  rule pass        &&C C           => C
  rule undeclared  &&C _           => undeclared
  rule ill         &&C undeclared  => undeclared
  rule ill         &&C pass        => ill
  rule ill         &&C ill         => ill
  rule ill         &&C partial(_)  => ill
  rule partial(_)  &&C undeclared  => undeclared
  rule partial(_)  &&C ill         => ill
  rule partial(T)  &&C pass        => partial(T)
  rule partial(T1) &&C partial(T2) => partial(T1)
    requires T1 ==String ticketSlice2() orBool T2 =/=String ticketSlice2()
  rule partial(T1) &&C partial(T2) => partial(T2)
    requires T1 =/=String ticketSlice2() andBool T2 ==String ticketSlice2()

  // ---------------------------------------------------------------- 1. names (kk:t414)
  //
  // A name given twice where the text asks for it once (kk:t414-duplicate-declaration). Every
  // sort, symbol and alias the text declares, in any module, in one set: a name declared a
  // second time, in the same category or another, fails kore-syntax.md:309, which asks a unique
  // name in the definition, not in a scope; and a module name a second time fails :315. A
  // hooked-sort sentence declares a sort, and a hooked-symbol sentence a symbol. A sort name and a
  // symbol name are the same KoreId token when they are written alike, so one set compares them.

  syntax DeclName ::= named(KoreSymbolId) [symbol(named)]
                    | "unnamed"           [symbol(unnamed)]
  syntax DeclName ::= declName(KoreSentence) [function, total, symbol(declName)]
  rule declName(sort N:KoreId { _:KoreSortVars } _:KoreAttrs) => named(N)
  rule declName(hooked-sort N:KoreId { _:KoreSortVars } _:KoreAttrs) => named(N)
  rule declName(symbol `kore'Head`(F:KoreSymbolId, _:KoreSortVars) ( _:KoreSorts ) : _:KoreSort _:KoreAttrs) => named(F)
  rule declName(hooked-symbol `kore'Head`(F:KoreSymbolId, _:KoreSortVars) ( _:KoreSorts ) : _:KoreSort _:KoreAttrs) => named(F)
  rule declName(alias `kore'Head`(F:KoreSymbolId, _:KoreSortVars) ( _:KoreSorts ) : _:KoreSort where _:KoreApp := _:KorePattern _:KoreAttrs)
    => named(F)
  rule declName(_:KoreSentence) => unnamed [owise]

  // A sentence's sort variable list names each sort variable once (definition condition 1b); for
  // a symbol or alias sentence the list is the declared sort parameters (2a). An import has none.
  syntax KoreSortVars ::= sortVarList(KoreSentence) [function, total, symbol(sortVarList)]
  rule sortVarList(sort _:KoreId { Vs:KoreSortVars } _:KoreAttrs) => Vs
  rule sortVarList(hooked-sort _:KoreId { Vs:KoreSortVars } _:KoreAttrs) => Vs
  rule sortVarList(symbol `kore'Head`(_:KoreSymbolId, Vs:KoreSortVars) ( _:KoreSorts ) : _:KoreSort _:KoreAttrs) => Vs
  rule sortVarList(hooked-symbol `kore'Head`(_:KoreSymbolId, Vs:KoreSortVars) ( _:KoreSorts ) : _:KoreSort _:KoreAttrs) => Vs
  rule sortVarList(alias `kore'Head`(_:KoreSymbolId, Vs:KoreSortVars) ( _:KoreSorts ) : _:KoreSort where _:KoreApp := _:KorePattern _:KoreAttrs)
    => Vs
  rule sortVarList(axiom { Vs:KoreSortVars } _:KorePattern _:KoreAttrs) => Vs
  rule sortVarList(`kore'Claim`(Vs:KoreSortVars, _:KorePattern, _:KoreAttrs)) => Vs
  rule sortVarList(import _:KoreId _:KoreAttrs) => .KoreSortVars

  syntax Bool ::= repeats(KoreSortVars, Set) [function, total, symbol(repeats)]
  rule repeats(.KoreSortVars, _) => false
  rule repeats(`kore'SortVars`(V:KoreId, _:KoreSortVars), Seen) => true requires V in Seen
  rule repeats(`kore'SortVars`(V:KoreId, Vs:KoreSortVars), Seen) => repeats(Vs, Seen SetItem(V)) requires notBool V in Seen

  // the module names so far, the declared names so far
  syntax Bool ::= declaredTwice(KoreModules, Set, Set)                 [function, total, symbol(declaredTwice)]
                | sentencesTwice(KoreSentences, KoreModules, Set, Set) [function, total, symbol(sentencesTwice)]
                | nameTwice(DeclName, KoreSentences, KoreModules, Set, Set) [function, total, symbol(nameTwice)]
  rule declaredTwice(.KoreModules, _, _) => false
  rule declaredTwice(`kore'Module`(N:KoreId, _:KoreSentences, _:KoreAttrs) _:KoreModules, Mn, _) => true
    requires N in Mn
  rule declaredTwice(`kore'Module`(N:KoreId, Ss:KoreSentences, _:KoreAttrs) Ms:KoreModules, Mn, Dn)
    => sentencesTwice(Ss, Ms, Mn SetItem(N), Dn)
    requires notBool N in Mn
  rule sentencesTwice(.KoreSentences, Ms:KoreModules, Mn, Dn) => declaredTwice(Ms, Mn, Dn)
  rule sentencesTwice(S:KoreSentence Ss:KoreSentences, Ms:KoreModules, Mn, Dn)
    => repeats(sortVarList(S), .Set) orBool nameTwice(declName(S), Ss, Ms, Mn, Dn)
  rule nameTwice(unnamed, Ss:KoreSentences, Ms:KoreModules, Mn, Dn) => sentencesTwice(Ss, Ms, Mn, Dn)
  rule nameTwice(named(F:KoreSymbolId), _, _, _, Dn) => true requires named(F) in Dn
  rule nameTwice(named(F:KoreSymbolId), Ss:KoreSentences, Ms:KoreModules, Mn, Dn)
    => sentencesTwice(Ss, Ms, Mn, Dn SetItem(named(F)))
    requires notBool named(F) in Dn

  // ---------------------------------------------------------------- the structure of a pattern
  //
  // The sorts written at a pattern's head, and its operands; a binder's operand is its body. Each
  // later walk over patterns is written once over these two.

  syntax List ::= sortsHere(KorePattern)   [function, total, symbol(sortsHere)]    // KoreSort items
                | subPatterns(KorePattern) [function, total, symbol(subPatterns)]  // KorePattern items
                | patList(KorePatterns)    [function, total, symbol(patList)]
                | sortList(KoreSorts)      [function, total, symbol(sortList)]
  rule patList(.KorePatterns) => .List
  rule patList(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => ListItem(P) patList(Ps)
  rule sortList(.KoreSorts) => .List
  rule sortList(`kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => ListItem(S) sortList(Ss)

  rule sortsHere(`kore'ElemVar`(_:KoreId, S:KoreSort)) => ListItem(S)
  rule sortsHere(`kore'SetVar`(_:KoreSetVarId, S:KoreSort)) => ListItem(S)
  rule sortsHere(_:KoreString) => .List
  rule sortsHere(`kore'App`(_:KoreSymbolId, Ss:KoreSorts, _:KorePatterns)) => sortList(Ss)
  rule sortsHere(\top { S:KoreSort } ( )) => ListItem(S)
  rule sortsHere(\bottom { S:KoreSort } ( )) => ListItem(S)
  rule sortsHere(\not { S:KoreSort } ( _:KorePattern )) => ListItem(S)
  rule sortsHere(\and { S:KoreSort } ( _:KorePatterns )) => ListItem(S)
  rule sortsHere(\or { S:KoreSort } ( _:KorePatterns )) => ListItem(S)
  rule sortsHere(\implies { S:KoreSort } ( _:KorePattern , _:KorePattern )) => ListItem(S)
  rule sortsHere(\iff { S:KoreSort } ( _:KorePattern , _:KorePattern )) => ListItem(S)
  rule sortsHere(\exists { S:KoreSort } ( `kore'ElemVar`(_:KoreId, T:KoreSort) , _:KorePattern )) => ListItem(S) ListItem(T)
  rule sortsHere(\forall { S:KoreSort } ( `kore'ElemVar`(_:KoreId, T:KoreSort) , _:KorePattern )) => ListItem(S) ListItem(T)
  rule sortsHere(\mu { } ( `kore'SetVar`(_:KoreSetVarId, T:KoreSort) , _:KorePattern )) => ListItem(T)
  rule sortsHere(\nu { } ( `kore'SetVar`(_:KoreSetVarId, T:KoreSort) , _:KorePattern )) => ListItem(T)
  rule sortsHere(\ceil { S1:KoreSort , S2:KoreSort } ( _:KorePattern )) => ListItem(S1) ListItem(S2)
  rule sortsHere(\floor { S1:KoreSort , S2:KoreSort } ( _:KorePattern )) => ListItem(S1) ListItem(S2)
  rule sortsHere(\equals { S1:KoreSort , S2:KoreSort } ( _:KorePattern , _:KorePattern )) => ListItem(S1) ListItem(S2)
  rule sortsHere(\in { S1:KoreSort , S2:KoreSort } ( _:KorePattern , _:KorePattern )) => ListItem(S1) ListItem(S2)
  rule sortsHere(\next { S:KoreSort } ( _:KorePattern )) => ListItem(S)
  rule sortsHere(\rewrites { S:KoreSort } ( _:KorePattern , _:KorePattern )) => ListItem(S)
  rule sortsHere(\dv { S:KoreSort } ( _:KoreString )) => ListItem(S)
  rule sortsHere(\left-assoc { } ( `kore'App`(_:KoreSymbolId, Ss:KoreSorts, _:KorePatterns) )) => sortList(Ss)
  rule sortsHere(\right-assoc { } ( `kore'App`(_:KoreSymbolId, Ss:KoreSorts, _:KorePatterns) )) => sortList(Ss)

  rule subPatterns(`kore'ElemVar`(_:KoreId, _:KoreSort)) => .List
  rule subPatterns(`kore'SetVar`(_:KoreSetVarId, _:KoreSort)) => .List
  rule subPatterns(_:KoreString) => .List
  rule subPatterns(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => patList(Ps)
  rule subPatterns(\top { _:KoreSort } ( )) => .List
  rule subPatterns(\bottom { _:KoreSort } ( )) => .List
  rule subPatterns(\not { _:KoreSort } ( P:KorePattern )) => ListItem(P)
  rule subPatterns(\and { _:KoreSort } ( Ps:KorePatterns )) => patList(Ps)
  rule subPatterns(\or { _:KoreSort } ( Ps:KorePatterns )) => patList(Ps)
  rule subPatterns(\implies { _:KoreSort } ( P:KorePattern , Q:KorePattern )) => ListItem(P) ListItem(Q)
  rule subPatterns(\iff { _:KoreSort } ( P:KorePattern , Q:KorePattern )) => ListItem(P) ListItem(Q)
  rule subPatterns(\exists { _:KoreSort } ( _:KoreElemVar , P:KorePattern )) => ListItem(P)
  rule subPatterns(\forall { _:KoreSort } ( _:KoreElemVar , P:KorePattern )) => ListItem(P)
  rule subPatterns(\mu { } ( _:KoreSetVar , P:KorePattern )) => ListItem(P)
  rule subPatterns(\nu { } ( _:KoreSetVar , P:KorePattern )) => ListItem(P)
  rule subPatterns(\ceil { _:KoreSort , _:KoreSort } ( P:KorePattern )) => ListItem(P)
  rule subPatterns(\floor { _:KoreSort , _:KoreSort } ( P:KorePattern )) => ListItem(P)
  rule subPatterns(\equals { _:KoreSort , _:KoreSort } ( P:KorePattern , Q:KorePattern )) => ListItem(P) ListItem(Q)
  rule subPatterns(\in { _:KoreSort , _:KoreSort } ( P:KorePattern , Q:KorePattern )) => ListItem(P) ListItem(Q)
  rule subPatterns(\next { _:KoreSort } ( P:KorePattern )) => ListItem(P)
  rule subPatterns(\rewrites { _:KoreSort } ( P:KorePattern , Q:KorePattern )) => ListItem(P) ListItem(Q)
  rule subPatterns(\dv { _:KoreSort } ( _:KoreString )) => .List
  rule subPatterns(\left-assoc { } ( `kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns) )) => patList(Ps)
  rule subPatterns(\right-assoc { } ( `kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns) )) => patList(Ps)

  // A variable, a binder of a variable, or neither. A name is an element variable's KoreId or a set
  // variable's KoreSetVarId, so the two kinds never share a name.
  syntax VarAt ::= isVar(KItem, KoreSort)    [symbol(isVar)]
                 | bindsVar(KItem, KoreSort) [symbol(bindsVar)]
                 | "notVar"                  [symbol(notVar)]
  syntax VarAt ::= varAt(KorePattern) [function, total, symbol(varAt)]
  rule varAt(`kore'ElemVar`(X:KoreId, S:KoreSort)) => isVar(X, S)
  rule varAt(`kore'SetVar`(X:KoreSetVarId, S:KoreSort)) => isVar(X, S)
  rule varAt(\exists { _:KoreSort } ( `kore'ElemVar`(X:KoreId, T:KoreSort) , _:KorePattern )) => bindsVar(X, T)
  rule varAt(\forall { _:KoreSort } ( `kore'ElemVar`(X:KoreId, T:KoreSort) , _:KorePattern )) => bindsVar(X, T)
  rule varAt(\mu { } ( `kore'SetVar`(X:KoreSetVarId, T:KoreSort) , _:KorePattern )) => bindsVar(X, T)
  rule varAt(\nu { } ( `kore'SetVar`(X:KoreSetVarId, T:KoreSort) , _:KorePattern )) => bindsVar(X, T)
  rule varAt(_:KorePattern) => notVar [owise]

  // The sorts at which the name X occurs free in P.
  syntax Set ::= freeSorts(KItem, KorePattern)            [function, total, symbol(freeSorts)]
               | freeSortsAt(KItem, VarAt, KorePattern)   [function, total, symbol(freeSortsAt)]
               | freeSortsAll(KItem, List)                [function, total, symbol(freeSortsAll)]
  rule freeSorts(X:KItem, P:KorePattern) => freeSortsAt(X, varAt(P), P)
  rule freeSortsAt(X:KItem, isVar(Y:KItem, S:KoreSort), _) => SetItem(S) requires X ==K Y
  rule freeSortsAt(X:KItem, isVar(Y:KItem, _), _) => .Set requires X =/=K Y
  rule freeSortsAt(X:KItem, bindsVar(Y:KItem, _), _) => .Set requires X ==K Y
  rule freeSortsAt(X:KItem, bindsVar(Y:KItem, _), P:KorePattern) => freeSortsAll(X, subPatterns(P)) requires X =/=K Y
  rule freeSortsAt(X:KItem, notVar, P:KorePattern) => freeSortsAll(X, subPatterns(P))
  rule freeSortsAll(_, .List) => .Set
  rule freeSortsAll(X:KItem, ListItem(P:KorePattern) L) => freeSorts(X, P) |Set freeSortsAll(X, L)

  // The free variables of P, each as its pattern (name and sort); B, the names bound around it.
  syntax Set ::= freeVars(KorePattern, Set)          [function, total, symbol(freeVars)]
               | freeVarsAt(VarAt, KorePattern, Set) [function, total, symbol(freeVarsAt)]
               | freeVarsAll(List, Set)              [function, total, symbol(freeVarsAll)]
  rule freeVars(P:KorePattern, B) => freeVarsAt(varAt(P), P, B)
  rule freeVarsAt(isVar(X:KItem, _), P:KorePattern, B) => SetItem(P) requires notBool X in B
  rule freeVarsAt(isVar(X:KItem, _), _, B) => .Set requires X in B
  rule freeVarsAt(bindsVar(X:KItem, _), P:KorePattern, B) => freeVarsAll(subPatterns(P), B |Set SetItem(X))
  rule freeVarsAt(notVar, P:KorePattern, B) => freeVarsAll(subPatterns(P), B)
  rule freeVarsAll(.List, _) => .Set
  rule freeVarsAll(ListItem(P:KorePattern) L, B) => freeVars(P, B) |Set freeVarsAll(L, B)

  // ---------------------------------------------------------------- 2. variable bindings (kk:t418)
  //
  // Every sort variable a sentence uses appears in its sort variable list (definition condition
  // 1a): in a symbol or alias sentence's argument and result sorts, in an alias's two sides, in an
  // axiom's or a claim's pattern. A sort variable is a sort written as a bare name. Attributes are
  // not read. In a binder, \exists, \forall, \mu or \nu, each free occurrence of the bound name in
  // the body is at the bound variable's sort (pattern condition 5); an occurrence under another
  // binder of the same name is not free there. Condition 5 is on a binder: two occurrences X:A and
  // X:B that no binder of X encloses are two variables and fail nothing (kk:t418 (3)).

  syntax Bool ::= bindingsFail(KoreModules)       [function, total, symbol(bindingsFail)]
                | sentencesBindFail(KoreSentences) [function, total, symbol(sentencesBindFail)]
                | sentenceBindFails(KoreSentence)  [function, total, symbol(sentenceBindFails)]
  rule bindingsFail(.KoreModules) => false
  rule bindingsFail(`kore'Module`(_:KoreId, Ss:KoreSentences, _:KoreAttrs) Ms:KoreModules)
    => sentencesBindFail(Ss) orBool bindingsFail(Ms)
  rule sentencesBindFail(.KoreSentences) => false
  rule sentencesBindFail(S:KoreSentence Ss:KoreSentences) => sentenceBindFails(S) orBool sentencesBindFail(Ss)

  rule sentenceBindFails(symbol `kore'Head`(_:KoreSymbolId, Vs:KoreSortVars) ( As:KoreSorts ) : R:KoreSort _:KoreAttrs)
    => notBool sortVarsIn(sortList(As) ListItem(R)) <=Set varSet(Vs)
  rule sentenceBindFails(hooked-symbol `kore'Head`(_:KoreSymbolId, Vs:KoreSortVars) ( As:KoreSorts ) : R:KoreSort _:KoreAttrs)
    => notBool sortVarsIn(sortList(As) ListItem(R)) <=Set varSet(Vs)
  rule sentenceBindFails(alias `kore'Head`(_:KoreSymbolId, Vs:KoreSortVars) ( As:KoreSorts ) : R:KoreSort where L:KoreApp := P:KorePattern _:KoreAttrs)
    => notBool (sortVarsIn(sortList(As) ListItem(R)) |Set patSortVars(L) |Set patSortVars(P)) <=Set varSet(Vs)
       orBool notBool bindersAgree(P)
  rule sentenceBindFails(axiom { Vs:KoreSortVars } P:KorePattern _:KoreAttrs)
    => notBool patSortVars(P) <=Set varSet(Vs) orBool notBool bindersAgree(P)
  rule sentenceBindFails(`kore'Claim`(Vs:KoreSortVars, P:KorePattern, _:KoreAttrs))
    => notBool patSortVars(P) <=Set varSet(Vs) orBool notBool bindersAgree(P)
  rule sentenceBindFails(_:KoreSentence) => false [owise]

  syntax Set ::= varSet(KoreSortVars)       [function, total, symbol(varSet)]
               | sortVarsIn(List)           [function, total, symbol(sortVarsIn)]   // a List of KoreSort
               | sortVarsOf(KoreSort)       [function, total, symbol(sortVarsOf)]
               | patSortVars(KorePattern)   [function, total, symbol(patSortVars)]
               | patsSortVars(List)         [function, total, symbol(patsSortVars)]
  rule varSet(.KoreSortVars) => .Set
  rule varSet(`kore'SortVars`(V:KoreId, Vs:KoreSortVars)) => SetItem(V) |Set varSet(Vs)
  rule sortVarsIn(.List) => .Set
  rule sortVarsIn(ListItem(S:KoreSort) L) => sortVarsOf(S) |Set sortVarsIn(L)
  rule sortVarsOf(V:KoreId) => SetItem(V)
  rule sortVarsOf(`kore'Sort'App`(_:KoreId, Ss:KoreSorts)) => sortVarsIn(sortList(Ss))
  rule patSortVars(P:KorePattern) => sortVarsIn(sortsHere(P)) |Set patsSortVars(subPatterns(P))
  rule patsSortVars(.List) => .Set
  rule patsSortVars(ListItem(P:KorePattern) L) => patSortVars(P) |Set patsSortVars(L)

  syntax Bool ::= bindersAgree(KorePattern)           [function, total, symbol(bindersAgree)]
                | bindersAgreeAt(VarAt, KorePattern)  [function, total, symbol(bindersAgreeAt)]
                | allBindersAgree(List)               [function, total, symbol(allBindersAgree)]
  rule bindersAgree(P:KorePattern) => bindersAgreeAt(varAt(P), P)
  rule bindersAgreeAt(bindsVar(X:KItem, T:KoreSort), P:KorePattern)
    => freeSortsAll(X, subPatterns(P)) <=Set SetItem(T) andBool allBindersAgree(subPatterns(P))
  rule bindersAgreeAt(_, P:KorePattern) => allBindersAgree(subPatterns(P)) [owise]
  rule allBindersAgree(.List) => true
  rule allBindersAgree(ListItem(P:KorePattern) L) => bindersAgree(P) andBool allBindersAgree(L)

  // ---------------------------------------------------------------- 3. imports (kk:t415)
  //
  // Each import names a module that appears earlier in the text (kore-syntax.md:317): one the text
  // does not hold, one after the importing module, and the importing module itself fail. Each
  // import comes before every other sentence of its module (:318); "non-import declarations" are
  // the other sentences, a sentence being a single declaration (:241).

  // the module names earlier in the text
  syntax Bool ::= importsMisordered(KoreModules, Set)        [function, total, symbol(importsMisordered)]
                | importsMisplaced(KoreSentences, Set, Bool) [function, total, symbol(importsMisplaced)]  // whether another sentence came before
  rule importsMisordered(.KoreModules, _) => false
  rule importsMisordered(`kore'Module`(N:KoreId, Ss:KoreSentences, _:KoreAttrs) Ms:KoreModules, E)
    => importsMisplaced(Ss, E, false) orBool importsMisordered(Ms, E |Set SetItem(N))
  rule importsMisplaced(.KoreSentences, _, _) => false
  rule importsMisplaced(import N:KoreId _:KoreAttrs Ss:KoreSentences, E, D:Bool)
    => D orBool notBool N in E orBool importsMisplaced(Ss, E, D)
  rule importsMisplaced(_:KoreSentence Ss:KoreSentences, E, _) => importsMisplaced(Ss, E, true) [owise]

  // ---------------------------------------------------------------- module scope
  //
  // A module's scope is the module and, transitively, each module it imports (a declaration is in
  // scope in a module if it appears there or is in scope in a module it imports,
  // kore-syntax.md:320). Each module is read once, however many paths import it. Once the imports
  // are in order (3) every import names a module of the text and none is missing; a name no module
  // has is still recorded in <missing>, which is then $MODULE alone.

  syntax ModEntry ::= mod(KoreSentences) [symbol(mod)]

  syntax Map ::= modulesOf(KoreModules) [function, total, symbol(modulesOf)]
  rule modulesOf(.KoreModules) => .Map
  rule modulesOf(`kore'Module`(N:KoreId, Ss:KoreSentences, _:KoreAttrs) Ms:KoreModules)
    => modulesOf(Ms)[N <- mod(Ss)]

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
  rule visitEntry(Ms, Q, mod(Ss), scope(V, X, C, L))
    => visit(Ms, Q importsOf(Ss), scope(V, X, C, L sentenceList(Ss)))

  syntax List ::= importsOf(KoreSentences)    [function, total, symbol(importsOf)]
                | sentenceList(KoreSentences) [function, total, symbol(sentenceList)]
                | patternsOf(KoreSentences)   [function, total, symbol(patternsOf)]
  rule importsOf(.KoreSentences) => .List
  rule importsOf(import N:KoreId _:KoreAttrs Ss:KoreSentences) => ListItem(N) importsOf(Ss)
  rule importsOf(_:KoreSentence Ss:KoreSentences) => importsOf(Ss) [owise]
  rule sentenceList(.KoreSentences) => .List
  rule sentenceList(S:KoreSentence Ss:KoreSentences) => ListItem(S) sentenceList(Ss)
  // The patterns of a module's own sentences: each axiom's and claim's, and each alias's right
  // side (kore-syntax.md:313, "the pattern is valid"). An alias's left side is condition 4's (7).
  rule patternsOf(.KoreSentences) => .List
  rule patternsOf(axiom { _:KoreSortVars } P:KorePattern _:KoreAttrs Ss:KoreSentences)
    => ListItem(P) patternsOf(Ss)
  rule patternsOf(`kore'Claim`(_:KoreSortVars, P:KorePattern, _:KoreAttrs) Ss:KoreSentences)
    => ListItem(P) patternsOf(Ss)
  rule patternsOf(alias _:KoreHead ( _:KoreSorts ) : _:KoreSort where _:KoreApp := P:KorePattern _:KoreAttrs Ss:KoreSentences)
    => ListItem(P) patternsOf(Ss)
  rule patternsOf(_:KoreSentence Ss:KoreSentences) => patternsOf(Ss) [owise]

  // ---------------------------------------------------------------- signature by name
  //
  // Sorts, and symbols and aliases, in scope, in Maps keyed by the name's token. A hooked-sort and
  // a hooked-symbol are declarations like the others, marked hooked. Every name has one
  // declaration in the text: a text that declares one twice is refused before a scope is read (1).

  syntax SortDecl ::= srt(KoreSortVars, Bool)                      [symbol(srt)]  // parameters, hooked
  syntax SymDecl  ::= sym(KoreSortVars, KoreSorts, KoreSort, Bool) [symbol(sym)]  // parameters, arguments, result, hooked
                    | ali(KoreSortVars, KoreSorts, KoreSort)       [symbol(ali)]  // an alias: parameters, arguments, result

  syntax Int ::= varCount(KoreSortVars) [function, total, symbol(varCount)]
               | sortCount(KoreSorts)   [function, total, symbol(sortCount)]
               | arityOf(SortDecl)      [function, total, symbol(arityOf)]
  rule varCount(.KoreSortVars) => 0
  rule varCount(`kore'SortVars`(_:KoreId, Vs:KoreSortVars)) => 1 +Int varCount(Vs)
  rule sortCount(.KoreSorts) => 0
  rule sortCount(`kore'Sorts`(_:KoreSort, Ss:KoreSorts)) => 1 +Int sortCount(Ss)
  rule arityOf(srt(Vs:KoreSortVars, _)) => varCount(Vs)

  // sorts, symbols, axioms, the verdict on the sentence kinds
  syntax Sig ::= sig(Map, Map, List, Check) [symbol(sig)]

  syntax Sig ::= readSentences(List, Sig)        [function, symbol(readSentences)]  // a List of KoreSentence
               | readSentence(KoreSentence, Sig) [function, total, symbol(readSentence)]
  rule readSentences(.List, G) => G
  rule readSentences(ListItem(S:KoreSentence) L, G) => readSentences(L, readSentence(S, G))

  rule readSentence(import _:KoreId _:KoreAttrs, G) => G   // read by the scope
  rule readSentence(sort N:KoreId { Vs:KoreSortVars } _:KoreAttrs, sig(So, Sy, Ax, C))
    => sig(So[N <- srt(Vs, false)], Sy, Ax, C)
  rule readSentence(hooked-sort N:KoreId { Vs:KoreSortVars } _:KoreAttrs, sig(So, Sy, Ax, C))
    => sig(So[N <- srt(Vs, true)], Sy, Ax, C)
  rule readSentence(symbol `kore'Head`(F:KoreSymbolId, Vs:KoreSortVars) ( As:KoreSorts ) : R:KoreSort _:KoreAttrs,
                    sig(So, Sy, Ax, C))
    => sig(So, Sy[F <- sym(Vs, As, R, false)], Ax, C)
  rule readSentence(hooked-symbol `kore'Head`(F:KoreSymbolId, Vs:KoreSortVars) ( As:KoreSorts ) : R:KoreSort _:KoreAttrs,
                    sig(So, Sy, Ax, C))
    => sig(So, Sy[F <- sym(Vs, As, R, true)], Ax, C)
  rule readSentence(alias `kore'Head`(F:KoreSymbolId, Vs:KoreSortVars) ( As:KoreSorts ) : R:KoreSort where _:KoreApp := _:KorePattern _:KoreAttrs,
                    sig(So, Sy, Ax, C))
    => sig(So, Sy[F <- ali(Vs, As, R)], Ax, C &&C partial(ticketSlice2()))
  rule readSentence(axiom { Vs:KoreSortVars } P:KorePattern As:KoreAttrs, sig(So, Sy, Ax, C))
    => sig(So, Sy, Ax ListItem(axiom { Vs } P As), C)
  rule readSentence(`kore'Claim`(_:KoreSortVars, _:KorePattern, _:KoreAttrs), sig(So, Sy, Ax, C))
    => sig(So, Sy, Ax, C &&C partial(ticketSlice2()))

  // ---------------------------------------------------------------- 4. declarations in scope (kk:t416)
  //
  // In a symbol or alias sentence, hooked or not, the argument and result sorts have declarations
  // in scope (kore-syntax.md:308): each sort the sorts hold, at any depth, is an instance of a sort
  // declaration in the module's scope, at as many sorts as the declaration has parameters. A sort
  // variable has no declaration and is not looked up (kk:t416, and kk:t413-inj-no-subsort-pair
  // reason (1)).

  syntax Bool ::= declsUndeclared(Map, KoreSentences) [function, total, symbol(declsUndeclared)]
                | sortsUndeclared(Map, KoreSorts)     [function, total, symbol(sortsUndeclared)]
                | sortUndeclared(Map, KoreSort)       [function, total, symbol(sortUndeclared)]
  rule declsUndeclared(_, .KoreSentences) => false
  rule declsUndeclared(So, symbol _:KoreHead ( As:KoreSorts ) : R:KoreSort _:KoreAttrs Ss:KoreSentences)
    => sortsUndeclared(So, As) orBool sortUndeclared(So, R) orBool declsUndeclared(So, Ss)
  rule declsUndeclared(So, hooked-symbol _:KoreHead ( As:KoreSorts ) : R:KoreSort _:KoreAttrs Ss:KoreSentences)
    => sortsUndeclared(So, As) orBool sortUndeclared(So, R) orBool declsUndeclared(So, Ss)
  rule declsUndeclared(So, alias _:KoreHead ( As:KoreSorts ) : R:KoreSort where _:KoreApp := _:KorePattern _:KoreAttrs Ss:KoreSentences)
    => sortsUndeclared(So, As) orBool sortUndeclared(So, R) orBool declsUndeclared(So, Ss)
  rule declsUndeclared(So, _:KoreSentence Ss:KoreSentences) => declsUndeclared(So, Ss) [owise]
  rule sortsUndeclared(_, .KoreSorts) => false
  rule sortsUndeclared(So, `kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => sortUndeclared(So, S) orBool sortsUndeclared(So, Ss)
  rule sortUndeclared(_, _:KoreId) => false
  rule sortUndeclared(So, `kore'Sort'App`(N:KoreId, _:KoreSorts)) => true requires notBool N in_keys(So)
  rule sortUndeclared(So, `kore'Sort'App`(N:KoreId, Ss:KoreSorts))
    => arityOf({So[N]}:>SortDecl) =/=Int sortCount(Ss) orBool sortsUndeclared(So, Ss)
    requires N in_keys(So)

  // ---------------------------------------------------------------- every module in its own scope
  //
  // The text is valid only if every module is, each read in its own scope: its sentences and those
  // in scope through its imports (kore-syntax.md:320), whether or not $MODULE imports it. A module's
  // own patterns are checked against its own scope; a pattern of an imported module is checked in
  // that module's scope, where it is written, not in the importer's. modCheck(B, C, A): B, whether
  // a symbol or alias sentence of the module fails 2b (4); C, the verdict on the module's patterns
  // (5, 6) and on the sentence kinds in its scope; A, whether an alias sentence of the module fails
  // condition 4 (7).

  syntax ModCheck ::= modCheck(Bool, Check, Bool) [symbol(modCheck)]
  syntax ModCheck ::= checkModules(Map, KoreModules)       [function, total, symbol(checkModules)]
                    | checkModule(KoreSentences, Scope)    [function, total, symbol(checkModule)]
                    | checkModuleSig(KoreSentences, Sig)   [function, total, symbol(checkModuleSig)]
                    | andMod(ModCheck, ModCheck)           [function, total, symbol(andMod)]
  rule checkModules(_, .KoreModules) => modCheck(false, pass, false)
  rule checkModules(Mm, `kore'Module`(N:KoreId, Ss:KoreSentences, _:KoreAttrs) Ms:KoreModules)
    => andMod(checkModule(Ss, visit(Mm, importsOf(Ss), scope(SetItem(N), .Set, pass, sentenceList(Ss)))),
              checkModules(Mm, Ms))
  rule checkModule(Ss:KoreSentences, scope(_, _, C, L)) => checkModuleSig(Ss, readSentences(L, sig(.Map, .Map, .List, C)))
  rule checkModuleSig(Ss:KoreSentences, sig(So, Sy, _, C))
    => modCheck(declsUndeclared(So, Ss), C &&C checkPatterns(names(So, Sy), patternsOf(Ss)), aliasesFail(names(So, Sy), Ss))
  rule andMod(modCheck(B1, C1, A1), modCheck(B2, C2, A2)) => modCheck(B1 orBool B2, C1 &&C C2, A1 orBool A2)

  // ---------------------------------------------------------------- 7. alias sentences (kk:t419)
  //
  // In an alias sentence alias g{Vs}(A1, ..., An) : R where g{..}(X1, ..., Xm) := P (kore-syntax.md:310-314):
  //   4a  the Xi are variables, of distinct names;
  //   4b  m is n, and each Xi is of the sort Ai;
  //   4c  P is of sort R (that P is a valid pattern is 5 and 6);
  //   4d  every variable free in P, by name and sort, is one of the Xi.
  // An element and a set variable are both variables. Where P's sort is not read (\mu, \nu, a
  // string, sugar), 4c is not decided; the alias is not read in slice 1 either.

  syntax Bool ::= aliasesFail(Names, KoreSentences)     [function, total, symbol(aliasesFail)]
                | aliasFails(Names, KoreSentence)        [function, total, symbol(aliasFails)]
                | lhsVars(List, List, Set)               [function, total, symbol(lhsVars)]  // the Xi, the Ai, the names so far
                | lhsVarAt(VarAt, KoreSort, Set, List, List) [function, total, symbol(lhsVarAt)]
                | resultIs(SortOf, KoreSort)             [function, total, symbol(resultIs)]
  rule aliasesFail(_, .KoreSentences) => false
  rule aliasesFail(Ns, S:KoreSentence Ss:KoreSentences) => aliasFails(Ns, S) orBool aliasesFail(Ns, Ss)
  rule aliasFails(Ns, alias _:KoreHead ( As:KoreSorts ) : R:KoreSort where `kore'App`(_:KoreSymbolId, _:KoreSorts, Xs:KorePatterns) := P:KorePattern _:KoreAttrs)
    => notBool lhsVars(patList(Xs), sortList(As), .Set)                 // 4a, 4b
       orBool notBool resultIs(sortOf(Ns, P), R)                        // 4c
       orBool notBool freeVars(P, .Set) <=Set patSet(Xs)                // 4d
  rule aliasFails(_, _:KoreSentence) => false [owise]

  syntax Set ::= patSet(KorePatterns) [function, total, symbol(patSet)]
  rule patSet(.KorePatterns) => .Set
  rule patSet(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => SetItem(P) |Set patSet(Ps)
  rule lhsVars(.List, .List, _) => true
  rule lhsVars(ListItem(X:KorePattern) Xs, ListItem(A:KoreSort) As, Seen) => lhsVarAt(varAt(X), A, Seen, Xs, As)
  rule lhsVars(.List, ListItem(_) _, _) => false
  rule lhsVars(ListItem(_) _, .List, _) => false
  rule lhsVarAt(isVar(N:KItem, S:KoreSort), A:KoreSort, Seen, Xs, As)
    => S ==K A andBool notBool N in Seen andBool lhsVars(Xs, As, Seen |Set SetItem(N))
  rule lhsVarAt(_, _, _, _, _) => false [owise]
  rule resultIs(sorted(S:KoreSort, _), R:KoreSort) => S ==K R
  rule resultIs(unsorted(_), _) => true

  // ---------------------------------------------------------------- sort parameters
  //
  // An application f{S1, ..., Sn}(..) of f{V1, ..., Vn}(A1, ..., Am) : R is at the instance of the
  // declaration where each Vi is Si: its argument sorts are the Aj and its sort is R, each with
  // every Vi replaced by Si at once (kk:t413-inj-no-subsort-pair, reason (2)). The replacement is
  // made once, in the declaration's sorts only: a sort variable of the axiom (axiom{R}) stays free
  // and is never replaced, even where it has the name of a declaration's parameter. A
  // declaration's parameters are distinct: a text that repeats one is refused first (1).

  syntax Inst ::= theta(Map)      [symbol(theta)]
                | "paramCount"    [symbol(paramCount)]     // another number of sort parameters

  syntax Inst ::= instOf(KoreSortVars, KoreSorts, Map) [function, total, symbol(instOf)]
  rule instOf(.KoreSortVars, .KoreSorts, Th) => theta(Th)
  rule instOf(`kore'SortVars`(V:KoreId, Vs:KoreSortVars), `kore'Sorts`(S:KoreSort, Ss:KoreSorts), Th)
    => instOf(Vs, Ss, Th[V <- S])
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

  // ---------------------------------------------------------------- 5, 6. validity of a pattern (kk:t417, kk:t412)
  //
  // The conditions of a valid KORE pattern (kore-syntax.md:323-330), in its module's scope:
  //   3   a symbol or alias applied, and a sort named, has a declaration in scope
  //       (kk:t417-undeclared-use): undeclared;
  //   1a  an application has as many sort parameters as its symbol's or alias's declaration;
  //   1b  it has as many arguments as the declaration, each of the declared argument sort at the
  //       application's sort parameters (the number and the sorts are two tests below);
  //   2   a sort named has as many sort parameters as its declaration;
  //   4   an operand of a connective is of the connective's argument sort parameter: the one sort
  //       parameter of \not, \and, \or, \implies, \iff, \exists, \forall, \next and \rewrites,
  //       which is also the connective's sort; the first of the two of \ceil, \floor, \equals and
  //       \in, whose second is the sort of the pattern.
  // 1a, 1b, 2 and 4 are kk:t412-ill-sorted-application's: ill. Condition 5 is checked with the
  // bindings (2). The sort of an application is its declaration's result sort at its sort
  // parameters; of a variable, its written sort; of \top, \bottom and \dv, their sort parameter. A
  // pattern whose sort this definition does not read is unsorted, and an operand that is unsorted
  // is compared with nothing. The parts of a failing pattern are still checked, so that an
  // undeclared name inside an ill pattern is found. A sort variable is not looked up. An alias
  // applied is checked as a symbol is, and is not read in slice 1 (KK-WAVE0-S2).
  //
  // sortOf(Ns, P) is sorted(S, C): P is of sort S, and C is the verdict on its parts; or
  // unsorted(C): P's sort is not read, C failing or partial. Ns holds the sorts and the symbols
  // and aliases in scope.

  syntax Names ::= names(Map, Map) [symbol(names)]  // sorts, symbols

  syntax SortOf ::= sorted(KoreSort, Check) [symbol(sorted)]
                  | unsorted(Check)         [symbol(unsorted)]

  syntax SortOf ::= sortOf(Names, KorePattern)                              [function, total, symbol(sortOf)]
                  | appSort(Names, KoreSymbolId, KoreSorts, KorePatterns)   [function, total, symbol(appSort)]
                  | declSort(Names, SymDecl, KoreSorts, KorePatterns)       [function, total, symbol(declSort)]
                  | instSort(Names, Inst, KoreSorts, KoreSort, KorePatterns) [function, total, symbol(instSort)]
                  | withCheck(SortOf, Check)                                [function, total, symbol(withCheck)]  // C added to the parts' verdict
  rule withCheck(sorted(S:KoreSort, C), D) => sorted(S, C &&C D)
  rule withCheck(unsorted(C), D) => unsorted(C &&C D)

  syntax Check ::= checkAt(Names, KorePattern, KoreSort)         [function, total, symbol(checkAt)]     // P at the sort E an operand must have
                 | checkAllAt(Names, KorePatterns, KoreSort)     [function, total, symbol(checkAllAt)]
                 | checkSorted(SortOf, KoreSort)                 [function, total, symbol(checkSorted)]
                 | checkAny(Names, KorePattern)                  [function, total, symbol(checkAny)]    // P's parts, at no sort
                 | checkAll(Names, KorePatterns)                 [function, total, symbol(checkAll)]
                 | partsOf(SortOf)                               [function, total, symbol(partsOf)]
                 | argCount(KoreSorts, KorePatterns)             [function, total, symbol(argCount)]    // 1b, the number
                 | argSorts(Names, Map, KoreSorts, KorePatterns) [function, total, symbol(argSorts)]    // 1b, the sorts
                 | sortKnown(Names, KoreSort)                    [function, total, symbol(sortKnown)]   // conditions 3 and 2, a sort
                 | sortsKnown(Names, KoreSorts)                  [function, total, symbol(sortsKnown)]
                 | checkPatterns(Names, List)                    [function, total, symbol(checkPatterns)]  // a List of KorePattern

  rule checkPatterns(_, .List) => pass
  rule checkPatterns(Ns, ListItem(P:KorePattern) L) => checkAny(Ns, P) &&C checkPatterns(Ns, L)

  rule sortKnown(_, _:KoreId) => pass
  rule sortKnown(names(So, Sy), `kore'Sort'App`(N:KoreId, Ss:KoreSorts)) => sortsKnown(names(So, Sy), Ss)
    requires N in_keys(So) andBool arityOf({So[N]}:>SortDecl) ==Int sortCount(Ss)
  rule sortKnown(names(So, Sy), `kore'Sort'App`(N:KoreId, Ss:KoreSorts)) => ill &&C sortsKnown(names(So, Sy), Ss)  // 2
    requires N in_keys(So) andBool arityOf({So[N]}:>SortDecl) =/=Int sortCount(Ss)
  rule sortKnown(names(So, Sy), `kore'Sort'App`(N:KoreId, Ss:KoreSorts)) => undeclared &&C sortsKnown(names(So, Sy), Ss)  // 3
    requires notBool N in_keys(So)
  rule sortsKnown(_, .KoreSorts) => pass
  rule sortsKnown(Ns, `kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => sortKnown(Ns, S) &&C sortsKnown(Ns, Ss)

  rule checkAt(Ns, P, E:KoreSort) => checkSorted(sortOf(Ns, P), E)
  rule checkSorted(sorted(S:KoreSort, C), E:KoreSort) => C   requires S ==K E
  rule checkSorted(sorted(S:KoreSort, C), E:KoreSort) => ill &&C C requires S =/=K E
  rule checkSorted(unsorted(C), _) => C
  rule checkAllAt(_, .KorePatterns, _) => pass
  rule checkAllAt(Ns, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), E:KoreSort)
    => checkAt(Ns, P, E) &&C checkAllAt(Ns, Ps, E)

  rule checkAny(Ns, P) => partsOf(sortOf(Ns, P))
  rule partsOf(sorted(_, C)) => C
  rule partsOf(unsorted(C)) => C
  rule checkAll(_, .KorePatterns) => pass
  rule checkAll(Ns, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => checkAny(Ns, P) &&C checkAll(Ns, Ps)

  // Variables.
  rule sortOf(Ns, `kore'ElemVar`(_:KoreId, S:KoreSort)) => sorted(S, sortKnown(Ns, S))
  rule sortOf(Ns, `kore'SetVar`(_:KoreSetVarId, S:KoreSort)) => sorted(S, sortKnown(Ns, S))
  // A string literal as a pattern (kore-syntax.md:166): its sort is not read.
  rule sortOf(_, _:KoreString) => unsorted(partial(ticketSlice2()))

  // Applications: 1a, then 1b.
  rule sortOf(Ns, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => appSort(Ns, F, Ss, Ps)
  rule appSort(names(So, Sy), F:KoreSymbolId, Ss:KoreSorts, Ps)
    => withCheck(declSort(names(So, Sy), {Sy[F]}:>SymDecl, Ss, Ps), sortsKnown(names(So, Sy), Ss))
    requires F in_keys(Sy)
  rule appSort(names(So, Sy), F:KoreSymbolId, Ss:KoreSorts, Ps)
    => unsorted(undeclared &&C sortsKnown(names(So, Sy), Ss) &&C checkAll(names(So, Sy), Ps))  // 3
    requires notBool F in_keys(Sy)
  rule declSort(Ns, sym(Vs:KoreSortVars, As:KoreSorts, R:KoreSort, _), Ss:KoreSorts, Ps)
    => instSort(Ns, instOf(Vs, Ss, .Map), As, R, Ps)
  rule declSort(Ns, ali(Vs:KoreSortVars, As:KoreSorts, R:KoreSort), Ss:KoreSorts, Ps)
    => withCheck(instSort(Ns, instOf(Vs, Ss, .Map), As, R, Ps), partial(ticketSlice2()))
  rule instSort(Ns, paramCount, _, _, Ps) => unsorted(ill &&C checkAll(Ns, Ps))              // 1a
  rule instSort(Ns, theta(Th), As:KoreSorts, R:KoreSort, Ps)
    => sorted(substSort(Th, R), argCount(As, Ps) &&C argSorts(Ns, Th, As, Ps))

  rule argCount(.KoreSorts, .KorePatterns) => pass
  rule argCount(`kore'Sorts`(_:KoreSort, As:KoreSorts), `kore'Patterns`(_:KorePattern, Ps:KorePatterns))
    => argCount(As, Ps)
  rule argCount(.KoreSorts, `kore'Patterns`(_:KorePattern, _:KorePatterns)) => ill          // 1b, number
  rule argCount(`kore'Sorts`(_:KoreSort, _:KoreSorts), .KorePatterns) => ill                // 1b, number

  // The arguments the declaration and the application both have, each at its declared sort; an
  // argument beyond the declared number is read at no sort (the number is argCount's).
  rule argSorts(_, _, .KoreSorts, .KorePatterns) => pass
  rule argSorts(Ns, Th, `kore'Sorts`(A:KoreSort, As:KoreSorts), `kore'Patterns`(P:KorePattern, Ps:KorePatterns))
    => checkAt(Ns, P, substSort(Th, A)) &&C argSorts(Ns, Th, As, Ps)                      // 1b, sort
  rule argSorts(Ns, _, .KoreSorts, `kore'Patterns`(P:KorePattern, Ps:KorePatterns))
    => checkAll(Ns, `kore'Patterns`(P, Ps))
  rule argSorts(_, _, `kore'Sorts`(_:KoreSort, _:KoreSorts), .KorePatterns) => pass

  // Connectives: condition 4.
  rule sortOf(Ns, \top { S:KoreSort } ( ))    => sorted(S, sortKnown(Ns, S))
  rule sortOf(Ns, \bottom { S:KoreSort } ( )) => sorted(S, sortKnown(Ns, S))
  rule sortOf(Ns, \not { S:KoreSort } ( P:KorePattern )) => sorted(S, sortKnown(Ns, S) &&C checkAt(Ns, P, S))
  rule sortOf(Ns, \and { S:KoreSort } ( Ps:KorePatterns )) => sorted(S, sortKnown(Ns, S) &&C checkAllAt(Ns, Ps, S))
  rule sortOf(Ns, \or { S:KoreSort } ( Ps:KorePatterns ))  => sorted(S, sortKnown(Ns, S) &&C checkAllAt(Ns, Ps, S))
  rule sortOf(Ns, \implies { S:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => sorted(S, sortKnown(Ns, S) &&C checkAt(Ns, P, S) &&C checkAt(Ns, Q, S))
  rule sortOf(Ns, \iff { S:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => sorted(S, sortKnown(Ns, S) &&C checkAt(Ns, P, S) &&C checkAt(Ns, Q, S))
  // Quantifiers: the bound variable's sort is not compared with its occurrences (condition 5 has
  // no ruling); it is looked up like any sort named.
  rule sortOf(Ns, \exists { S:KoreSort } ( `kore'ElemVar`(_:KoreId, T:KoreSort) , P:KorePattern ))
    => sorted(S, sortKnown(Ns, S) &&C sortKnown(Ns, T) &&C checkAt(Ns, P, S))
  rule sortOf(Ns, \forall { S:KoreSort } ( `kore'ElemVar`(_:KoreId, T:KoreSort) , P:KorePattern ))
    => sorted(S, sortKnown(Ns, S) &&C sortKnown(Ns, T) &&C checkAt(Ns, P, S))
  // Fixpoints: not read in slice 1; their parts are still checked.
  rule sortOf(Ns, \mu { } ( _:KoreSetVar , P:KorePattern ))
    => unsorted(partial(ticketSlice2()) &&C checkAny(Ns, P))
  rule sortOf(Ns, \nu { } ( _:KoreSetVar , P:KorePattern ))
    => unsorted(partial(ticketSlice2()) &&C checkAny(Ns, P))
  // Predicates: the operand at the first sort parameter, the pattern at the second.
  rule sortOf(Ns, \ceil { S1:KoreSort , S2:KoreSort } ( P:KorePattern ))
    => sorted(S2, sortKnown(Ns, S1) &&C sortKnown(Ns, S2) &&C checkAt(Ns, P, S1))
  rule sortOf(Ns, \floor { S1:KoreSort , S2:KoreSort } ( P:KorePattern ))
    => sorted(S2, sortKnown(Ns, S1) &&C sortKnown(Ns, S2) &&C checkAt(Ns, P, S1))
  rule sortOf(Ns, \equals { S1:KoreSort , S2:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => sorted(S2, sortKnown(Ns, S1) &&C sortKnown(Ns, S2) &&C checkAt(Ns, P, S1) &&C checkAt(Ns, Q, S1))
  rule sortOf(Ns, \in { S1:KoreSort , S2:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => sorted(S2, sortKnown(Ns, S1) &&C sortKnown(Ns, S2) &&C checkAt(Ns, P, S1) &&C checkAt(Ns, Q, S1))
  // Rewriting.
  rule sortOf(Ns, \next { S:KoreSort } ( P:KorePattern )) => sorted(S, sortKnown(Ns, S) &&C checkAt(Ns, P, S))
  rule sortOf(Ns, \rewrites { S:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => sorted(S, sortKnown(Ns, S) &&C checkAt(Ns, P, S) &&C checkAt(Ns, Q, S))
  // Domain values.
  rule sortOf(Ns, \dv { S:KoreSort } ( _:KoreString )) => sorted(S, sortKnown(Ns, S))
  // Syntactic sugar: not read in slice 1. The chain's application is no application of its symbol
  // at its own arity, so only its arguments are checked.
  rule sortOf(Ns, \left-assoc { } ( `kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns) ))
    => unsorted(partial(ticketSlice2()) &&C checkAll(Ns, Ps))
  rule sortOf(Ns, \right-assoc { } ( `kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns) ))
    => unsorted(partial(ticketSlice2()) &&C checkAll(Ns, Ps))

  // A sentence's patterns are checked each at no sort (checkPatterns). Attributes are not
  // patterns of the theory and are not checked: an attribute's symbol has no declaration
  // (sortInjection{}() in kk:t413).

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

  // ---------------------------------------------------------------- the theory of $MODULE
  //
  // Reached only when the text meets every validity condition (1 to 7); Cm is pass or partial, the
  // verdict on every module's patterns and on the sentence kinds in each module's scope. $MODULE's
  // scope gives the signature and the axioms of the theory read; a $MODULE no module has is
  // partial(KK-WAVE0-L2), with its name in <missing>.

  syntax KItem ::= read(Scope, Check)  [symbol(read)]
                 | judge(Sig, Check)   [symbol(judge)]
                 | verdict(Check, List) [symbol(verdict)]

  rule <k> read(scope(_, X, C, L), Cm) => judge(readSentences(L, sig(.Map, .Map, .List, C)), Cm) </k>
       <missing> _ => X </missing>

  rule <k> judge(sig(So, Sy, Ax, C), Cm) => verdict(C &&C Cm, Ax) </k>
       <sorts> _ => So </sorts>
       <symbols> _ => Sy </symbols>

  rule <k> verdict(partial(T), _) => .K </k>
       <answer> _ => unsupported(T) </answer>
  // A valid text: its axioms by kind, and the step, lane L3's.
  rule <k> verdict(pass, Ax) => .K </k>
       <rules> _ => rulesOf(Ax) </rules>
       <stated> _ => statedOf(Ax) </stated>
       <answer> _ => unsupported(ticketStep()) </answer>

endmodule
