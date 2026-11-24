// kore.k: KORE in K, read natively. Module KORE-NATIVE, over KORE's grammar (kore-syntax.k).
//
// The program is the real KORE text of a case, with no encoder. Three inputs:
//   $DEF    the text, a KoreDefinition;
//   $PGM    the start pattern, a KorePattern;
//   $MODULE the name of the module whose theory is read, a KoreId.
//
// This is the reader (WAVE0-PLAN lanes L2 and L2b): the validity of the whole text, every module
// in its own scope, as far as the catalogue rules it; the theory of $MODULE, its module scope and
// its signature by name; and the kinds of its axioms. Then the step (lane L3): the final
// configurations from $PGM under that theory ("the step", below).
//
// The answer cell holds one of
//   done(Fs)        the final configurations from the start, a Set of KorePattern;
//   open(Id)        a named silence: the catalogue entry Id leaves the point open;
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

  syntax Answer ::= done(Set)           [symbol(done)]
                  | open(String)        [symbol(open)]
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
      <attrs> .Map </attrs>      // symbol name |-> its attributes, a List of KoreApp
      <answer> .K </answer>
    </kore>

  // The ends a run of this definition has, by class (kink's declared ends, FLOW.toml [[end]]).
  // A run ends where the answer cell holds an answer: done(_) and open(_) finish (an open answer is
  // a named silence of the catalogue, no refusal), refused(_) and unsupported(_) refuse, and the
  // reason of a refusal is its id or ticket, a String, so that two refusals compare by it. A run
  // that ends with no answer is of no class.
  syntax Bool   ::= answerFinished(KoreCell) [function, total, symbol(answerFinished)]
                  | answerRefused(KoreCell)  [function, total, symbol(answerRefused)]
  syntax String ::= answerReason(KoreCell)   [function, symbol(answerReason)]
  rule answerFinished(<kore> <answer> done(_) </answer> ... </kore>) => true
  rule answerFinished(<kore> <answer> open(_) </answer> ... </kore>) => true
  rule answerFinished(_) => false [owise]
  rule answerRefused(<kore> <answer> refused(_) </answer> ... </kore>) => true
  rule answerRefused(<kore> <answer> unsupported(_) </answer> ... </kore>) => true
  rule answerRefused(_) => false [owise]
  rule answerReason(<kore> <answer> refused(R) </answer> ... </kore>) => R
  rule answerReason(<kore> <answer> unsupported(T) </answer> ... </kore>) => T

  // The tickets of an unsupported answer.
  //   KK-WAVE0-S2: a construct a later slice reads: \mu, \nu, \left-assoc, \right-assoc, a string
  //     literal as a pattern, an alias sentence, a claim sentence; and what the step meets beyond
  //     slice 1 ("the step", below).
  //   KK-WAVE0-L2: an input no entry rules: $MODULE names no module of the text (every validity
  //     condition of kore-syntax.md has its entry; which theory a valid text has under a name it
  //     does not give a module is what no entry rules), or the start is not a valid pattern of
  //     the theory.
  //   KK-WAVE0-L3-UNSTATED: the step needs a fact of the symbols that no sentence of the text
  //     states and no entry names ("the step", below).
  syntax String ::= ticketSlice2()  [function, total, symbol(ticketSlice2)]
                  | ticketUnruled() [function, total, symbol(ticketUnruled)]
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
       <attrs> _ => symAttrs(L) </attrs>

  rule <k> judge(sig(So, Sy, Ax, C), Cm) => verdict(C &&C Cm, Ax) </k>
       <sorts> _ => So </sorts>
       <symbols> _ => Sy </symbols>

  rule <k> verdict(partial(T), _) => .K </k>
       <answer> _ => unsupported(T) </answer>
  // A valid text: its axioms by kind, then the step from the start.
  rule <k> verdict(pass, Ax) => stepFrom </k>
       <rules> _ => rulesOf(Ax) </rules>
       <stated> _ => statedOf(Ax) </stated>

  // The attributes of each symbol in scope, by name, a List of KoreApp: the step reads function,
  // hook, constructor and functional there.
  syntax Map ::= symAttrs(List) [function, total, symbol(symAttrs)]  // a List of KoreSentence
  rule symAttrs(.List) => .Map
  rule symAttrs(ListItem(symbol `kore'Head`(F:KoreSymbolId, _:KoreSortVars) ( _:KoreSorts ) : _:KoreSort `kore'Attrs`(Al:KoreAppList)) L)
    => symAttrs(L)[F <- attrList(Al)]
  rule symAttrs(ListItem(hooked-symbol `kore'Head`(F:KoreSymbolId, _:KoreSortVars) ( _:KoreSorts ) : _:KoreSort `kore'Attrs`(Al:KoreAppList)) L)
    => symAttrs(L)[F <- attrList(Al)]
  rule symAttrs(ListItem(_) L) => symAttrs(L) [owise]

  // ================================================================ the step (lane L3)
  //
  // From the start $PGM, under the theory of $MODULE: the rewrite axioms as rules, completed by the
  // conventions of kk:t02-step-successors's [ruling.kore], (1) the priority restriction, (2) the
  // closure and (3) the result restriction. The answer is done(Fs): the final configurations
  // reachable from the elements of the start are exactly the elements of the patterns of Fs, in
  // every model of the theory. A pattern of Fs is a configuration to which no rule applies
  // (kk:t06-final-configuration); a configuration whose run never ends (a => a) contributes none.
  //
  // Slice 1 reads ground terms built by symbols without sort parameters that are neither hooked nor
  // function symbols, rules whose two sides are such terms with element variables (a side may be
  // written \and{S}(P, \top{S}())), and the attributes priority and owise. Anything else the step
  // meets answers unsupported(KK-WAVE0-S2).
  //
  // What a verdict of the step rests on. That a left side holds every element of a term it matches
  // syntactically needs nothing, except at a repeated variable, where the two matched subterms must
  // each denote one element. Every other verdict rests on facts about the symbols, which the
  // theory states only through its sentences (kk:t396-ctor-attribute-alone reason (3),
  // kk:t397-functional-attribute-alone reason (2)):
  //   one value: that a term denotes exactly one element, for the start that steps and each
  //     result (closure (2) and the result restriction (3): each element of the start has a
  //     successor, and every element of the result is one; and a repeated variable);
  //   apart: that two symbols of a sort build no common element (a left side that does not match
  //     at a head);
  //   one way: that a symbol is injective (a left side that does not match below a head).
  // A fact holds where the text writes its sentence, in the forms below. Where the step needs a fact
  // the text does not write:
  //   - the symbols carry constructor{}() (apart, one way): kk:t396-ctor-attribute-alone's open
  //     point, open("kk:t396-ctor-attribute-alone");
  //   - the symbol carries functional{}() (one value): open("kk:t397-functional-attribute-alone");
  //   - neither: under every reading of both entries nothing states the fact (kk:t396 reason (6),
  //     kk:t397 reason (4); the symbol is a relation, kk:t413-inj-no-subsort-pair (2)), and the
  //     answer is unsupported("KK-WAVE0-L3-UNSTATED"), a ticket name, not a catalogue id. What the
  //     ticket now covers differs by fact (apartWhy, oneWayWhy, oneValueWhy below):
  //       apart: kk:t423-unstated-fact-conditional-end rules the end, a finals list whose patterns
  //         carry the missing fact as a condition (the start inside the left side, or outside it);
  //         this definition does not compute such a list, and every executor answers unsupported
  //         where a conditioned end is due until its normal form is ruled (../SCHEMA.md 2.3, "The
  //         patterns"): the interim answer;
  //       one way: the same split, on whether the symbol is injective, is a proposal no entry
  //         rules;
  //       one value: t423 (7) rules that a text leaving a result's one value unstated has no end of
  //         that kind, and no entry rules what it has: the ticket stands for that point.
  // A term of a sort that no rule has is final whatever its symbols state, so a text with no
  // rewrite axiom needs no fact (kk:t413-inj-no-subsort-pair's text: done of its start).
  //
  // The written axioms that are not rewrite axioms are no rules and no competitors (t02 (2), last
  // bullets), and the step reads no other one: every verdict above is a consequence of the
  // theory, so it holds in each model of it. Whether the theory has a model is not decided here
  // (WAVE0-PLAN Q13).

  syntax String ::= ticketUnstated()      [function, total, symbol(ticketUnstated)]
                  | priorityNotNumeral()  [function, total, symbol(priorityNotNumeral)]
                  | twoPriorities()       [function, total, symbol(twoPriorities)]
                  | owiseBeside()         [function, total, symbol(owiseBeside)]
                  | freeSetVariable()     [function, total, symbol(freeSetVariable)]
                  | ctorAlone()           [function, total, symbol(ctorAlone)]
                  | functionalAlone()     [function, total, symbol(functionalAlone)]
  rule ticketUnstated()     => "KK-WAVE0-L3-UNSTATED"
  rule priorityNotNumeral() => "kk:t409-priority-not-numeral"
  rule twoPriorities()      => "kk:t410-two-priority-attributes"
  rule owiseBeside()        => "kk:t424-rewrite-owise-beside-another-priority"
  rule freeSetVariable()    => "kk:t411-rewrite-free-set-variable"
  rule ctorAlone()          => "kk:t396-ctor-attribute-alone"
  rule functionalAlone()    => "kk:t397-functional-attribute-alone"

  // ---------------------------------------------------------------- attributes by name
  //
  // An attribute is an application; it is named by its symbol. The names are KoreId tokens.

  syntax Bool ::= attrNamed(KoreApp, KoreId)      [function, total, symbol(attrNamed)]
                | hasNamed(List, KoreId)          [function, total, symbol(hasNamed)]   // any form
                | hasBare(List, KoreId)           [function, total, symbol(hasBare)]    // the form N{}()
                | symHas(Map, KoreSymbolId, KoreId) [function, total, symbol(symHas)]   // a symbol's attribute, N{}()
                | symHasNamed(Map, KoreSymbolId, KoreId) [function, total, symbol(symHasNamed)]  // any form
  rule attrNamed(`kore'App`(F:KoreSymbolId, _:KoreSorts, _:KorePatterns), N:KoreId) => F ==K N
  rule hasNamed(.List, _) => false
  rule hasNamed(ListItem(A:KoreApp) L, N:KoreId) => attrNamed(A, N) orBool hasNamed(L, N)
  rule hasBare(.List, _) => false
  rule hasBare(ListItem(A:KoreApp) L, N:KoreId) => A ==K `kore'App`(N, .KoreSorts, .KorePatterns) orBool hasBare(L, N)
  rule symHas(At, F:KoreSymbolId, N:KoreId) => hasBare({At[F]}:>List, N) requires F in_keys(At)
  rule symHas(At, F:KoreSymbolId, _) => false requires notBool F in_keys(At)
  rule symHasNamed(At, F:KoreSymbolId, N:KoreId) => hasNamed({At[F]}:>List, N) requires F in_keys(At)
  rule symHasNamed(At, F:KoreSymbolId, _) => false requires notBool F in_keys(At)

  // ---------------------------------------------------------------- 1. a rule's number (t02 (1))
  //
  // priority{}("N"), one argument, a string literal whose string N is one or more of the digits 0
  // to 9 and nothing else, is the number N in decimal: "060" is 60. owise{}() is 200; a rule with
  // neither attribute is 50. Marks that state one number give that number: two priority attributes
  // of one number ("40" and "040"), owise{}() with priority{}("200") (kk:t246-owise-prio200-agree).
  // Marks that state two or more numbers leave the axiom's number open among them (t02 (1)); each
  // stated number is a candidate, and section 2 reads where the choice changes an order.
  //   badNum: a priority attribute of any other form (not digits only, no argument or several, an
  //     argument that is no string literal, sort parameters): kk:t409-priority-not-numeral's point,
  //     which bears where another rewrite axiom stands at the axiom's sort (badBears, section 2).
  //   unreadNum (KK-WAVE0-S2): a string literal with an escape, whose string this definition does
  //     not decode; owise in another form than owise{}(); and the axiom's standing as a rule, which
  //     the attributes simplification (a claim, kk:t217-simp-ens) and anywhere change.
  //   nums(Ns, K, Sp): Ns the numbers stated, K the number of priority attributes, Sp their span.
  //     Where Ns holds two or more, the axiom is of kk:t410-two-priority-attributes's form, and
  //     owise{}() beside them adds the 200 it states to the candidates (t02 (1): owise{}() states
  //     200 wherever it stands; t424 reason (6)).
  //   withOwise(Ns, Sp): owise{}() beside priority attributes that state the one number n of Ns, n
  //     not 200: kk:t424-rewrite-owise-beside-another-priority's form, whose candidates are n and
  //     200 (t424 reason (2): priority-attribute and priority-owise). Sp is the span of Ns.
  // The span: span(Lo, Hi), the least and the largest of the numbers stated, under numLess, or
  // noSpan where none is stated. It is gathered with the numbers, as the attribute List is read
  // (priorityText, addNum, numOfMarks), so that no rule takes a number out of the Set: the Set
  // serves size, |Set and ==K only. Each Num built has the span of its Set (priorityText: one
  // number, its own span; addNum: the union of two sets, whose least is the lesser of their
  // least, and largest the greater of their largest, joinSpan; numOfMarks: each Set it builds
  // with the span it builds beside it).

  syntax Span ::= "noSpan"       [symbol(noSpan)]
                | span(Int, Int) [symbol(span)]   // the least and the largest, under numLess
  syntax Num ::= nums(Set, Int, Span) [symbol(nums)]
               | withOwise(Set, Span) [symbol(withOwise)]
               | "badNum"             [symbol(badNum)]
               | "unreadNum"          [symbol(unreadNum)]

  syntax String ::= kstring(KoreString) [function, total, hook(STRING.token2string), symbol(kstring)]
  syntax String ::= unquote(String)     [function, total, symbol(unquote)]
  rule unquote(S) => substrString(S, 1, lengthString(S) -Int 1) requires lengthString(S) >=Int 2
  rule unquote(S) => S requires lengthString(S) <Int 2

  syntax Bool ::= digitsOnly(String) [function, total, symbol(digitsOnly)]
                | allDigits(String)  [function, total, symbol(allDigits)]
  rule digitsOnly(S) => S =/=String "" andBool allDigits(S)
  rule allDigits("") => true
  rule allDigits(S) => findString("0123456789", substrString(S, 0, 1), 0) >=Int 0
                       andBool allDigits(substrString(S, 1, lengthString(S)))
    requires S =/=String ""

  // One priority attribute's argument: the number it states, or why it states none.
  syntax Num ::= priorityArg(KoreSorts, KorePatterns) [function, total, symbol(priorityArg)]
               | priorityText(String)               [function, total, symbol(priorityText)]
  rule priorityArg(.KoreSorts, `kore'Patterns`(S:KoreString, .KorePatterns)) => priorityText(unquote(kstring(S)))
  rule priorityArg(_, _) => badNum [owise]
  rule priorityText(S) => unreadNum requires findString(S, "\\", 0) >=Int 0
  rule priorityText(S) => nums(SetItem(String2Int(S)), 1, span(String2Int(S), String2Int(S)))
    requires findString(S, "\\", 0) <Int 0 andBool digitsOnly(S)
  rule priorityText(S) => badNum
    requires findString(S, "\\", 0) <Int 0 andBool notBool digitsOnly(S)

  // The marks of an attribute list, gathered: the priority numbers, a bad or unread one, owise.
  syntax Marks ::= marks(Num, Bool) [symbol(marks)]   // the priority attributes, owise{}()
  syntax Marks ::= marksOf(List, Marks) [function, total, symbol(marksOf)]
  syntax Num ::= addNum(Num, Num) [function, total, symbol(addNum)]
  rule addNum(unreadNum, _) => unreadNum
  rule addNum(badNum, unreadNum) => unreadNum
  rule addNum(badNum, _) => badNum [owise]
  rule addNum(nums(_, _, _), unreadNum) => unreadNum
  rule addNum(nums(_, _, _), badNum) => badNum
  rule addNum(nums(N1, K1, Sp1), nums(N2, K2, Sp2)) => nums(N1 |Set N2, K1 +Int K2, joinSpan(Sp1, Sp2))

  rule marksOf(.List, M) => M
  rule marksOf(ListItem(`kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) L, marks(N, O))
    => marksOf(L, marks(addNum(N, priorityArg(Ss, Ps)), O))
    requires F ==K #token("priority", "KoreId")
  rule marksOf(ListItem(A:KoreApp) L, marks(N, _)) => marksOf(L, marks(N, true))
    requires A ==K `kore'App`(#token("owise", "KoreId"), .KoreSorts, .KorePatterns)
  rule marksOf(ListItem(A:KoreApp) L, marks(_, O)) => marksOf(L, marks(unreadNum, O))
    requires (attrNamed(A, #token("owise", "KoreId"))
              andBool A =/=K `kore'App`(#token("owise", "KoreId"), .KoreSorts, .KorePatterns))
             orBool attrNamed(A, #token("simplification", "KoreId"))
             orBool attrNamed(A, #token("anywhere", "KoreId"))
  rule marksOf(ListItem(_) L, M) => marksOf(L, M) [owise]

  syntax Num ::= numOf(List)      [function, total, symbol(numOf)]   // an axiom's attributes
               | numOfMarks(Marks) [function, total, symbol(numOfMarks)]
  // A number is stated exactly where the span is span(_, _): noSpan is the span of .Set alone, so
  // the rules below tell the two apart by the span, and match no Set.
  rule numOf(As) => numOfMarks(marksOf(As, marks(nums(.Set, 0, noSpan), false)))
  rule numOfMarks(marks(nums(_, _, noSpan), false)) => nums(SetItem(50), 0, span(50, 50))
  rule numOfMarks(marks(nums(_, _, noSpan), true)) => nums(SetItem(200), 0, span(200, 200))
  rule numOfMarks(marks(nums(N, K, span(Lo, Hi)), false)) => nums(N, K, span(Lo, Hi))
  rule numOfMarks(marks(nums(N, K, span(Lo, Hi)), true)) => nums(N, K, span(Lo, Hi)) requires N ==K SetItem(200)
  // owise{}() beside one other number: t424's form, the two candidates kept (resolved in section 2).
  rule numOfMarks(marks(nums(N, _, span(Lo, Hi)), true)) => withOwise(N, span(Lo, Hi))
    requires N =/=K SetItem(200) andBool size(N) <Int 2
  // owise{}() beside two or more numbers: t410's form, owise's 200 a candidate beside them
  // (t424 reason (6) and [ruling.kore], "where they state two or more").
  rule numOfMarks(marks(nums(N, K, span(Lo, Hi)), true)) => nums(N |Set SetItem(200), K, joinSpan(span(Lo, Hi), span(200, 200)))
    requires N =/=K SetItem(200) andBool size(N) >=Int 2
  rule numOfMarks(marks(badNum, _)) => badNum
  rule numOfMarks(marks(unreadNum, _)) => unreadNum

  // The order of the numbers: rules are tried in increasing numerical order (t02 (1)).
  syntax Bool ::= numLess(Int, Int) [function, total, symbol(numLess)]
  rule numLess(I, J) => I <Int J

  // The span of a union of two sets of numbers: the lesser of the two least, the greater of the
  // two largest; noSpan, the span of .Set, adds nothing. numLess is a total order, so the lesser
  // and the greater of two numbers are each one of them, whatever the order of the arguments.
  syntax Span ::= joinSpan(Span, Span) [function, total, symbol(joinSpan)]
  syntax Int  ::= lesser(Int, Int)     [function, total, symbol(lesser)]
                | greater(Int, Int)    [function, total, symbol(greater)]
  rule joinSpan(noSpan, Sp) => Sp
  rule joinSpan(span(Lo, Hi), noSpan) => span(Lo, Hi)
  rule joinSpan(span(Lo1, Hi1), span(Lo2, Hi2)) => span(lesser(Lo1, Lo2), greater(Hi1, Hi2))
  rule lesser(I, J) => I requires notBool numLess(J, I)
  rule lesser(I, J) => J requires numLess(J, I)
  rule greater(I, J) => I requires notBool numLess(I, J)
  rule greater(I, J) => J requires numLess(I, J)

  // Marks that state two numbers (kk:t410-two-priority-attributes, two priority attributes;
  // kk:t424-rewrite-owise-beside-another-priority, owise{}() beside a priority of another
  // number). The readings of each entry give the axiom one of its candidates, and nothing else
  // (t410 reason (4) and t424 reason (3) rule not-a-rule out). By t02 (1) a sentence whose form is
  // the same under every candidate keeps it; a guard of (1) reads only which axioms of its sort
  // have a smaller number, so the forms differ exactly where the order of two rewrite axioms of
  // the sort differs between the candidates (t410 and t424 [ruling.kore], "Where it bears"): for an
  // axiom of the form whose candidates range from N1 to N2, where another rewrite axiom of its sort
  // has a number q with N1 <= q <= N2 (q = N1 or q = N2 moves a tie to a strict order). The run
  // reads the sentences of the start's sort alone, so the check is made over the rules at that
  // sort, and the end is the entry's open point exactly there. Elsewhere, the form alone at its
  // sort or beside numbers outside [N1, N2] only, every sentence keeps the one form all candidates
  // give, and the step runs (ruleList: the number it uses).
  //
  // Both entries rule one axiom of a form at a sort. Where the interval of one axiom of a form holds
  // a candidate of another such axiom and no single number, whether the two vary together is
  // ruled by neither entry (each reading of t410 is stated of an axiom, and t410's beside t424's
  // would be a product): that is not read here, KK-WAVE0-S2. A single number q in an axiom's
  // interval makes the order of that pair differ under every reading, so the point is open there
  // whatever the other axioms of a form do.
  //   candsOf(M): the numbers an axiom may have; one for an axiom whose number is fixed. Only its
  //     size is read.
  //   spanOf(M): the least and the largest of candsOf(M), as Ints (the span above).
  //   ofForm(M, F): M is of t410's form (twoNumbers) or of t424's (owisePair).
  //   meets(Os, M, Fixed): some axiom of Os has a candidate in M's interval [least, most] (an
  //     overlap of the two intervals); with Fixed, only an axiom of one number counts.
  //   formMeets(Seen, Rs, F, Fixed): some axiom of form F in Rs meets another axiom (of Seen or the
  //     rest of Rs).
  //   orderVaries(Rs, F): the one predicate of t410's open (F = twoNumbers) and t424's (owisePair):
  //     an axiom of the form has another axiom's one number in its interval.
  //   numbersFixed(Rs): no interval of an axiom of either form holds a candidate of another axiom,
  //     so every choice of candidates gives the one order, and the rules have the numbers ruleList
  //     gives them.
  // Attributes that state one number twice ("40" and "040") are that number, of no form.
  syntax Form ::= "twoNumbers" [symbol(twoNumbers)]
                | "owisePair"  [symbol(owisePair)]
  syntax Set  ::= candsOf(Num) [function, total, symbol(candsOf)]
  syntax Span ::= spanOf(Num)  [function, total, symbol(spanOf)]
  syntax Int  ::= leastOf(Span) [function, total, symbol(leastOf)]
                | mostOf(Span)  [function, total, symbol(mostOf)]
  syntax Bool ::= ofForm(Num, Form)                  [function, total, symbol(ofForm)]
                | overlaps(Span, Span)               [function, total, symbol(overlaps)]
                | meets(List, Num, Bool)             [function, total, symbol(meets)]   // a List of nrule
                | formMeets(List, List, Form, Bool)  [function, total, symbol(formMeets)]
                | orderVaries(List, Form)            [function, total, symbol(orderVaries)]
                | numbersFixed(List)                 [function, total, symbol(numbersFixed)]
  rule candsOf(nums(N, _, _)) => N
  rule candsOf(withOwise(N, _)) => N |Set SetItem(200)
  // A priority attribute of another form (kk:t409-priority-not-numeral), reached only where the
  // axiom stands alone at the start's sort (badBears): there its guard is \bottom under every
  // candidate and the closure holds its one disjunct (t409 [ruling.kore], "Where it bears"), so the
  // step reads its number against no other and any candidate gives the one run. 50 is one,
  // unread-is-50's: the axiom's one candidate here, and its span below (spanOf), from which
  // ruleList reads the number the step uses.
  rule candsOf(badNum) => SetItem(50)
  rule candsOf(_) => .Set [owise]
  // The span of candsOf(M), case by case: withOwise's adds 200 to its Set's.
  rule spanOf(nums(_, _, Sp)) => Sp
  rule spanOf(withOwise(_, Sp)) => joinSpan(Sp, span(200, 200))
  rule spanOf(badNum) => span(50, 50)
  rule spanOf(_) => noSpan [owise]
  // The least and the largest candidate; 50 where there is none (an unread number, which stops
  // the step before it is read, prepareAt).
  // These replace leastOf, leastFrom and mostOf over the Set of candidates (kore.k before
  // KK-POSTL6): leastOf(SetItem(I) N) and leastFrom chose an element of the Set and kept the
  // least under numLess, and mostOf removed the least until one was left. numLess is a total
  // order on Int, so each gave the minimum (the maximum) of the Set whatever element was chosen
  // first, and 50 for .Set: they were confluent on every Set. The span carries the same minimum
  // and maximum (the span above), and noSpan gives 50 as .Set did, so leastOf and mostOf here
  // give the old answers on every axiom.
  rule leastOf(span(Lo, _)) => Lo
  rule leastOf(noSpan) => 50
  rule mostOf(span(_, Hi)) => Hi
  rule mostOf(noSpan) => 50
  rule ofForm(nums(N, _, _), twoNumbers) => size(N) >=Int 2
  rule ofForm(withOwise(_, _), owisePair) => true
  rule ofForm(_, _) => false [owise]
  // Two intervals [least, most] meet where neither lies wholly below the other.
  rule overlaps(C1, C2) => notBool numLess(mostOf(C1), leastOf(C2)) andBool notBool numLess(mostOf(C2), leastOf(C1))
  rule meets(.List, _, _) => false
  rule meets(ListItem(nrule(M2:Num, _, _)) Os, M:Num, Fixed)
    => ((notBool Fixed orBool size(candsOf(M2)) <Int 2) andBool overlaps(spanOf(M2), spanOf(M)))
       orBool meets(Os, M, Fixed)
  rule meets(ListItem(_) Os, M:Num, Fixed) => meets(Os, M, Fixed) [owise]
  rule formMeets(_, .List, _, _) => false
  rule formMeets(Seen, ListItem(nrule(M:Num, L:KorePattern, R:KorePattern)) Rs, F:Form, Fixed)
    => (ofForm(M, F) andBool (meets(Seen, M, Fixed) orBool meets(Rs, M, Fixed)))
       orBool formMeets(Seen ListItem(nrule(M, L, R)), Rs, F, Fixed)
  rule formMeets(Seen, ListItem(_) Rs, F:Form, Fixed) => formMeets(Seen, Rs, F, Fixed) [owise]
  rule orderVaries(Rs, F:Form) => formMeets(.List, Rs, F, true)
  rule numbersFixed(Rs) => notBool formMeets(.List, Rs, twoNumbers, false) andBool notBool formMeets(.List, Rs, owisePair, false)

  // ---------------------------------------------------------------- 2. the rules at a sort
  //
  // The rules of the step at the start's sort S: the rewrite axioms of sort S (t02 (2): a rule of
  // another sort is no competitor and steps no element of S; every term the step reaches is of
  // sort S). A rewrite axiom whose sort holds a sort variable stands for its instances (t02 (2)),
  // which slice 1 does not form: KK-WAVE0-S2.

  syntax NRule ::= nrule(Num, KorePattern, KorePattern) [symbol(nrule)]  // number, left, right
  syntax StepRule ::= rl(Int, KorePattern, KorePattern) [symbol(rl)]

  syntax Bool ::= anyParametric(List) [function, total, symbol(anyParametric)]   // a List of Held
  rule anyParametric(.List) => false
  rule anyParametric(ListItem(heldRule(_, S:KoreSort, _, _, _)) L) => sortVarsOf(S) =/=K .Set orBool anyParametric(L)
  rule anyParametric(ListItem(_) L) => anyParametric(L) [owise]

  syntax List ::= rulesAt(List, KoreSort) [function, total, symbol(rulesAt)]   // nrule items
  rule rulesAt(.List, _) => .List
  rule rulesAt(ListItem(heldRule(_, S:KoreSort, L:KorePattern, R:KorePattern, As)) Hs, T:KoreSort)
    => ListItem(nrule(numOf(As), L, R)) rulesAt(Hs, T)
    requires S ==K T
  rule rulesAt(ListItem(_) Hs, T:KoreSort) => rulesAt(Hs, T) [owise]

  syntax Bool ::= anyNum(List, Num)  [function, total, symbol(anyNum)]
                | anySetVar(List)    [function, total, symbol(anySetVar)]
                | allFormed(Map, Map, List) [function, total, symbol(allFormed)]
  rule anyNum(.List, _) => false
  rule anyNum(ListItem(nrule(N, _, _)) L, M) => N ==K M orBool anyNum(L, M)
  rule anyNum(ListItem(_) L, M) => anyNum(L, M) [owise]
  // A free set variable of a rewrite axiom (kk:t411-rewrite-free-set-variable).
  rule anySetVar(.List) => false
  rule anySetVar(ListItem(nrule(_, L:KorePattern, R:KorePattern)) Rs)
    => freeSetVar(L, .Set) orBool freeSetVar(R, .Set) orBool anySetVar(Rs)
  rule anySetVar(ListItem(_) Rs) => anySetVar(Rs) [owise]

  // Whether P has a free set variable: an occurrence of a set variable whose name no binder above
  // it binds; B, the names bound around P (as freeVars carries them). This replaces setVarIn over
  // freeVars(L, .Set) |Set freeVars(R, .Set) (kore.k before KK-POSTL6), which chose an element of
  // that Set and asked whether it was a set variable, dropping it where it was not ([owise]):
  // a disjunction over the Set, so every choice of elements gave the same answer, and that answer
  // was whether some free variable of L or of R is a set variable. The walk below is freeVars's
  // walk (the same varAt, the same names bound at each binder, the same subPatterns) asking that
  // question at each variable it would collect, so it gives that answer on every rule.
  syntax Bool ::= freeSetVar(KorePattern, Set)          [function, total, symbol(freeSetVar)]
                | freeSetVarAt(VarAt, KorePattern, Set) [function, total, symbol(freeSetVarAt)]
                | freeSetVarAll(List, Set)              [function, total, symbol(freeSetVarAll)]
                | isSetVar(KorePattern)                 [function, total, symbol(isSetVar)]
  rule freeSetVar(P:KorePattern, B) => freeSetVarAt(varAt(P), P, B)
  rule freeSetVarAt(isVar(X:KItem, _), P:KorePattern, B) => isSetVar(P) andBool notBool X in B
  rule freeSetVarAt(bindsVar(X:KItem, _), P:KorePattern, B) => freeSetVarAll(subPatterns(P), B |Set SetItem(X))
  rule freeSetVarAt(notVar, P:KorePattern, B) => freeSetVarAll(subPatterns(P), B)
  rule freeSetVarAll(.List, _) => false
  rule freeSetVarAll(ListItem(P:KorePattern) L, B) => freeSetVar(P, B) orBool freeSetVarAll(L, B)
  rule isSetVar(`kore'SetVar`(_:KoreSetVarId, _:KoreSort)) => true
  rule isSetVar(_) => false [owise]

  // A side as slice 1 reads it: a term built by symbols the step reads, with element variables on
  // a rule's sides; P and \and{S}(P, \top{S}()) are the same pattern. A right side's variables are
  // its left side's.
  syntax KorePattern ::= side(KorePattern) [function, total, symbol(side)]
  rule side(\and { _:KoreSort } ( `kore'Patterns`(P:KorePattern, `kore'Patterns`(\top { _:KoreSort } ( ), .KorePatterns)) )) => P
  rule side(P:KorePattern) => P [owise]

  syntax Bool ::= ctorSym(Map, Map, KoreSymbolId)            [function, total, symbol(ctorSym)]
                | ctorTerm(Map, Map, KorePattern, Bool)      [function, total, symbol(ctorTerm)]   // variables allowed
                | ctorTerms(Map, Map, KorePatterns, Bool)    [function, total, symbol(ctorTerms)]
  rule ctorSym(Sy, At, F:KoreSymbolId)
    => isPlainSym({Sy[F]}:>SymDecl)
       andBool notBool symHasNamed(At, F, #token("function", "KoreId"))
       andBool notBool symHasNamed(At, F, #token("hook", "KoreId"))
    requires F in_keys(Sy)
  rule ctorSym(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  syntax Bool ::= isPlainSym(SymDecl) [function, total, symbol(isPlainSym)]
  rule isPlainSym(sym(.KoreSortVars, _, _, false)) => true
  rule isPlainSym(_) => false [owise]
  rule ctorTerm(_, _, `kore'ElemVar`(_:KoreId, _:KoreSort), B) => B
  rule ctorTerm(Sy, At, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns), B)
    => ctorSym(Sy, At, F) andBool ctorTerms(Sy, At, Ps, B)
  rule ctorTerm(_, _, _, _) => false [owise]
  rule ctorTerms(_, _, .KorePatterns, _) => true
  rule ctorTerms(Sy, At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), B)
    => ctorTerm(Sy, At, P, B) andBool ctorTerms(Sy, At, Ps, B)

  rule allFormed(_, _, .List) => true
  rule allFormed(Sy, At, ListItem(nrule(_, L:KorePattern, R:KorePattern)) Rs)
    => ctorTerm(Sy, At, side(L), true) andBool ctorTerm(Sy, At, side(R), true)
       andBool freeVars(side(R), .Set) <=Set freeVars(side(L), .Set)
       andBool allFormed(Sy, At, Rs)
  rule allFormed(Sy, At, ListItem(_) Rs) => allFormed(Sy, At, Rs) [owise]

  // The rules, each with one number (numbersFixed held): the least of its candidates, which is its
  // one number where it has one. For an axiom of t410's or t424's form this is one choice among
  // candidates that give one order: by numbersFixed no other axiom's candidate lies in its interval
  // [N1, N2], so every other number of the sort is below N1 or above N2, and each number of
  // [N1, N2] is smaller than, equal to and larger than the same numbers. The step reads a number
  // only through that order (numLess, and equality in successors), so every candidate gives the
  // same successors, the same finals and the same answer. Both forms resolve here, withOwise
  // included: no axiom of the sort is dropped.
  syntax List ::= ruleList(List) [function, total, symbol(ruleList)]
  rule ruleList(.List) => .List
  rule ruleList(ListItem(nrule(M:Num, L:KorePattern, R:KorePattern)) Rs)
    => ListItem(rl(leastOf(spanOf(M)), side(L), side(R))) ruleList(Rs)
  rule ruleList(ListItem(_) Rs) => ruleList(Rs) [owise]

  // The order of the checks at the start's sort S. First which axioms are rules of the step at S
  // (unsupported: a rule with sort variables, an attribute that changes an axiom's standing, a
  // number this definition does not read). Then the open points of t02's conventions at S, each
  // where it bears at S (a sentence of S whose form varies with the point), which leaves the
  // closure at S open, and so the successors of every term of S:
  //   kk:t409-priority-not-numeral, a rule of no number, where another rewrite axiom stands at S
  //     (badBears): its candidates (50, an integer the attribute states, and every number under
  //     unstated) lie on both sides of every other axiom's number, so its guard, the other's and
  //     the closure differ (t409 [ruling.kore], "Where it bears"; t02 (1)). Alone at S its guard is
  //     \bottom under every candidate and the step runs, with the number spanOf gives it, 50;
  //   kk:t410-two-priority-attributes, a rule stating two numbers, where the order at S differs
  //     between them (orderVaries); its form presupposes that every priority argument is digits
  //     only (t410 [ruling.kore]), so t409 comes first;
  //   kk:t424-rewrite-owise-beside-another-priority, owise{}() beside one other number, where the
  //     order at S differs between the two (orderVaries); its form presupposes that the priority
  //     attributes state one number (t424 [ruling.kore], else t410's point), so t410 comes first;
  //   two rules of those forms whose candidates order each other, with no single number in an
  //     interval: no entry rules it (numbersFixed above), unsupported(KK-WAVE0-S2);
  //   kk:t411-rewrite-free-set-variable, a rule with a free set variable; its open guard is that
  //     of each rule of a larger number than this one, which reads the numbers, so it comes last.
  // Then the forms slice 1 reads (unsupported otherwise).
  syntax Bool ::= badBears(List) [function, total, symbol(badBears)]   // a List of nrule
  rule badBears(Rs) => anyNum(Rs, badNum) andBool size(Rs) >=Int 2
  syntax Prep ::= ready(List)      [symbol(ready)]   // rl items
                | stopWith(Answer) [symbol(stopWith)]
  syntax Prep ::= prepare(Map, Map, List, KoreSort) [function, total, symbol(prepare)]
                | prepareAt(Map, Map, List)         [function, total, symbol(prepareAt)]
  rule prepare(_, _, Hs, _) => stopWith(unsupported(ticketSlice2())) requires anyParametric(Hs)
  rule prepare(Sy, At, Hs, S:KoreSort) => prepareAt(Sy, At, rulesAt(Hs, S)) requires notBool anyParametric(Hs)
  rule prepareAt(_, _, Rs) => stopWith(unsupported(ticketSlice2()))
    requires anyNum(Rs, unreadNum)
  rule prepareAt(_, _, Rs) => stopWith(open(priorityNotNumeral()))
    requires notBool anyNum(Rs, unreadNum) andBool badBears(Rs)
  rule prepareAt(_, _, Rs) => stopWith(open(twoPriorities()))
    requires notBool anyNum(Rs, unreadNum) andBool notBool badBears(Rs)
             andBool notBool numbersFixed(Rs) andBool orderVaries(Rs, twoNumbers)
  rule prepareAt(_, _, Rs) => stopWith(open(owiseBeside()))
    requires notBool anyNum(Rs, unreadNum) andBool notBool badBears(Rs)
             andBool notBool numbersFixed(Rs) andBool notBool orderVaries(Rs, twoNumbers)
             andBool orderVaries(Rs, owisePair)
  rule prepareAt(_, _, Rs) => stopWith(unsupported(ticketSlice2()))
    requires notBool anyNum(Rs, unreadNum) andBool notBool badBears(Rs)
             andBool notBool numbersFixed(Rs) andBool notBool orderVaries(Rs, twoNumbers)
             andBool notBool orderVaries(Rs, owisePair)
  rule prepareAt(_, _, Rs) => stopWith(open(freeSetVariable()))
    requires notBool anyNum(Rs, unreadNum) andBool notBool badBears(Rs)
             andBool numbersFixed(Rs) andBool anySetVar(Rs)
  rule prepareAt(Sy, At, Rs) => stopWith(unsupported(ticketSlice2()))
    requires notBool anyNum(Rs, unreadNum) andBool notBool badBears(Rs)
             andBool numbersFixed(Rs) andBool notBool anySetVar(Rs)
             andBool notBool allFormed(Sy, At, Rs)
  rule prepareAt(Sy, At, Rs) => ready(ruleList(Rs))
    requires notBool anyNum(Rs, unreadNum) andBool notBool badBears(Rs)
             andBool numbersFixed(Rs) andBool notBool anySetVar(Rs)
             andBool allFormed(Sy, At, Rs)

  // ---------------------------------------------------------------- 3. the facts the text writes
  //
  // A sentence states what it states whatever the attributes of its symbols carry (kk:t396 reason
  // (3)). These forms, the kompiled ones the entries quote, state the three facts; each is read of
  // a symbol with no sort parameters, its variables distinct element variables:
  //   one value  \exists{R}(V:S, \equals{S, R}(V:S, f{}(X1, ..., Xn))), either side of the equality
  //              (kk:t397 [ruling.kore] basis, kore.txt:47): f has exactly one value at every
  //              argument (introduction-to-matching-logic.tex:960-964);
  //   apart      \not{S}(\and{S}(f{}(X1, ..), g{}(Y1, ..))), f and g two symbols (kk:t396 basis,
  //              kore.txt:16-17 and 23): no element is both an f-term and a g-term;
  //   one way    \implies{S}(\and{S}(f{}(X1, .., Xn), f{}(Y1, .., Yn)), f{}(\and(X1, Y1), ..,
  //              \and(Xn, Yn))) (kk:t396 basis, kore.txt:16): f(x) and f(y) meet only in
  //              f(x and y). A symbol with no argument has it trivially.
  // Any other sentence states no fact the step reads. A sentence carrying simplification is a claim,
  // no sentence of the theory (kk:t217-simp-ens; kk:t396 reason (7)), so it states no fact either.

  syntax Facts ::= facts(Set, Set, Set, Map, Map) [symbol(facts)]  // one value, apart pairs, one way, attributes, symbols
  syntax Facts ::= factsOf(List, Facts)          [function, total, symbol(factsOf)]   // a List of Held
                 | factOf(Facts, KorePattern)    [function, total, symbol(factOf)]
  rule factsOf(.List, Fa) => Fa
  rule factsOf(ListItem(stated(_, P:KorePattern, As)) L, Fa) => factsOf(L, factOf(Fa, P))
    requires notBool hasNamed(As, #token("simplification", "KoreId"))
  rule factsOf(ListItem(stated(_, _, As)) L, Fa) => factsOf(L, Fa)
    requires hasNamed(As, #token("simplification", "KoreId"))
  rule factsOf(ListItem(_) L, Fa) => factsOf(L, Fa) [owise]

  syntax DPair ::= dpair(KoreSymbolId, KoreSymbolId) [symbol(dpair)]

  rule factOf(facts(Fu, Di, In, At, Sy),
              \exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) ,
                \equals { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(V, S) , `kore'App`(F:KoreSymbolId, .KoreSorts, Xs:KorePatterns) ) ))
    => facts(Fu SetItem(F), Di, In, At, Sy)
    requires distinctVars(Xs, SetItem(V)) andBool notBool F in Fu
  rule factOf(facts(Fu, Di, In, At, Sy),
              \exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) ,
                \equals { _:KoreSort , _:KoreSort } ( `kore'App`(F:KoreSymbolId, .KoreSorts, Xs:KorePatterns) , `kore'ElemVar`(V, S) ) ))
    => facts(Fu SetItem(F), Di, In, At, Sy)
    requires distinctVars(Xs, SetItem(V)) andBool notBool F in Fu
  rule factOf(facts(Fu, Di, In, At, Sy),
              \not { _:KoreSort } ( \and { _:KoreSort } ( `kore'Patterns`(`kore'App`(F:KoreSymbolId, .KoreSorts, Xs:KorePatterns),
                `kore'Patterns`(`kore'App`(G:KoreSymbolId, .KoreSorts, Ys:KorePatterns), .KorePatterns)) ) ))
    => facts(Fu, Di |Set SetItem(dpair(F, G)) |Set SetItem(dpair(G, F)), In, At, Sy)
    requires F =/=K G andBool distinctVars(Xs, .Set) andBool distinctVars(Ys, varNames(Xs))
  rule factOf(facts(Fu, Di, In, At, Sy),
              \implies { _:KoreSort } ( \and { _:KoreSort } ( `kore'Patterns`(`kore'App`(F:KoreSymbolId, .KoreSorts, Xs:KorePatterns),
                `kore'Patterns`(`kore'App`(F, .KoreSorts, Ys:KorePatterns), .KorePatterns)) ) ,
                `kore'App`(F, .KoreSorts, Zs:KorePatterns) ))
    => facts(Fu, Di, In |Set SetItem(F), At, Sy)
    requires distinctVars(Xs, .Set) andBool distinctVars(Ys, varNames(Xs)) andBool pairedAnds(Xs, Ys, Zs)
  rule factOf(Fa, _) => Fa [owise]

  syntax Bool ::= distinctVars(KorePatterns, Set)              [function, total, symbol(distinctVars)]  // names seen
                | pairedAnds(KorePatterns, KorePatterns, KorePatterns) [function, total, symbol(pairedAnds)]
  syntax Set  ::= varNames(KorePatterns)                       [function, total, symbol(varNames)]
  rule distinctVars(.KorePatterns, _) => true
  rule distinctVars(`kore'Patterns`(`kore'ElemVar`(X:KoreId, _:KoreSort), Ps:KorePatterns), Seen)
    => notBool X in Seen andBool distinctVars(Ps, Seen |Set SetItem(X))
  rule distinctVars(_, _) => false [owise]
  // varNames(Ps): the names of the element variables among Ps; any other pattern names none. A
  // KorePatterns is empty or a cons, so one rule holds each shape: the cons whose head is an
  // element variable, else ([owise]) any other cons.
  rule varNames(.KorePatterns) => .Set
  rule varNames(`kore'Patterns`(`kore'ElemVar`(X:KoreId, _:KoreSort), Ps:KorePatterns)) => SetItem(X) |Set varNames(Ps)
  rule varNames(`kore'Patterns`(_:KorePattern, Ps:KorePatterns)) => varNames(Ps) [owise]
  rule pairedAnds(.KorePatterns, .KorePatterns, .KorePatterns) => true
  rule pairedAnds(`kore'Patterns`(X:KorePattern, Xs:KorePatterns), `kore'Patterns`(Y:KorePattern, Ys:KorePatterns),
                  `kore'Patterns`(\and { _:KoreSort } ( `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)) ), Zs:KorePatterns))
    => ((A ==K X andBool B ==K Y) orBool (A ==K Y andBool B ==K X)) andBool pairedAnds(Xs, Ys, Zs)
  rule pairedAnds(_, _, _) => false [owise]

  // Why a fact is not known: the answer it leaves (see the head of this section).
  syntax Why ::= "noWhy"     [symbol(noWhy)]
               | why(Answer) [symbol(why)]
  syntax Int ::= whyRank(Why) [function, total, symbol(whyRank)]
  rule whyRank(noWhy) => 0
  rule whyRank(why(unsupported(_))) => 3
  rule whyRank(why(open(S))) => 2 requires S ==String ctorAlone()
  rule whyRank(why(open(S))) => 1 requires S =/=String ctorAlone()
  rule whyRank(why(_)) => 0 [owise]
  // The worse of two: an unstated fact, which no reading states, before an open point; between the
  // two entries, whether a left side holds a term (kk:t396) before what the term denotes (kk:t397).
  syntax Why ::= worse(Why, Why) [function, total, symbol(worse)]
  rule worse(W1, W2) => W1 requires whyRank(W1) >=Int whyRank(W2)
  rule worse(W1, W2) => W2 requires whyRank(W1) <Int whyRank(W2)

  syntax Why ::= oneValueWhy(Facts, KoreSymbolId)            [function, total, symbol(oneValueWhy)]
               | apartWhy(Facts, KoreSymbolId, KoreSymbolId) [function, total, symbol(apartWhy)]
               | oneWayWhy(Facts, KoreSymbolId)              [function, total, symbol(oneWayWhy)]
               | oneWayIn(Facts, KorePattern)                [function, total, symbol(oneWayIn)]
               | oneWayInAll(Facts, KorePatterns)            [function, total, symbol(oneWayInAll)]
               | valuesIn(Facts, KorePattern)                [function, total, symbol(valuesIn)]
               | valuesInAll(Facts, KorePatterns)            [function, total, symbol(valuesInAll)]
               | termsValuesWhy(Facts, List)                 [function, total, symbol(termsValuesWhy)]
  rule oneValueWhy(facts(Fu, _, _, _, _), F:KoreSymbolId) => noWhy requires F in Fu
  rule oneValueWhy(facts(Fu, _, _, At, _), F:KoreSymbolId) => why(open(functionalAlone()))
    requires notBool F in Fu andBool symHas(At, F, #token("functional", "KoreId"))
  // One value unstated: outside kk:t423-unstated-fact-conditional-end's ruling (its reason (7)).
  rule oneValueWhy(facts(Fu, _, _, At, _), F:KoreSymbolId) => why(unsupported(ticketUnstated()))
    requires notBool F in Fu andBool notBool symHas(At, F, #token("functional", "KoreId"))
  rule apartWhy(facts(_, Di, _, _, _), F:KoreSymbolId, G:KoreSymbolId) => noWhy requires dpair(F, G) in Di
  rule apartWhy(facts(_, Di, _, At, _), F:KoreSymbolId, G:KoreSymbolId) => why(open(ctorAlone()))
    requires notBool dpair(F, G) in Di
             andBool symHas(At, F, #token("constructor", "KoreId")) andBool symHas(At, G, #token("constructor", "KoreId"))
  // The interim answer to kk:t423-unstated-fact-conditional-end's ruled end (a conditioned finals
  // list, which no executor emits before its normal form is ruled, ../SCHEMA.md 2.3).
  rule apartWhy(facts(_, Di, _, At, _), F:KoreSymbolId, G:KoreSymbolId) => why(unsupported(ticketUnstated()))
    requires notBool dpair(F, G) in Di
             andBool notBool (symHas(At, F, #token("constructor", "KoreId")) andBool symHas(At, G, #token("constructor", "KoreId")))
  rule oneWayWhy(facts(_, _, In, _, Sy), F:KoreSymbolId) => noWhy
    requires F in In orBool symArity(Sy, F) ==Int 0
  rule oneWayWhy(facts(_, _, In, At, Sy), F:KoreSymbolId) => why(open(ctorAlone()))
    requires notBool F in In andBool symArity(Sy, F) =/=Int 0 andBool symHas(At, F, #token("constructor", "KoreId"))
  // Injectivity unstated: t423's split into a conditioned finals list would apply here too, a
  // proposal no entry rules.
  rule oneWayWhy(facts(_, _, In, At, Sy), F:KoreSymbolId) => why(unsupported(ticketUnstated()))
    requires notBool F in In andBool symArity(Sy, F) =/=Int 0 andBool notBool symHas(At, F, #token("constructor", "KoreId"))
  // The worse of oneWayWhy (oneValueWhy) over the symbols a pattern applies, in the order of a walk
  // of its applications: the symbol at the head, then its arguments from the left; a pattern that
  // is no application applies none, and its Why is noWhy. These replace oneWayAll and valuesWhy
  // over symsOf's Set of those symbols (kore.k before KK-POSTL6), which chose an element of the Set
  // and took the worse of its Why and the rest's. worse keeps its first argument on a tie of rank,
  // so it does not commute over every Why; but the Whys folded here are only oneWayWhy's (noWhy,
  // why(open(ctorAlone())), why(unsupported(ticketUnstated())), ranks 0, 2, 3) or only
  // oneValueWhy's (noWhy, why(open(functionalAlone())), why(unsupported(ticketUnstated())), ranks
  // 0, 1, 3). In each of those ranges every rank holds one Why, so worse is the maximum by rank,
  // commutative, associative and idempotent there, with noWhy its unit. So the old folds gave one
  // answer whatever element was chosen first, the maximum over the set of symbols; and the walk
  // gives the same maximum, over the same symbols (symsOf's: the head of an application and,
  // through symsOfAll, those of its arguments; nothing below another pattern), a symbol the walk
  // meets twice changing nothing.
  rule oneWayIn(Fa, `kore'App`(F:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => worse(oneWayWhy(Fa, F), oneWayInAll(Fa, Ps))
  rule oneWayIn(_, _) => noWhy [owise]
  rule oneWayInAll(_, .KorePatterns) => noWhy
  rule oneWayInAll(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => worse(oneWayIn(Fa, P), oneWayInAll(Fa, Ps))
  rule valuesIn(Fa, `kore'App`(F:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => worse(oneValueWhy(Fa, F), valuesInAll(Fa, Ps))
  rule valuesIn(_, _) => noWhy [owise]
  rule valuesInAll(_, .KorePatterns) => noWhy
  rule valuesInAll(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => worse(valuesIn(Fa, P), valuesInAll(Fa, Ps))
  rule termsValuesWhy(_, .List) => noWhy
  rule termsValuesWhy(Fa, ListItem(T:KorePattern) Ts) => worse(valuesIn(Fa, T), termsValuesWhy(Fa, Ts))
  rule termsValuesWhy(Fa, ListItem(_) Ts) => termsValuesWhy(Fa, Ts) [owise]

  syntax Int ::= symArity(Map, KoreSymbolId) [function, total, symbol(symArity)]
  rule symArity(Sy, F:KoreSymbolId) => arityOfSym({Sy[F]}:>SymDecl) requires F in_keys(Sy)
  rule symArity(_, _) => 0 [owise]
  syntax Int ::= arityOfSym(SymDecl) [function, total, symbol(arityOfSym)]
  rule arityOfSym(sym(_, As:KoreSorts, _, _)) => sortCount(As)
  rule arityOfSym(ali(_, As:KoreSorts, _)) => sortCount(As)

  // ---------------------------------------------------------------- 4. matching
  //
  // match(Fa, L, T): a left side L against a ground term T.
  //   matched(Th): every element of T is in L at the valuation Th (a Map from L's element
  //     variables to subterms of T);
  //   apart: no element of T is in L at any valuation;
  //   undecided(A): which holds rests on a fact the text does not write; A is the answer it leaves.
  // At a head f against g: apart if f and g are apart. Below a head f: apart if some argument is
  // apart and f is one way. A variable met twice at two subterms: the same subterm, matched if it
  // denotes one element; two subterms, apart if they are apart and every symbol from that head to
  // the two occurrences is one way (each symbol of the head's subpattern, which holds them).

  syntax Match ::= matched(Map)      [symbol(matched)]
                 | "apart"           [symbol(apart)]
                 | undecided(Answer) [symbol(undecided)]
  syntax Acc ::= acc(Map, Bool, Bool, Why) [symbol(acc)]   // the valuation, an argument apart, two occurrences apart, why undecided

  syntax Match ::= match(Facts, KorePattern, KorePattern)            [function, total, symbol(match)]
                 | argsDone(Facts, KorePattern, Acc)                 [function, total, symbol(argsDone)]
                 | headsApart(Why)                                   [function, total, symbol(headsApart)]
  syntax Acc   ::= matchArgs(Facts, KorePatterns, KorePatterns, Acc) [function, total, symbol(matchArgs)]
                 | addMatch(Facts, Acc, Match)                       [function, total, symbol(addMatch)]
                 | mergeSub(Facts, Acc, Map, List)                   [function, total, symbol(mergeSub)]
                 | conflict(Acc, Match)                              [function, total, symbol(conflict)]

  rule match(_, `kore'ElemVar`(X:KoreId, S:KoreSort), T:KorePattern) => matched(`kore'ElemVar`(X, S) |-> T)
  rule match(Fa, `kore'App`(G:KoreSymbolId, _:KoreSorts, _:KorePatterns), `kore'App`(F:KoreSymbolId, _:KoreSorts, _:KorePatterns))
    => headsApart(apartWhy(Fa, F, G))
    requires F =/=K G
  rule match(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), `kore'App`(F, _:KoreSorts, Ts:KorePatterns))
    => argsDone(Fa, `kore'App`(F, Ss, Ps), matchArgs(Fa, Ps, Ts, acc(.Map, false, false, noWhy)))
  rule match(_, _, _) => undecided(unsupported(ticketSlice2())) [owise]   // a form allFormed reads out
  rule headsApart(noWhy) => apart
  rule headsApart(why(A:Answer)) => undecided(A)

  rule matchArgs(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), `kore'Patterns`(T:KorePattern, Ts:KorePatterns), A)
    => matchArgs(Fa, Ps, Ts, addMatch(Fa, A, match(Fa, P, T)))
  rule matchArgs(_, _, _, A) => A [owise]   // the numbers agree: the patterns are valid

  rule addMatch(Fa, A, matched(Th)) => mergeSub(Fa, A, Th, keys_list(Th))
  rule addMatch(_, acc(Th, _, C, W), apart) => acc(Th, true, C, W)
  rule addMatch(_, acc(Th, B, C, W), undecided(A:Answer)) => acc(Th, B, C, worse(W, why(A)))

  rule mergeSub(_, A, _, .List) => A
  rule mergeSub(Fa, acc(Th, B, C, W), Th2, ListItem(V) Vs) => mergeSub(Fa, acc(Th[V <- Th2[V]], B, C, W), Th2, Vs)
    requires notBool V in_keys(Th)
  rule mergeSub(Fa, acc(Th, B, C, W), Th2, ListItem(V) Vs)
    => mergeSub(Fa, acc(Th, B, C, worse(W, valuesIn(Fa, {Th[V]}:>KorePattern))), Th2, Vs)
    requires V in_keys(Th) andBool Th[V] ==K Th2[V]
  rule mergeSub(Fa, acc(Th, B, C, W), Th2, ListItem(V) Vs)
    => mergeSub(Fa, conflict(acc(Th, B, C, W), match(Fa, {Th[V]}:>KorePattern, {Th2[V]}:>KorePattern)), Th2, Vs)
    requires V in_keys(Th) andBool Th[V] =/=K Th2[V]
  rule conflict(acc(Th, B, _, W), apart) => acc(Th, B, true, W)
  rule conflict(acc(Th, B, C, W), undecided(A:Answer)) => acc(Th, B, C, worse(W, why(A)))
  rule conflict(A, _) => A [owise]   // two ground subterms that differ never match

  rule argsDone(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), acc(_, B, C, W))
    => apartBelow(oneWayBelow(Fa, F, `kore'App`(F, Ss, Ps), C), W)
    requires B orBool C
  rule argsDone(_, _, acc(_, false, false, why(A:Answer))) => undecided(A)
  rule argsDone(_, _, acc(Th, false, false, noWhy)) => matched(Th)
  rule argsDone(_, _, _) => undecided(unsupported(ticketSlice2())) [owise]
  // The symbols that must be one way for an apart argument (C false) or two apart occurrences (C
  // true) to make the head apart: the head alone, or every symbol of the head's subpattern. Before
  // KK-POSTL6 this was oneWayAll over SetItem(F) or over symsOf(P); oneWayAll of one symbol is
  // worse(oneWayWhy(Fa, F), noWhy), which is oneWayWhy(Fa, F) (every rank is at least noWhy's),
  // and oneWayIn walks the symbols symsOf collected (oneWayIn, above).
  syntax Why ::= oneWayBelow(Facts, KoreSymbolId, KorePattern, Bool) [function, total, symbol(oneWayBelow)]
  rule oneWayBelow(Fa, F:KoreSymbolId, _, false) => oneWayWhy(Fa, F)
  rule oneWayBelow(Fa, _, P:KorePattern, true) => oneWayIn(Fa, P)
  syntax Match ::= apartBelow(Why, Why) [function, total, symbol(apartBelow)]
  rule apartBelow(noWhy, _) => apart
  rule apartBelow(why(A:Answer), W) => undecidedOf(worse(why(A), W))
  syntax Match ::= undecidedOf(Why) [function, total, symbol(undecidedOf)]
  rule undecidedOf(why(A:Answer)) => undecided(A)
  rule undecidedOf(noWhy) => undecided(unsupported(ticketSlice2()))

  syntax KorePattern  ::= subst(Map, KorePattern)    [function, total, symbol(subst)]
  syntax KorePatterns ::= substAll(Map, KorePatterns) [function, total, symbol(substAll)]
  rule subst(Th, `kore'ElemVar`(X:KoreId, S:KoreSort)) => {Th[`kore'ElemVar`(X, S)]}:>KorePattern
    requires `kore'ElemVar`(X, S) in_keys(Th)
  rule subst(Th, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => `kore'App`(F, Ss, substAll(Th, Ps))
  rule subst(_, P:KorePattern) => P [owise]
  rule substAll(_, .KorePatterns) => .KorePatterns
  rule substAll(Th, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => `kore'Patterns`(subst(Th, P), substAll(Th, Ps))

  // ---------------------------------------------------------------- 5. the search
  //
  // One term at a time, from the start, each term once. At a term T, each rule's verdict:
  //   - the least number of a rule that matches T (t02 (1): a rule of a larger number is guarded by
  //     it at every element of T, and one of a smaller number does not match);
  //   - a rule whose verdict is undecided and whose number is not larger than that (or any, where
  //     none matches) leaves the successors of T open: the answer is its reason;
  //   - no rule matches: T is final (t02 (2): no element of T is in any rule's left side, so none
  //     has a successor; and no rule applies to it, t06);
  //   - otherwise the successors of T are the right sides, at their valuations, of the rules of
  //     that number (each a successor, t02 (1)), each of which must denote one element, as T must:
  //     every element of T has a successor in the one element of the result (the result
  //     restriction (3) keeps the instance, its \ceil holding), and by the closure no other. Where
  //     a result has one element, App' of kk:t03-applied-rule-blocks's two readings holds at T
  //     alike, so t03's point does not bear.
  // Each term the step reaches is of the start's sort, since a rule's two sides are of its sort.

  syntax Least ::= "noLeast" [symbol(noLeast)]
                 | least(Int) [symbol(least)]
  syntax Res ::= res(Int, Match, KorePattern) [symbol(res)]   // a rule's number, verdict, right side

  syntax List ::= results(Facts, List, KorePattern) [function, total, symbol(results)]
  rule results(_, .List, _) => .List
  rule results(Fa, ListItem(rl(I, L:KorePattern, R:KorePattern)) Rs, T:KorePattern)
    => ListItem(res(I, match(Fa, L, T), R)) results(Fa, Rs, T)
  rule results(Fa, ListItem(_) Rs, T:KorePattern) => results(Fa, Rs, T) [owise]

  syntax Least ::= leastMatched(List, Least) [function, total, symbol(leastMatched)]
  rule leastMatched(.List, Lo) => Lo
  rule leastMatched(ListItem(res(I, matched(_), _)) Rs, noLeast) => leastMatched(Rs, least(I))
  rule leastMatched(ListItem(res(I, matched(_), _)) Rs, least(J)) => leastMatched(Rs, least(I)) requires numLess(I, J)
  rule leastMatched(ListItem(_) Rs, Lo) => leastMatched(Rs, Lo) [owise]

  syntax Why ::= relevantWhy(List, Least) [function, total, symbol(relevantWhy)]
  syntax Bool ::= relevantAt(Int, Least) [function, total, symbol(relevantAt)]
  rule relevantAt(_, noLeast) => true
  rule relevantAt(I, least(J)) => notBool numLess(J, I)
  rule relevantWhy(.List, _) => noWhy
  rule relevantWhy(ListItem(res(I, undecided(A:Answer), _)) Rs, Lo) => worse(why(A), relevantWhy(Rs, Lo))
    requires relevantAt(I, Lo)
  rule relevantWhy(ListItem(_) Rs, Lo) => relevantWhy(Rs, Lo) [owise]

  syntax List ::= successors(List, Int) [function, total, symbol(successors)]
  rule successors(.List, _) => .List
  rule successors(ListItem(res(I, matched(Th), R:KorePattern)) Rs, J) => ListItem(subst(Th, R)) successors(Rs, J)
    requires notBool numLess(I, J) andBool notBool numLess(J, I)
  rule successors(ListItem(_) Rs, J) => successors(Rs, J) [owise]

  // The successors not seen yet, each once.
  syntax List ::= unseen(List, Set) [function, total, symbol(unseen)]
  rule unseen(.List, _) => .List
  rule unseen(ListItem(U) Us, Seen) => ListItem(U) unseen(Us, Seen SetItem(U)) requires notBool U in Seen
  rule unseen(ListItem(U) Us, Seen) => unseen(Us, Seen) requires U in Seen
  syntax Set ::= listSet(List) [function, total, symbol(listSet)]
  rule listSet(.List) => .Set
  rule listSet(ListItem(U) Us) => SetItem(U) |Set listSet(Us)

  syntax Answer ::= whyAnswer(Why) [function, total, symbol(whyAnswer)]
  rule whyAnswer(why(A:Answer)) => A
  rule whyAnswer(noWhy) => unsupported(ticketSlice2())

  syntax KItem ::= "stepFrom"                                        [symbol(stepFrom)]
                 | sortChecked(SortOf, KorePattern)                  [symbol(sortChecked)]
                 | groundChecked(Bool, KoreSort, KorePattern)        [symbol(groundChecked)]
                 | prepared(Prep, KorePattern)                       [symbol(prepared)]
                 | explore(Facts, List, List, Set, Set)              [symbol(explore)]   // facts, rules, to visit, seen, finals
                 | judged(Facts, List, KorePattern, List, Least, List, Set, Set) [symbol(judged)]
                 | stepped(Facts, List, KorePattern, List, List, Set, Set)       [symbol(stepped)]

  // The start: a pattern of the theory, its sort S read as any pattern's. A start no condition of
  // validity admits is a pattern of no theory; no entry rules what a step from it is
  // (KK-WAVE0-L2). Its constructs are slice 1's, and it is ground.
  rule <k> stepFrom => sortChecked(sortOf(names(So, Sy), P), P) </k>
       <start> P:KorePattern </start>
       <sorts> So </sorts>
       <symbols> Sy </symbols>
  rule <k> sortChecked(sorted(S:KoreSort, pass), P:KorePattern) => groundChecked(ctorTerm(Sy, At, P, false), S, P) </k>
       <symbols> Sy </symbols>
       <attrs> At </attrs>
  rule <k> sortChecked(sorted(_, partial(T)), _) => .K </k>
       <answer> _ => unsupported(T) </answer>
  rule <k> sortChecked(unsorted(partial(T)), _) => .K </k>
       <answer> _ => unsupported(T) </answer>
  rule <k> sortChecked(_, _) => .K </k>
       <answer> _ => unsupported(ticketUnruled()) </answer>
    [owise]

  rule <k> groundChecked(false, _, _) => .K </k>
       <answer> _ => unsupported(ticketSlice2()) </answer>
  rule <k> groundChecked(true, S:KoreSort, P:KorePattern) => prepared(prepare(Sy, At, Hs, S), P) </k>
       <symbols> Sy </symbols>
       <attrs> At </attrs>
       <rules> Hs </rules>

  rule <k> prepared(stopWith(A:Answer), _) => .K </k>
       <answer> _ => A </answer>
  rule <k> prepared(ready(Rs), P:KorePattern)
        => explore(factsOf(St, facts(.Set, .Set, .Set, At, Sy)), Rs, ListItem(P), SetItem(P), .Set) </k>
       <symbols> Sy </symbols>
       <attrs> At </attrs>
       <stated> St </stated>

  rule <k> explore(_, _, .List, _, Fs) => .K </k>
       <answer> _ => done(Fs) </answer>
  rule <k> explore(Fa, Rs, ListItem(T:KorePattern) Q, Seen, Fs)
        => judged(Fa, Rs, T, results(Fa, Rs, T), leastMatched(results(Fa, Rs, T), noLeast), Q, Seen, Fs) </k>

  rule <k> judged(_, _, _, Res, Lo, _, _, _) => .K </k>
       <answer> _ => whyAnswer(relevantWhy(Res, Lo)) </answer>
    requires relevantWhy(Res, Lo) =/=K noWhy
  rule <k> judged(Fa, Rs, T:KorePattern, Res, noLeast, Q, Seen, Fs) => explore(Fa, Rs, Q, Seen, Fs SetItem(T)) </k>
    requires relevantWhy(Res, noLeast) ==K noWhy
  rule <k> judged(Fa, Rs, T:KorePattern, Res, least(I), Q, Seen, Fs) => stepped(Fa, Rs, T, successors(Res, I), Q, Seen, Fs) </k>
    requires relevantWhy(Res, least(I)) ==K noWhy

  rule <k> stepped(Fa, _, T:KorePattern, Us, _, _, _) => .K </k>
       <answer> _ => whyAnswer(termsValuesWhy(Fa, ListItem(T) Us)) </answer>
    requires termsValuesWhy(Fa, ListItem(T) Us) =/=K noWhy
  rule <k> stepped(Fa, Rs, T:KorePattern, Us, Q, Seen, Fs) => explore(Fa, Rs, Q unseen(Us, Seen), Seen |Set listSet(Us), Fs) </k>
    requires termsValuesWhy(Fa, ListItem(T) Us) ==K noWhy

endmodule
