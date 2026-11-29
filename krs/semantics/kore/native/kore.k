// kore.k: KORE in K, read natively. Module KORE-NATIVE, over KORE's grammar (kore-syntax.k).
//
// The program is the real KORE text of a case, with no encoder. Four inputs:
//   $DEF    the text, a KoreDefinition;
//   $PGM    the start pattern, a KorePattern;
//   $MODULE the name of the module whose theory is read, a KoreId; $READINGS the hypotheses, a KorePattern (section 14).
//
// This is the reader (WAVE0-PLAN lanes L2 and L2b): the validity of the whole text, every module
// in its own scope, as far as the catalogue rules it; the theory of $MODULE, its module scope and
// its signature by name; and the kinds of its axioms. Then the step (lane L3): the final
// configurations from $PGM under that theory ("the step", below).
//
// The answer cell holds one of
//   done(Fs)        the final configurations from the start, a Set of KorePattern;
//   open(Ids)       a named silence: the Set of the catalogue entries whose readings give
//                   different ends (../SCHEMA.md 2.3, `open`), one id or several;
//   nomodel(Id)     the theory has no model at a point the run reaches, by the settled entry Id;
//   refused(Id)    the text is not a valid KORE definition, by the catalogue entry Id;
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
  imports MINT    // the host's machine integers, applied inside one application (MINTSLICE, section 11)
  imports BYTES
  imports FLOAT   // FLOATSLICE: the host's Float, applied inside one application (HOOK-PLAN rule 5)

  // ---------------------------------------------------------------- answers

  syntax Answer ::= done(Set)           [symbol(done)]
                  | open(Set)           [symbol(open)]
                  | nomodel(String)     [symbol(nomodel)]
                  | refused(String)     [symbol(refused)]
                  | unsupported(String) [symbol(unsupported)]
  // Within a run, a named silence is openAt(S), the Set of the ids of the open points met at a
  // point without a fork: a lower bound on the open set only, since no reading was run to its end
  // (section 8, outAnswer). openAt never reaches the answer cell; open(S) there is a set the forks
  // found exactly.
  syntax Answer ::= openAt(Set)         [symbol(openAt)]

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
      <attrs> .Map </attrs>      // symbol or sort name |-> its attributes, a List of KoreApp
      <answer> .K </answer> <readings> $READINGS:KorePattern </readings>   // the hypotheses, never rewritten (section 14)
    </kore>

  // The declared ends (kink's, FLOW.toml [[end]]). done(_), open(_) and nomodel(_) finish: an open
  // answer is a named silence, a nomodel one an inconsistency a settled entry rules. refused(_), a
  // ruled refusal, and unsupported(_), a construct not read yet, each refuse at an end of its own,
  // so no reason's form tells them apart. The reason is the id or ticket, a String. No answer: no class.
  syntax Bool   ::= answerFinished(KoreCell)    [function, total, symbol(answerFinished)]
                  | answerRefused(KoreCell)     [function, total, symbol(answerRefused)]
                  | answerUnsupported(KoreCell) [function, total, symbol(answerUnsupported)]
  syntax String ::= answerReason(KoreCell)      [function, symbol(answerReason)]
  rule answerFinished(<kore> <answer> done(_) </answer> ... </kore>) => true
  rule answerFinished(<kore> <answer> open(_) </answer> ... </kore>) => true
  rule answerFinished(<kore> <answer> nomodel(_) </answer> ... </kore>) => true
  rule answerFinished(_) => false [owise]
  rule answerRefused(<kore> <answer> refused(_) </answer> ... </kore>) => true
  rule answerRefused(_) => false [owise]
  rule answerUnsupported(<kore> <answer> unsupported(_) </answer> ... </kore>) => true
  rule answerUnsupported(_) => false [owise]
  rule answerReason(<kore> <answer> refused(R) </answer> ... </kore>) => R
  rule answerReason(<kore> <answer> unsupported(T) </answer> ... </kore>) => T

  // The tickets of an unsupported answer.
  //   KK-WAVE0-S2's tickets: a construct a later slice reads, each its own ticket (section 10,
  //     native/TICKETS.toml): \mu, \nu, \left-assoc, \right-assoc, a string literal as a pattern,
  //     an alias sentence, a claim sentence; and what the step meets beyond slice 1 ("the step").
  //   KK-WAVE0-L2: the start is not a valid pattern of the theory, which
  //     kk:t463-start-not-valid-pattern now rules refused (not read here yet). Within the reader it
  //     also carries a $MODULE no module of the text has, which the verdict answers
  //     refused(kk:t462-requested-module-absent) since INTEG-E ("the theory of $MODULE").
  //   KK-WAVE0-L3-UNSTATED: the step needs a fact of the symbols that no sentence of the text
  //     states and no entry names ("the step", below).
  syntax String ::= ticketUnruled() [function, total, symbol(ticketUnruled)]
  // KK-WAVE0-S2 is the family of section 10's tickets, and no answer: each construct answers its
  // own whole name, compared as a whole (k-rust-a8, ticket H0b).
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
  // The entries whose rulings refuse a request of a valid text (k-rust-a8's ruling (a), MAINMOD).
  syntax String ::= requestedModuleAbsent() [function, total, symbol(requestedModuleAbsent)]
  rule requestedModuleAbsent() => "kk:t462-requested-module-absent"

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
       <start> _ => P </start> <readings> H:KorePattern </readings> requires readingsCheck(H) ==K rdPass   // else section 14's refusal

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
  // and undeclared comes before ill ("the order of the checks", 5 and 6). Of two partial reasons a
  // construct's ticket wins over KK-WAVE0-L2 (it names a construct, the other a name), and of two
  // construct tickets the lesser: the verdict does not depend on the order of sentences.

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
    requires T2 ==String ticketUnruled() orBool (T1 =/=String ticketUnruled() andBool notBool T2 <String T1)
  rule partial(T1) &&C partial(T2) => partial(T2)
    requires T2 =/=String ticketUnruled() andBool (T1 ==String ticketUnruled() orBool T2 <String T1)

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
    => modulesOf(Ms)::Map [ N:KoreId <- mod(Ss)::ModEntry ]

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
    => visitEntry(Ms, Q, {Ms:Map [ N:KoreId ]}:>ModEntry, scope(V SetItem(N), X, C, L))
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
    => sig(So:Map [ N <- srt(Vs, false) ], Sy, Ax, C)
  rule readSentence(hooked-sort N:KoreId { Vs:KoreSortVars } _:KoreAttrs, sig(So, Sy, Ax, C))
    => sig(So:Map [ N <- srt(Vs, true) ], Sy, Ax, C)
  rule readSentence(symbol `kore'Head`(F:KoreSymbolId, Vs:KoreSortVars) ( As:KoreSorts ) : R:KoreSort _:KoreAttrs,
                    sig(So, Sy, Ax, C))
    => sig(So, Sy:Map [ F <- sym(Vs, As, R, false) ], Ax, C)
  rule readSentence(hooked-symbol `kore'Head`(F:KoreSymbolId, Vs:KoreSortVars) ( As:KoreSorts ) : R:KoreSort _:KoreAttrs,
                    sig(So, Sy, Ax, C))
    => sig(So, Sy:Map [ F <- sym(Vs, As, R, true) ], Ax, C)
  rule readSentence(alias `kore'Head`(F:KoreSymbolId, Vs:KoreSortVars) ( As:KoreSorts ) : R:KoreSort where _:KoreApp := _:KorePattern _:KoreAttrs,
                    sig(So, Sy, Ax, C))
    => sig(So, Sy:Map [ F <- ali(Vs, As, R) ], Ax, C)   // KK-ALIAS: an alias sentence alone does not bear (section 15)
  rule readSentence(axiom { Vs:KoreSortVars } P:KorePattern As:KoreAttrs, sig(So, Sy, Ax, C))
    => sig(So, Sy, Ax ListItem(axiom { Vs } P As), C)
  rule readSentence(`kore'Claim`(_:KoreSortVars, _:KorePattern, _:KoreAttrs), sig(So, Sy, Ax, C))
    => sig(So, Sy, Ax, C &&C partial(ticketClaim()))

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
    => arityOf({So:Map [ N ]}:>SortDecl) =/=Int sortCount(Ss) orBool sortsUndeclared(So, Ss)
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
    => modCheck(declsUndeclared(So, Ss), C &&C checkPatterns(names(So, Sy), axiomPatternsOf(Ss)) &&C aliasBodiesCheck(names(So, Sy), Ss), aliasesFail(names(So, Sy), Ss))
  rule andMod(modCheck(B1, C1, A1), modCheck(B2, C2, A2)) => modCheck(B1 orBool B2, C1 &&C C2, A1 orBool A2)

  // ---------------------------------------------------------------- 7. alias sentences (kk:t419)
  //
  // In an alias sentence alias g{Vs}(A1, ..., An) : R where g{..}(X1, ..., Xm) := P (kore-syntax.md:310-314):
  //   4a  the Xi are variables, of distinct names;
  //   4b  m is n, and each Xi is of the sort Ai;
  //   4c  P is of sort R (that P is a valid pattern is 5 and 6);
  //   4d  every variable free in P, by name and sort, is one of the Xi.
  // An element and a set variable are both variables. Where a sort in P is not read (\mu, \nu, a
  // string, sugar), 4c is not decided: KK-VALIDITY-UNDECIDED-4C (aliasBodiesCheck, 15).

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
    => instOf(Vs, Ss, Th:Map [ V <- S ])
  rule instOf(.KoreSortVars, `kore'Sorts`(_:KoreSort, _:KoreSorts), _) => paramCount
  rule instOf(`kore'SortVars`(_:KoreId, _:KoreSortVars), .KoreSorts, _) => paramCount

  syntax KoreSort  ::= substSort(Map, KoreSort)   [function, total, symbol(substSort)]
  syntax KoreSorts ::= substSorts(Map, KoreSorts) [function, total, symbol(substSorts)]
  rule substSort(Th, V:KoreId) => {Th:Map [ V ]}:>KoreSort requires V in_keys(Th)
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
  // applied is checked as a symbol is, and is read by its meaning (KK-ALIAS, section 15).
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
    requires N in_keys(So) andBool arityOf({So:Map [ N ]}:>SortDecl) ==Int sortCount(Ss)
  rule sortKnown(names(So, Sy), `kore'Sort'App`(N:KoreId, Ss:KoreSorts)) => ill &&C sortsKnown(names(So, Sy), Ss)  // 2
    requires N in_keys(So) andBool arityOf({So:Map [ N ]}:>SortDecl) =/=Int sortCount(Ss)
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
  rule sortOf(_, _:KoreString) => unsorted(partial(ticketString()))

  // Applications: 1a, then 1b.
  rule sortOf(Ns, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => appSort(Ns, F, Ss, Ps)
  rule appSort(names(So, Sy), F:KoreSymbolId, Ss:KoreSorts, Ps)
    => withCheck(declSort(names(So, Sy), {Sy:Map [ F ]}:>SymDecl, Ss, Ps), sortsKnown(names(So, Sy), Ss))
    requires F in_keys(Sy)
  rule appSort(names(So, Sy), F:KoreSymbolId, Ss:KoreSorts, Ps)
    => unsorted(undeclared &&C sortsKnown(names(So, Sy), Ss) &&C checkAll(names(So, Sy), Ps))  // 3
    requires notBool F in_keys(Sy)
  rule declSort(Ns, sym(Vs:KoreSortVars, As:KoreSorts, R:KoreSort, _), Ss:KoreSorts, Ps)
    => instSort(Ns, instOf(Vs, Ss, .Map), As, R, Ps)
  rule declSort(Ns, ali(Vs:KoreSortVars, As:KoreSorts, R:KoreSort), Ss:KoreSorts, Ps)
    => instSort(Ns, instOf(Vs, Ss, .Map), As, R, Ps)   // KK-ALIAS: read by its meaning (section 15)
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
    => unsorted(partial(ticketFixpoint()) &&C checkAny(Ns, P))
  rule sortOf(Ns, \nu { } ( _:KoreSetVar , P:KorePattern ))
    => unsorted(partial(ticketFixpoint()) &&C checkAny(Ns, P))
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
    => unsorted(partial(ticketAssoc()) &&C checkAll(Ns, Ps))
  rule sortOf(Ns, \right-assoc { } ( `kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns) ))
    => unsorted(partial(ticketAssoc()) &&C checkAll(Ns, Ps))

  // A sentence's patterns are checked each at no sort (checkPatterns). Attributes are not
  // patterns of the theory and are not checked: an attribute's symbol has no declaration
  // (sortInjection{}() in kk:t413).

  // ---------------------------------------------------------------- axiom kinds
  //
  // A rewrite axiom is a rule of the step (kk:t02-step-successors, [ruling.kore] (2): only rewrite
  // axioms step), held for it with its attributes, which the step reads (priority, t02 (1)). Any
  // other axiom is stated: closure (2) takes only rewrite axioms, so no other axiom is a rule or a
  // competitor. A stated axiom bears on the successors only through what it states: the facts
  // (section 3), and the values of function applications that the equation axioms and the
  // equalities state (sections 6 and 7).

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

  // ---------------------------------------------------------------- errata: written sentences the theory leaves out
  //
  // A compiler erratum is a written sentence that the K text does not state, ruled by its exact
  // form; the theory read leaves it out whoever wrote the text, by the id of the entry that rules
  // it. Three entries rule one: kk:t100-ctor-unit [ruling.kore] (4), kk:t35-set-concat-overlap
  // [ruling.kore] (4) and kk:t446-cell-collection-nojunk-erratum [ruling.kore] (1).
  // The shape test is one function, erratumOf. It reads an axiom's sort variables and its pattern,
  // never the axiom's attributes (each entry: "the sentence is the form"), and gives the id of the
  // entry whose form the sentence has, or "" where it has none, or ticketUnitUndeclared() where it
  // has t100's form only at symbols whose unit attributes name nothing ("t100 (4)'s condition on
  // c", below), or ticketErratumParametric() where it is t100's form but for the axiom's sort
  // parameters (errataCheck answers both tickets). Each entry's form is stated by its
  // own rules below, which cite it and state nothing beyond it. Variables are matched up to their
  // renaming: a rule binds each by a K variable, so only which of them are the same is read.
  // The filter is applied once, to the axioms of $MODULE's theory before they are sorted by kind
  // (judge, below), so every reader of <rules> and <stated> (the facts, the equation axioms, the
  // equalities, the sentences not read) reads one theory. The validity conditions still read the
  // whole text: an erratum is a sentence of a valid text. A sentence of another form stays in the
  // theory as written, a fact where section 3 reads one: a variant of t100's form with an
  // exchanged inner pair, or whose symbols are applied with sort arguments, t100's sentences at a
  // symbol carrying no unit{}(e{}()), the idempotency axiom under a premise or at a sort that fails
  // t35's test. t100's form with the axiom's sort parameters is no fact: its ticket (above).

  syntax ErrCx    ::= errCx(Map, Map, List)         [symbol(errCx)]     // symbols, attributes, the cell declarations in scope
  syntax CellDecl ::= cellDecl(KoreSorts, KoreSort) [symbol(cellDecl)]  // a symbol declared with cell{}(): argument sorts, result sort
  syntax MaybeSort ::= someSort(KoreSort) [symbol(someSort)]
                     | "noSort"           [symbol(noSort)]

  syntax String ::= erratumOf(ErrCx, KoreSentence) [function, total, symbol(erratumOf)]
  syntax List   ::= keptAxioms(ErrCx, List)        [function, total, symbol(keptAxioms)]   // a List of axiom sentences
                  | cellDecls(List)                [function, total, symbol(cellDecls)]    // a List of KoreSentence
  rule keptAxioms(_, .List) => .List
  rule keptAxioms(Ec, ListItem(S:KoreSentence) L) => ListItem(S) keptAxioms(Ec, L) requires erratumOf(Ec, S) ==String ""
  rule keptAxioms(Ec, ListItem(S:KoreSentence) L) => keptAxioms(Ec, L) requires erratumOf(Ec, S) =/=String ""
  rule keptAxioms(Ec, ListItem(_) L) => keptAxioms(Ec, L) [owise]   // no axiom sentence: none reaches it

  // kk:t100-ctor-unit [ruling.kore] (4)(a): axiom{} \not{S}(\and{S}(c{}(X1, .., Xn), d{}(Y1, .., Ym))),
  // c's application first or second, c a symbol whose declaration carries unit{}(e{}()) for any e
  // (unitMark), d any symbol, the Xi and Yj pairwise different element variables.
  rule erratumOf(errCx(Sy, At, _), axiom { Vs:KoreSortVars } \not { _:KoreSort } ( \and { _:KoreSort } ( `kore'Patterns`(`kore'App`(F:KoreSymbolId, .KoreSorts, Xs:KorePatterns),
                  `kore'Patterns`(`kore'App`(G:KoreSymbolId, .KoreSorts, Ys:KorePatterns), .KorePatterns)) ) ) _:KoreAttrs)
    => t100Of(unitMark(Sy, At, F) |M unitMark(Sy, At, G))
    requires Vs ==K .KoreSortVars andBool (unitMark(Sy, At, F) |M unitMark(Sy, At, G)) =/=K markNone
             andBool distinctVars(Xs, .Set) andBool distinctVars(Ys, varNames(Xs))
  // kk:t100-ctor-unit [ruling.kore] (4)(b): axiom{} \implies{S}(\and{S}(c{}(X1, .., Xn), c{}(Y1, .., Yn)),
  // c{}(\and{S1}(X1, Y1), .., \and{Sn}(Xn, Yn))), each inner pair strictly in the order written
  // (orderedAnds), c carrying unit{}(e{}()), the variables pairwise different element variables.
  rule erratumOf(errCx(Sy, At, _), axiom { Vs:KoreSortVars } \implies { _:KoreSort } ( \and { _:KoreSort } ( `kore'Patterns`(`kore'App`(F:KoreSymbolId, .KoreSorts, Xs:KorePatterns),
                  `kore'Patterns`(`kore'App`(F, .KoreSorts, Ys:KorePatterns), .KorePatterns)) ) , `kore'App`(F, .KoreSorts, Zs:KorePatterns) ) _:KoreAttrs)
    => t100Of(unitMark(Sy, At, F))
    requires Vs ==K .KoreSortVars andBool unitMark(Sy, At, F) =/=K markNone
             andBool distinctVars(Xs, .Set) andBool distinctVars(Ys, varNames(Xs)) andBool orderedAnds(Xs, Ys, Zs)
  // t100 (4)'s parametric variant: (a)'s or (b)'s sentence but for the axiom's sort parameters
  // (axiom{R}, ..). (4) puts it outside the form ("never extended to it by analogy") and makes it a
  // point on which t100 is silent, so it is neither left out by t100's id nor read as written: the
  // theory read answers its ticket (ticketErratumParametric, errataCheck at judge), a named silence.
  // Each rule is exclusive of its axiom{} rule above by Vs alone.
  rule erratumOf(errCx(Sy, At, _), axiom { Vs:KoreSortVars } \not { _:KoreSort } ( \and { _:KoreSort } ( `kore'Patterns`(`kore'App`(F:KoreSymbolId, .KoreSorts, Xs:KorePatterns),
                  `kore'Patterns`(`kore'App`(G:KoreSymbolId, .KoreSorts, Ys:KorePatterns), .KorePatterns)) ) ) _:KoreAttrs)
    => ticketErratumParametric()
    requires Vs =/=K .KoreSortVars andBool (unitMark(Sy, At, F) |M unitMark(Sy, At, G)) =/=K markNone
             andBool distinctVars(Xs, .Set) andBool distinctVars(Ys, varNames(Xs))
  rule erratumOf(errCx(Sy, At, _), axiom { Vs:KoreSortVars } \implies { _:KoreSort } ( \and { _:KoreSort } ( `kore'Patterns`(`kore'App`(F:KoreSymbolId, .KoreSorts, Xs:KorePatterns),
                  `kore'Patterns`(`kore'App`(F, .KoreSorts, Ys:KorePatterns), .KorePatterns)) ) , `kore'App`(F, .KoreSorts, Zs:KorePatterns) ) _:KoreAttrs)
    => ticketErratumParametric()
    requires Vs =/=K .KoreSortVars andBool unitMark(Sy, At, F) =/=K markNone
             andBool distinctVars(Xs, .Set) andBool distinctVars(Ys, varNames(Xs)) andBool orderedAnds(Xs, Ys, Zs)
  // kk:t35-set-concat-overlap [ruling.kore] (4): axiom{R} \equals{S, R}(f{}(K:S, K:S), K:S), up to
  // renaming R and K, f declared with hook{}("SET.concat") (the one hook K's text makes nilpotent
  // today) at (S, S) : S, S passing kk:t405-hook-attribute [ruling.kore] (2)'s test (c1Sym, section
  // 12) and no cell collection's sort by its (5)'s reader's test (instanceSort), stated apart as t35
  // states it.
  rule erratumOf(errCx(Sy, At, Cs), axiom { `kore'SortVars`(R:KoreId, .KoreSortVars) } \equals { S:KoreSort , R } (
                  `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(K:KoreId, S), `kore'Patterns`(`kore'ElemVar`(K, S), .KorePatterns))) ,
                  `kore'ElemVar`(K, S) ) _:KoreAttrs)
    => "kk:t35-set-concat-overlap"
    requires hookOf(At, F) ==String "SET.concat" andBool c1Sym(Sy, At, F) andBool sigSSS(Sy, F, S)
             andBool instanceSort(Sy, At, Cs, S) ==K noSort
  // kk:t446-cell-collection-nojunk-erratum [ruling.kore] (1): axiom{} \or{Y}(\exists{Y}(V:C, inj{C, Y}(V:C)),
  // \bottom{Y}()), up to renaming V, inj the symbol declared with sortInjection{}(), Y a cell
  // collection's sort and C its instance sort by kk:t405-hook-attribute [ruling.kore] (5)'s reader's
  // test (instanceSort).
  rule erratumOf(errCx(Sy, At, Cs), axiom { Vs:KoreSortVars } \or { Y:KoreSort } ( `kore'Patterns`(
                  \exists { Y } ( `kore'ElemVar`(V:KoreId, C:KoreSort) , `kore'App`(I:KoreSymbolId, `kore'Sorts`(C, `kore'Sorts`(Y, .KoreSorts)), `kore'Patterns`(`kore'ElemVar`(V, C), .KorePatterns)) ),
                  `kore'Patterns`(\bottom { Y } ( ), .KorePatterns)) ) _:KoreAttrs)
    => "kk:t446-cell-collection-nojunk-erratum"
    requires Vs ==K .KoreSortVars andBool symHas(At, I, #token("sortInjection", "KoreId"))
             andBool instanceSort(Sy, At, Cs, Y) ==K someSort(C)
  rule erratumOf(_, _) => "" [owise]

  // The pairs of t100 (4)(b)'s conclusion: \and{Si}(Xi, Yi), Xi first.
  syntax Bool ::= orderedAnds(KorePatterns, KorePatterns, KorePatterns) [function, total, symbol(orderedAnds)]
  rule orderedAnds(.KorePatterns, .KorePatterns, .KorePatterns) => true
  rule orderedAnds(`kore'Patterns`(X:KorePattern, Xs:KorePatterns), `kore'Patterns`(Y:KorePattern, Ys:KorePatterns),
                   `kore'Patterns`(\and { _:KoreSort } ( `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)) ), Zs:KorePatterns))
    => A ==K X andBool B ==K Y andBool orderedAnds(Xs, Ys, Zs)
  rule orderedAnds(_, _, _) => false [owise]

  // t100 (4)'s condition on c: an attribute unit{}(e{}()) on its declaration, for any e. A symbol's
  // attributes are its symbol or hooked-symbol sentence's (symAttrs); a sort's unit{}() is no
  // symbol's (a sort and a symbol never share a name, section 1). unitMark gives markNamed where
  // some such attribute names a symbol declared in scope, markUnnamed where every such attribute
  // names none, markNone where there is no such attribute. An e declared nowhere names nothing, so
  // whether c carries unit{}(e()) is not read (a8's ruling on KERR Q3, 2026-11-27): a sentence of
  // (a)'s or (b)'s form at such symbols alone gives ticketUnitUndeclared, not t100's id (t100Of),
  // and the theory read answers unsupported with it (errataCheck, at judge). In (a) the mark of
  // the two applications is joined (|M), so a declared unit at either symbol, in either order of
  // the conjuncts, makes the sentence t100's erratum.
  syntax UnitMark ::= "markNone"    [symbol(markNone)]
                    | "markNamed"   [symbol(markNamed)]
                    | "markUnnamed" [symbol(markUnnamed)]
  syntax UnitMark ::= unitMark(Map, Map, KoreSymbolId)  [function, total, symbol(unitMark)]   // symbols, attributes
                    | markIn(Map, List, UnitMark)        [function, total, symbol(markIn)]
                    | markOf(Bool)                       [function, total, symbol(markOf)]
  syntax UnitMark ::= UnitMark "|M" UnitMark             [function, total, left, symbol(joinMark)]
  rule unitMark(Sy, At, F:KoreSymbolId) => markIn(Sy, {At:Map [ F ]}:>List, markNone) requires F in_keys(At)
  rule unitMark(_, At, F:KoreSymbolId) => markNone requires notBool F in_keys(At)
  rule markIn(_, .List, M) => M
  rule markIn(Sy, ListItem(`kore'App`(U:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(E:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns))) L, M)
    => markIn(Sy, L, M |M markOf(E in_keys(Sy))) requires U ==K #token("unit", "KoreId")
  rule markIn(Sy, ListItem(_) L, M) => markIn(Sy, L, M) [owise]
  rule markOf(true)  => markNamed
  rule markOf(false) => markUnnamed
  rule markNone    |M M           => M
  rule markNamed   |M _           => markNamed
  rule markUnnamed |M markNamed   => markNamed
  rule markUnnamed |M markUnnamed => markUnnamed
  rule markUnnamed |M markNone    => markUnnamed
  syntax String ::= t100Of(UnitMark) [function, total, symbol(t100Of)]
  rule t100Of(markNamed)   => "kk:t100-ctor-unit"
  rule t100Of(markUnnamed) => ticketUnitUndeclared()
  rule t100Of(markNone)    => ""
  // The theory read is unsupported where some axiom has t100's form at symbols whose unit
  // attributes name nothing (above), or is t100's parametric variant (above): erratumOf gives a
  // ticket there, not an id, and the sentence is neither left out by an entry nor read.
  syntax Check ::= errataCheck(ErrCx, List) [function, total, symbol(errataCheck)]   // a List of axiom sentences
  syntax Bool  ::= errataTicket(String)     [function, total, symbol(errataTicket)]
  rule errataTicket(T) => T ==String ticketUnitUndeclared() orBool T ==String ticketErratumParametric()
  rule errataCheck(_, .List) => pass
  rule errataCheck(Ec, ListItem(S:KoreSentence) L) => partial(erratumOf(Ec, S)) &&C errataCheck(Ec, L)
    requires errataTicket(erratumOf(Ec, S))
  rule errataCheck(Ec, ListItem(_) L) => errataCheck(Ec, L) [owise]

  // t35's signature (S, S) : S.
  syntax Bool ::= sigSSS(Map, KoreSymbolId, KoreSort) [function, total, symbol(sigSSS)]
                | declSSS(SymDecl, KoreSort)          [function, total, symbol(declSSS)]
  rule sigSSS(Sy, F:KoreSymbolId, S:KoreSort) => declSSS({Sy:Map [ F ]}:>SymDecl, S) requires F in_keys(Sy)
  rule sigSSS(Sy, F:KoreSymbolId, _) => false requires notBool F in_keys(Sy)
  rule declSSS(sym(.KoreSortVars, `kore'Sorts`(S1:KoreSort, `kore'Sorts`(S2:KoreSort, .KoreSorts)), S3:KoreSort, _), S:KoreSort)
    => S1 ==K S andBool S2 ==K S andBool S3 ==K S
  rule declSSS(_, _) => false [owise]

  // kk:t405-hook-attribute [ruling.kore] (5)'s reader's test, from the written text alone. A sort S
  // with no sort parameter declared with hook{}("SET.Set") or hook{}("MAP.Map") is a cell
  // collection's sort where (a) S is the argument sort of a symbol declared with cell{}() (read as
  // one argument, S: a reading this lane added from (a)'s "the argument sort", which states no
  // number of arguments; not settled, KERR Q2), and (b) the symbol S's element{}() attribute names is declared at (C) for SET.Set,
  // at (K, C) for MAP.Map, C the result sort of a symbol declared with cell{}() (the instance) and,
  // for MAP.Map, K that symbol's first argument sort. instanceSort gives C, or noSort where S fails.
  syntax MaybeSort ::= instanceSort(Map, Map, List, KoreSort)     [function, total, symbol(instanceSort)]
                     | instanceBy(Map, List, KoreSort, String, ElemOf) [function, total, symbol(instanceBy)]
                     | instanceAt(List, KoreSort, String, SymDecl) [function, total, symbol(instanceAt)]
  rule instanceSort(Sy, At, Cs, `kore'Sort'App`(N:KoreId, .KoreSorts))
    => instanceBy(Sy, Cs, `kore'Sort'App`(N, .KoreSorts), "SET.Set", elemOf({At:Map [ N ]}:>List, noElem))
    requires N in_keys(At) andBool hookIs(At, N, "SET.Set")
  rule instanceSort(Sy, At, Cs, `kore'Sort'App`(N:KoreId, .KoreSorts))
    => instanceBy(Sy, Cs, `kore'Sort'App`(N, .KoreSorts), "MAP.Map", elemOf({At:Map [ N ]}:>List, noElem))
    requires N in_keys(At) andBool hookIs(At, N, "MAP.Map") andBool notBool hookIs(At, N, "SET.Set")   // exclusive of the rule above as written, so the pair joins
  rule instanceSort(_, _, _, _) => noSort [owise]
  rule instanceBy(Sy, Cs, S:KoreSort, H, elemIs(E:KoreSymbolId)) => instanceAt(Cs, S, H, {Sy:Map [ E ]}:>SymDecl) requires E in_keys(Sy)
  rule instanceBy(_, _, _, _, _) => noSort [owise]
  rule instanceAt(Cs, S:KoreSort, "SET.Set", sym(_, `kore'Sorts`(C:KoreSort, .KoreSorts), _, _)) => someSort(C)
    requires collCell(Cs, S) andBool keyedInst(Cs, noSort, C)
  rule instanceAt(Cs, S:KoreSort, "MAP.Map", sym(_, `kore'Sorts`(K:KoreSort, `kore'Sorts`(C:KoreSort, .KoreSorts)), _, _)) => someSort(C)
    requires collCell(Cs, S) andBool keyedInst(Cs, someSort(K), C)
  rule instanceAt(_, _, _, _) => noSort [owise]
  // (a): a cell symbol at (S), one argument by the lane's reading above; (b): a cell symbol of result
  // C, and of first argument K where K is given.
  syntax Bool ::= collCell(List, KoreSort)             [function, total, symbol(collCell)]
                | keyedInst(List, MaybeSort, KoreSort) [function, total, symbol(keyedInst)]
                | firstIs(KoreSorts, MaybeSort)        [function, total, symbol(firstIs)]
  rule collCell(.List, _) => false
  rule collCell(ListItem(cellDecl(As:KoreSorts, _)) L, S:KoreSort) => As ==K `kore'Sorts`(S, .KoreSorts) orBool collCell(L, S)
  rule collCell(ListItem(_) L, S:KoreSort) => collCell(L, S) [owise]
  rule keyedInst(.List, _, _) => false
  rule keyedInst(ListItem(cellDecl(As:KoreSorts, R:KoreSort)) L, K, C:KoreSort) => (R ==K C andBool firstIs(As, K)) orBool keyedInst(L, K, C)
  rule keyedInst(ListItem(_) L, K, C:KoreSort) => keyedInst(L, K, C) [owise]
  rule firstIs(_, noSort) => true
  rule firstIs(`kore'Sorts`(A:KoreSort, _:KoreSorts), someSort(K:KoreSort)) => A ==K K
  rule firstIs(_, _) => false [owise]
  // The symbols declared with cell{}() among the sentences in scope, in their order.
  rule cellDecls(.List) => .List
  rule cellDecls(ListItem(symbol `kore'Head`(_:KoreSymbolId, _:KoreSortVars) ( As:KoreSorts ) : R:KoreSort `kore'Attrs`(Al:KoreAppList)) L)
    => ListItem(cellDecl(As, R)) cellDecls(L) requires hasBare(attrList(Al), #token("cell", "KoreId"))
  rule cellDecls(ListItem(hooked-symbol `kore'Head`(_:KoreSymbolId, _:KoreSortVars) ( As:KoreSorts ) : R:KoreSort `kore'Attrs`(Al:KoreAppList)) L)
    => ListItem(cellDecl(As, R)) cellDecls(L) requires hasBare(attrList(Al), #token("cell", "KoreId"))
  rule cellDecls(ListItem(_) L) => cellDecls(L) [owise]

  // ---------------------------------------------------------------- the unit law (kk:t100-ctor-unit [ruling.kore] (2))
  //
  // A convention keyed on unit{}(): at a symbol c : S, S -> S, declared by a symbol or hooked-symbol
  // sentence with no sort parameters, whose attributes hold exactly one unit attribute, unit{}(e{}()),
  // e a symbol of no argument and result sort S, the theory holds c(K, e()) = K and c(e(), K) = K.
  // unitOf gives unitLaw(e) there; noUnit where the declaration carries no unit attribute; and
  // unitOther at a declaration of another shape (other arities or sorts, an argument that is no such
  // application, more than one unit attribute), where t100 states no form of the law and no entry
  // holds the point (ticketUnitShape, native/TICKETS.toml).
  // Where the step reads it. A constructor application's value (evUnit, section 7): c(V, e()) is V
  // and c(e(), V) is V, the arguments evaluated first, so every term the step reaches holds no
  // application of c with an argument e(). At a function symbol the equations do not read the law
  // (ticketUnitFn). A hooked symbol's value is its hook's (sections 9 and 12): C1's SET.concat and
  // MAP.concat give their unit as the law does. A left side or an equation's argument pattern that
  // applies a symbol carrying a unit attribute and holds a variable is not matched (section 4,
  // ticketUnitMatch): under the law c(X, Y) holds an element t at X = t, Y = e as well, so a syntactic
  // match would miss valuations.
  // unitUndeclared: a unit attribute unit{}(e{}()) whose e is declared nowhere in scope. It names
  // nothing (c(K, e()) is no pattern of the text), so no law is read, and the answer is
  // ticketUnitUndeclared (a8's ruling on KERR Q3, 2026-11-27); it comes before the shape test.
  syntax UnitLaw ::= "noUnit"               [symbol(noUnit)]
                   | unitLaw(KoreSymbolId)  [symbol(unitLaw)]
                   | "unitOther"            [symbol(unitOther)]
                   | "unitUndeclared"       [symbol(unitUndeclared)]
  syntax UnitLaw ::= unitOf(Map, Map, KoreSymbolId)       [function, total, symbol(unitOf)]   // symbols, attributes
                   | unitAt(Map, SymDecl, List)            [function, total, symbol(unitAt)]
  syntax List ::= unitAttrs(List) [function, total, symbol(unitAttrs)]
  // unitOf's condition reads only operands defined at every F (in_keys, symHasNamed); F's
  // declaration and attributes are looked up after it holds (symHasNamed holds only where
  // F in_keys(At)), and unitBy tells an undeclared unit from a declared one. So no condition reads
  // At[F] where F has no attributes, and its value does not hang on whether andBool skips it.
  syntax UnitLaw ::= unitBy(Map, SymDecl, List) [function, total, symbol(unitBy)]   // symbols, F's declaration, its unit attributes
  rule unitOf(Sy, At, F:KoreSymbolId) => unitBy(Sy, {Sy:Map [ F ]}:>SymDecl, unitAttrs({At:Map [ F ]}:>List))
    requires F in_keys(Sy) andBool symHasNamed(At, F, #token("unit", "KoreId"))
  rule unitOf(_, _, _) => noUnit [owise]
  rule unitBy(Sy, _, Us) => unitUndeclared requires markIn(Sy, Us, markNone) ==K markUnnamed
  rule unitBy(Sy, D:SymDecl, Us) => unitAt(Sy, D, Us) requires markIn(Sy, Us, markNone) =/=K markUnnamed
  rule unitAt(Sy, sym(.KoreSortVars, `kore'Sorts`(S:KoreSort, `kore'Sorts`(S, .KoreSorts)), S, _),
              ListItem(`kore'App`(_:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(E:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns))))
    => unitLaw(E) requires E in_keys(Sy) andBool {Sy:Map [ E ]}:>SymDecl ==K sym(.KoreSortVars, .KoreSorts, S, false)
  rule unitAt(Sy, sym(.KoreSortVars, `kore'Sorts`(S:KoreSort, `kore'Sorts`(S, .KoreSorts)), S, _),
              ListItem(`kore'App`(_:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(E:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns))))
    => unitLaw(E) requires E in_keys(Sy) andBool {Sy:Map [ E ]}:>SymDecl ==K sym(.KoreSortVars, .KoreSorts, S, true)
  rule unitAt(_, _, _) => unitOther [owise]
  rule unitAttrs(.List) => .List
  rule unitAttrs(ListItem(A:KoreApp) L) => ListItem(A) unitAttrs(L) requires attrNamed(A, #token("unit", "KoreId"))
  rule unitAttrs(ListItem(_) L) => unitAttrs(L) [owise]

  syntax String ::= ticketUnitShape() [function, total, symbol(ticketUnitShape)]   // t100 states no form of the law at the declaration
                  | ticketUnitFn()    [function, total, symbol(ticketUnitFn)]      // the law at a function symbol, which the equations do not read
                  | ticketUnitMatch() [function, total, symbol(ticketUnitMatch)]   // a pattern with a variable under a unit symbol
                  | ticketUnitUndeclared() [function, total, symbol(ticketUnitUndeclared)]   // unit{}(e{}()) with e declared nowhere in scope
                  | ticketErratumParametric() [function, total, symbol(ticketErratumParametric)]   // t100 (4)'s form but for the axiom's sort parameters
  rule ticketUnitUndeclared() => "KK-UNIT-UNDECLARED"
  rule ticketErratumParametric() => "KK-ERRATUM-PARAMETRIC"
  rule ticketUnitShape() => "KK-UNIT-SHAPE"
  rule ticketUnitFn()    => "KK-UNIT-FN"
  rule ticketUnitMatch() => "KK-UNIT-MATCH"

  // ---------------------------------------------------------------- the theory of $MODULE
  //
  // Reached only when the text meets every validity condition (1 to 7); Cm is pass or partial, the
  // verdict on every module's patterns and on the sentence kinds in each module's scope. $MODULE's
  // scope gives the signature and the axioms of the theory read; a $MODULE no module has is
  // partial(KK-WAVE0-L2), with its name in <missing>, which the verdict answers refused by
  // kk:t462-requested-module-absent where no construct ticket stands beside it.

  syntax KItem ::= read(Scope, Check)  [symbol(read)]
                 | judge(Sig, Check, Map, List) [symbol(judge)]   // KK-ALIAS: the alias definitions in scope (section 15); the cell declarations in scope, for the errata
                 | verdict(Check, List) [symbol(verdict)]

  rule <k> read(scope(_, X, C, L), Cm) => judge(readSentences(L, sig(.Map, .Map, .List, C)), Cm, aliasDefs(L), cellDecls(L)) </k>
       <missing> _ => X </missing>
       <attrs> _ => sortAttrs(L, symAttrs(L)) </attrs>

  // The axioms of the theory: the written ones but the errata ("errata", above), then each kept one
  // read through its aliases (section 15). An erratum is a written sentence by its exact form, so the
  // errata are found among the axioms as written, before any alias is expanded.
  // kk:t100-ctor-unit [ruling.kore] (4)(a): the errata filter comes before alias reading, since an erratum is defined by a sentence's written form, which decides which sentences are in the theory before any is read for meaning.
  rule <k> judge(sig(So, Sy, Ax, C), Cm, Ad, Cs)
        => aliasRead(axiomsRead(names(So, Sy), Ad, keptAxioms(errCx(Sy, At, Cs), Ax)), C &&C Cm &&C errataCheck(errCx(Sy, At, Cs), Ax), Ad) </k>
       <sorts> _ => So </sorts>
       <symbols> _ => Sy </symbols>
       <attrs> At => At:Map [ cellsKey <- Cs ] </attrs>   // the cell declarations, for c1Sym's cell test (cellsIn, section 12)

  // A $MODULE no module of the text has (MAINMOD, kk:t462-requested-module-absent, settled; k-rust-a8's
  // ruling (a), 2026-11-27, widening refused to a request a valid text cannot answer): refused by
  // that entry. Only where no construct ticket stands beside it (&&C keeps a construct's ticket
  // before KK-WAVE0-L2): a construct not read leaves the text's validity unknown, and t462 rules a
  // valid text. Nothing else reaches the verdict as KK-WAVE0-L2: the start is read after it.
  rule <k> verdict(partial(T), _) => .K </k>
       <missing> X:Set </missing>
       <answer> _ => refused(requestedModuleAbsent()) </answer>
    requires T ==String ticketUnruled() andBool X =/=K .Set
  rule <k> verdict(partial(T), _) => .K </k>
       <missing> X:Set </missing>
       <answer> _ => unsupported(T) </answer>
    requires notBool (T ==String ticketUnruled() andBool X =/=K .Set)
  // A valid text: its axioms by kind, then the step from the start.
  rule <k> verdict(pass, Ax) => stepFrom </k>
       <rules> _ => rulesOf(Ax) </rules>
       <stated> _ => statedOf(Ax) </stated>

  // The attributes of each symbol in scope, by name, a List of KoreApp: the step reads function,
  // hook, constructor and functional there. Each sort's are beside them (sortAttrs, section 9).
  syntax Map ::= symAttrs(List) [function, total, symbol(symAttrs)]  // a List of KoreSentence
  rule symAttrs(.List) => .Map
  rule symAttrs(ListItem(symbol `kore'Head`(F:KoreSymbolId, _:KoreSortVars) ( _:KoreSorts ) : _:KoreSort `kore'Attrs`(Al:KoreAppList)) L)
    => symAttrs(L)::Map [ F <- attrList(Al) ]
  rule symAttrs(ListItem(hooked-symbol `kore'Head`(F:KoreSymbolId, _:KoreSortVars) ( _:KoreSorts ) : _:KoreSort `kore'Attrs`(Al:KoreAppList)) L)
    => symAttrs(L)::Map [ F <- attrList(Al) ]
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
  // written \and{S}(P, \top{S}())), a right side or a start that also applies function symbols
  // (evaluated, sections 6 to 8), and the attributes priority and owise. Anything else the step
  // meets answers its construct's ticket (section 10), or one of the equation slice's (section 6).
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
  // A fact holds where the text writes its sentence, in the forms below, or where a decided default
  // states it (section 3, "the decided defaults"): where the symbols carry constructor{}() (apart,
  // one way), kk:t396-ctor-attribute-alone's default constructors-for-sort states the fact
  // (ctorApart, ctorOneWay); where kk:t400-ctor-functional's reader's test selects the symbol (one
  // value), t400's default one-value states it (oneValueStated's rule
  // t400-constructor-term-value-count); where the symbol carries injective{}() (one value),
  // kk:t493-injective-attribute-alone's default unique-output states it (injectiveOneValue); where
  // the symbol carries functional{}() (one value), kk:t397-functional-attribute-alone's default
  // functional-axiom states it (oneValueWhy's rule t397-functional-attribute-meaning). Before
  // KDEFAULTS each of t396's and t397's was its entry's open point,
  // openAt(SetItem("kk:t396-ctor-attribute-alone")) or openAt(SetItem("kk:t397-functional-attribute-alone")),
  // a named silence, which the answer gave as unsupported("KK-EQ-OPEN-SET-PARTIAL"); no answer of
  // the step rests on either now. Where the step needs a fact the text does not write and no
  // default states:
  //   - one value at a symbol t400's test does not select (a hooked-symbol or alias sentence, the
  //     result sort SortK{}, or one of function{}(), sortInjection{}(), anywhere{}(), macro{}(),
  //     macro-rec{}(), alias{}(), alias-rec{}()) and that carries neither functional{}() nor
  //     injective{}(); apart where one of the two symbols carries no constructor{}(); one way where
  //     the symbol carries none, injective{}() aside, which states none under t493's default:
  //     under every reading of t396 and t397 nothing states the fact (kk:t396 reason (6),
  //     kk:t397 reason (4); the symbol is a relation, kk:t413-inj-no-subsort-pair (2)), and t400
  //     speaks of no symbol its test leaves out ((3)); the answer is
  //     unsupported("KK-WAVE0-L3-UNSTATED"), a ticket name, not a catalogue id. What the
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
  // bullets); the step reads the facts, the equation axioms and the equalities of sections 6 and
  // 7, and no other one: every verdict above is a consequence of the theory, so it holds in each
  // model of it. Whether the theory has a model is not decided here (WAVE0-PLAN Q13), except at an
  // application the run evaluates, whose values no model makes one (section 7, no model).

  syntax String ::= ticketUnstated()      [function, total, symbol(ticketUnstated)]
                  | priorityNotNumeral()  [function, total, symbol(priorityNotNumeral)]
                  | twoPriorities()       [function, total, symbol(twoPriorities)]
                  | owiseBeside()         [function, total, symbol(owiseBeside)]
                  | ticketSetVarRhs()     [function, total, symbol(ticketSetVarRhs)]
                  | ticketSetVarLhs()     [function, total, symbol(ticketSetVarLhs)]
                  | ctorAlone()           [function, total, symbol(ctorAlone)]
  rule ticketUnstated()     => "KK-WAVE0-L3-UNSTATED"
  rule priorityNotNumeral() => "kk:t409-priority-not-numeral"
  rule twoPriorities()      => "kk:t410-two-priority-attributes"
  rule owiseBeside()        => "kk:t424-rewrite-owise-beside-another-priority"
  // KK-SETVAR-RHS and KK-SETVAR-LHS: a rewrite axiom at the start's sort with a free set variable
  // that the set-variable reading (section 2a) does not read: in its right side, or in its left
  // side under a construct other than symbol applications and \and (prepareAt, setVarTicket).
  rule ticketSetVarRhs()    => "KK-SETVAR-RHS"
  rule ticketSetVarLhs()    => "KK-SETVAR-LHS"
  // KK-T409-RULES: two or more rewrite axioms of t409's form at the start's sort (ruleOrders).
  syntax String ::= ticketT409Rules() [function, total, symbol(ticketT409Rules)]
  rule ticketT409Rules()    => "KK-T409-RULES"
  rule ctorAlone()          => "kk:t396-ctor-attribute-alone"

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
  rule symHas(At, F:KoreSymbolId, N:KoreId) => hasBare({At:Map [ F ]}:>List, N) requires F in_keys(At)
  rule symHas(At, F:KoreSymbolId, _) => false requires notBool F in_keys(At)
  rule symHasNamed(At, F:KoreSymbolId, N:KoreId) => hasNamed({At:Map [ F ]}:>List, N) requires F in_keys(At)
  rule symHasNamed(At, F:KoreSymbolId, _) => false requires notBool F in_keys(At)

  // ---------------------------------------------------------------- 1. a rule's number (t02 (1))
  //
  // priority{}("N"), one argument, a string literal whose string N is one or more of the digits 0
  // to 9 and nothing else, is the number N in decimal: "060" is 60. owise{}() is 200; a rule with
  // neither attribute is 50. Marks that state one number give that number: two priority attributes
  // of one number ("40" and "040"), owise{}() with priority{}("200") (kk:t246-owise-prio200-agree).
  // Marks that state two or more numbers leave the axiom's number open among them (t02 (1)); each
  // stated number is a candidate, and the registry's decided defaults choose one (section 2,
  // ruleNum: KDEFAULTS, k-rust-a8's ruling, 2026-11-27).
  //   badNum: a priority attribute of any other form (not digits only, no argument or several, an
  //     argument that is no string literal, sort parameters): kk:t409-priority-not-numeral's point,
  //     which bears where another rewrite axiom stands at the axiom's sort (badBears, section 2).
  //   unreadNum (ticketAttr): a string literal with an escape, whose string this definition does
  //     not decode; owise in another form than owise{}(); and the axiom's standing as a rule, which
  //     the attributes simplification (a claim, kk:t217-simp-ens) and anywhere change.
  //   nums(Ns, K, Sp): Ns the numbers stated, K the number of priority attributes, Sp their span.
  //     Where Ns holds two or more, the axiom is of kk:t410-two-priority-attributes's form, and
  //     owise{}() beside them adds the 200 it states to the candidates (t02 (1): owise{}() states
  //     200 wherever it stands; t424 reason (6)).
  //   withOwise(Ns, Sp): owise{}() beside priority attributes that state the one number n of Ns, n
  //     not 200: kk:t424-rewrite-owise-beside-another-priority's form, whose candidates are n and
  //     200 (t424 reason (2): priority-attribute and priority-owise). Sp is the span of Ns, so n
  //     alone; spanOf (below) joins 200 to it.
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
  rule unquote(S) => substrString(S, 1, lengthString(S) -Int 1) requires lengthString(S) >=Int 3
  rule unquote(S) => #if lengthString(S) ==Int 2 #then "" #else S #fi requires lengthString(S) <Int 3   // H0b: "\"\"" gives "" with no substrString over an empty range

  syntax Bool ::= digitsOnly(String) [function, total, symbol(digitsOnly)]
                | allDigits(String)  [function, total, symbol(allDigits)]
  rule digitsOnly(S) => S =/=String "" andBool allDigits(S)
  rule allDigits("") => true
  rule allDigits(S) => findString("0123456789", substrString(S, 0, 1), 0) >=Int 0
                       andBool allDigits(substrString(S, 1, lengthString(S)))
    requires S =/=String ""

  // One priority attribute's argument: the number it states, or why it states none.
  syntax Num ::= priorityArg(KoreSorts, KorePatterns) [function, total, symbol(priorityArg)]
               | priorityText(String)               [function, total, symbol(priorityText)] | priorityEsc(Bool, String) [function, total, symbol(priorityEsc)]   // whether a backslash stands, the text
  rule priorityArg(.KoreSorts, `kore'Patterns`(S:KoreString, .KorePatterns)) => priorityText(unquote(kstring(S)))
  rule priorityArg(_, _) => badNum [owise]
  rule priorityEsc(true, _) => unreadNum   // an escape
  rule priorityText(S) => badNum requires S ==String ""   // H0b: tested before findString, not applied at index 0 of an empty text; "" is no digits, as before
  rule priorityEsc(false, S) => nums(SetItem(String2Int(S)), 1, span(String2Int(S), String2Int(S))) requires digitsOnly(S)
  rule priorityText(S) => priorityEsc(findString(S, "\\", 0) >=Int 0, S) requires S =/=String ""
  rule priorityEsc(false, S) => badNum requires notBool digitsOnly(S)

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
  // has a number q with N1 <= q <= N2 (q = N1 or q = N2 moves a tie to a strict order). Elsewhere,
  // the form alone at its sort or beside numbers outside [N1, N2] only, every sentence keeps the
  // one form all candidates give.
  //
  // Where it bears, the registry decides each entry's point (KDEFAULTS, k-rust-a8's ruling,
  // 2026-11-27): a run with no hypotheses computes the decided default, and an alternative reading
  // is an in-place edit of one rule (MUTATIONS.toml, the "-taken" mutations). The axiom then has
  // one number, the one ruleNum gives it (section 2): t410's priority-smaller, its least stated
  // number, and t424's least-candidate policy, its priority attribute's number below 200 and owise's
  // 200 above. So where an axiom of a form has another axiom's number in its interval the step runs
  // as it does where the forms keep their form (prepareAt), and neither entry's point is an end
  // kore.k reaches.
  //
  // Both entries rule one axiom of a form at a sort, and each decided default is stated of every
  // axiom of its form. Where the interval of one axiom of a form holds a candidate of another such
  // axiom and no single number, each of the two has its default's number, so the order of the two
  // is fixed and no choice is left of whether they vary together (KD-T400). Before KD-T400 that
  // case answered the ticket KK-WAVE0-S2-PRIO-PAIR (ticketPrioPair, section 10, now retired), as
  // before KDEFAULTS, and the predicates that told it from the rest (ofForm, overlaps, meets,
  // formMeets, orderVaries, numbersFixed, numbered) are removed with it.
  //   candsOf(M): the numbers an axiom may have; one for an axiom whose number is fixed. Only its
  //     size is read.
  //   spanOf(M): the least and the largest of candsOf(M), as Ints (the span above).
  //   leastOf(Sp) and mostOf(Sp): the least and the largest of a span. mostOf is read by no rule
  //     of kore.k as written; the mutations that take a form's largest number (MUTATIONS.toml,
  //     t410-priority-larger-taken and t410-priority-larger-taken-equation-taken) write it.
  // Attributes that state one number twice ("40" and "040") are that number, of no form.
  syntax Set  ::= candsOf(Num) [function, total, symbol(candsOf)]
  syntax Span ::= spanOf(Num)  [function, total, symbol(spanOf)]
  syntax Int  ::= leastOf(Span) [function, total, symbol(leastOf)]
                | mostOf(Span)  [function, total, symbol(mostOf)]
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

  // ---------------------------------------------------------------- 2. the rules at a sort
  //
  // The rules of the step at the start's sort S: the rewrite axioms of sort S (t02 (2): a rule of
  // another sort is no competitor and steps no element of S; every term the step reaches is of
  // sort S).
  //
  // A rewrite axiom whose sort holds a sort variable stands for its instances, and enters the
  // closure instance by instance, at the sort of each (kk:t02-step-successors [ruling], the closure
  // at two sorts: "A rewrite axiom with sort parameters stands for its instances, and enters (1),
  // (2) and (3) instance by instance, at the sort of each"). Its instances at the start's sort T
  // are those at which its sort S is T: the replacements Th of S's sort variables with
  // substSort(Th, S) = T (matchSort, below; at most one, since each variable of S stands at a
  // place of S that T fixes). Where there is none, no instance of the axiom is of sort T, so it is
  // no competitor at T and steps no element of T, as a rule of another sort (t02 (2)). Where there
  // is one, the instance is the axiom's pattern with every sort it writes replaced at once,
  // its variables' and binders' sorts included (expand, section 15, with no alias and no
  // argument: kk:t480-alias-sort-instance's replacement), and that instance is the rule at T.
  // A sort variable of the axiom that S does not hold is not replaced, as at an axiom whose sort
  // holds none (rule t02-sort-same, below). Rule labels: t02-sort-same, t02-sort-instance,
  // t02-sort-no-instance. Before KDCOREA any such axiom in scope, of whatever sort, answered
  // unsupported("KK-WAVE0-S2-SORTVAR") (ticketSortVar, now produced by no rule; TICKETS.toml).

  syntax NRule ::= nrule(Num, KorePattern, KorePattern) [symbol(nrule)]  // number, left, right
  syntax StepRule ::= rl(Int, KorePattern, KorePattern) [symbol(rl)]

  // matchSort(S, T, Th): the replacement Th of S's sort variables, extended, at which S is T, or
  // noSortMatch. A sort that is a KoreId is a sort variable (kore-syntax.md:145-153). Each rule's
  // conditions are complementary to its siblings', and none reads a Map entry it has not tested.
  syntax SortMatch ::= sortMatch(Map) [symbol(sortMatch)]
                     | "noSortMatch"  [symbol(noSortMatch)]
  syntax SortMatch ::= matchSort(KoreSort, KoreSort, Map)       [function, total, symbol(matchSort)]
                     | matchSorts(KoreSorts, KoreSorts, Map)    [function, total, symbol(matchSorts)]
                     | matchSortsAt(SortMatch, KoreSorts, KoreSorts) [function, total, symbol(matchSortsAt)]
                     | sortBoundAs(KItem, KoreSort, Map)        [function, total, symbol(sortBoundAs)]
  rule matchSort(V:KoreId, T:KoreSort, Th) => sortMatch(Th:Map [ V <- T ]) requires notBool V in_keys(Th)
  rule matchSort(V:KoreId, T:KoreSort, Th) => sortBoundAs(Th:Map [ V ] orDefault V, T, Th) requires V in_keys(Th)
  rule sortBoundAs(B:KItem, T:KoreSort, Th) => sortMatch(Th) requires B ==K T
  rule sortBoundAs(B:KItem, T:KoreSort, _)  => noSortMatch    requires B =/=K T
  rule matchSort(`kore'Sort'App`(N:KoreId, Ss:KoreSorts), `kore'Sort'App`(M:KoreId, Ts:KoreSorts), Th)
    => matchSorts(Ss, Ts, Th) requires N ==K M
  rule matchSort(`kore'Sort'App`(N:KoreId, _:KoreSorts), `kore'Sort'App`(M:KoreId, _:KoreSorts), _)
    => noSortMatch requires N =/=K M
  rule matchSort(`kore'Sort'App`(_:KoreId, _:KoreSorts), _:KoreId, _) => noSortMatch
  rule matchSorts(.KoreSorts, .KoreSorts, Th) => sortMatch(Th)
  rule matchSorts(`kore'Sorts`(S:KoreSort, Ss:KoreSorts), `kore'Sorts`(T:KoreSort, Ts:KoreSorts), Th)
    => matchSortsAt(matchSort(S, T, Th), Ss, Ts)
  rule matchSorts(.KoreSorts, `kore'Sorts`(_:KoreSort, _:KoreSorts), _) => noSortMatch
  rule matchSorts(`kore'Sorts`(_:KoreSort, _:KoreSorts), .KoreSorts, _) => noSortMatch
  rule matchSortsAt(sortMatch(Th), Ss:KoreSorts, Ts:KoreSorts) => matchSorts(Ss, Ts, Th)
  rule matchSortsAt(noSortMatch, _, _) => noSortMatch

  syntax List ::= rulesAt(List, KoreSort) [function, total, symbol(rulesAt)]   // nrule items
                | instRule(SortMatch, List, KorePattern, KorePattern) [function, total, symbol(instRule)]
                | instOut(Num, Exp, Exp) [function, total, symbol(instOut)]
  rule rulesAt(.List, _) => .List
  rule [t02-sort-same]: rulesAt(ListItem(heldRule(_, S:KoreSort, L:KorePattern, R:KorePattern, As)) Hs, T:KoreSort)
    => ListItem(nrule(numOf(As), L, R)) rulesAt(Hs, T)
    requires S ==K T
  rule [t02-sort-instance]: rulesAt(ListItem(heldRule(_, S:KoreSort, L:KorePattern, R:KorePattern, As)) Hs, T:KoreSort)
    => instRule(matchSort(S, T, .Map), As, L, R) rulesAt(Hs, T)
    requires S =/=K T andBool sortVarsOf(S) =/=K .Set
  rule rulesAt(ListItem(_) Hs, T:KoreSort) => rulesAt(Hs, T) [owise]
  rule instRule(sortMatch(Th), As, L:KorePattern, R:KorePattern)
    => instOut(numOf(As), expand(.Map, .Set, Th, .Map, .Set, L), expand(.Map, .Set, Th, .Map, .Set, R))
  rule [t02-sort-no-instance]: instRule(noSortMatch, _, _, _) => .List
  rule instOut(N:Num, expd(L:KorePattern), expd(R:KorePattern)) => ListItem(nrule(N, L, R))
  rule instOut(_, _, _) => .List [owise]   // no instance built: instStopIn stops the run first

  // Whether the instance of some axiom at T is not built (expand stops: with no alias and no
  // argument, only at a form no rule of section 15 rebuilds). prepare answers KK-WAVE0-S2-UNBUILT
  // there, the answer of the cases no rule builds, so that no instance is silently left out.
  syntax Bool ::= instStopIn(List, KoreSort)                         [function, total, symbol(instStopIn)]
                | instStops(SortMatch, KorePattern, KorePattern)     [function, total, symbol(instStops)]
                | expBuilt(Exp)                                      [function, total, symbol(expBuilt)]
  rule instStopIn(.List, _) => false
  rule instStopIn(ListItem(heldRule(_, S:KoreSort, L:KorePattern, R:KorePattern, _)) Hs, T:KoreSort)
    => instStops(matchSort(S, T, .Map), L, R) orBool instStopIn(Hs, T)
    requires S =/=K T andBool sortVarsOf(S) =/=K .Set
  rule instStopIn(ListItem(_) Hs, T:KoreSort) => instStopIn(Hs, T) [owise]
  rule instStops(noSortMatch, _, _) => false
  rule instStops(sortMatch(Th), L:KorePattern, R:KorePattern)
    => notBool (expBuilt(expand(.Map, .Set, Th, .Map, .Set, L)) andBool expBuilt(expand(.Map, .Set, Th, .Map, .Set, R)))
  rule expBuilt(expd(_)) => true
  rule expBuilt(_) => false [owise]

  syntax Bool ::= anyNum(List, Num)  [function, total, symbol(anyNum)]
                | anySetVar(List)    [function, total, symbol(anySetVar)]
                | allFormed(Map, Map, List) [function, total, symbol(allFormed)]
  rule anyNum(.List, _) => false
  rule anyNum(ListItem(nrule(N, _, _)) L, M) => N ==K M orBool anyNum(L, M)
  rule anyNum(ListItem(_) L, M) => anyNum(L, M) [owise]
  // A free set variable of a rewrite axiom that section 2a's reading leaves in place
  // (kk:t411-rewrite-free-set-variable; KK-SETVAR-RHS and KK-SETVAR-LHS, prepareAt).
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

  // ---------------------------------------------------------------- 2a. set variables in a rule's sides (SETVARSLICE)
  //
  // What a rewrite axiom with a free set variable states (kk:t411-rewrite-free-set-variable).
  // A set variable @X of sort s ranges over the subsets of s's carrier, and a pattern holding it
  // denotes, at each valuation, the set its parts denote there (kore-syntax.md:195-200: \mu and
  // \nu bind set variables, \exists element variables only). An axiom holds at every valuation of
  // its free variables, so \rewrites{S}(L, R) states, at each valuation of @X as of its element
  // variables, that every element of L's set has a successor in R's set. KCore's registry decides
  // the point (parameter rewrite-free-set-variable, default model-condition, labelled rule
  // [t411-model-condition], native/DEFAULTS.toml): the axiom is a rule of the step, and a step is an
  // instance of a rule at some valuation, set variables included. So the step such an axiom gives
  // from an element e is to the elements of R's set at a valuation whose L holds e, and the
  // axiom's guard against a rule of a larger number (t02 (2)) is the union of L's sets over the
  // valuations.
  //
  // The form read: the set variable only passes beside the left side. L is \and{S}(P, @X), with no
  // free set variable in P or in R. R's set is then one set at every valuation of @X. L's set at
  // @X = V is P's set met with V, and the union over every V is P's set itself: each element e of
  // P's set is in the meet at V = {e} (or at V the whole carrier), and the meet is never more than
  // P's. So the axiom requires exactly what \rewrites{S}(P, R) requires (every element of P's set
  // has a successor in R's), the steps model-condition admits are exactly that axiom's instances
  // (from e in P's set, at some valuation, to an element of R's set), and its guard is P's set. The
  // axiom is read as the rule \and{S}(P, \top{S}()) => R, which side reads as P => R; the element
  // variables are untouched, so the equivalence holds at each of their valuations too.
  //
  // Every other place of a free set variable is not read, and the rule answers a narrower ticket
  // (setVarTicket, before t409's classes and the forms gate):
  //   - in the right side, KK-SETVAR-RHS (t411's own text, a(@X) => b(@X)). R's set then varies
  //     with the valuation: every valuation's instance is required (at @X = {n}, a(n) steps into
  //     b(n)), and the closure also admits an instance at a larger valuation (a(n) to b(m), at
  //     {n, m}), so the step is not fixed by the text; and at @X = {} R's set may be empty while
  //     L's is not, so the theory may have no model. Neither the successors nor that test are
  //     computed.
  //   - in the left side, where every free occurrence is reached from L's root through symbol
  //     applications and \and alone (a(@X) => b, c(@X, @X) => b, \and(c(@X), @Y) => b; KDALSET,
  //     rule [t411-model-condition-positive]): R is free of set variables, so its set is one set at
  //     every valuation of them, and the axiom requires, and model-condition admits, a step from e
  //     to R's set exactly where e is in L's set at some valuation. An application to sets denotes
  //     the union of its applications to one element of each (pointwise extension), and \and is
  //     intersection, which distributes over unions; so L's set at @X = V is the union, over every
  //     choice of one element of V at each occurrence, of L with those elements in place, each
  //     occurrence choosing apart from the others (c(@X, @X) holds c(a, b) at {a, b}; kk:t129's
  //     reason (2) reads a set variable named twice so). At V = {} it is empty. The union over
  //     every V is then L with each occurrence an element variable of its own, free and fresh, over
  //     every valuation of them: the rule L' => R, which the matcher reads as any rule. The renaming
  //     is a rule's only (setVarRules, in prepare): match is shared with the equations, where a
  //     set variable is read otherwise. The fresh names are none of the element variable names L
  //     or R writes, free or bound (occName, freeIndex).
  //   - in the left side otherwise, KK-SETVAR-LHS: under \not, \implies, \or, a binder or any
  //     other construct (\and(a, \not(@X)) => b). There L is not built of the occurrences by
  //     applications and intersections alone, and the union over the valuations is not read here.
  syntax List ::= setVarRules(List) [function, total, symbol(setVarRules)]   // nrule items
                | setVarRule(NRule) [function, total, symbol(setVarRule)]
  rule setVarRules(.List) => .List
  rule setVarRules(ListItem(Q:NRule) Rs) => setVarRule(Q) setVarRules(Rs)
  rule setVarRules(ListItem(X) Rs) => ListItem(X) setVarRules(Rs) [owise]
  // The default model-condition at the form read: the axiom is a rule of the step, its left side
  // P's set, the union over its set variable's valuations.
  rule [t411-model-condition]: setVarRule(nrule(N:Num, \and { S:KoreSort } ( `kore'Patterns`(P:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns)) ), R:KorePattern))
    => ListItem(nrule(N, \and { S } ( `kore'Patterns`(P, `kore'Patterns`(\top { S } ( ), .KorePatterns)) ), R))
    requires isSetVar(V) andBool notBool freeSetVar(P, .Set) andBool notBool freeSetVar(R, .Set)
  // The default model-condition where every free occurrence in L is under symbols and \and alone
  // and R holds none: each occurrence an element variable of its own (the comment above). The form
  // the rule above reads is left to it (besideOnly), which reads it as \and(P, \top), the same set.
  rule [t411-model-condition-positive]: setVarRule(nrule(N:Num, L:KorePattern, R:KorePattern))
    => ListItem(nrule(N, renOf(occRen(elemNames(L) |Set elemNames(R), L, 0)), R))
    requires freeSetVar(L, .Set) andBool notBool freeSetVar(R, .Set) andBool posOnly(L)
             andBool notBool besideOnly(L, R)
  rule setVarRule(Q:NRule) => ListItem(Q) [owise]

  syntax Bool ::= besideOnly(KorePattern, KorePattern) [function, total, symbol(besideOnly)]
                | posOnly(KorePattern)                 [function, total, symbol(posOnly)]
                | posOnlyAll(KorePatterns)             [function, total, symbol(posOnlyAll)]
  rule besideOnly(\and { _:KoreSort } ( `kore'Patterns`(P:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns)) ), R:KorePattern)
    => isSetVar(V) andBool notBool freeSetVar(P, .Set) andBool notBool freeSetVar(R, .Set)
  rule besideOnly(_, _) => false [owise]
  // Every free set variable of P is reached from P's root through applications and \and alone.
  rule posOnly(`kore'SetVar`(_:KoreSetVarId, _:KoreSort)) => true
  rule posOnly(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => posOnlyAll(Ps)
  rule posOnly(\and { _:KoreSort } ( Ps:KorePatterns )) => posOnlyAll(Ps)
  rule posOnly(P:KorePattern) => notBool freeSetVar(P, .Set) [owise]
  rule posOnlyAll(.KorePatterns) => true
  rule posOnlyAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => posOnly(P) andBool posOnlyAll(Ps)

  // The element variable names a pattern writes, free or bound, as Strings.
  syntax Set ::= elemNames(KorePattern) [function, total, symbol(elemNames)]
               | elemNamesAll(List)     [function, total, symbol(elemNamesAll)]
  rule elemNames(`kore'ElemVar`(X:KoreId, _:KoreSort)) => SetItem(idString(X))
  rule elemNames(\exists { _:KoreSort } ( `kore'ElemVar`(X:KoreId, _:KoreSort) , P:KorePattern )) => SetItem(idString(X)) |Set elemNames(P)
  rule elemNames(\forall { _:KoreSort } ( `kore'ElemVar`(X:KoreId, _:KoreSort) , P:KorePattern )) => SetItem(idString(X)) |Set elemNames(P)
  rule elemNames(P:KorePattern) => elemNamesAll(subPatterns(P)) [owise]
  rule elemNamesAll(.List) => .Set
  rule elemNamesAll(ListItem(P:KorePattern) L) => elemNames(P) |Set elemNamesAll(L)
  rule elemNamesAll(ListItem(_) L) => elemNamesAll(L) [owise]

  // Each occurrence its own fresh element variable, of the set variable's sort: occName(I) for
  // the least I from the counter whose name the rule does not write (U), then the counter past it.
  // A walk under applications and \and only, where posOnly holds, so every set variable it meets
  // is free.
  syntax KoreId ::= koreIdOf(String) [function, total, hook(STRING.string2token), symbol(koreIdOf)]
  syntax String ::= occName(Int) [function, total, symbol(occName)]
  rule occName(I) => "VarSetOcc" +String Int2String(I)
  syntax Int ::= freeIndex(Set, Int) [function, total, symbol(freeIndex)]
  rule freeIndex(U, I) => freeIndex(U, I +Int 1) requires occName(I) in U
  rule freeIndex(U, I) => I requires notBool occName(I) in U
  syntax RenP  ::= renP(KorePattern, Int)   [symbol(renP)]
  syntax RenPs ::= renPs(KorePatterns, Int) [symbol(renPs)]
  syntax RenP  ::= occRen(Set, KorePattern, Int)                 [function, total, symbol(occRen)]
                 | appRen(KoreSymbolId, KoreSorts, RenPs)        [function, total, symbol(appRen)]
                 | andRen(KoreSort, RenPs)                       [function, total, symbol(andRen)]
  syntax RenPs ::= occRenAll(Set, KorePatterns, Int)             [function, total, symbol(occRenAll)]
                 | consRen(RenP, Set, KorePatterns)              [function, total, symbol(consRen)]
                 | consRenTail(KorePattern, RenPs)               [function, total, symbol(consRenTail)]
  syntax KorePattern ::= renOf(RenP) [function, total, symbol(renOf)]
  rule occRen(U, `kore'SetVar`(_:KoreSetVarId, S:KoreSort), I)
    => renP(`kore'ElemVar`(koreIdOf(occName(freeIndex(U, I))), S), freeIndex(U, I) +Int 1)
  rule occRen(U, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), I) => appRen(F, Ss, occRenAll(U, Ps, I))
  rule occRen(U, \and { S:KoreSort } ( Ps:KorePatterns ), I) => andRen(S, occRenAll(U, Ps, I))
  rule occRen(_, P:KorePattern, I) => renP(P, I) [owise]
  rule appRen(F:KoreSymbolId, Ss:KoreSorts, renPs(Qs:KorePatterns, J:Int)) => renP(`kore'App`(F, Ss, Qs), J)
  rule andRen(S:KoreSort, renPs(Qs:KorePatterns, J:Int)) => renP(\and { S } ( Qs ), J)
  rule occRenAll(_, .KorePatterns, I) => renPs(.KorePatterns, I)
  rule occRenAll(U, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), I) => consRen(occRen(U, P, I), U, Ps)
  rule consRen(renP(Q:KorePattern, J:Int), U, Ps:KorePatterns) => consRenTail(Q, occRenAll(U, Ps, J))
  rule consRenTail(Q:KorePattern, renPs(Qs:KorePatterns, J:Int)) => renPs(`kore'Patterns`(Q, Qs), J)
  rule renOf(renP(Q:KorePattern, _)) => Q

  // The ticket of a free set variable left in place: a right side's first, as t411's form.
  syntax Bool   ::= anySetVarRhs(List)  [function, total, symbol(anySetVarRhs)]
  syntax String ::= setVarTicket(List)  [function, total, symbol(setVarTicket)]
  rule anySetVarRhs(.List) => false
  rule anySetVarRhs(ListItem(nrule(_, _, R:KorePattern)) Rs) => freeSetVar(R, .Set) orBool anySetVarRhs(Rs)
  rule anySetVarRhs(ListItem(_) Rs) => anySetVarRhs(Rs) [owise]
  rule setVarTicket(Rs) => ticketSetVarRhs() requires anySetVarRhs(Rs)
  rule setVarTicket(Rs) => ticketSetVarLhs() requires notBool anySetVarRhs(Rs)

  // A side as slice 1 reads it: a term built by symbols the step reads, with element variables on
  // a rule's sides; P and \and{S}(P, \top{S}()) are the same pattern. A left side (and an equation's
  // argument pattern) may also hold \and{S}(P1, P2) of two such terms, the intersection of what
  // they denote (kk:t234-lhs-and-pred (2), (3); section 4, "a conjunction"). A right side's variables are
  // its left side's. A right side may also apply function symbols (fnTerm, section 6), whose
  // values the text's equation axioms state (section 7); a left side may not: no entry rules a KORE
  // left side that applies one (kk:t222-rule-lhs-fun-rejected and kk:t361-rule-lhs-ceil-fn-rejected
  // are K-level entries with no KORE text), so such a rule stays unsupported (ticketFnLhs).
  syntax KorePattern ::= side(KorePattern) [function, total, symbol(side)]
  rule side(\and { _:KoreSort } ( `kore'Patterns`(P:KorePattern, `kore'Patterns`(\top { _:KoreSort } ( ), .KorePatterns)) )) => P
  rule side(P:KorePattern) => P [owise]

  // A rule's requires (KDREQ). kompile writes a rule P => R requires e as the rewrite axiom whose
  // left side is \and{S}(P, \equals{SortBool{}, S}(e, \dv{SortBool{}}("true"))) (kk:t01-rule-applies
  // [ruling.kore]; kk:t123-req-and, kk:t235-req-not-term [ruling.kore]). A conjunction denotes the
  // intersection of what its operands denote, and a predicate the whole carrier where it holds and
  // nothing where it does not (kk:t234-lhs-and-pred [ruling] (1), introduction-to-matching-logic.tex:
  // 732-736, 880-885). So at a valuation the left side holds exactly what P holds there where the
  // predicate holds, and nothing where it does not: the rule applies where P matches and its requires,
  // under the match, holds (t01 [ruling]: evaluates to true), and nowhere else. lhsTerm is the term
  // part P, the matcher's; lhsReq the predicate, judged at the match's valuation (section 5,
  // reqRes). \and commutes, so the predicate is read as either operand; a left side with no
  // predicate operand has noReq. The gate reads one predicate form, \equals of two terms a right
  // side may hold (reqRead), whose variables P binds (an equality holds at a valuation where its two
  // sides denote the same set, tex:880-885; a variable P does not bind would range over its whole
  // sort, and the requires would be another sentence, kk:t122-rule-lhs-exists's kind).
  syntax Req ::= "noReq"          [symbol(noReq)]
               | req(KorePattern) [symbol(req)]
  syntax KorePattern ::= lhsTerm(KorePattern) [function, total, symbol(lhsTerm)]
  syntax Req ::= lhsReq(KorePattern) [function, total, symbol(lhsReq)]
  rule lhsTerm(\and { _:KoreSort } ( `kore'Patterns`(P:KorePattern, `kore'Patterns`(Q:KorePattern, .KorePatterns)) )) => P
    requires isPred(Q) andBool notBool isPred(P)
  rule lhsTerm(\and { _:KoreSort } ( `kore'Patterns`(Q:KorePattern, `kore'Patterns`(P:KorePattern, .KorePatterns)) )) => P
    requires isPred(Q) andBool notBool isPred(P)
  rule lhsTerm(P:KorePattern) => P [owise]
  rule lhsReq(\and { _:KoreSort } ( `kore'Patterns`(P:KorePattern, `kore'Patterns`(Q:KorePattern, .KorePatterns)) )) => req(Q)
    requires isPred(Q) andBool notBool isPred(P)
  rule lhsReq(\and { _:KoreSort } ( `kore'Patterns`(Q:KorePattern, `kore'Patterns`(P:KorePattern, .KorePatterns)) )) => req(Q)
    requires isPred(Q) andBool notBool isPred(P)
  rule lhsReq(_) => noReq [owise]
  syntax Bool ::= reqRead(Map, Map, Req, KorePattern) [function, total, symbol(reqRead)]   // the requires, the term part
  rule reqRead(_, _, noReq, _) => true
  rule reqRead(_, _, req(\top { _:KoreSort } ( )), _) => true   // \top holds at every valuation (a left side \and(\top, P), read as before KDREQ)
  rule reqRead(Sy, At, req(\equals { S1:KoreSort , S2:KoreSort } ( A:KorePattern , B:KorePattern )), P:KorePattern)
    => fnTerm(Sy, At, A, true) andBool fnTerm(Sy, At, B, true)
       andBool freeVars(\equals { S1 , S2 } ( A , B ), .Set) <=Set freeVars(P, .Set)
  rule reqRead(_, _, _, _) => false [owise]

  syntax Bool ::= ctorSym(Map, Map, KoreSymbolId)            [function, total, symbol(ctorSym)]
                | ctorTerm(Map, Map, KorePattern, Bool)      [function, total, symbol(ctorTerm)]   // variables allowed
                | ctorTerms(Map, Map, KorePatterns, Bool)    [function, total, symbol(ctorTerms)]
  rule ctorSym(Sy, At, F:KoreSymbolId)
    => isPlainSym({Sy:Map [ F ]}:>SymDecl)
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
  // A conjunction of two patterns, read where both operands are (section 4, "a conjunction"):
  // kk:t234-lhs-and-pred (2) and (3), kompile's form of a left side's term reuse and of #as.
  rule [t234-lhs-and-read]: ctorTerm(Sy, At, \and { _:KoreSort } ( `kore'Patterns`(P1:KorePattern, `kore'Patterns`(P2:KorePattern, .KorePatterns)) ), B)
    => ctorTerm(Sy, At, P1, B) andBool ctorTerm(Sy, At, P2, B)
  // \top in a left side, under a symbol or as a conjunction's operand (section 4, rule
  // t124-lhs-top-match): the whole carrier of its sort (kk:t124-rule-lhs-top (2)).
  rule [t124-lhs-top-read]: ctorTerm(_, _, \top { _:KoreSort } ( ), _) => true
  rule ctorTerm(Sy, At, P:KorePattern, B) => ctorOther(Sy, At, P, B) [owise]   // an injection (section 16), a \dv of a domain the hooks read (H3, section 11), else false
  rule ctorTerms(_, _, .KorePatterns, _) => true
  rule ctorTerms(Sy, At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), B)
    => ctorTerm(Sy, At, P, B) andBool ctorTerms(Sy, At, Ps, B)

  rule allFormed(_, _, .List) => true
  rule allFormed(Sy, At, ListItem(nrule(_, L:KorePattern, R:KorePattern)) Rs)
    => ctorTerm(Sy, At, lhsTerm(side(L)), true) andBool reqRead(Sy, At, lhsReq(side(L)), lhsTerm(side(L)))
       andBool fnTerm(Sy, At, side(R), true)
       andBool freeVars(side(R), .Set) <=Set freeVars(side(L), .Set)
       andBool allFormed(Sy, At, Rs)
  rule allFormed(Sy, At, ListItem(_) Rs) => allFormed(Sy, At, Rs) [owise]

  // The rules, each with one number: ruleNum's. Where an axiom of t410's or t424's form keeps its
  // form (no other axiom's candidate lies in its interval [N1, N2], so every other number of the
  // sort is below N1 or above N2, and each number of [N1, N2] is smaller than, equal to and larger
  // than the same numbers), any candidate gives the same successors, the same finals and the same
  // answer, the step reading a number only through that order (numLess, and equality in
  // successors). Where its point bears, the number is the decided default's, and the end is the
  // end under that default; where two axioms of the forms bear on each other, each has its
  // default's number. Both forms resolve here, withOwise included: no axiom of the sort is dropped.
  syntax List ::= ruleList(List) [function, total, symbol(ruleList)]
  rule ruleList(.List) => .List
  rule ruleList(ListItem(nrule(M:Num, L:KorePattern, R:KorePattern)) Rs)
    => ListItem(rl(ruleNum(M), side(L), side(R))) ruleList(Rs)
  rule ruleList(ListItem(_) Rs) => ruleList(Rs) [owise]

  // ---- the decided defaults of a rule's number (KDEFAULTS, k-rust-a8's ruling, 2026-11-27)
  //
  // Two open points of a rule's number the registry decides: kore.k computes the decided default,
  // in the strict run too, and each choice is one rule below, so that an alternative reading is an
  // edit of that rule in place (MUTATIONS.toml, the "-taken" mutations). Each choice rule carries a
  // label naming its entry and default (t410-priority-default, t424-priority-default-attribute,
  // t424-priority-default-owise), by which a check of the citations finds it. No hypothesis of either
  // entry is read (KK-READINGS-UNREAD).
  //
  // kk:t410-two-priority-attributes, parameter rule-with-two-priorities, default priority-smaller:
  // "The smaller of the stated numbers holds, whatever the order of the attributes". The span's
  // least is the least stated number (section 1, joinSpan), whatever the order of the attributes.
  // owise{}() beside two or more numbers is of this form, 200 among the candidates (t424 reason
  // (6); the row rule-owise-beside-priority: "Owise beside two or more numbers takes
  // rule-with-two-priorities' default"). The alternative: priority-larger (mutation
  // t410-priority-larger-taken: the span's largest).
  //
  // kk:t424-rewrite-owise-beside-another-priority, parameter rule-owise-beside-priority, policy
  // least-candidate, picks priority-attribute and priority-owise: of the candidates n and 200 the
  // least, which is the reading of one mark at each n. Below 200 it is priority-attribute ("The
  // priority attribute's number holds, whatever owise states"); above 200, priority-owise ("owise's
  // number holds, whatever the priority attribute states"). n = 200 is no withOwise (section 1,
  // numOfMarks). Each pick is one rule; its alternative at its n is the other mark's number
  // (mutations t424-priority-owise-taken below 200, t424-priority-attribute-taken above).
  syntax Int ::= ruleNum(Num) [function, total, symbol(ruleNum)]
  // rule-with-two-priorities: kk:t410-two-priority-attributes#priority-smaller.
  rule [t410-priority-default]: ruleNum(nums(N, _, Sp)) => leastOf(Sp) requires size(N) >=Int 2
  // rule-owise-beside-priority, n < 200: kk:t424-rewrite-owise-beside-another-priority#priority-attribute.
  rule [t424-priority-default-attribute]: ruleNum(withOwise(_, Sp)) => leastOf(Sp) requires numLess(leastOf(Sp), 200)
  // rule-owise-beside-priority, n > 200: kk:t424-rewrite-owise-beside-another-priority#priority-owise.
  rule [t424-priority-default-owise]: ruleNum(withOwise(_, Sp)) => 200 requires numLess(200, leastOf(Sp))
  // One number, no choice: an axiom's one stated number, 50 or 200 by default, and badNum's 50
  // (section 1, candsOf), each the least of its span.
  rule ruleNum(M) => leastOf(spanOf(M)) [owise]

  // The order of the checks at the start's sort S. First which axioms are rules of the step at S
  // (unsupported: a rule with sort variables, an attribute that changes an axiom's standing, a
  // number this definition does not read). Then the open points of t02's conventions at S, each
  // where it bears at S (a sentence of S whose form varies with the point), which leaves the
  // closure at S open, and so the successors of every term of S:
  //   kk:t409-priority-not-numeral, a rule of no number, where another rewrite axiom stands at S
  //     (badBears): its number lies on either side of every other axiom's, so its guard, the
  //     other's and the closure differ (t409 [ruling.kore], "Where it bears"; t02 (1)). The registry
  //     decides the point (default unstated): the rule has a natural number no sentence names, and
  //     each interpretation fixes one. The step reads a rule's number only through its order against
  //     the other numbers at S, so the classes of that order are the theories the text may be, and
  //     the run is made once per class (ruleOrders, rule [t409-unstated-rule]; orders, below the
  //     step's start). Their ends combine as one reading's interpretations, as rule
  //     [t409-unstated-ends] (section 8) has it for an equation: where every class ends alike, that
  //     end; where two differ, the request has no end the same in every model, and is refused
  //     naming kk:t409-priority-not-numeral (orderEnds; k-rust-a8's ruling, KDRULESITE). Before it
  //     prepareAt answered open(kk:t409-priority-not-numeral) here. A union of the classes'
  //     successors is no end: with r unstated beside q at 50, one class ends {r's} and another
  //     {q's}, and no step has both. Alone at S its guard is \bottom under every candidate and the
  //     step runs, with the number spanOf gives it, 50;
  //   kk:t410-two-priority-attributes, a rule stating two numbers, where the order at S differs
  //     between them (another axiom's number in its interval), and
  //     kk:t424-rewrite-owise-beside-another-priority, owise{}()
  //     beside one other number, likewise: no end of their own. The registry decides both
  //     (rule-with-two-priorities, kk:t410-two-priority-attributes#priority-smaller;
  //     rule-owise-beside-priority, kk:t424-rewrite-owise-beside-another-priority#priority-attribute
  //     below 200 and #priority-owise above), so the rule has the default's number (ruleNum) and
  //     the checks below go on. Each default is stated of every axiom of its form, so two such
  //     axioms at S, whose candidates order each other, each have the default's number too, and the
  //     order of the two is the order of those numbers (KD-T400; before it such a pair answered
  //     the ticket KK-WAVE0-S2-PRIO-PAIR, ticketPrioPair, now retired). Their forms presuppose
  //     that every priority argument is digits only (t410 and t424 [ruling.kore]), so t409 comes
  //     first;
  // A rule with a free set variable (kk:t411-rewrite-free-set-variable) is read first, by section
  // 2a (setVarRules, in prepare): the registry decides t411 (parameter rewrite-free-set-variable,
  // default model-condition), and where the set variable only passes beside the left side the
  // axiom is the rule of its left side's other conjunct (rule [t411-model-condition]); where every
  // occurrence in the left side is under symbols and \and alone, and the right side holds none,
  // the rule with each occurrence a fresh element variable (rule [t411-model-condition-positive],
  // KDALSET). A free set
  // variable left in place is checked before these points and answers its construct ticket,
  // KK-SETVAR-RHS or KK-SETVAR-LHS (setVarTicket), whatever the numbers at S. Before KDROWS3's
  // rule-site ruling it answered open(kk:t411-rewrite-free-set-variable) here, and before
  // SETVARSLICE the construct ticket KK-SETVAR wherever a free set variable stood.
  // The forms slice 1 reads (unsupported otherwise) are checked next, and only then t409's
  // classes: the construct gates hold whatever the rule's number.
  syntax Bool ::= badBears(List) [function, total, symbol(badBears)]   // a List of nrule
  rule badBears(Rs) => anyNum(Rs, badNum) andBool size(Rs) >=Int 2
  syntax Prep ::= ready(List)      [symbol(ready)]   // rl items
                | stopWith(Answer) [symbol(stopWith)]
  syntax Prep ::= prepare(Map, Map, List, KoreSort) [function, total, symbol(prepare)]
                | prepareAt(Map, Map, List)         [function, total, symbol(prepareAt)]
  rule prepare(_, _, Hs, S:KoreSort) => stopWith(unsupported(ticketUnbuilt())) requires instStopIn(Hs, S)
  rule prepare(Sy, At, Hs, S:KoreSort) => prepareAt(Sy, At, setVarRules(rulesAt(Hs, S))) requires notBool instStopIn(Hs, S)
  rule prepareAt(_, _, Rs) => stopWith(unsupported(ticketAttr()))
    requires anyNum(Rs, unreadNum)
  rule prepareAt(_, _, Rs) => stopWith(unsupported(setVarTicket(Rs)))
    requires notBool anyNum(Rs, unreadNum) andBool anySetVar(Rs)
  rule prepareAt(Sy, At, Rs) => stopWith(unsupported(gateTicket(rulesGate(Sy, At, Rs))))
    requires notBool anyNum(Rs, unreadNum) andBool notBool anySetVar(Rs)
             andBool notBool allFormed(Sy, At, Rs)
  rule prepareAt(Sy, At, Rs) => ready(ruleList(Rs))
    requires notBool anyNum(Rs, unreadNum) andBool notBool anySetVar(Rs)
             andBool allFormed(Sy, At, Rs) andBool notBool badBears(Rs)
  rule prepareAt(Sy, At, Rs) => ruleOrders(Rs)
    requires notBool anyNum(Rs, unreadNum) andBool notBool anySetVar(Rs)
             andBool allFormed(Sy, At, Rs) andBool badBears(Rs)

  // t409 at a rule site (KDRULESITE; the comment above prepareAt). One class of the order of the
  // t409 rule's number against the other rules' numbers at S per run, each a ready rule list with
  // that rule at the class's number: one number of each class, as for an equation (numReadings's
  // rule [t409-unstated], whose classes and between this reads): below the least other number
  // where it is above 0, each other number, one between two that leave a gap, one above the
  // largest, and 0. Every rule's number is read only through numLess and equality (ruleList's
  // comment), so the class's number stands for the class. Two or more t409 rules at S have
  // numbers no sentence names whose order against each other varies too, a joint order this does
  // not enumerate: KK-T409-RULES. The alternatives are edits of rule [t409-unstated-rule]:
  // unread-is-50 (the rule has 50; t409-rule-unread-is-50-taken).
  syntax Prep ::= orders(List)                [symbol(orders)]   // ready(..) items, one per class
                | ruleOrders(List)            [function, total, symbol(ruleOrders)]
  syntax List ::= orderNums(List)             [function, total, symbol(orderNums)]
                | fixedNums(List)             [function, total, symbol(fixedNums)]
                | readyAt(List, List)         [function, total, symbol(readyAt)]
                | ruleListAt(List, Int)       [function, total, symbol(ruleListAt)]
  syntax Int  ::= badCount(List)              [function, total, symbol(badCount)]
  rule ruleOrders(Rs) => orders(readyAt(Rs, orderNums(Rs))) requires badCount(Rs) <=Int 1
  rule ruleOrders(Rs) => stopWith(unsupported(ticketT409Rules())) requires badCount(Rs) >Int 1
  rule [t409-unstated-rule]: orderNums(Rs) => allInts(classes(sortInts(fixedNums(Rs), .List)) ListItem(0), .List)
  rule fixedNums(.List) => .List
  rule fixedNums(ListItem(nrule(M:Num, _, _)) Rs) => #if M ==K badNum #then fixedNums(Rs) #else ListItem(ruleNum(M)) fixedNums(Rs) #fi
  rule fixedNums(ListItem(_) Rs) => fixedNums(Rs) [owise]
  rule badCount(.List) => 0
  rule badCount(ListItem(nrule(M:Num, _, _)) Rs) => #if M ==K badNum #then 1 #else 0 #fi +Int badCount(Rs)
  rule badCount(ListItem(_) Rs) => badCount(Rs) [owise]
  rule readyAt(_, .List) => .List
  rule readyAt(Rs, ListItem(N:Int) Ns) => ListItem(ready(ruleListAt(Rs, N))) readyAt(Rs, Ns)
  rule readyAt(Rs, ListItem(_) Ns) => readyAt(Rs, Ns) [owise]
  rule ruleListAt(.List, _) => .List
  rule ruleListAt(ListItem(nrule(M:Num, L:KorePattern, R:KorePattern)) Rs, N)
    => ListItem(rl(#if M ==K badNum #then N #else ruleNum(M) #fi, side(L), side(R))) ruleListAt(Rs, N)
  rule ruleListAt(ListItem(_) Rs, N) => ruleListAt(Rs, N) [owise]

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

  // The apart pairs' Set also holds an overload family's pairs and members (ovlPair, ovlMember;
  // section 3b, OVLSLICE), which no apart test reads as apart.
  syntax Facts ::= facts(Set, Set, Set, Map, Map) [symbol(facts)]  // one value, apart pairs (and overload pairs), one way, attributes, symbols
  syntax Facts ::= factsOf(List, Facts)          [function, total, symbol(factsOf)]   // a List of Held
                 | factOf(Facts, KorePattern)    [function, total, symbol(factOf)]
  rule factsOf(.List, Fa) => Fa
  rule factsOf(ListItem(stated(_, P:KorePattern, As)) L, Fa) => factsOf(L, ovlRecord(Fa, P))
    requires notBool hasNamed(As, #token("simplification", "KoreId")) andBool ovlAxiom(Fa, P, As)   // ovlAxiom reads no simplification either: a claim, no fact
  rule factsOf(ListItem(stated(_, P:KorePattern, As)) L, Fa) => factsOf(L, factOf(Fa, P))
    requires notBool hasNamed(As, #token("simplification", "KoreId")) andBool notBool ovlAxiom(Fa, P, As)
  rule factsOf(ListItem(stated(_, _, As)) L, Fa) => factsOf(L, Fa)
    requires hasNamed(As, #token("simplification", "KoreId"))
  rule factsOf(ListItem(_) L, Fa) => factsOf(L, Fa) [owise]

  syntax DPair ::= dpair(KoreSymbolId, KoreSymbolId) [symbol(dpair)]
                 | ovlPair(KoreSymbolId, KoreSymbolId) [symbol(ovlPair)]   // Q, P: P a more specific overload of Q (section 3b)
                 | ovlMember(KoreSymbolId)             [symbol(ovlMember)] // a symbol of an overload family (section 3b)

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
  rule factOf(Fa, P:KorePattern) => factInst(Fa, P) [owise]   // one value at sort arguments (section 16)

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
  rule whyRank(why(openAt(_))) => 1
  rule whyRank(why(_)) => 0 [owise]
  // The worse of two, one Why whatever the order of the two (worseEv, section 7, combines two
  // answers by the same cases):
  //   - noWhy, a fact known, is the unit;
  //   - an unstated fact, which no reading states (unsupported), comes before an open point;
  //   - two open points combine as the union of their sets, with no ranking between the entries
  //     (k-rust-a8 with KCore): each may bear, and which of them does is not shown here, so neither
  //     stands for the other (section 8 reads every such union as a lower bound, outAnswer);
  //   - two unsupported answers give the lesser ticket. Each is true of the verdict: it rests on a
  //     fact or a construct this definition does not read. An answer names one ticket, the String
  //     of unsupported(T) that is the refusal's reason (answerReason, kink's declared ends), so
  //     both could be carried only in an answer form no declared end reads. The lesser by String
  //     order is one of the two, the same whatever the order of the operands, as worseEv takes it.
  //     Until KK-EQ-SILENT the first operand was kept on this tie, which made the verdict depend
  //     on the order of a left side's arguments or of the rules (worse's folds, below) wherever
  //     two tickets met; since an inspected unnamed value answers KK-EQ-SILENT in a match (section
  //     4), it meets KK-WAVE0-L3-UNSTATED there;
  //   - two other Whys: none is built. Every why(A) holds the answer of a fact not known
  //     (oneValueWhy, apartWhy, oneWayWhy) or of a match left undecided by one (undecided(A), whose
  //     A is one of those or unsupported(..)), so A is openAt(..) or unsupported(..). Two such
  //     others give one Why only where they are the same; otherwise the construct this definition
  //     does not read, unsupported (ticketUnbuilt), in either order.
  syntax Why ::= worse(Why, Why) [function, total, symbol(worse)]
  rule worse(noWhy, W) => W
  rule worse(why(A:Answer), noWhy) => why(A)
  rule worse(why(openAt(S1)), why(openAt(S2))) => why(openAt(S1 |Set S2))
  rule worse(why(unsupported(T1)), why(unsupported(T2))) => why(unsupported(T1)) requires notBool T2 <String T1
  rule worse(why(unsupported(T1)), why(unsupported(T2))) => why(unsupported(T2)) requires T2 <String T1
  rule worse(why(A1:Answer), why(A2:Answer)) => why(A1) requires whyRank(why(A1)) >Int whyRank(why(A2))
  rule worse(why(A1:Answer), why(A2:Answer)) => why(A2) requires whyRank(why(A1)) <Int whyRank(why(A2))
  rule worse(why(A1:Answer), why(A2:Answer)) => #if A1 ==K A2 #then why(A1) #else why(unsupported(ticketUnbuilt())) #fi [owise]

  syntax Why ::= oneValueWhy(Facts, KoreSymbolId)            [function, total, symbol(oneValueWhy)]
               | apartWhy(Facts, KoreSymbolId, KoreSymbolId) [function, total, symbol(apartWhy)]
               | oneWayWhy(Facts, KoreSymbolId)              [function, total, symbol(oneWayWhy)]
               | oneWayIn(Facts, KorePattern)                [function, total, symbol(oneWayIn)]
               | oneWayInAll(Facts, KorePatterns)            [function, total, symbol(oneWayInAll)]
               | valuesIn(Facts, KorePattern)                [function, total, symbol(valuesIn)]
               | valuesInAll(Facts, KorePatterns)            [function, total, symbol(valuesInAll)]
               | termsValuesWhy(Facts, List)                 [function, total, symbol(termsValuesWhy)]
  // One value: a written sentence, or a symbol kk:t400-ctor-functional's reader's test selects,
  // under its default one-value (oneValueStated, below); or injective{}() under
  // kk:t493-injective-attribute-alone's default unique-output (injectiveOneValue, below). Only then
  // functional{}() alone, which states the one value under kk:t397-functional-attribute-alone's
  // default functional-axiom (section 3, "the decided defaults"; registry row t397, reading
  // functional-axiom). The three rules read one guard G, oneValueStated(..) orBool
  // injectiveOneValue(..): the first holds where G holds; the other two where it does not, the
  // second where the symbol carries functional{}() and the third where it does not. So exactly one
  // rule applies to each symbol whatever G computes, and so under each -taken mutation of t400,
  // t493 and t397 too, which edits G's parts or the second rule's right side and no guard.
  rule oneValueWhy(facts(Fu, _, _, At, Sy), F:KoreSymbolId) => noWhy
    requires oneValueStated(F in Fu, Sy, At, F) orBool injectiveOneValue(At, F)
  rule [t397-functional-attribute-meaning]: oneValueWhy(facts(Fu, _, _, At, Sy), F:KoreSymbolId) => noWhy
    requires notBool (oneValueStated(F in Fu, Sy, At, F) orBool injectiveOneValue(At, F)) andBool symHas(At, F, #token("functional", "KoreId"))
  // One value unstated: outside kk:t423-unstated-fact-conditional-end's ruling (its reason (7)).
  rule oneValueWhy(facts(Fu, _, _, At, Sy), F:KoreSymbolId) => why(unsupported(ticketUnstated()))
    requires notBool (oneValueStated(F in Fu, Sy, At, F) orBool injectiveOneValue(At, F)) andBool notBool symHas(At, F, #token("functional", "KoreId"))
  // Apart: a written sentence, or ctorApart (below: both symbols carry constructor{}(), under
  // kk:t396-ctor-attribute-alone's default constructors-for-sort). Two rules, one the negation of
  // the other's guard, at two symbols not both of overload families; the third rule takes those
  // (section 3b, rule [t407-family-apart-uncovered]). A match asks it through apartAt (section
  // 18), which first reads kk:t401-inj-ctor-distinct (1) where one head is an injection at its sorts.
  rule apartWhy(facts(_, Di, _, At, Sy), F:KoreSymbolId, G:KoreSymbolId) => noWhy
    requires notBool ovlBoth(Di, F, G) andBool (dpair(F, G) in Di orBool ctorApart(Sy, At, F, G))
  // The interim answer to kk:t423-unstated-fact-conditional-end's ruled end (a conditioned finals
  // list, which no executor emits before its normal form is ruled, ../SCHEMA.md 2.3).
  rule apartWhy(facts(_, Di, _, At, Sy), F:KoreSymbolId, G:KoreSymbolId) => why(unsupported(ticketUnstated()))
    requires notBool ovlBoth(Di, F, G) andBool notBool (dpair(F, G) in Di orBool ctorApart(Sy, At, F, G))
  // One way: a written sentence, a symbol of no argument, injectiveOneWay (below: false under
  // kk:t493-injective-attribute-alone's default unique-output), or ctorOneWay (below: the symbol
  // carries constructor{}(), under kk:t396-ctor-attribute-alone's default constructors-for-sort).
  rule oneWayWhy(facts(_, _, In, At, Sy), F:KoreSymbolId) => noWhy
    requires F in In orBool symArity(Sy, F) ==Int 0 orBool injectiveOneWay(At, F) orBool ctorOneWay(Sy, At, F)
  // Injectivity unstated: t423's split into a conditioned finals list would apply here too, a
  // proposal no entry rules.
  rule oneWayWhy(facts(_, _, In, At, Sy), F:KoreSymbolId) => why(unsupported(ticketUnstated()))
    requires notBool (F in In orBool symArity(Sy, F) ==Int 0 orBool injectiveOneWay(At, F) orBool ctorOneWay(Sy, At, F))

  // ---------------------------------------------------------------- 3b. overload families (OVLSLICE, increment 1)
  //
  // K's overload attribute (user_manual.md:379-389, K 7.1.337): P is a more specific overload of Q
  // where both carry one overload attribute and (S_P, S_p1, .., S_pn) lies below (S_Q, S_q1, ..,
  // S_qn); then a term from P is a restriction of one from Q. kompile writes that restriction as
  // the overload axiom (kk:t197-overload-ctor, kore.txt:90; kk:t407-overload-uncovered [ruling.kore]
  // (1)):
  //   axiom{R} \equals{S, R}(Q{}(A1, .., An), P{}(K1, .., Kn)) [symbol-overload{}(Q{}(), P{}())]
  // each Ki an element variable, pairwise different, and Ai = Ki where P's i-th argument sort is
  // Q's, else Ai = inj{S_pi, S_qi}(Ki), inj the symbol declared with sortInjection{}(). The
  // members of a family are the symbols one symbol-overload{}() attribute names, and an argument
  // position's coverage is what the axiom's left side writes there (t407 [ruling.kore] (2)), so
  // every test below reads the written text and the declarations alone.
  //
  // What is read: an axiom of exactly that form, the attribute naming exactly Q and P, Q and P two
  // symbols the step reads as constructors (ctorSym: declared without sort parameters, carrying
  // neither function{}() nor a hook) of one result sort, the signatures different, and no
  // simplification attribute (a claim). It records ovlPair(Q, P) and ovlMember of each in the apart
  // pairs' Set (ovlRecord). Any other form, a family with a function production among them
  // (kk:t330-ovl-fun-ctor, kk:t332-ovl-fun-lhs-int: t407 rules constructor families only), or a
  // right side injected into Q's result sort, stays as it was read before: a function
  // production's axiom is an equality of that function where it is an operand (equalitiesOf,
  // section 6; capGas(inj(K0)) = capN(K0) of t330's text is read so), the rest no fact.
  //
  // What the decided default states (registry row overload-uncovered-arguments, kk:t407's policy
  // meet-closed-family, picks overload-equal and overload-equal-covered-only; DEFAULTS.toml). Both
  // picks state the restriction at covered arguments: Q(.., inj(t), ..) at a covered position is
  // P(.., t, ..), one element (t407 reading overload-equal's and overload-equal-covered-only's first
  // clause; its reason: distinct and as-written have no model wherever an overload equation
  // applies). So a written no-confusion sentence between two members (t197's kore.txt:78) is false
  // at covered arguments, and t396's constructors-for-sort apart, which would state the same of two
  // members that carry constructor{}(), gives way to the restriction there too. The picks differ
  // only at uncovered arguments: overload-equal (a meet-closed family) states the members apart
  // there, overload-equal-covered-only states nothing. Increment 2 reads overload-equal where the
  // case is a P-pattern against a Q-term an overload axiom links (rule
  // [t407-overload-equal-uncovered], below, with the meet test); two members no axiom links
  // directly, of one family or of two, are never apart by a fact here (rule
  // [t407-family-apart-uncovered], ticket KK-OVL-UNCOVERED): their terms may meet at a third
  // member's, and no rule reads which member's term a written one is.
  //
  // kk:t197-overload-ctor's own point is decided too (registry row overload-covered-arguments,
  // default overload-equal: the restriction holds at covered arguments), and t407's picks rest on
  // it. A constructor overloading a function (kk:t330-ovl-fun-ctor, row
  // constructor-overloading-function, default overload-equal) is not read in increment 1, and
  // kk:t332-ovl-fun-lhs-int's row overloading-constructor-in-left-side is undecided.
  // The matcher reads the restriction (section 4, rules [t197-overload-equal] and
  // [t197-overload-equal-down]): a Q-pattern against a P-term matches as against the Q-term
  // the restriction makes it, each covered argument t written inj{S_pi, S_qi}(t) (ovlUp); a
  // P-pattern against a Q-term whose covered positions each hold inj{S_pi, S_qi}(t) (that injection
  // exactly, sort arguments compared) matches as against P's term of the t's (ovlDown).
  syntax Bool  ::= ovlAxiom(Facts, KorePattern, List)                  [function, total, symbol(ovlAxiom)]
                 | ovlAttr(List, KoreSymbolId, KoreSymbolId)           [function, total, symbol(ovlAttr)]
                 | ovlArgs(Map, KorePatterns, KorePatterns, KoreSorts, KoreSorts) [function, total, symbol(ovlArgs)]
                 | ovlArg(Map, KorePattern, KorePattern, KoreSort, KoreSort)      [function, total, symbol(ovlArg)]
                 | ovlBoth(Set, KoreSymbolId, KoreSymbolId)            [function, total, symbol(ovlBoth)]
  syntax Facts ::= ovlRecord(Facts, KorePattern)                       [function, total, symbol(ovlRecord)]
  syntax KoreSorts ::= ovlSorts(Map, KoreSymbolId)                     [function, total, symbol(ovlSorts)]   // a symbol's argument sorts
  rule ovlAxiom(facts(_, _, _, At, Sy), \equals { _:KoreSort , _:KoreSort } ( `kore'App`(Q:KoreSymbolId, .KoreSorts, As:KorePatterns) ,
                  `kore'App`(P:KoreSymbolId, .KoreSorts, Ks:KorePatterns) ), L)
    => Q =/=K P andBool notBool hasNamed(L, #token("simplification", "KoreId")) andBool ovlAttr(L, Q, P)
       andBool ctorSym(Sy, At, Q) andBool ctorSym(Sy, At, P) andBool sameResult(Sy, Q, P)
       andBool ovlSorts(Sy, P) =/=K ovlSorts(Sy, Q) andBool distinctVars(Ks, .Set)
       andBool ovlArgs(At, As, Ks, ovlSorts(Sy, P), ovlSorts(Sy, Q))
  rule ovlAxiom(_, _, _) => false [owise]
  // The attribute naming exactly Q and P, in that order.
  rule ovlAttr(.List, _, _) => false
  rule ovlAttr(ListItem(A:KoreApp) L, Q:KoreSymbolId, P:KoreSymbolId)
    => A ==K `kore'App`(#token("symbol-overload", "KoreId"), .KoreSorts, `kore'Patterns`(`kore'App`(Q, .KoreSorts, .KorePatterns),
                          `kore'Patterns`(`kore'App`(P, .KoreSorts, .KorePatterns), .KorePatterns)))
       orBool ovlAttr(L, Q, P)
  rule ovlArgs(_, .KorePatterns, .KorePatterns, .KoreSorts, .KoreSorts) => true
  rule ovlArgs(At, `kore'Patterns`(A:KorePattern, As:KorePatterns), `kore'Patterns`(K:KorePattern, Ks:KorePatterns),
               `kore'Sorts`(PS:KoreSort, PSs:KoreSorts), `kore'Sorts`(QS:KoreSort, QSs:KoreSorts))
    => ovlArg(At, A, K, PS, QS) andBool ovlArgs(At, As, Ks, PSs, QSs)
  rule ovlArgs(_, _, _, _, _) => false [owise]
  rule ovlArg(_, A:KorePattern, K:KorePattern, PS:KoreSort, QS:KoreSort) => A ==K K requires PS ==K QS
  rule ovlArg(At, `kore'App`(I:KoreSymbolId, `kore'Sorts`(A1:KoreSort, `kore'Sorts`(A2:KoreSort, .KoreSorts)), `kore'Patterns`(X:KorePattern, .KorePatterns)),
              K:KorePattern, PS:KoreSort, QS:KoreSort)
    => symHasNamed(At, I, #token("sortInjection", "KoreId")) andBool X ==K K andBool A1 ==K PS andBool A2 ==K QS
    requires PS =/=K QS
  rule ovlArg(_, _, _, _, _) => false [owise]
  // sameResult, which ovlAxiom reads, is the one the unit law reads (its rules beside
  // unitSameResult): two declared symbols of one result sort.
  rule ovlSorts(Sy, F:KoreSymbolId) => declArgSorts({Sy:Map [ F ]}:>SymDecl) requires F in_keys(Sy)
  rule ovlSorts(_, _) => .KoreSorts [owise]
  syntax KoreSorts ::= declArgSorts(SymDecl) [function, total, symbol(declArgSorts)]
  rule declArgSorts(sym(_, Ss:KoreSorts, _, _)) => Ss
  rule declArgSorts(ali(_, Ss:KoreSorts, _)) => Ss
  rule ovlRecord(facts(Fu, Di, In, At, Sy), \equals { _:KoreSort , _:KoreSort } ( `kore'App`(Q:KoreSymbolId, .KoreSorts, _:KorePatterns) ,
                  `kore'App`(P:KoreSymbolId, .KoreSorts, _:KorePatterns) ))
    => facts(Fu, Di |Set SetItem(ovlPair(Q, P)) |Set SetItem(ovlMember(Q)) |Set SetItem(ovlMember(P)), In, At, Sy)
  rule ovlRecord(Fa, _) => Fa [owise]
  rule ovlBoth(Di, F:KoreSymbolId, G:KoreSymbolId) => ovlMember(F) in Di andBool ovlMember(G) in Di
  // Two members of overload families, of one family or not, that no overload axiom links (the
  // match's first rule; a linked pair takes section 4's three rules): no fact states them apart
  // here. At covered arguments the decided default denies it (both picks); at uncovered ones
  // overload-equal states it of a meet-closed family's members at their most specific productions,
  // and which production's term a written one is kore.k does not read here (KK-OVL-UNCOVERED). Two
  // members of different families are read so too, which can only leave a verdict undecided.
  rule [t407-family-apart-uncovered]: apartWhy(facts(_, Di, _, _, _), F:KoreSymbolId, G:KoreSymbolId) => why(unsupported(ticketOvlUncovered()))
    requires ovlBoth(Di, F, G)
  syntax String ::= ticketOvlUncovered() [function, total, symbol(ticketOvlUncovered)]
  rule ticketOvlUncovered() => "KK-OVL-UNCOVERED"

  // OVLSLICE increment 2: overload-equal's distinctness at uncovered arguments, read where the
  // decided policy meet-closed-family picks it (registry row overload-uncovered-arguments). The
  // case is a P-pattern against a Q-term (rule [t197-overload-equal-down]) whose covered positions
  // are not all written as their injections. Q(x) is some P(y) only where each covered x_i is
  // inj{S_pi, S_qi}(y_i) (the restriction is the only sentence equating them), so Q(x) is at
  // arguments P does not cover where some covered x_i shares no element with any
  // inj{S_pi, S_qi}(Y): a match of inj{S_pi, S_qi}(Y) against x_i whose verdict is apart, the
  // matcher's own facts deciding (kk:t401-inj-ctor-distinct (1), a written apart sentence), so a
  // function application or an unstated pair is never apart here (ovlUncovered). In a meet-closed
  // family such a Q(x) shares no element with any P(y): were Q(x) = P(y), the most specific
  // production M of the family covering x, which exists and is one by the meet closure, would be
  // that of P(y) too, and M below P covers only what P covers, so P would cover x. That is t407's
  // reading overload-equal (its statement: P(x) and Q(y) share no element unless P is Q, each at
  // arguments no more specific overload covers). Under overload-equal-covered-only, the pick for a
  // family that is not meet-closed, nothing is stated of Q(x) there, and the answer stays the
  // ticket; so does a family whose meet closure kore.k cannot decide (ovlMeetClosed false).
  // Alternatives, each an edit of rule [t407-overload-equal-uncovered]: overload-equal-covered-only
  // taken at every family (the ticket, t407-overload-equal-covered-only-taken), as-written (no
  // model, t407-as-written-taken); the test dropped, t407-meet-test-dropped.
  syntax Match ::= ovlUncoveredMatch(Bool) [function, total, symbol(ovlUncoveredMatch)]
  rule [t407-overload-equal-uncovered]: ovlUncoveredMatch(true) => apart
  rule ovlUncoveredMatch(false) => undecided(unsupported(ticketOvlUncovered()))
  // Some covered position (P's and Q's argument sorts differ) whose argument is apart from every
  // injected element of P's argument sort there.
  syntax Bool ::= ovlUncovered(Facts, MaybeSym, KoreSorts, KoreSorts, KorePatterns) [function, total, symbol(ovlUncovered)]
                | ovlInjApart(Match)                                                [function, total, symbol(ovlInjApart)]
  rule ovlUncovered(Fa, someSym(I:KoreSymbolId), `kore'Sorts`(PS:KoreSort, PSs:KoreSorts), `kore'Sorts`(QS:KoreSort, QSs:KoreSorts), `kore'Patterns`(T:KorePattern, Ts:KorePatterns))
    => ovlInjApart(match(Fa, `kore'App`(I, `kore'Sorts`(PS, `kore'Sorts`(QS, .KoreSorts)), `kore'Patterns`(`kore'ElemVar`(#token("OvlY", "KoreId"), PS), .KorePatterns)), T))
       orBool ovlUncovered(Fa, someSym(I), PSs, QSs, Ts)
    requires PS =/=K QS
  rule ovlUncovered(Fa, someSym(I:KoreSymbolId), `kore'Sorts`(PS:KoreSort, PSs:KoreSorts), `kore'Sorts`(QS:KoreSort, QSs:KoreSorts), `kore'Patterns`(_:KorePattern, Ts:KorePatterns))
    => ovlUncovered(Fa, someSym(I), PSs, QSs, Ts)
    requires PS ==K QS
  rule ovlUncovered(_, _, _, _, _) => false [owise]
  rule ovlInjApart(apart) => true
  rule ovlInjApart(_) => false [owise]
  // The meet test of t407's policy, over the family of Q and P: the members an overload axiom of
  // section 3b links to them, step by step (ovlFamily). For every two members, a common lower bound
  // of their argument sorts is read where each position's two sorts are one sort or one below the
  // other in the closed subsort relation (subBelow, section 18): the meet is then the lower sort at
  // each position, and the family must have a member declared at exactly those sorts. Two members
  // with a position whose sorts are neither may or may not have a lower bound: not decided, so the
  // family is not read as meet-closed (the ticket). The test is on sorts alone, as the policy's is.
  syntax Bool ::= ovlMeetClosed(Facts, KoreSymbolId, KoreSymbolId) [function, total, symbol(ovlMeetClosed)]
                | ovlAllMeet(Facts, List, List)                     [function, total, symbol(ovlAllMeet)]
                | ovlMeetsWith(Facts, List, KoreSymbolId, List)     [function, total, symbol(ovlMeetsWith)]
                | ovlPairMeets(Facts, List, MaybeSorts)             [function, total, symbol(ovlPairMeets)]
                | ovlHasAt(Facts, List, KoreSorts)                  [function, total, symbol(ovlHasAt)]
  syntax List ::= ovlFamily(Facts, List, Set, List)                 [function, total, symbol(ovlFamily)]   // .., to visit, seen, the members found
                | ovlScan(Facts, KoreSymbolId, List, List, Set, List) [function, total, symbol(ovlScan)]   // .., a member, the symbols left, ..
  syntax MaybeSorts ::= someSorts(KoreSorts) [symbol(someSorts)]
                      | "noSorts"            [symbol(noSorts)]
  syntax MaybeSorts ::= ovlMeet(Set, KoreSorts, KoreSorts)          [function, total, symbol(ovlMeet)]
                      | ovlMeetCons(KoreSort, MaybeSorts)           [function, total, symbol(ovlMeetCons)]
  rule ovlMeetClosed(Fa, Q:KoreSymbolId, P:KoreSymbolId)
    => ovlAllMeet(Fa, ovlFamily(Fa, ListItem(Q) ListItem(P), SetItem(Q) SetItem(P), ListItem(Q) ListItem(P)),
                      ovlFamily(Fa, ListItem(Q) ListItem(P), SetItem(Q) SetItem(P), ListItem(Q) ListItem(P)))
       andBool ovlAllRead(Fa, keys_list(cxSyOf(Fa)))
    requires Q =/=K P
  rule ovlMeetClosed(_, _, _) => false [owise]
  // A family's members are every argument of a symbol-overload{}() attribute (t407 [ruling.kore]
  // (2)), whatever its axiom's form; ovlFamily sees only those section 3b's axioms link. So the
  // test holds only where every symbol an overload attribute names is such a member: a member whose
  // axiom is not read (a function production, a result-injected right side) leaves the ticket.
  syntax Bool ::= ovlAllRead(Facts, List) [function, total, symbol(ovlAllRead)]
  rule ovlAllRead(_, .List) => true
  rule ovlAllRead(facts(Fu, Di, In, At, Sy), ListItem(X:KoreSymbolId) L)
    => (notBool overloadNamed(X) in Fu orBool ovlMember(X) in Di) andBool ovlAllRead(facts(Fu, Di, In, At, Sy), L)
  rule ovlAllRead(Fa, ListItem(_) L) => ovlAllRead(Fa, L) [owise]
  rule ovlFamily(_, .List, _, Fam) => Fam
  rule ovlFamily(Fa, ListItem(M:KoreSymbolId) Todo, Seen, Fam) => ovlScan(Fa, M, keys_list(cxSyOf(Fa)), Todo, Seen, Fam)
  rule ovlFamily(Fa, ListItem(_) Todo, Seen, Fam) => ovlFamily(Fa, Todo, Seen, Fam) [owise]
  rule ovlScan(Fa, _, .List, Todo, Seen, Fam) => ovlFamily(Fa, Todo, Seen, Fam)
  rule ovlScan(Fa, M:KoreSymbolId, ListItem(X:KoreSymbolId) L, Todo, Seen, Fam)
    => ovlScan(Fa, M, L, Todo ListItem(X), Seen SetItem(X), Fam ListItem(X))
    requires notBool X in Seen andBool (ovlLinked(Fa, M, X) orBool ovlLinked(Fa, X, M))
  rule ovlScan(Fa, M:KoreSymbolId, ListItem(_) L, Todo, Seen, Fam) => ovlScan(Fa, M, L, Todo, Seen, Fam) [owise]
  rule ovlAllMeet(_, _, .List) => true
  rule ovlAllMeet(Fa, Fam, ListItem(A:KoreSymbolId) L) => ovlMeetsWith(Fa, Fam, A, L) andBool ovlAllMeet(Fa, Fam, L)
  rule ovlAllMeet(_, _, _) => false [owise]
  rule ovlMeetsWith(_, _, _, .List) => true
  rule ovlMeetsWith(Fa, Fam, A:KoreSymbolId, ListItem(B:KoreSymbolId) L)
    => ovlPairMeets(Fa, Fam, ovlMeet(cxFuOf(Fa), ovlSorts(cxSyOf(Fa), A), ovlSorts(cxSyOf(Fa), B))) andBool ovlMeetsWith(Fa, Fam, A, L)
  rule ovlMeetsWith(_, _, _, _) => false [owise]
  rule ovlPairMeets(Fa, Fam, someSorts(Ss:KoreSorts)) => ovlHasAt(Fa, Fam, Ss)
  rule ovlPairMeets(_, _, noSorts) => false
  rule ovlHasAt(_, .List, _) => false
  rule ovlHasAt(Fa, ListItem(M:KoreSymbolId) L, Ss:KoreSorts) => ovlSorts(cxSyOf(Fa), M) ==K Ss orBool ovlHasAt(Fa, L, Ss)
  rule ovlHasAt(Fa, ListItem(_) L, Ss:KoreSorts) => ovlHasAt(Fa, L, Ss) [owise]
  rule ovlMeet(_, .KoreSorts, .KoreSorts) => someSorts(.KoreSorts)
  rule ovlMeet(Fu, `kore'Sorts`(A:KoreSort, As:KoreSorts), `kore'Sorts`(B:KoreSort, Bs:KoreSorts)) => ovlMeetCons(A, ovlMeet(Fu, As, Bs))
    requires A ==K B orBool subBelow(A, B) in Fu
  rule ovlMeet(Fu, `kore'Sorts`(A:KoreSort, As:KoreSorts), `kore'Sorts`(B:KoreSort, Bs:KoreSorts)) => ovlMeetCons(B, ovlMeet(Fu, As, Bs))
    requires notBool (A ==K B orBool subBelow(A, B) in Fu) andBool subBelow(B, A) in Fu
  rule ovlMeet(_, _, _) => noSorts [owise]
  rule ovlMeetCons(S:KoreSort, someSorts(Ss:KoreSorts)) => someSorts(`kore'Sorts`(S, Ss))
  rule ovlMeetCons(_, noSorts) => noSorts
  syntax Set ::= cxFuOf(Facts) [function, total, symbol(cxFuOf)]
  rule cxFuOf(facts(Fu, _, _, _, _)) => Fu

  // The terms the restriction relates (section 4's two rules). ovlUp(I, P's sorts, Q's sorts, Ts):
  // P(Ts)'s arguments as Q's, each where the sorts differ under inj{S_pi, S_qi}, I the injection
  // symbol. ovlDown(At, P's sorts, Q's sorts, Ts): Q(Ts)'s arguments as P's where each position whose
  // sorts differ holds inj{S_pi, S_qi}(t) (an application of a symbol carrying sortInjection{}()),
  // else noOvlArgs.
  syntax OvlArgs ::= ovlArgsOf(KorePatterns) [symbol(ovlArgsOf)]
                   | "noOvlArgs"             [symbol(noOvlArgs)]
                   | ovlCons(KorePattern, OvlArgs) [function, total, symbol(ovlCons)]
  rule ovlCons(T, ovlArgsOf(Ts)) => ovlArgsOf(`kore'Patterns`(T, Ts))
  rule ovlCons(_, noOvlArgs) => noOvlArgs
  syntax KorePatterns ::= ovlUp(KoreSymbolId, KoreSorts, KoreSorts, KorePatterns) [function, total, symbol(ovlUp)]
  rule ovlUp(I:KoreSymbolId, `kore'Sorts`(PS:KoreSort, PSs:KoreSorts), `kore'Sorts`(QS:KoreSort, QSs:KoreSorts), `kore'Patterns`(T:KorePattern, Ts:KorePatterns))
    => `kore'Patterns`(#if PS ==K QS #then T #else `kore'App`(I, `kore'Sorts`(PS, `kore'Sorts`(QS, .KoreSorts)), `kore'Patterns`(T, .KorePatterns)) #fi,
                       ovlUp(I, PSs, QSs, Ts))
  rule ovlUp(_, _, _, Ts) => Ts [owise]   // the numbers agree: the overload axiom was read at both signatures
  syntax OvlArgs ::= ovlDown(Map, KoreSorts, KoreSorts, KorePatterns) [function, total, symbol(ovlDown)]
  rule ovlDown(_, .KoreSorts, .KoreSorts, .KorePatterns) => ovlArgsOf(.KorePatterns)
  rule ovlDown(At, `kore'Sorts`(PS:KoreSort, PSs:KoreSorts), `kore'Sorts`(QS:KoreSort, QSs:KoreSorts), `kore'Patterns`(T:KorePattern, Ts:KorePatterns))
    => ovlCons(T, ovlDown(At, PSs, QSs, Ts)) requires PS ==K QS
  rule ovlDown(At, `kore'Sorts`(PS:KoreSort, PSs:KoreSorts), `kore'Sorts`(QS:KoreSort, QSs:KoreSorts),
               `kore'Patterns`(`kore'App`(I:KoreSymbolId, `kore'Sorts`(A1:KoreSort, `kore'Sorts`(A2:KoreSort, .KoreSorts)), `kore'Patterns`(U:KorePattern, .KorePatterns)), Ts:KorePatterns))
    => ovlCons(U, ovlDown(At, PSs, QSs, Ts))
    requires PS =/=K QS andBool A1 ==K PS andBool A2 ==K QS andBool symHasNamed(At, I, #token("sortInjection", "KoreId"))
  rule ovlDown(_, _, _, _) => noOvlArgs [owise]
  // The injection symbol: a key of the attributes that carries sortInjection{}(). Where the overload
  // axiom was read, one exists (ovlArg); a text declaring two answers the one keys_list meets first,
  // never reached by a valid text of one injection.
  syntax MaybeSym ::= someSym(KoreSymbolId) [symbol(someSym)]
                    | "noSym"               [symbol(noSym)]
  syntax MaybeSym ::= injSymIn(Map, List) [function, total, symbol(injSymIn)]
  rule injSymIn(_, .List) => noSym
  rule injSymIn(At, ListItem(I:KoreSymbolId) L) => #if symHasNamed(At, I, #token("sortInjection", "KoreId")) #then someSym(I) #else injSymIn(At, L) #fi
  rule injSymIn(At, ListItem(_) L) => injSymIn(At, L) [owise]

  // ---- the decided defaults kore.k reads (KDEFAULTS, k-rust-a8's ruling, 2026-11-27)
  //
  // Four attributes whose meaning is an open point the registry decides, and one point on what the
  // written text states (t400's, below t397's): kore.k computes the decided default, in the strict
  // run too, and each choice is one rule, so that an alternative reading is an edit of that rule in
  // place (MUTATIONS.toml, the "-taken" mutations; t400's alternative also edits someIn). A
  // hypothesis naming the default is read (section 14) and fixes nothing more; a hypothesis of an
  // alternative reading is not read (KK-READINGS-UNREAD).
  //
  // kk:t493-injective-attribute-alone, parameter injective-attribute-meaning, default unique-output.
  // The reading's statement: injective{}() "states what the manual's gloss names ..., one output
  // for each input: the functional pattern for the symbol (introduction-to-matching-logic.tex:
  // 960-964), and no injectivity". The functional pattern is the one-value fact of this section's
  // head (exactly one value at every argument), so a symbol carrying injective{}() has its one value
  // (injectiveOneValue, rule t493-one-value), and the attribute states no one-way fact
  // (injectiveOneWay false, rule t493-one-way): where injectivity is needed and not written, the
  // answer stays the missing fact's, as before.
  // The alternatives: attribute-only (mutation t493-attribute-only-taken: injectiveOneValue false)
  // states neither; injectivity-axiom (mutation t493-injectivity-axiom-taken: injectiveOneValue
  // false, injectiveOneWay the attribute) states the no confusion of the symbol with itself
  // (tex:1017-1027) and no one value.
  syntax Bool ::= injectiveOneValue(Map, KoreSymbolId) [function, total, symbol(injectiveOneValue)]
                | injectiveOneWay(Map, KoreSymbolId)   [function, total, symbol(injectiveOneWay)]
  rule [t493-one-value]: injectiveOneValue(At, F:KoreSymbolId) => symHas(At, F, #token("injective", "KoreId"))
  rule [t493-one-way]: injectiveOneWay(_, _:KoreSymbolId) => false
  //
  // kk:t397-functional-attribute-alone, parameter functional-attribute-meaning, default
  // functional-axiom. The reading's statement: functional{}() "states the pattern for all x there is
  // y with f(x) = y: the symbol has exactly one value at every argument, as though that sentence were
  // written". That pattern is the one-value fact of this section's head, so a symbol carrying
  // functional{}() with no written one-value sentence has its one value. The choice is the rule
  // [t397-functional-attribute-meaning] of oneValueWhy (above): where neither a written sentence,
  // t400's default (oneValueStated, below) nor injectiveOneValue gives the one value and the symbol
  // carries functional{}(), it answers noWhy
  // (kore.k answered openAt of t397 there before KDEFAULTS, through a ticket function, functionalAlone,
  // that KDEFAULTS removed with its last use; so did uncoveredBy, now [t397-functional-uncovered],
  // section 7). The alternative
  // stated-laws-only (mutation t397-stated-laws-only-taken: that rule answers
  // why(unsupported(ticketUnstated()))) states nothing, so the symbol's one value is unstated, as at
  // a symbol carrying no such attribute (oneValueWhy's third rule).
  //
  // kk:t400-ctor-functional, parameter constructor-term-value-count, default one-value. The point
  // is not an attribute's meaning but a reader's test over the written text ([ruling.kore] (3)):
  // the symbols it speaks of are those declared by a symbol sentence, not a hooked-symbol sentence
  // (nor an alias sentence), with a result sort other than SortK{}, whose attributes hold none of
  // function{}(), sortInjection{}(), anywhere{}(), macro{}(), macro-rec{}(), alias{}() and
  // alias-rec{}() (ctorSelected). The test reads the attributes in the form (3) writes them, N{}()
  // (symHas); alias{}() is written alias'Kywd'{}() in a KORE text, alias being a keyword of KORE
  // that no identifier spells (kore-syntax.k, KoreId; texts/t166-macro/kore.txt:2). It reads no
  // constructor{}(), no assoc, comm, idem or unit, and no sort parameter ((3)). Under one-value
  // each symbol it selects has, as a sentence, \exists Val. Val = c(K0, ..., Kn-1) at every
  // argument ((4)), the one-value fact of this section's head, written or not; where it is written
  // the theory adds nothing ((4)). The choice is the rule [t400-constructor-term-value-count] of
  // oneValueStated(W, Sy, At, F), W whether a one-value sentence of F is written: one value where
  // it is written or the test selects F. kore.k answered one value at a selected symbol only where
  // the sentence was written, else t493's or t397's default or KK-WAVE0-L3-UNSTATED, before this
  // rule.
  // The alternative at-least-one (mutation t400-at-least-one-taken) states \ceil(c(K0, ..., Kn-1))
  // at each selected symbol and no upper bound, and reads a written one-value sentence of such a
  // symbol as its at-least part, its at-most part an erratum ((1), (4)): the rule's right side
  // becomes W andBool notBool ctorSelected(Sy, At, F), and someIn reads the selected symbol's
  // existence as it reads totalAtLeastOne's (below). Where the symbol also carries functional{}()
  // or injective{}(), t397's or t493's default still gives the one value (oneValueWhy's rules).
  syntax Bool ::= oneValueStated(Bool, Map, Map, KoreSymbolId) [function, total, symbol(oneValueStated)]  // written, symbols, attributes
                | ctorSelected(Map, Map, KoreSymbolId)         [function, total, symbol(ctorSelected)]
                | ctorDecl(SymDecl)                            [function, total, symbol(ctorDecl)]
                | ctorExcluded(Map, KoreSymbolId)              [function, total, symbol(ctorExcluded)]
  rule [t400-constructor-term-value-count]: oneValueStated(W:Bool, Sy, At, F:KoreSymbolId) => W orBool ctorSelected(Sy, At, F)
  rule ctorSelected(Sy, At, F:KoreSymbolId) => ctorDecl({Sy:Map [ F ]}:>SymDecl) andBool notBool ctorExcluded(At, F) requires F in_keys(Sy)
  rule ctorSelected(_, _, _) => false [owise]
  rule ctorDecl(sym(_, _, R:KoreSort, false)) => R =/=K `kore'Sort'App`(#token("SortK", "KoreId"), .KoreSorts)
  rule ctorDecl(_) => false [owise]   // a hooked-symbol sentence, an alias sentence
  rule ctorExcluded(At, F:KoreSymbolId)
    => symHas(At, F, #token("function", "KoreId")) orBool symHas(At, F, #token("sortInjection", "KoreId"))
       orBool symHas(At, F, #token("anywhere", "KoreId")) orBool symHas(At, F, #token("macro", "KoreId"))
       orBool symHas(At, F, #token("macro-rec", "KoreId")) orBool symHas(At, F, #token("alias'Kywd'", "KoreId"))
       orBool symHas(At, F, #token("alias-rec", "KoreId"))
  //
  // kk:t396-ctor-attribute-alone, parameter constructor-attribute-meaning, default
  // constructors-for-sort. The reading's statement: constructor{}() "marks the symbol as one of the
  // constructors for its result sort in matching logic's sense: no confusion with itself and with
  // the sort's other symbols that carry the attribute, and no junk" (introduction-to-matching-logic.tex:
  // 1011-1027). No confusion with itself is the one-way fact of this section's head: a symbol that
  // carries the attribute is one way (ctorOneWay, rule t396-one-way). No confusion of two such
  // symbols is the apart fact (ctorApart, rule t396-apart): apartWhy asks it only of two different
  // symbols heading a left side and a term at one place of a match, which are of one sort, and t396
  // states it within one result sort only (its reason (6)). Both hold at every symbol that carries
  // the attribute, whatever sentences stand, one carrying unit{}() among them: there the unit law
  // (kk:t100-ctor-unit [ruling.kore] (2)) and the default leave no model, or only one where the
  // sort has one element (t396 [ruling.kore] (4)), which "no model under the unit law" (below)
  // reads from these facts. No junk is read by no rule (an uncovered application stays
  // kk:t13-fn-no-equation's point). The facts were openAt(t396) before KDEFAULTS.
  // The alternatives: stated-laws-only states neither fact at a symbol whose terms the unit law,
  // unitOf's unitLaw(E), equates with others of its sort, and both elsewhere; it is two mutations,
  // one per rule: t396-stated-laws-only-taken (no one-way fact there, rule t396-one-way) and
  // t396-stated-laws-only-taken-apart (no apart fact where either symbol is such, rule t396-apart).
  // no-confusion states what the default states but no junk, which no rule here reads, so it
  // changes no rule and has no mutation (native/UNMUTATED.toml).
  syntax Bool ::= ctorOneWay(Map, Map, KoreSymbolId)               [function, total, symbol(ctorOneWay)]   // symbols, attributes
                | ctorApart(Map, Map, KoreSymbolId, KoreSymbolId)  [function, total, symbol(ctorApart)]
  rule [t396-one-way]: ctorOneWay(_, At, F:KoreSymbolId) => symHas(At, F, #token("constructor", "KoreId"))
  rule [t396-apart]: ctorApart(_, At, F:KoreSymbolId, G:KoreSymbolId)
    => symHas(At, F, #token("constructor", "KoreId")) andBool symHas(At, G, #token("constructor", "KoreId"))
  //
  // ---- no model under the unit law (NOMODEL)
  //
  // At a symbol c : S, S -> S whose declaration gives the unit law with e (unitOf's unitLaw(E);
  // kk:t100-ctor-unit [ruling.kore] (2): c(K, e()) = K and c(e(), K) = K), the law meets the facts
  // above, whatever source each fact has (a written sentence, or a decided default of this
  // section). Four meetings leave the theory no model, each by t100 [ruling.kore] (3)'s steps (a
  // conjunction of two different elements is empty, and a symbol applied to the empty set is empty):
  //   (a) c apart from a symbol d of S (apartWhy), where d's term has a value (valuedAt) or d is e.
  //       Every element x of S is in c(x, e()), so e() is not empty (S's carrier is not), and x is
  //       in c(x, u) for some u of e(): every element of S is a c-term's. An element of d's term
  //       is then both a c-term's and a d-term's, which the apart fact denies. e() has an element,
  //       so d = e needs no value of its own. (t396 [ruling.kore] (4), "Where e also carries
  //       constructor{}()"; t100 [ruling.kore] (5) under t396's no-confusion and
  //       constructors-for-sort.)
  //   (b) c one way (oneWayWhy), and a symbol d of S apart from e whose term has a value. An
  //       element x of S is in c(x, e()) and in c(e(), x), so in c(x, u1) and c(u2, x) for some u1,
  //       u2 of e(), and by the one-way fact in c(x and u2, u1 and x), which is empty unless x is
  //       u2: every element of S is e()'s (t396 [ruling.kore] (4), "Where e does not carry
  //       constructor{}()"). d's element is then e()'s, which the apart fact denies.
  //   (c) c one way and e one value (oneValueWhy): by (b)'s steps S is e(), one element; two
  //       symbols of S apart from each other whose terms have values give it two.
  //   (d) c one way and c's term with a value at every argument (valuedAt), and two apart symbols
  //       of S whose terms have values. By (b)'s steps every element of S is e()'s. For elements a
  //       and b of S, b is e()'s, so c(a, b) is within c(a, e()), which is a; a is e()'s, so c(a, b)
  //       is within c(e(), b), which is b. c(a, b) has an element, so a is b: S has one element,
  //       and the two apart symbols give it two. The one way fact alone does not give one element:
  //       S = {0, 1}, e() = S, c(a, a) = a and c(a, b) empty for a not b meets the law and the one
  //       way fact, so c's value is read. (c) and (d) differ where e has no one-value fact but c has
  //       a value: e excluded from t400's reader's test, or t400's at-least-one reading, where c is
  //       valued by its existence and e is not one value (k-rust-a8's ruling (2), 2026-11-28, at
  //       native/controls/c125's text).
  // Where one holds the run answers nomodel(kk:t100-ctor-unit), a settled entry (its (3) rules the
  // no model of the law against such facts, and its (4) a written sentence of another form than
  // its errata that states the law's negation), before any step: the theory has no model, so no
  // start has an end in one. The check reads the facts only, so a fact the run would not ask
  // still counts: a theory has a model or not whatever the start. It is a sufficient condition,
  // not a decision of every theory that has no model. A fact the facts do not hold (an erratum
  // of t100 (4)'s form, left out of the theory; a fact no sentence or default states) is no
  // meeting. A symbol is read with its result sort, so ctorApart, which reads no sort, meets the
  // law only within S (t396 reason (6)).
  syntax Bool ::= unitNoModel(Facts)                                  [function, total, symbol(unitNoModel)]
                | unitNoModelIn(Facts, List)                          [function, total, symbol(unitNoModelIn)]
                | unitClash(Facts, KoreSymbolId, UnitLaw)             [function, total, symbol(unitClash)]
                | apartValued(Facts, KoreSymbolId, KoreSymbolId, List) [function, total, symbol(apartValued)]   // f, a symbol of S, the symbols
                | twoApartValued(Facts, KoreSymbolId, List, List)     [function, total, symbol(twoApartValued)]
                | valuedAt(Facts, KoreSymbolId)                       [function, total, symbol(valuedAt)]
                | sameResult(Map, KoreSymbolId, KoreSymbolId)         [function, total, symbol(sameResult)]
                | unitSameResult(SymDecl, SymDecl)                    [function, total, symbol(unitSameResult)]
  rule unitNoModel(facts(Fu, Di, In, At, Sy)) => unitNoModelIn(facts(Fu, Di, In, At, Sy), keys_list(Sy))
  rule unitNoModelIn(_, .List) => false
  rule unitNoModelIn(facts(Fu, Di, In, At, Sy), ListItem(C:KoreSymbolId) L)
    => unitClash(facts(Fu, Di, In, At, Sy), C, unitOf(Sy, At, C)) orBool unitNoModelIn(facts(Fu, Di, In, At, Sy), L)
  rule unitNoModelIn(Fa, ListItem(_) L) => unitNoModelIn(Fa, L) [owise]
  rule unitClash(facts(Fu, Di, In, At, Sy), C:KoreSymbolId, unitLaw(E:KoreSymbolId))
    => (C =/=K E andBool apartWhy(facts(Fu, Di, In, At, Sy), C, E) ==K noWhy)
       orBool apartValued(facts(Fu, Di, In, At, Sy), C, E, unitOfSort(Sy, E, keys_list(Sy)))
       orBool (oneWayWhy(facts(Fu, Di, In, At, Sy), C) ==K noWhy
               andBool (apartValued(facts(Fu, Di, In, At, Sy), E, E, unitOfSort(Sy, E, keys_list(Sy)))
                        orBool ((oneValueWhy(facts(Fu, Di, In, At, Sy), E) ==K noWhy
                                 orBool valuedAt(facts(Fu, Di, In, At, Sy), C))
                                andBool twoApartValued(facts(Fu, Di, In, At, Sy), E, unitOfSort(Sy, E, keys_list(Sy)), unitOfSort(Sy, E, keys_list(Sy))))))
  rule unitClash(_, _, _) => false [owise]
  // apartValued(Fa, F, E, Ds): some D of Ds, of E's result sort and not F, whose term has a value,
  // is apart from F.
  rule apartValued(_, _, _, .List) => false
  rule apartValued(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, E:KoreSymbolId, ListItem(D:KoreSymbolId) L)
    => (D =/=K F andBool sameResult(Sy, D, E) andBool valuedAt(facts(Fu, Di, In, At, Sy), D)
        andBool apartWhy(facts(Fu, Di, In, At, Sy), F, D) ==K noWhy)
       orBool apartValued(facts(Fu, Di, In, At, Sy), F, E, L)
  rule apartValued(Fa, F:KoreSymbolId, E:KoreSymbolId, ListItem(_) L) => apartValued(Fa, F, E, L) [owise]
  // twoApartValued(Fa, E, Ds, All): some D of Ds, of E's result sort, whose term has a value, is
  // apart from another such symbol of All.
  rule twoApartValued(_, _, .List, _) => false
  rule twoApartValued(facts(Fu, Di, In, At, Sy), E:KoreSymbolId, ListItem(D:KoreSymbolId) L, All)
    => (sameResult(Sy, D, E) andBool valuedAt(facts(Fu, Di, In, At, Sy), D) andBool apartValued(facts(Fu, Di, In, At, Sy), D, E, All))
       orBool twoApartValued(facts(Fu, Di, In, At, Sy), E, L, All)
  rule twoApartValued(Fa, E:KoreSymbolId, ListItem(_) L, All) => twoApartValued(Fa, E, L, All) [owise]
  // A term of the symbol has a value at every argument (its one value; or total{}()'s at least
  // one, totalAtLeastOne); the argument sorts' carriers are not empty, so it has one somewhere.
  rule valuedAt(facts(Fu, Di, In, At, Sy), F:KoreSymbolId) => oneValueWhy(facts(Fu, Di, In, At, Sy), F) ==K noWhy orBool totalAtLeastOne(At, F)
  rule sameResult(Sy, D:KoreSymbolId, E:KoreSymbolId) => unitSameResult({Sy:Map [ D ]}:>SymDecl, {Sy:Map [ E ]}:>SymDecl)
    requires D in_keys(Sy) andBool E in_keys(Sy)
  rule sameResult(_, _, _) => false [owise]
  rule unitSameResult(sym(_, _, R:KoreSort, _), sym(_, _, R2:KoreSort, _)) => R ==K R2
  rule unitSameResult(_, _) => false [owise]
  syntax String ::= unitLawEntry() [function, total, symbol(unitLawEntry)]
  rule unitLawEntry() => "kk:t100-ctor-unit"
  //
  // kk:t464-total-attribute-alone, parameter total-attribute-meaning, default at-least-one. The
  // reading's statement: total{}() on a symbol that carries no function{}() "states that every
  // application of it has at least one value: axiom{R} \ceil{S, R}(f(X1:S1, ..., Xn:Sn)) at the
  // symbol's signature, as though written"; its consequence: "A reader may take f(x) to be defined
  // at every x (a \ceil of it is true), but not to be one value". So it gives existence and never
  // one value: totalAtLeastOne (rule t464-at-least-one) feeds someIn (below), which \ceil and an empty side read (ceilOf,
  // sameSets, section 7), and never oneValueWhy, which a match and two values compared read. With
  // function{}() the symbol is kk:t465-total-with-function's case (exactly one value), which this
  // rule does not read (uncovered keeps KK-EQ-TOTAL-ATTR). The alternative states-nothing
  // (mutation t464-states-nothing-taken: totalAtLeastOne false) leaves existence to one value alone.
  syntax Bool ::= totalAtLeastOne(Map, KoreSymbolId) [function, total, symbol(totalAtLeastOne)]
  rule [t464-at-least-one]: totalAtLeastOne(At, F:KoreSymbolId) => symHas(At, F, #token("total", "KoreId")) andBool notBool symHas(At, F, #token("function", "KoreId"))
  // Existence of a term's value, which \ceil and \equals against the empty set ask: the head has at
  // least one value at every argument (totalAtLeastOne, or its one value as valuesIn asks it) and
  // every argument is not empty. Where no symbol of P passes totalAtLeastOne, someIn(Fa, P) is
  // valuesIn(Fa, P): the same walk, the same head Why (headValueWhy) and the same leaves.
  syntax Why ::= someIn(Facts, KorePattern)                         [function, total, symbol(someIn)]
               | someInAll(Facts, KorePatterns)                     [function, total, symbol(someInAll)]
               | someHead(Bool, Facts, KoreSymbolId, KorePatterns)  [function, total, symbol(someHead)]
  rule someIn(facts(Fu, Di, In, At, Sy), `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns))
    => someAt(Ss, totalAtLeastOne(At, F), facts(Fu, Di, In, At, Sy), F, Ps)   // at sort arguments: section 16
  rule someIn(Fa, P:KorePattern) => dvValuesWhy(Fa, P) [owise]
  rule someHead(true, Fa, _, Ps:KorePatterns) => someInAll(Fa, Ps)
  rule someHead(false, Fa, F:KoreSymbolId, Ps:KorePatterns) => worse(headValueWhy(Fa, F, Ps), someInAll(Fa, Ps))
  rule someInAll(_, .KorePatterns) => noWhy
  rule someInAll(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => worse(someIn(Fa, P), someInAll(Fa, Ps))
  // The worse of oneWayWhy (oneValueWhy) over the symbols a pattern applies, in the order of a walk
  // of its applications: the symbol at the head, then its arguments from the left; a pattern that
  // is no application applies none, and its Why is noWhy. These replace oneWayAll and valuesWhy
  // over symsOf's Set of those symbols (kore.k before KK-POSTL6), which chose an element of the Set
  // and took the worse of its Why and the rest's. The Whys folded here are only oneWayWhy's (noWhy,
  // why(unsupported(ticketUnstated())), ranks 0, 3; why(openAt(SetItem(ctorAlone()))), rank 1, before
  // KDEFAULTS decided t396) or only oneValueWhy's (noWhy, why(unsupported(ticketUnstated())), ranks 0,
  // 3; its openAt of t397, rank 1, went with KDEFAULTS's t397 default). worse is commutative on every
  // Why since KK-EQ-SILENT, and on these, where every
  // rank holds one Why, it is the maximum by rank, associative and idempotent, with noWhy its unit
  // (it was so on these before too, when it kept its first argument on a tie of rank). So the old
  // folds gave one answer whatever element was chosen first, the maximum over the set of symbols;
  // and the walk gives the same maximum, over the same symbols (symsOf's: the head of an
  // application and, through symsOfAll, those of its arguments; nothing below another pattern), a
  // symbol the walk meets twice changing nothing. Since KK-GUARDED-FACT valuesIn's head Why may also
  // be a key pair's (headValueWhy, section 12: the matcher's undecided answer, an openAt(..) or an
  // unsupported(..)); worse on those is still commutative, so the walk's order changes nothing.
  rule oneWayIn(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => worse(oneWayAt(Fa, F, Ss), oneWayInAll(Fa, Ps))
  // A left side's conjunction holds symbols in its operands, each on a path to an occurrence: walked
  // as an application's arguments are (section 4, "a conjunction"; kk:t234-lhs-and-pred).
  rule oneWayIn(Fa, \and { _:KoreSort } ( Ps:KorePatterns )) => oneWayInAll(Fa, Ps)
  rule oneWayIn(_, _) => noWhy [owise]
  rule oneWayInAll(_, .KorePatterns) => noWhy
  rule oneWayInAll(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => worse(oneWayIn(Fa, P), oneWayInAll(Fa, Ps))
  // The head's one value: its written sentence (oneValueWhy), else, at a collection concatenation,
  // the guarded fact of its hook (KK-GUARDED-FACT, section 12: headValueWhy). valuesIn sees only
  // values the evaluation built, and relies on dec (section 12) as the single place that refuses
  // a concatenation whose operands share an item (key).
  rule valuesIn(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => worse(headValueAt(Fa, F, Ss, Ps), valuesInAll(Fa, Ps))
  rule valuesIn(Fa, P:KorePattern) => dvValuesWhy(Fa, P) [owise]   // a \dv's literal facts (section 11); any other: noWhy
  rule valuesInAll(_, .KorePatterns) => noWhy
  rule valuesInAll(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => worse(valuesIn(Fa, P), valuesInAll(Fa, Ps))
  rule termsValuesWhy(_, .List) => noWhy
  rule termsValuesWhy(Fa, ListItem(T:KorePattern) Ts) => worse(valuesIn(Fa, T), termsValuesWhy(Fa, Ts))
  rule termsValuesWhy(Fa, ListItem(_) Ts) => termsValuesWhy(Fa, Ts) [owise]

  syntax Int ::= symArity(Map, KoreSymbolId) [function, total, symbol(symArity)]
  rule symArity(Sy, F:KoreSymbolId) => arityOfSym({Sy:Map [ F ]}:>SymDecl) requires F in_keys(Sy)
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
  // A conjunction \and{S}(P1, P2), kompile's form of a left side's term reuse (go(z) => ok(z +Int z)
  // gives go(\and(z(), _Gen4))) and of #as: T is in it at a valuation exactly where T is in both
  // operands there (kk:t234-lhs-and-pred (2), (3)), each operand matched against T itself and the two
  // valuations merged on their shared variables (andDone, below). Another arity is not read (the
  // gate's walk, ticketSide).
  // An unnamed value (section 7, unnamedValue): an application f(Vs) of a function symbol that a
  // value holds where no equation names its one element (kk:t14-total-no-equation's shape). A match
  // is where a verdict reads which element a term is, so this is the one place that decides whether
  // the run inspects an unnamed value: at two heads one of which is such an application, a written
  // apart fact still decides (apart), and otherwise the verdict rests on which element the value is.
  // That end would be conditioned on it (kk:t423-unstated-fact-conditional-end's kind), whose normal
  // form is not ruled (../SCHEMA.md 2.3, "The patterns"): undecided(silentAnswer()). Two applications
  // of one function symbol keep the verdict the facts give below the head (apart arguments under a
  // one-way fact, or the same term), and are otherwise inspected alike. No other verdict reads an
  // element: identity is the same term, and the one-value facts (valuesIn) state one element of
  // f(Vs) without naming it.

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
  rule match(Fa, `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Gp:KorePatterns), `kore'App`(F:KoreSymbolId, Fs:KoreSorts, _:KorePatterns))
    => headsAt(unnamedSym(Fa, F), unnamedSym(Fa, G), apartAt(Fa, F, Fs, G, Gs))   // apartWhy, or t401 (1) at an injection (section 18)
    requires F =/=K G andBool notBool unitOpen(Fa, `kore'App`(G, Gs, Gp)) andBool notBool ovlLinked(Fa, G, F) andBool notBool ovlLinked(Fa, F, G)
  // Two heads an overload axiom relates (section 3b): kk:t197-overload-ctor's decided default
  // overload-equal (registry row overload-covered-arguments), the restriction at covered arguments,
  // which both picks of kk:t407-overload-uncovered's meet-closed-family also hold. A Q-pattern
  // against a P-term: the P-term is the Q-term of its arguments, each covered one under its
  // injection, so the match is against that term. Its alternatives are edits of this rule:
  // distinct (the restriction dropped: apart, t197-distinct-taken), as-written (both the
  // restriction and the written no-confusion hold: no model at the pair, t197-as-written-taken).
  rule [t197-overload-equal]: match(Fa, `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Gp:KorePatterns), `kore'App`(F:KoreSymbolId, _:KoreSorts, Ts:KorePatterns))
    => ovlUpMatch(Fa, `kore'App`(G, Gs, Gp), G, injSymIn(cxAtOf(Fa), keys_list(cxAtOf(Fa))), ovlSorts(cxSyOf(Fa), F), ovlSorts(cxSyOf(Fa), G), Ts)
    requires F =/=K G andBool notBool unitOpen(Fa, `kore'App`(G, Gs, Gp)) andBool ovlLinked(Fa, G, F) andBool notBool ovlLinked(Fa, F, G)
  // A P-pattern against a Q-term: the Q-term is P's term where each covered position holds its
  // injection (ovlDown); otherwise the term may still be P's at arguments not written as the
  // injection, and is apart from it only under overload-equal at uncovered arguments (section 3b,
  // rule [t407-overload-equal-uncovered]).
  rule [t197-overload-equal-down]: match(Fa, `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Gp:KorePatterns), `kore'App`(F:KoreSymbolId, _:KoreSorts, Ts:KorePatterns))
    => ovlDownMatch(Fa, `kore'App`(G, Gs, Gp), G, F, Ts, ovlDown(cxAtOf(Fa), ovlSorts(cxSyOf(Fa), G), ovlSorts(cxSyOf(Fa), F), Ts))
    requires F =/=K G andBool notBool unitOpen(Fa, `kore'App`(G, Gs, Gp)) andBool notBool ovlLinked(Fa, G, F) andBool ovlLinked(Fa, F, G)
  // An overload axiom each way between two symbols: no restriction is read.
  rule match(Fa, `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Gp:KorePatterns), `kore'App`(F:KoreSymbolId, _:KoreSorts, _:KorePatterns))
    => undecided(unsupported(ticketOvlUncovered()))
    requires F =/=K G andBool notBool unitOpen(Fa, `kore'App`(G, Gs, Gp)) andBool ovlLinked(Fa, G, F) andBool ovlLinked(Fa, F, G)
  // ovlLinked(Fa, Q, P): an overload axiom of section 3b makes P a more specific overload of Q. The
  // four rules above read it at (G, F) and at (F, G), each pair of them told apart by a literal and
  // its negation, so exactly one applies at two heads whatever the facts hold.
  syntax Bool ::= ovlLinked(Facts, KoreSymbolId, KoreSymbolId) [function, total, symbol(ovlLinked)]
  rule ovlLinked(facts(_, Di, _, _, _), Q:KoreSymbolId, P:KoreSymbolId) => ovlPair(Q, P) in Di
  syntax Map ::= cxAtOf(Facts) [function, total, symbol(cxAtOf)]
               | cxSyOf(Facts) [function, total, symbol(cxSyOf)]
  rule cxAtOf(facts(_, _, _, At, _)) => At
  rule cxSyOf(facts(_, _, _, _, Sy)) => Sy
  syntax Match ::= ovlUpMatch(Facts, KorePattern, KoreSymbolId, MaybeSym, KoreSorts, KoreSorts, KorePatterns) [function, total, symbol(ovlUpMatch)]
                 | ovlDownMatch(Facts, KorePattern, KoreSymbolId, KoreSymbolId, KorePatterns, OvlArgs) [function, total, symbol(ovlDownMatch)]
  rule ovlUpMatch(Fa, L:KorePattern, Q:KoreSymbolId, someSym(I:KoreSymbolId), PSs:KoreSorts, QSs:KoreSorts, Ts:KorePatterns)
    => match(Fa, L, `kore'App`(Q, .KoreSorts, ovlUp(I, PSs, QSs, Ts)))
  rule ovlUpMatch(_, _, _, noSym, _, _, _) => undecided(unsupported(ticketOvlUncovered()))
  rule ovlDownMatch(Fa, L:KorePattern, P:KoreSymbolId, _:KoreSymbolId, _:KorePatterns, ovlArgsOf(Us:KorePatterns)) => match(Fa, L, `kore'App`(P, .KoreSorts, Us))
  rule ovlDownMatch(Fa, _, P:KoreSymbolId, Q:KoreSymbolId, Ts:KorePatterns, noOvlArgs)
    => ovlUncoveredMatch(ovlMeetClosed(Fa, Q, P) andBool ovlUncovered(Fa, injSymIn(cxAtOf(Fa), keys_list(cxAtOf(Fa))), ovlSorts(cxSyOf(Fa), P), ovlSorts(cxSyOf(Fa), Q), Ts))
  rule match(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), `kore'App`(F, Ss, Ts:KorePatterns))   // one symbol at the same sorts
    => sameHead(unnamedSym(Fa, F), argsDone(Fa, `kore'App`(F, Ss, Ps), matchArgs(Fa, Ps, Ts, acc(.Map, false, false, noWhy))))
    requires notBool unitOpen(Fa, `kore'App`(F, Ss, Ps))
  // A pattern headed by a symbol that carries a unit attribute, holding a variable: under the law
  // the match has valuations no syntactic match gives ("the unit law", section "axiom kinds").
  rule match(Fa, `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Gp:KorePatterns), `kore'App`(_:KoreSymbolId, _:KoreSorts, _:KorePatterns))
    => undecided(unsupported(ticketUnitMatch()))
    requires unitOpen(Fa, `kore'App`(G, Gs, Gp))
  // A conjunction: both operands against the same T, their valuations merged as an application's
  // arguments' are (mergeSub), and the verdict by andDone below.
  rule [t234-lhs-and-match]: match(Fa, \and { S:KoreSort } ( `kore'Patterns`(P1:KorePattern, `kore'Patterns`(P2:KorePattern, .KorePatterns)) ), T:KorePattern)
    => andDone(Fa, \and { S } ( `kore'Patterns`(P1, `kore'Patterns`(P2, .KorePatterns)) ),
               addMatch(Fa, addMatch(Fa, acc(.Map, false, false, noWhy), match(Fa, P1, T)), match(Fa, P2, T)))
  // \top (KDSIDE): it denotes the whole carrier of its sort (kk:t124-rule-lhs-top [ruling] and reason
  // (2): \top is \exists x. x, introduction-to-matching-logic.tex:679, 737-741), so every element of T
  // is in it, at every valuation, and it binds no variable. Under a symbol, c(\top) holds c(x) for
  // every x of the argument's sort (t124 (2), kk:t10-fn-innermost (2)); as a conjunction's operand,
  // \and(P, \top) is P. The matcher is the equations' too: an argument pattern \top holds every value.
  rule [t124-lhs-top-match]: match(_, \top { _:KoreSort } ( ), _) => matched(.Map)
  // Two buffer terms (section 12 (e)): one element where their contents are one string (kk:t474-stringbuffer-modules (3)), read through their contents, not their spelling; tried before the rules above.
  rule [t474-buffer-match]: match(Fa, P:KorePattern, T:KorePattern) => bufSame(bufContent(Fa, P), bufContent(Fa, T)) requires bufHead(Fa, P) andBool bufHead(Fa, T) [priority(40)]
  rule match(Fa, P:KorePattern, T:KorePattern) => matchOther(Fa, P, T) [owise]   // two injections at different sorts (section 16), two \dv values (section 11), else ticketDvMatch
  syntax Bool ::= unitOpen(Facts, KorePattern) [function, total, symbol(unitOpen)]
  rule unitOpen(facts(_, _, _, At, _), `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Gp:KorePatterns))
    => symHasNamed(At, G, #token("unit", "KoreId")) andBool freeVars(`kore'App`(G, Gs, Gp), .Set) =/=K .Set
  rule unitOpen(_, _) => false [owise]
  rule headsApart(noWhy) => apart
  rule headsApart(why(A:Answer)) => undecided(A)
  // Whether a head is an unnamed value's: a function symbol the evaluation reads (fnSym), since a
  // value holds no other application of one. Dispatch by rule on the two tests, as the context's
  // facts are never left in an operand a backend may skip.
  syntax Bool  ::= unnamedSym(Facts, KoreSymbolId) [function, total, symbol(unnamedSym)]
  syntax Match ::= headsAt(Bool, Bool, Why)        [function, total, symbol(headsAt)]
                 | unnamedApart(Why)               [function, total, symbol(unnamedApart)]
                 | sameHead(Bool, Match)           [function, total, symbol(sameHead)]
  rule unnamedSym(facts(_, _, _, At, Sy), F:KoreSymbolId) => fnSym(Sy, At, F)
  rule headsAt(false, false, W) => headsApart(W)
  rule headsAt(_, _, W) => unnamedApart(W) [owise]
  rule unnamedApart(noWhy) => apart
  rule unnamedApart(why(_)) => undecided(silentAnswer())
  rule sameHead(true, undecided(_)) => undecided(silentAnswer())
  rule sameHead(_, M) => M [owise]

  rule matchArgs(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), `kore'Patterns`(T:KorePattern, Ts:KorePatterns), A)
    => matchArgs(Fa, Ps, Ts, addMatch(Fa, A, match(Fa, P, T)))
  rule matchArgs(_, _, _, A) => A [owise]   // the numbers agree: the patterns are valid

  rule addMatch(Fa, A, matched(Th)) => mergeSub(Fa, A, Th, keys_list(Th))
  rule addMatch(_, acc(Th, _, C, W), apart) => acc(Th, true, C, W)
  rule addMatch(_, acc(Th, B, C, W), undecided(A:Answer)) => acc(Th, B, C, worse(W, why(A)))

  rule mergeSub(_, A, _, .List) => A
  rule mergeSub(Fa, acc(Th, B, C, W), Th2, ListItem(V) Vs) => mergeSub(Fa, acc(Th:Map [ V <- Th2:Map [ V ] ], B, C, W), Th2, Vs)
    requires notBool V in_keys(Th)
  rule mergeSub(Fa, acc(Th, B, C, W), Th2, ListItem(V) Vs)
    => mergeSub(Fa, acc(Th, B, C, worse(W, valuesIn(Fa, {Th:Map [ V ]}:>KorePattern))), Th2, Vs)
    requires V in_keys(Th) andBool Th:Map [ V ] ==K Th2:Map [ V ]
  rule mergeSub(Fa, acc(Th, B, C, W), Th2, ListItem(V) Vs)
    => mergeSub(Fa, conflict(acc(Th, B, C, W), match(Fa, {Th:Map [ V ]}:>KorePattern, {Th2:Map [ V ]}:>KorePattern)), Th2, Vs)
    requires V in_keys(Th) andBool Th:Map [ V ] =/=K Th2:Map [ V ]
  rule conflict(acc(Th, B, _, W), apart) => acc(Th, B, true, W)
  rule conflict(acc(Th, B, C, W), undecided(A:Answer)) => acc(Th, B, C, worse(W, why(A)))
  rule conflict(A, _) => A [owise]   // two ground subterms that differ never match

  rule argsDone(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), acc(_, B, C, W))
    => apartBelow(oneWayBelow(Fa, F, `kore'App`(F, Ss, Ps), C), W)
    requires B orBool C
  rule argsDone(_, _, acc(_, false, false, why(A:Answer))) => undecided(A)
  rule argsDone(_, _, acc(Th, false, false, noWhy)) => matched(Th)
  rule argsDone(_, _, _) => undecided(unsupported(ticketUnbuilt())) [owise]
  // The symbols that must be one way for an apart argument (C false) or two apart occurrences (C
  // true) to make the head apart: the head alone, or every symbol of the head's subpattern. Before
  // KK-POSTL6 this was oneWayAll over SetItem(F) or over symsOf(P); oneWayAll of one symbol is
  // worse(oneWayWhy(Fa, F), noWhy), which is oneWayWhy(Fa, F) (every rank is at least noWhy's),
  // and oneWayIn walks the symbols symsOf collected (oneWayIn, above).
  syntax Why ::= oneWayBelow(Facts, KoreSymbolId, KorePattern, Bool) [function, total, symbol(oneWayBelow)]
  rule oneWayBelow(Fa, F:KoreSymbolId, P:KorePattern, false) => oneWayAt(Fa, F, sortsOf(P))   // the head at its sorts (section 16)
  rule oneWayBelow(Fa, _, P:KorePattern, true) => oneWayIn(Fa, P)
  syntax Match ::= apartBelow(Why, Why) [function, total, symbol(apartBelow)]
  rule apartBelow(noWhy, _) => apart
  rule apartBelow(why(A:Answer), W) => undecidedOf(worse(why(A), W))
  syntax Match ::= undecidedOf(Why) [function, total, symbol(undecidedOf)]
  rule undecidedOf(why(A:Answer)) => undecided(A)
  rule undecidedOf(noWhy) => undecided(unsupported(ticketUnbuilt()))

  // The verdict of a conjunction P = \and(P1, P2) at T, from the two operands' (kk:t234-lhs-and-pred
  // [ruling] (2), (3) and reason (1): \and denotes the intersection of what its operands denote,
  // introduction-to-matching-logic.tex:732-736; kk:t18-as-pattern [ruling.kore], the operand a
  // variable). Dispatched on the accumulator's two flags by complementary literals:
  //   - an operand apart (no element of T in it at any valuation): no element of T is in the
  //     intersection either, whatever the other operand and whatever symbol is one way;
  //   - both matched, a variable they share bound at two subterms that are apart: at a valuation
  //     each operand holds T only where the variable is the subterm its own match bound, where every
  //     symbol of P is one way (as at an application's two occurrences, oneWayBelow); then no
  //     valuation holds T in both, apart; otherwise the missing one-way fact's answer;
  //   - an operand undecided, the other not apart: undecided, its reason;
  //   - both matched, the shared variables at one subterm (mergeSub, that subterm one element by
  //     kk:t17-nonlinear's reading of a variable met twice): every element of T is in both at the
  //     merged valuation, matched.
  syntax Match ::= andDone(Facts, KorePattern, Acc) [function, total, symbol(andDone)]
  rule andDone(_, _, acc(_, true, _, _)) => apart
  rule andDone(Fa, P:KorePattern, acc(_, false, true, W)) => apartBelow(oneWayIn(Fa, P), W)
  rule andDone(_, _, acc(_, false, false, why(A:Answer))) => undecided(A)
  rule andDone(_, _, acc(Th, false, false, noWhy)) => matched(Th)

  syntax KorePattern  ::= subst(Map, KorePattern)    [function, total, symbol(subst)]
  syntax KorePatterns ::= substAll(Map, KorePatterns) [function, total, symbol(substAll)]
  rule subst(Th, `kore'ElemVar`(X:KoreId, S:KoreSort)) => {Th:Map [ `kore'ElemVar`(X, S) ]}:>KorePattern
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
  //   - otherwise the successors of T are the right sides, at their valuations and evaluated
  //     (section 7: an application of a function symbol has the value the equation axioms state,
  //     innermost first, kk:t10-fn-innermost), of the rules of that number (each a successor, t02
  //     (1)), each of which must denote one element, as T must: every element of T has a successor
  //     in the one element of the result (the result restriction (3) keeps the instance, its \ceil
  //     holding), and by the closure no other. A right side whose value is empty gives no
  //     successor there (the result restriction). Where one rule of that number gives a value, App'
  //     of kk:t03-applied-rule-blocks's two readings holds at T alike (stepEv); where none does,
  //     t03's point is met (section 8). A result with no value through a function's equations is
  //     empty through its right side, not through an ensures: slice 1 reads no rule ensures.
  // Each term the step reaches is of the start's sort, since a rule's two sides are of its sort.

  syntax Least ::= "noLeast" [symbol(noLeast)]
                 | least(Int) [symbol(least)]
  syntax Res ::= res(Int, Match, KorePattern) [symbol(res)]   // a rule's number, verdict, right side

  syntax List ::= results(Ctx, Map, List, KorePattern) [function, total, symbol(results)]
  rule results(_, _, .List, _) => .List
  rule results(Cx, Sg, ListItem(rl(I, L:KorePattern, R:KorePattern)) Rs, T:KorePattern)
    => ListItem(reqRes(I, lhsReq(L), match(cxFa(Cx), lhsTerm(L), T), R)) results(Cx, Sg, Rs, T)
  rule results(Cx, Sg, ListItem(_) Rs, T:KorePattern) => results(Cx, Sg, Rs, T) [owise]

  // A rule's requires at T (KDREQ; section 2, lhsReq), judged where the term part matches, at the
  // match's valuation Th, as a premise is (jdg, section 7): evaluated with no application around it,
  // as a right side is, so that the hooks and \dv read there are read in it. kk:t01-rule-applies
  // [ruling]: the rule applies to T where its left side matches T and its requires, under the
  // match, evaluates to true; where it evaluates to anything else, false or no value, the rule does
  // not apply, gives no step, and the rules of a larger number are tried as where its left side does
  // not match.
  //
  // Judged in number order, and only as far as a number bears (KDREQ2). A rule of a larger number
  // is tried only where no rule of a smaller number applies (t01 [ruling] and reason (1), "only
  // tried after the first rule has been shown not to apply"; in the axioms, its instance is guarded
  // by \not of the smaller rules' left sides, requires included, t01 [ruling.kore]). So where a
  // number below a rule's has a rule that applies, the larger rule states nothing at T, whatever its
  // requires denotes, and the requires bears on no consequence: it is not judged. Its evaluation may
  // not end (kk:c46-prio-nonterm-requires: a requires loop(X) whose equations never end, beside a
  // smaller rule that applies), so judging it at all is no harmless extra work. The matches are
  // made first, for every rule (a match ends); a matched rule with a requires is pend(I, Q, Th, R),
  // not judged yet. judgeReqs then takes the least number N that has a pend:
  //   - where a number below N has a matched rule (one that applies) or a verdict that leaves the
  //     answer open (undecided, resStop), N does not bear: the pends stay unjudged (settledBelow).
  //     An open verdict at J < N bears whatever N's rules give, since no number below J applies;
  //   - otherwise every pend of number N is judged (all the rules of the least applying number give
  //     successors), and the walk goes on to the next number.
  // A pend left is no verdict: leastMatched, relevantWhy, reqStopsAt, stepEv and dropAt pass over
  // it. The search's least number is the lesser of the least matched and the least pend
  // (leastBound), so an open verdict below a pend is read at a number no larger than the pend's.
  // A judged requires gives:
  //   - jHolds: the rule's verdict is the match's (rule t01-requires-holds);
  //   - jFails: no element of T is in the left side at any valuation the match leaves, which is
  //     apart, the verdict of a left side that does not match (rule t01-requires-not-true). A
  //     requires with no value fails here: \equals(e, true) with e empty compares the empty set with
  //     {true} (sameSets, section 7; t01 (3)), so it is not true, as t01 rules;
  //   - jStop(evStop(A)): which holds rests on what A stands for; the verdict is undecided(A), as a
  //     match's that rests on a missing fact;
  //   - jStop(E), E another answer that is no value (a parameter to fork on, no model): resStop(I, E),
  //     which the search reads where the rule's number bears (judged, below): a fork there, as at a
  //     right side (stepAt), or the run's end.
  // A verdict that is not matched is the match's: where the left side is apart from T the requires
  // states nothing, and where the match is undecided no valuation is known to judge it at.
  syntax Res ::= resStop(Int, EvRes) [symbol(resStop)]   // a rule's number, the requires' answer that is no value
               | pend(Int, KorePattern, Map, KorePattern) [symbol(pend)]   // a rule's number, its requires, the match's valuation, its right side: not judged yet
  syntax Res ::= reqRes(Int, Req, Match, KorePattern)    [function, total, symbol(reqRes)]
               | reqBy(Int, Map, Jd, KorePattern)         [function, total, symbol(reqBy)]
               | reqStopBy(Int, EvRes, KorePattern)       [function, total, symbol(reqStopBy)]
  rule [t01-requires-pending]: reqRes(I, req(Q:KorePattern), matched(Th), R:KorePattern) => pend(I, Q, Th, R)
  rule reqRes(I, _, M, R:KorePattern) => res(I, M, R) [owise]

  syntax List ::= judgeReqs(Ctx, Map, List)       [function, total, symbol(judgeReqs)]
                | judgeNext(Ctx, Map, List, Least) [function, total, symbol(judgeNext)]
                | judgeAt(Ctx, Map, List, Int)     [function, total, symbol(judgeAt)]
  rule judgeReqs(Cx, Sg, Rs) => judgeNext(Cx, Sg, Rs, leastPend(Rs, noLeast))
  rule judgeNext(_, _, Rs, noLeast) => Rs
  rule judgeNext(Cx, Sg, Rs, least(N)) => judgeReqs(Cx, Sg, judgeAt(Cx, Sg, Rs, N)) requires notBool settledBelow(Rs, N)
  rule [t01-requires-larger-unjudged]: judgeNext(_, _, Rs, least(N)) => Rs requires settledBelow(Rs, N)
  rule judgeAt(_, _, .List, _) => .List
  rule [t01-requires-judged]: judgeAt(Cx, Sg, ListItem(pend(I, Q:KorePattern, Th, R:KorePattern)) Rs, N) => ListItem(reqBy(I, Th, jdg(Cx, Sg, .List, Th, Q), R)) judgeAt(Cx, Sg, Rs, N)
    requires I ==Int N
  rule judgeAt(Cx, Sg, ListItem(E) Rs, N) => ListItem(E) judgeAt(Cx, Sg, Rs, N) [owise]
  // A verdict below N that applies or leaves the answer open.
  syntax Bool ::= settledBelow(List, Int) [function, total, symbol(settledBelow)]
  rule settledBelow(.List, _) => false
  rule settledBelow(ListItem(res(J, matched(_), _)) _, N) => true requires numLess(J, N)
  rule settledBelow(ListItem(res(J, undecided(_), _)) _, N) => true requires numLess(J, N)
  rule settledBelow(ListItem(resStop(J, _)) _, N) => true requires numLess(J, N)
  rule settledBelow(ListItem(_) Rs, N) => settledBelow(Rs, N) [owise]
  syntax Least ::= leastPend(List, Least)    [function, total, symbol(leastPend)]
                 | leastBound(List)          [function, total, symbol(leastBound)]
                 | leastOfTwo(Least, Least)  [function, total, symbol(leastOfTwo)]
  rule leastPend(.List, Lo) => Lo
  rule leastPend(ListItem(pend(I, _, _, _)) Rs, noLeast) => leastPend(Rs, least(I))
  rule leastPend(ListItem(pend(I, _, _, _)) Rs, least(J)) => leastPend(Rs, least(I)) requires numLess(I, J)
  rule leastPend(ListItem(_) Rs, Lo) => leastPend(Rs, Lo) [owise]
  rule leastBound(Rs) => leastOfTwo(leastMatched(Rs, noLeast), leastPend(Rs, noLeast))
  rule leastOfTwo(noLeast, Lo) => Lo
  rule leastOfTwo(least(I), noLeast) => least(I)
  rule leastOfTwo(least(I), least(J)) => least(lesser(I, J))
  rule [t01-requires-holds]: reqBy(I, Th, jHolds, R:KorePattern) => res(I, matched(Th), R)
  rule [t01-requires-not-true]: reqBy(I, _, jFails, R:KorePattern) => res(I, apart, R)
  rule reqBy(I, _, jStop(E), R:KorePattern) => reqStopBy(I, E, R)
  rule reqStopBy(I, evStop(A:Answer), R:KorePattern) => res(I, undecided(A), R)
  rule reqStopBy(I, E, _) => resStop(I, E) [owise]

  // The requires' answers that are no value, of the rules whose number bears at the least number
  // Lo (relevantAt, as relevantWhy reads the undecided verdicts), combined as commuting operands'
  // (worseEv, section 7); vals(.List) where there is none.
  syntax EvRes ::= reqStopsAt(List, Least) [function, total, symbol(reqStopsAt)]
                 | whyEv(Why)              [function, total, symbol(whyEv)]
  rule reqStopsAt(.List, _) => vals(.List)
  rule reqStopsAt(ListItem(resStop(I, E)) Rs, Lo) => worseEv(E, reqStopsAt(Rs, Lo)) requires relevantAt(I, Lo)
  rule reqStopsAt(ListItem(_) Rs, Lo) => reqStopsAt(Rs, Lo) [owise]
  rule whyEv(noWhy) => vals(.List)
  rule whyEv(why(A:Answer)) => evStop(A)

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

  // The results of the rules of the least number I that match T: each right side at its valuation,
  // evaluated (section 7). Each gives one element, none, or no value answer:
  //   succs(Us): every right side that has a value has one element, and Us holds them, in the
  //     order of the rules; a right side with none adds nothing. Where one rule of number I gives a
  //     value, the rules of I that give none change nothing under either of
  //     kk:t03-applied-rule-blocks's readings: under applied-blocks they apply and add no
  //     successor, under undefined-rhs-does-not-block they do not apply, and the number I still
  //     has an applying rule, so no larger rule is tried under either;
  //   stepEmpty: no rule of number I gives a value, t03's point (section 8);
  //   stepStop(E): a right side with no value answer E, or several values (unsupported), the
  //     worse of them (worseEv).
  syntax StepEv ::= succs(List)     [symbol(succs)]
                  | "stepEmpty"     [symbol(stepEmpty)]
                  | stepStop(EvRes) [symbol(stepStop)]
  syntax StepEv ::= stepEv(Ctx, Map, List, Int)  [function, total, symbol(stepEv)]
                  | stepAdd(StepEv, EvRes)        [function, total, symbol(stepAdd)]
  rule stepEv(_, _, .List, _) => stepEmpty
  rule stepEv(Cx, Sg, ListItem(res(J, matched(Th), R:KorePattern)) Rs, I)
    => stepAdd(stepEv(Cx, Sg, Rs, I), ev(Cx, Sg, .List, Th, R))
    requires J ==Int I
  rule stepEv(Cx, Sg, ListItem(_) Rs, I) => stepEv(Cx, Sg, Rs, I) [owise]
  rule stepAdd(stepStop(E1), E2) => stepStop(worseEv(E2, E1)) requires notBool isValue(E2)
  rule stepAdd(stepStop(E1), E2) => stepStop(E1) requires isValue(E2)
  rule stepAdd(stepEmpty, E) => stepStop(E) requires notBool isValue(E)
  rule stepAdd(succs(_), E) => stepStop(E) requires notBool isValue(E)
  rule stepAdd(stepEmpty, vals(.List)) => stepEmpty
  rule stepAdd(stepEmpty, vals(ListItem(V:KorePattern))) => succs(ListItem(V))
  rule stepAdd(succs(Us), vals(.List)) => succs(Us)
  rule stepAdd(succs(Us), vals(ListItem(V:KorePattern))) => succs(ListItem(V) Us)
  rule stepAdd(S, vals(ListItem(_) ListItem(_) _)) => stepStop(evStop(unsupported(ticketEqS1()))) requires notBool isStepStop(S)
  syntax Bool ::= isStepStop(StepEv) [function, total, symbol(isStepStop)]
  rule isStepStop(stepStop(_)) => true
  rule isStepStop(_) => false [owise]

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
  rule whyAnswer(noWhy) => unsupported(ticketUnbuilt())

  // A run's end, before it is an answer (endAnswer): the finals reached, as a Set and as a List in
  // the order they were reached (the List serves the end's canonical form, endInOrder, section 13,
  // so that no rule matches the Set); no model, by no entry yet (noModelEnd) or by a settled entry
  // (noModelEndAt); or another answer.
  syntax RunEnd ::= finalsEnd(Set, List)  [symbol(finalsEnd)]
                  | "noModelEnd"          [symbol(noModelEnd)]
                  | noModelEndAt(String)  [symbol(noModelEndAt)]
                  | stopEnd(Answer)       [symbol(stopEnd)]
  syntax RunEnd ::= endOfEv(EvRes) [function, total, symbol(endOfEv)]
  rule endOfEv(evStop(A:Answer)) => stopEnd(A)
  rule endOfEv(evNoModel) => noModelEnd
  rule endOfEv(evNoModelAt(Id)) => noModelEndAt(Id)
  rule endOfEv(_) => stopEnd(unsupported(ticketEqS1())) [owise]   // several values where one is due
  syntax Answer ::= endAnswer(RunEnd) [function, total, symbol(endAnswer)]
                  | outAnswer(Answer) [function, total, symbol(outAnswer)]
  rule endAnswer(finalsEnd(Fs, _)) => done(Fs)
  rule endAnswer(noModelEnd) => noModelAnswer()
  rule endAnswer(noModelEndAt(Id)) => nomodel(Id)
  rule endAnswer(stopEnd(A:Answer)) => outAnswer(A)
  // A named silence, met at a point without a fork, gives only a lower bound on the open set: its
  // readings were not run to their ends, and under one of them another entry could bear. So it is
  // no open answer (k-rust-a8 with KCore, open-set completeness): partialAnswer (section 6).
  rule outAnswer(openAt(_)) => partialAnswer()
  rule outAnswer(A) => A [owise]

  syntax KItem ::= "stepFrom"                                        [symbol(stepFrom)]
                 | sortChecked(SortOf, KorePattern)                  [symbol(sortChecked)]
                 | groundChecked(Bool, KoreSort, KorePattern)        [symbol(groundChecked)]
                 | prepared(Prep, Ctx, KorePattern)                  [symbol(prepared)]
                 | begin(Ctx, List, Map, KorePattern)                [symbol(begin)]     // context, rules, readings, the start
                 | begun(Ctx, List, Map, KorePattern, EvRes)         [symbol(begun)]
                 | explore(Ctx, List, Map, List, Set, Set, List)     [symbol(explore)]   // context, rules, readings, to visit, seen, finals (Set, List)
                 | judging(Ctx, List, Map, KorePattern, List, List, Set, Set, List)       [symbol(judging)]
                 | judged(Ctx, List, Map, KorePattern, List, Least, List, Set, Set, List) [symbol(judged)]
                 | stepAt(Ctx, List, Map, KorePattern, List, Int, StepEv, List, Set, Set, List) [symbol(stepAt)]
                 | stepped(Ctx, List, Map, KorePattern, List, List, Set, Set, List)       [symbol(stepped)]
                 | ended(RunEnd)                                     [symbol(ended)]
                 | fork(Param, List, KItem)                          [symbol(fork)]      // the parameter, its readings, the state each runs from
                 | branch(Param, List, KItem, List)                  [symbol(branch)]    // .., the readings left, the state, the ends of those run

  // The start: a pattern of the theory, its sort S read as any pattern's. A start no condition of
  // validity admits is a pattern of no theory; no entry rules what a step from it is
  // (KK-WAVE0-L2). Its constructs are slice 1's, and it is ground; it may apply function symbols
  // (fnTerm), and is evaluated first (begin).
  rule <k> stepFrom => sortChecked(sortOf(names(So, Sy), P), P) </k>
       <start> P:KorePattern </start>
       <sorts> So </sorts>
       <symbols> Sy </symbols>
  rule <k> sortChecked(sorted(S:KoreSort, pass), P:KorePattern) => groundChecked(fnTerm(Sy, At, P, false), S, P) </k>
       <symbols> Sy </symbols>
       <attrs> At </attrs>
  rule <k> sortChecked(sorted(_, partial(T)), _) => .K </k>
       <answer> _ => unsupported(T) </answer>
  rule <k> sortChecked(unsorted(partial(T)), _) => .K </k>
       <answer> _ => unsupported(T) </answer>
  rule <k> sortChecked(_, _) => .K </k>
       <answer> _ => unsupported(ticketUnruled()) </answer>
    [owise]

  rule <k> groundChecked(false, _, P:KorePattern) => .K </k> <symbols> Sy </symbols> <attrs> At </attrs>
       <answer> _ => unsupported(gateTicket(rhsGate(Sy, At, P, false))) </answer>
  // A theory the unit law leaves no model (section 3, "no model under the unit law") has no end
  // in a model: nomodel, before the rules of S are read (prepare) and before the start is. The check
  // reads the facts, which come from <stated> and the attributes alone, never from <rules>; a rule
  // more or less, or one read or not, adds a sentence to the theory or leaves one out of what is
  // read, and a sentence added gives no model to a theory that has none. So no exit of prepare (an
  // open point of t02's conventions at S, a rule this definition does not read) stands before it:
  // a theory with no model answers nomodel whatever its rules (NOMODEL, k-rust-a8's ruling (3),
  // 2026-11-28; before it prepare ran first, and a t409 rule pair at S answered open(t409) at a theory
  // with no model). Dispatch by rule.
  // The context also holds the closed subsort relation and the symbols an overload attribute names,
  // read from the attributes of every axiom of the scope, rules among them (section 18); the check
  // reads neither.
  rule <k> groundChecked(true, S:KoreSort, P:KorePattern) => modelOf(convCtx(ctxOf(St, At, Sy), St Hs), S, P) </k>
       <symbols> Sy </symbols>
       <attrs> At </attrs>
       <stated> St </stated>
       <rules> Hs </rules>
  syntax KItem ::= modelOf(Ctx, KoreSort, KorePattern)       [symbol(modelOf)]
                 | modelBy(Bool, Ctx, KoreSort, KorePattern) [symbol(modelBy)]
  rule <k> modelOf(Cx, S:KoreSort, P:KorePattern) => modelBy(unitNoModel(cxFa(Cx)), Cx, S, P) </k>
  rule <k> modelBy(true, _, _, _) => .K </k>
       <answer> _ => nomodel(unitLawEntry()) </answer>
  // Then IOInt's and IOString's either-or sentence (section 18, "the either-or sentence of IOInt and
  // IOString"), which reads the facts alone too: under t770's decided inclusive it leaves every
  // theory a model, and the run goes on.
  rule <k> modelBy(false, Cx, S:KoreSort, P:KorePattern) => ioResultBy(t770NoModel(cxFa(Cx)), Cx, S, P) </k>
  syntax KItem ::= ioResultBy(Bool, Ctx, KoreSort, KorePattern) [symbol(ioResultBy)]
  rule <k> ioResultBy(true, _, _, _) => .K </k>
       <answer> _ => nomodel(t770ClashEntry()) </answer>
  rule <k> ioResultBy(false, Cx, S:KoreSort, P:KorePattern) => prepared(prepare(Sy, At, Hs, S), Cx, P) </k>
       <symbols> Sy </symbols>
       <attrs> At </attrs>
       <rules> Hs </rules>

  rule <k> prepared(stopWith(A:Answer), _, _) => .K </k>
       <answer> _ => A </answer>
  rule <k> prepared(ready(Rs), Cx, P:KorePattern) => begin(Cx, Rs, readingsMap(H), P) ... </k>
       <readings> H:KorePattern </readings>
  // t409 at a rule site (prepareAt, ruleOrders): the whole run once per class of the t409 rule's
  // number, each from the start, in order; the classes' ends, each in the canonical form as a
  // fork's are (endsInOrder), combined by orderEnds.
  rule <k> prepared(orders(ListItem(Pr:Prep) Os), Cx, P:KorePattern) => prepared(Pr, Cx, P) ~> ordersRun(Os, Cx, P, .List) ... </k>
  rule <k> ended(E:RunEnd) ~> ordersRun(ListItem(Pr:Prep) Os, Cx, P:KorePattern, Es) => prepared(Pr, Cx, P) ~> ordersRun(Os, Cx, P, Es ListItem(E)) ... </k>
  rule <k> ended(F:RunEnd) ~> ordersRun(.List, Cx, _, Fs) => ended(orderEnds(cxFa(Cx), endsInOrder(Sy, At, Fs ListItem(F)))) ... </k>
       <symbols> Sy </symbols> <attrs> At </attrs>
  syntax KItem ::= ordersRun(List, Ctx, KorePattern, List) [symbol(ordersRun)]   // the classes left, the context, the start, the ends so far

  // The classes' ends combined: the classes are interpretations of one reading, unstated, as at an
  // equation (rule [t409-unstated-ends]), never the readings of an open point.
  //   - A class whose run reaches no model makes the end no model (k-rust-a8, RULESITE review). The
  //     priority classes differ only in the priority encoding of the rewrite axioms (ruleListAt
  //     changes only the t409 rule's number; every run reads the same cells). A no-model comes from
  //     the facts kore.k's no-model checks read, <stated> and the attributes, meaning equations and
  //     attribute facts, and those are identical in every class: a rule's number restricts no
  //     equation (kk:t12-eq-priority-owise [ruling.kore]: only f's own equations restrict). So
  //     reaching a no-model in one class shows the shared theory has none, and nomodel is the end,
  //     kept by the NOMODEL rule over the classes that reached it (keptEnd), whatever the other
  //     classes end in: their ends are stated under the hypothesis that the theory has a model
  //     (../SCHEMA.md 2.3, nomodel). This differs from the equation case, where the class does
  //     change the equations (rule [t409-unstated-ends]). Control: c188-t409-rule-nomodel-one-class.
  //   - Otherwise a class that ends in no end gives its ticket: the request's answer rests on that
  //     class's run, which has none (stopsOf, below).
  //   - Otherwise every class ends in finals: where all are the same (allSame), that end; where two
  //     differ, each interpretation has its own end and none is the same in every model, so the
  //     request has no answer under the decided reading: refused, naming
  //     kk:t409-priority-not-numeral (k-rust-a8's ruling, KDRULESITE; ../SCHEMA.md 2.3, refused).
  //     Where the comparison is not told, ticketEndsUndecided's ticket: neither the end nor the
  //     refusal is shown.
  syntax RunEnd ::= orderEnds(Facts, List)          [function, total, symbol(orderEnds)]
                  | orderEndsBy(Facts, List, List)  [function, total, symbol(orderEndsBy)]
                  | orderBy(List, Cmp)              [function, total, symbol(orderBy)]
  syntax List ::= noModelsOf(List) [function, total, symbol(noModelsOf)]
  rule noModelsOf(.List) => .List
  rule noModelsOf(ListItem(E:RunEnd) L) => #if isNoModelEnd(E) #then ListItem(E) noModelsOf(L) #else noModelsOf(L) #fi
  rule noModelsOf(ListItem(_) L) => noModelsOf(L) [owise]
  // The classes that end in no end (stopEnd), their stops combined as worseEv combines two
  // operands' (section 7), which is the same whatever the order of the classes: an unsupported
  // class's ticket, the lesser of two; otherwise open points' union. The answer: the ticket where
  // a class rests on a construct this definition does not read; where a class's run stops at a
  // named silence, its finals are only a lower bound on the open set, and so is the request's,
  // partialAnswer. Another stop is not told (ticketEndsUndecided); vals(.List), no stop, is a
  // totality guard, since stopsOf is read only where anyStopEnd holds.
  syntax Bool ::= anyStopEnd(List) [function, total, symbol(anyStopEnd)]
  syntax EvRes ::= stopsOf(List)   [function, total, symbol(stopsOf)]
  syntax Answer ::= stopAnswerOf(EvRes) [function, total, symbol(stopAnswerOf)]
  rule anyStopEnd(.List) => false
  rule anyStopEnd(ListItem(stopEnd(_)) _) => true
  rule anyStopEnd(ListItem(_) L) => anyStopEnd(L) [owise]
  rule stopsOf(.List) => vals(.List)
  rule stopsOf(ListItem(stopEnd(A:Answer)) L) => worseEv(evStop(A), stopsOf(L))
  rule stopsOf(ListItem(_) L) => stopsOf(L) [owise]
  rule stopAnswerOf(evStop(unsupported(T))) => unsupported(T)
  rule stopAnswerOf(evStop(openAt(_))) => partialAnswer()
  rule stopAnswerOf(_) => unsupported(ticketEndsUndecided()) [owise]
  rule orderEnds(Fa, Es) => orderEndsBy(Fa, Es, noModelsOf(Es))
  rule orderEndsBy(_, _, ListItem(E:RunEnd) L) => keptEnd(E, L)
  rule orderEndsBy(_, Es, .List) => stopEnd(stopAnswerOf(stopsOf(Es))) requires anyStopEnd(Es)
  rule orderEndsBy(Fa, Es, .List) => orderBy(Es, allSame(Fa, Es)) requires notBool anyStopEnd(Es)
  rule orderEndsBy(_, _, _) => stopEnd(unsupported(ticketEndsUndecided())) [owise]
  rule orderBy(ListItem(E:RunEnd) _, cmpSame) => E
  rule orderBy(_, cmpDiffer) => stopEnd(refused(priorityNotNumeral()))
  rule orderBy(_, _) => stopEnd(unsupported(ticketEndsUndecided())) [owise]

  // The classes' ends compared, local to orderEnds: orderEndsBy compares only where no class
  // reaches no model and none ends in no end, so every end compared is finals. Two finals ends are
  // the same where they denote the same set: each final of one is an element of the other's, a
  // final being one element (it was stepped from or reached as one, the step's one-value facts).
  // Two finals are one element where they match, two where they are apart (section 4), and
  // otherwise the comparison is not told. Their sets differ where some final of one is apart from
  // every final of the other and denotes an element (valuesIn), since that element is then in one
  // set and not the other. Three values, since a comparison may be not told (orderBy's [owise]).
  syntax Cmp ::= "cmpSame" [symbol(cmpSame)] | "cmpDiffer" [symbol(cmpDiffer)] | "cmpUndecided" [symbol(cmpUndecided)]
  syntax Cmp ::= allSame(Facts, List)                  [function, total, symbol(allSame)]
               | allSameAs(Facts, RunEnd, List)        [function, total, symbol(allSameAs)]
               | finalsCmp(Facts, RunEnd, RunEnd)      [function, total, symbol(finalsCmp)]
               | covers(Facts, List, List)             [function, total, symbol(covers)]
               | elemIn(Facts, KorePattern, List, Cmp) [function, total, symbol(elemIn)]
               | elemAt(Facts, KorePattern, List, Cmp, Match) [function, total, symbol(elemAt)]
               | cmpAnd(Cmp, Cmp)                      [function, total, symbol(cmpAnd)]
  // The conjunction of comparisons: all the same where each is; different where one is, whatever
  // the others (one difference shows the ends are not all the same); otherwise not told.
  rule cmpAnd(cmpDiffer, _) => cmpDiffer
  rule cmpAnd(C, cmpDiffer) => cmpDiffer requires C =/=K cmpDiffer
  rule cmpAnd(cmpSame, C) => C requires C =/=K cmpDiffer
  rule cmpAnd(cmpUndecided, C) => cmpUndecided requires C =/=K cmpDiffer
  // All the ends the same: each the same as the first (sameness of what ends denote is an
  // equivalence). allSame at .List and the [owise] rules are totality guards: orderEnds passes
  // endsInOrder's List of one RunEnd per class, at least one.
  rule allSame(_, .List) => cmpSame
  rule allSame(Fa, ListItem(E:RunEnd) L) => allSameAs(Fa, E, L)
  rule allSame(_, _) => cmpUndecided [owise]
  rule allSameAs(_, _, .List) => cmpSame
  rule allSameAs(Fa, E, ListItem(E2:RunEnd) L) => cmpAnd(finalsCmp(Fa, E, E2), allSameAs(Fa, E, L))
  rule allSameAs(_, _, _) => cmpUndecided [owise]
  // Two finals ends: the same set where each covers the other. An end of another kind is a
  // totality guard (orderEndsBy compares finals alone, above).
  rule finalsCmp(Fa, finalsEnd(_, L1), finalsEnd(_, L2)) => cmpAnd(covers(Fa, L1, L2), covers(Fa, L2, L1))
  rule finalsCmp(_, _, _) => cmpUndecided [owise]
  rule covers(_, .List, _) => cmpSame
  rule covers(Fa, ListItem(X:KorePattern) L1, L2) => cmpAnd(elemIn(Fa, X, L2, cmpDiffer), covers(Fa, L1, L2))
  rule covers(_, _, _) => cmpUndecided [owise]
  // elemIn(Fa, X, L, C): X matches some element of L (cmpSame); C, cmpDiffer while every element
  // so far is apart from X, cmpUndecided once one is not told. Apart from all, X differs only if
  // it denotes an element (valuesIn).
  rule elemIn(Fa, X:KorePattern, .List, cmpDiffer) => #if valuesIn(Fa, X) ==K noWhy #then cmpDiffer #else cmpUndecided #fi
  rule elemIn(_, _, .List, C) => C requires C =/=K cmpDiffer
  rule elemIn(Fa, X:KorePattern, ListItem(Y:KorePattern) L, C) => elemAt(Fa, X, L, C, match(Fa, X, Y))
  rule elemIn(_, _, _, _) => cmpUndecided [owise]
  rule elemAt(_, _, _, _, matched(_)) => cmpSame
  rule elemAt(Fa, X:KorePattern, L, C, apart) => elemIn(Fa, X, L, C)
  rule elemAt(Fa, X:KorePattern, L, _, undecided(_)) => elemIn(Fa, X, L, cmpUndecided)

  // The start is evaluated (kk:t10-fn-innermost); one element is where the search starts. A start
  // that denotes nothing has no element, so no configuration is reached from it and the finals are
  // none (kk:t07-undefined-initial-term).
  rule <k> begin(Cx, Rs, Sg, P:KorePattern) => begun(Cx, Rs, Sg, P, ev(Cx, Sg, .List, .Map, P)) ... </k>
  rule <k> begun(Cx, Rs, Sg, _, vals(ListItem(V:KorePattern))) => explore(Cx, Rs, Sg, ListItem(V), SetItem(V), .Set, .List) ... </k>
  rule <k> begun(_, _, _, _, vals(.List)) => ended(finalsEnd(.Set, .List)) ... </k>
  rule <k> begun(_, _, _, _, E) => ended(endOfEv(E)) ... </k>
    requires (notBool isValue(E) andBool notBool isNeeds(E)) orBool sizeOfVals(E) >=Int 2
  rule <k> begun(Cx, Rs, Sg, P:KorePattern, evNeeds(Pm, Rds)) => fork(Pm, Rds, begin(Cx, Rs, Sg, P)) ... </k>

  rule <k> explore(_, _, _, .List, _, Fs, FL) => ended(finalsEnd(Fs, FL)) ... </k>
  rule <k> explore(Cx, Rs, Sg, ListItem(T:KorePattern) Q, Seen, Fs, FL)
        => judging(Cx, Rs, Sg, T, judgeReqs(Cx, Sg, residResults(Cx, Sg, Rs, T)), Q, Seen, Fs, FL) ... </k>
  // The verdicts, the requires judged as far as a number bears (judgeReqs, above), once; then the
  // least number they bound (leastBound).
  rule <k> judging(Cx, Rs, Sg, T:KorePattern, Res, Q, Seen, Fs, FL) => judged(Cx, Rs, Sg, T, Res, leastBound(Res), Q, Seen, Fs, FL) ... </k>

  // The verdicts at a residual the readings mark as defined (residual, section 7; resDefined(Ls),
  // made where the classes of kk:t409-priority-not-numeral's number disagree, rule
  // [t409-unstated-ends]): in each model the residual T denotes one of the values Ls, the value of
  // the class that model interprets. So a left side apart from every value of Ls has no element of
  // T in any model, and is apart from T; where the match against T is undecided and not every
  // value of Ls is apart, the verdict stays undecided, the gap (the end would be conditioned on
  // which value T is). Only a configuration that is itself the residual is read so: a residual
  // inside a configuration's argument is the matcher's gap as before. A residual of unknown
  // definedness ([t13-rest]) is read by its head as before.
  // A rule's requires is judged after residMatch, at the valuation of the term part's match, and
  // only where its number bears (reqRes, judgeReqs).
  syntax List ::= residResults(Ctx, Map, List, KorePattern)    [function, total, symbol(residResults)]
                | residResultsBy(Ctx, Map, KItem, List, KorePattern) [function, total, symbol(residResultsBy)]
  rule residResults(Cx, Sg, Rs, T:KorePattern) => residResultsBy(Cx, Sg, Sg[pResid(T)] orDefault resUnknown, Rs, T)
    requires pResid(T) in_keys(Sg)
  rule residResults(Cx, Sg, Rs, T:KorePattern) => results(Cx, Sg, Rs, T) [owise]
  rule residResultsBy(_, _, _, .List, _) => .List
  rule residResultsBy(Cx, Sg, D, ListItem(rl(I, L:KorePattern, R:KorePattern)) Rs, T:KorePattern)
    => ListItem(reqRes(I, lhsReq(L), residMatch(cxFa(Cx), lhsTerm(L), D, match(cxFa(Cx), lhsTerm(L), T)), R)) residResultsBy(Cx, Sg, D, Rs, T)
  rule residResultsBy(Cx, Sg, D, ListItem(_) Rs, T:KorePattern) => residResultsBy(Cx, Sg, D, Rs, T) [owise]
  syntax Match ::= residMatch(Facts, KorePattern, KItem, Match) [function, total, symbol(residMatch)]
                 | residApart(Bool, Match)                       [function, total, symbol(residApart)]
  syntax Bool  ::= apartAll(Facts, KorePattern, List)            [function, total, symbol(apartAll)]
  rule residMatch(Fa, L:KorePattern, resDefined(Ls), undecided(A:Answer)) => residApart(apartAll(Fa, L, Ls), undecided(A))
    requires Ls =/=K .List
  rule residMatch(_, _, _, M) => M [owise]
  rule residApart(true, _) => apart
  rule residApart(false, M) => M
  rule apartAll(_, _, .List) => true
  rule apartAll(Fa, L:KorePattern, ListItem(V:KorePattern) Ls) => match(Fa, L, V) ==K apart andBool apartAll(Fa, L, Ls)
  rule apartAll(_, _, _) => false [owise]

  rule <k> judged(_, _, _, _, Res, Lo, _, _, _, _) => ended(stopEnd(whyAnswer(relevantWhy(Res, Lo)))) ... </k>
    requires relevantWhy(Res, Lo) =/=K noWhy andBool reqStopsAt(Res,Lo) ==K vals(.List)
  rule <k> judged(Cx, Rs, Sg, T:KorePattern, Res, noLeast, Q, Seen, Fs, FL) => explore(Cx, Rs, Sg, Q, Seen, Fs SetItem(T), FL ListItem(T)) ... </k>
    requires relevantWhy(Res, noLeast) ==K noWhy andBool reqStopsAt(Res,noLeast) ==K vals(.List)
  rule <k> judged(Cx, Rs, Sg, T:KorePattern, Res, least(I), Q, Seen, Fs, FL)
        => stepAt(Cx, Rs, Sg, T, Res, I, stepEv(Cx, Sg, Res, I), Q, Seen, Fs, FL) ... </k>
    requires relevantWhy(Res, least(I)) ==K noWhy andBool reqStopsAt(Res,least(I)) ==K vals(.List)
  // A requires whose answer is no value where its rule's number bears (resStop, reqStopsAt): with the
  // undecided verdicts' answers, combined by worseEv. A parameter to fork on forks there, T explored
  // again under each reading, as a right side's does at stepAt; any other answer ends the run.
  rule <k> judged(Cx, Rs, Sg, T:KorePattern, Res, Lo, Q, Seen, Fs, FL)
        => reqStopped(worseEv(reqStopsAt(Res,Lo), whyEv(relevantWhy(Res, Lo))), explore(Cx, Rs, Sg, ListItem(T) Q, Seen, Fs, FL)) ... </k>
    requires reqStopsAt(Res,Lo) =/=K vals(.List)
  syntax KItem ::= reqStopped(EvRes, KItem) [symbol(reqStopped)]   // the answer, the state a fork runs from
  rule <k> reqStopped(evNeeds(Pm, Rds), St) => fork(Pm, Rds, St) ... </k>
  rule <k> reqStopped(E, _) => ended(endOfEv(E)) ... </k> requires notBool isNeeds(E)

  rule <k> stepAt(Cx, Rs, Sg, T:KorePattern, _, _, succs(Us), Q, Seen, Fs, FL) => stepped(Cx, Rs, Sg, T, Us, Q, Seen, Fs, FL) ... </k>
  rule <k> stepAt(_, _, _, _, _, _, stepStop(E), _, _, _, _) => ended(endOfEv(E)) ... </k>
    requires notBool isNeeds(E)
  rule <k> stepAt(Cx, Rs, Sg, T:KorePattern, _, _, stepStop(evNeeds(Pm, Rds)), Q, Seen, Fs, FL)
        => fork(Pm, Rds, explore(Cx, Rs, Sg, ListItem(T) Q, Seen, Fs, FL)) ... </k>
  // No rule of the least number I gives T a value: kk:t03-applied-rule-blocks's point, whose
  // readings part on whether those rules apply (section 8). A hypothesis of t03 fixes pBlocks
  // (section 14); with none, the reading is the registry's decided default, blocksDefault (below),
  // and no fork is made. Under applied-blocks (true) they apply and give T no successor, and T is
  // no final configuration (kk:t06-final-configuration: a rule applies to it); under
  // undefined-rhs-does-not-block (false) they have been tried and failed, and the rules of the
  // next number that match T are tried (the rules of I dropped), T final where none does.
  rule <k> stepAt(Cx, Rs, Sg, _, _, _, stepEmpty, Q, Seen, Fs, FL) => explore(Cx, Rs, Sg, Q, Seen, Fs, FL) ... </k>
    requires (Sg[pBlocks] orDefault blocksDefault()) ==K true
  rule <k> stepAt(Cx, Rs, Sg, T:KorePattern, Res, I, stepEmpty, Q, Seen, Fs, FL)
        => judging(Cx, Rs, Sg, T, judgeReqs(Cx, Sg, dropAt(Res, I)), Q, Seen, Fs, FL) ... </k>
    requires (Sg[pBlocks] orDefault blocksDefault()) ==K false
  // The decided default (KDEFAULTS, k-rust-a8's ruling (A), 2026-11-27): kk:t03-applied-rule-blocks,
  // parameter rule-blocks-with-undefined-result, reading applied-blocks. Its statement: "Whether a
  // rule applies is decided by its left side and its requires": a rule whose left side matches and
  // whose requires holds applies, whatever its right side denotes, and blocks the rules of larger
  // numbers. So the strict run takes pBlocks true. The alternative undefined-rhs-does-not-block is
  // the mutation t03-undefined-rhs-does-not-block-taken (blocksDefault false); its hypothesis is
  // still read (section 14) and fixes pBlocks false, as applied-blocks's fixes it true.
  syntax Bool ::= blocksDefault() [function, total, symbol(blocksDefault)]
  rule [t03-applied-blocks-default]: blocksDefault() => true
  syntax List ::= dropAt(List, Int) [function, total, symbol(dropAt)]
  rule dropAt(.List, _) => .List
  rule dropAt(ListItem(res(J, _, _)) Rs, I) => dropAt(Rs, I) requires J ==Int I
  rule dropAt(ListItem(R) Rs, I) => ListItem(R) dropAt(Rs, I) [owise]

  rule <k> stepped(Cx, _, Sg, T:KorePattern, Us, _, _, _, _) => ended(stopEnd(whyAnswer(steppedWhy(cxFa(Cx), Sg, T, Us)))) ... </k>
    requires steppedWhy(cxFa(Cx), Sg, T, Us) =/=K noWhy
  rule <k> stepped(Cx, Rs, Sg, T:KorePattern, Us, Q, Seen, Fs, FL) => explore(Cx, Rs, Sg, Q unseen(Us, Seen), Seen |Set listSet(Us), Fs, FL) ... </k>
    requires steppedWhy(cxFa(Cx), Sg, T, Us) ==K noWhy
  // A step from T to the successors Us passes where T and each successor is read so (stepValuesWhy,
  // below) and every successor keeps each residual of unknown definedness T holds (residsKeptWhy).
  // Where such a residual R denotes nothing, T, an application holding it, denotes nothing too
  // (a symbol applied to the empty set gives the empty set), so no state T is reached there and T's
  // successors are the states reached only where R has a value. A successor U holding R denotes
  // nothing exactly where R does, so U is those states in every model. A successor U that does not
  // hold R (a rule c(X) => d whose match binds X to R and whose right side drops X) denotes its
  // states in every model, also where R has none and no state was reached: the end would be
  // conditioned on R's definedness, silentAnswer's until the end writer writes that form. So for
  // go => c(1.0 /Float 0.0), c(X) => d (control c741) the end is {d} where the quotient has a value
  // and, where it has none, {} under t03's applied-blocks (go's rule applies and gives no
  // successor, and go is no final configuration, stepEmpty above) and {go} under
  // undefined-rhs-does-not-block (go's rule failed, no other applies, go is final). Where the
  // residual stays in every successor nothing changes; a defined residual (resDefined) and an
  // unnamed value (hUnnamed, one element by a fact) are not read here. A residual that a right side
  // takes and drops within itself does not reach this point: an equation's argument that is a
  // residual falls to its gap or ticket (apply, termsValuesWhy), an H1 hook's to argTicket, KEQUAL.eq's
  // and .ne's to valuesIn's missing one-value fact (keqArgs), and a collection hook or KEQUAL.ite
  // whose one value does not hold a residual its evaluated arguments hold answers silentAnswer there
  // (keptOf, section 12, which argues each route): no right side holds a value computed from one
  // that drops it.
  syntax Why ::= steppedWhy(Facts, Map, KorePattern, List)  [function, total, symbol(steppedWhy)]
               | residsKeptWhy(List, List)                    [function, total, symbol(residsKeptWhy)]
  syntax List ::= unknownResids(Map, KorePattern)            [function, total, symbol(unknownResids)]
                | unknownResidsAll(Map, KorePatterns)        [function, total, symbol(unknownResidsAll)]
  syntax Bool ::= heldIn(KorePattern, KorePattern)           [function, total, symbol(heldIn)]
                | heldInAll(KorePattern, KorePatterns)       [function, total, symbol(heldInAll)]
                | allHeldIn(List, KorePattern)               [function, total, symbol(allHeldIn)]
  rule steppedWhy(Fa, Sg, T:KorePattern, Us) => worse(stepValuesWhy(Fa, Sg, ListItem(T) Us), residsKeptWhy(unknownResids(Sg, T), Us))
  rule residsKeptWhy(.List, _) => noWhy
  rule residsKeptWhy(Ds, .List) => noWhy requires Ds =/=K .List
  rule residsKeptWhy(Ds, ListItem(U:KorePattern) Us) => #if allHeldIn(Ds, U) #then residsKeptWhy(Ds, Us) #else why(silentAnswer()) #fi
    requires Ds =/=K .List
  rule residsKeptWhy(Ds, ListItem(_) Us) => residsKeptWhy(Ds, Us) [owise]
  // The residuals of unknown definedness T holds, walked as stepValuesIn walks it: a marked
  // application is read by its mark and not entered; another application by its arguments.
  rule unknownResids(Sg, P:KorePattern) => #if (Sg[pResid(P)] orDefault resUnknown) ==K resUnknown #then ListItem(P) #else .List #fi
    requires pResid(P) in_keys(Sg)
  rule unknownResids(Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => unknownResidsAll(Sg, Ps)
    requires notBool pResid(`kore'App`(F, Ss, Ps)) in_keys(Sg)
  rule unknownResids(_, _) => .List [owise]
  rule unknownResidsAll(_, .KorePatterns) => .List
  rule unknownResidsAll(Sg, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => unknownResids(Sg, P) unknownResidsAll(Sg, Ps)
  rule allHeldIn(.List, _) => true
  rule allHeldIn(ListItem(R:KorePattern) Ds, U:KorePattern) => heldIn(R, U) andBool allHeldIn(Ds, U)
  rule allHeldIn(_, _) => false [owise]
  rule heldIn(R:KorePattern, U:KorePattern) => true requires R ==K U
  rule heldIn(R:KorePattern, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => heldInAll(R, Ps)
    requires R =/=K `kore'App`(F, Ss, Ps)
  rule heldIn(_, _) => false [owise]
  rule heldInAll(_, .KorePatterns) => false
  rule heldInAll(R:KorePattern, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => heldIn(R, P) orBool heldInAll(R, Ps)
  // termsValuesWhy, where a residual the readings mark (residual, beside unnamedValue) is read by
  // its definedness instead of a one-value fact of its head, which it does not rest on. Its
  // arguments are values apply checked. A residual of unknown definedness ([t13-rest]) passes
  // under t03's applied-blocks: where it denotes nothing, the successor holding it does too, the
  // rule applies there and gives no successor, so the pattern denotes the successors in every
  // model while it holds the residual (a later step that drops it is residsKeptWhy's, above);
  // under undefined-rhs-does-not-block whether the state is final turns on it, an end
  // conditioned on its definedness, silentAnswer's until the end writer writes that form.
  syntax Why ::= stepValuesWhy(Facts, Map, List)          [function, total, symbol(stepValuesWhy)]
               | stepValuesIn(Facts, Map, KorePattern)    [function, total, symbol(stepValuesIn)]
               | stepValuesInAll(Facts, Map, KorePatterns) [function, total, symbol(stepValuesInAll)]
               | residStepBy(KItem, KItem)                [function, total, symbol(residStepBy)]
  rule stepValuesWhy(_, _, .List) => noWhy
  rule stepValuesWhy(Fa, Sg, ListItem(T:KorePattern) Ts) => worse(stepValuesIn(Fa, Sg, T), stepValuesWhy(Fa, Sg, Ts))
  rule stepValuesWhy(Fa, Sg, ListItem(_) Ts) => stepValuesWhy(Fa, Sg, Ts) [owise]
  rule stepValuesIn(_, Sg, P:KorePattern) => residStepBy(Sg[pBlocks] orDefault blocksDefault(), Sg[pResid(P)] orDefault resUnknown)
    requires pResid(P) in_keys(Sg)
  rule stepValuesIn(Fa, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => worse(headValueAt(Fa, F, Ss, Ps), stepValuesInAll(Fa, Sg, Ps))
    requires notBool pResid(`kore'App`(F, Ss, Ps)) in_keys(Sg)
  rule stepValuesIn(Fa, _, P:KorePattern) => valuesIn(Fa, P) [owise]
  rule stepValuesInAll(_, _, .KorePatterns) => noWhy
  rule stepValuesInAll(Fa, Sg, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => worse(stepValuesIn(Fa, Sg, P), stepValuesInAll(Fa, Sg, Ps))
  rule residStepBy(true, _) => noWhy
  rule residStepBy(false, resDefined(_)) => noWhy
  rule residStepBy(false, resUnknown) => why(silentAnswer())
  rule residStepBy(_, _) => why(unsupported(ticketUnbuilt())) [owise]

  // A fork (section 8): the state runs to its end under the parameter's reading, and endsOf gives
  // the end. Every fork is of one reading, a mark (evNeeds is made by residual's pResid and by
  // classesLive's pNarrow, section 7, each with one reading), so branch's readings left and the
  // ends before it are always none (.List), and the state it holds is not read again: the rule that
  // ran a second reading was reached by no run and was deleted (KDRESID4). The end is written with
  // each final in the canonical form (endsInOrder, section 13; INTEG-C, a defect a8 confirmed): a
  // collection value stands as its object term in the order it was built (section 12).
  rule <k> fork(Pm, ListItem(R) Rds, St) => withReading(St, Pm, R) ~> branch(Pm, Rds, St, .List) ... </k>
  rule <k> ended(E:RunEnd) ~> branch(Pm, .List, _, Es) => ended(endsOf(Pm, endsInOrder(Sy, At, Es ListItem(E)))) ... </k>
       <symbols> Sy </symbols> <attrs> At </attrs>

  // The run's end is the answer, each final written in the canonical form (section 13, D1).
  rule <k> ended(E:RunEnd) => .K </k> <symbols> Sy </symbols> <attrs> At </attrs>
       <answer> _ => endAnswer(endInOrder(Sy, At, E)) </answer>

  // ================================================================ equations (KORE-K-EQUATIONS)
  //
  // A rule's right side and the start may apply function symbols. The value of such an application
  // is what the text's equation axioms state of it under kk:t12-eq-priority-owise [ruling.kore]'s
  // priority restriction of equations: section 6 reads the equation axioms, section 7 evaluates.

  // The tickets of the equation slice, each produced in one place.
  //   KK-EQ-S1: a construct slice 1 of the equations does not read: \mu, \nu, \forall, \next,
  //     \rewrites, \dv or an application of a hooked symbol in a premise or a value; an \exists
  //     that matching does not determine, or one in a right side (kk:t121-eq-rhs-exists-ml,
  //     kk:t312-eq-exists-unconfined, kk:t313-eq-exists-determined); a set variable, a variable
  //     left unbound, a sort-parametric or hooked function symbol (the hook slices; its equations
  //     are sentences beside the hook, kk:t193-hook-eq-user, ordered by kk:t12-eq-priority-owise,
  //     kk:t341-hook-eq-owise); a function symbol inside an argument pattern; several values where
  //     a term has one; owise{}() in another form, anywhere, or a priority string with an escape
  //     on an equation axiom (unreadNum, section 1).
  //     Also two equation axioms whose numbers are open (kk:t409's form) where both bear in one
  //     run: the entry's readings are stated of one axiom, and it does not rule whether two such
  //     axioms' numbers vary together (as for rules, open point 4). kk:t425's form leaves no
  //     number open since KDEFAULTS (eqDecidedNum, section 6).
  //   KK-EQ-NO-MODEL: the text has no model at the application evaluated, and no entry states it
  //     (noModelAnswer, below).
  //   KK-EQ-CYCLE: an application re-entered at the same arguments while it is evaluated, under a
  //     context (f(a) = s(f(a))) or through a premise. A right side that is exactly an
  //     application being evaluated is no cycle of this kind (kk:t13-fn-no-equation, section 7).
  //   KK-EQ-OFF-FORM: an uncovered application of f where the text holds a sentence applying f
  //     that is no equation axiom, no fact and no equality this definition reads (section 6): it
  //     may constrain f there, and open would claim that the readings alone decide the end
  //     (../SCHEMA.md 2.3).
  //   KK-EQ-SILENT: an unnamed value inspected. At an uncovered application of f whose one-value
  //     fact is written a value exists and the text names none (kk:t14-total-no-equation); the value
  //     is the application itself (unnamedValue), and where nothing inspects it the end holds it.
  //     Where a match reads which element it is (section 4), the end would be conditioned on it
  //     (kk:t423-unstated-fact-conditional-end's kind), and the ticket waits on the ruling of a
  //     conditioned pattern's normal form (../SCHEMA.md 2.3, "The patterns") (silentAnswer). Since
  //     KD-DECIDE4 also kk:t13-fn-no-equation's point under its decided default rest, whose end is
  //     conditioned on the application's definedness and value (rule [t13-rest]).
  //   KK-EQ-TOTAL-ATTR: an uncovered application of f carrying the attribute total{}() with no
  //     one-value fact written, which no entry rules (Q7 of the design note).
  //   KK-EQ-ENDS-UNDECIDED: a totality guard since KDRESID3, reached by no decided input. It was
  //     the ticket of readings whose ends this definition could not compare, and no fork compares
  //     ends now (every fork is of one reading); it stands where a total function has no rule
  //     otherwise: endsOf's [owise] (section 8), classesAt at no class (numReadings gives 0
  //     always), needsOf where anyNeeds held, evOfEnd beside keptEnd of no-model ends.
  //   KK-EQ-OPEN-SET-PARTIAL: only a lower bound on the open set is known: an open point named
  //     where it is met, without a fork (partialAnswer).
  syntax String ::= ticketEqS1()            [function, total, symbol(ticketEqS1)]
                  | ticketNoModel()         [function, total, symbol(ticketNoModel)]
                  | ticketCycle()           [function, total, symbol(ticketCycle)]
                  | ticketOffForm()         [function, total, symbol(ticketOffForm)]
                  | ticketSilent()          [function, total, symbol(ticketSilent)]
                  | ticketTotalAttr()       [function, total, symbol(ticketTotalAttr)]
                  | ticketEndsUndecided()   [function, total, symbol(ticketEndsUndecided)]
                  | ticketOpenPartial()     [function, total, symbol(ticketOpenPartial)]
  rule ticketEqS1()          => "KK-EQ-S1"
  rule ticketNoModel()       => "KK-EQ-NO-MODEL"
  rule ticketCycle()         => "KK-EQ-CYCLE"
  rule ticketOffForm()       => "KK-EQ-OFF-FORM"
  rule ticketSilent()        => "KK-EQ-SILENT"
  rule ticketTotalAttr()     => "KK-EQ-TOTAL-ATTR"
  rule ticketEndsUndecided() => "KK-EQ-ENDS-UNDECIDED"
  rule ticketOpenPartial()   => "KK-EQ-OPEN-SET-PARTIAL"

  // The entries the equation slice names.
  syntax String ::= eqOwiseBeside()      [function, total, symbol(eqOwiseBeside)]
                  | appliedBlocks()      [function, total, symbol(appliedBlocks)]
                  | eqPriorityOwise()    [function, total, symbol(eqPriorityOwise)]
  rule eqOwiseBeside()   => "kk:t425-eq-owise-beside-another-priority"
  rule appliedBlocks()   => "kk:t03-applied-rule-blocks"
  rule eqPriorityOwise() => "kk:t12-eq-priority-owise"

  // The value at a silent point (kk:t14-total-no-equation's shape: no equation states a value,
  // no equality applies, and f's one-value fact is written), produced here alone: the application
  // itself, f at its arguments' values, a term that denotes the one element in every model whatever
  // element that is (NORTH-STAR, the silent point; ../SCHEMA.md 2.3, "A value the text names none
  // of"). It is one element by the fact (valuesIn), so it may stand in a configuration and in a final
  // one. No reading is taken: under every reading of t14 the term denotes that reading's value.
  syntax EvRes ::= unnamedValue(KoreSymbolId, KorePatterns) [function, total, symbol(unnamedValue)]
  rule unnamedValue(F:KoreSymbolId, Vs:KorePatterns) => vals(ListItem(`kore'App`(F, .KoreSorts, Vs)))

  // A residual (k-rust-a8, KDROWS3; ../SCHEMA.md 2.3, "A value the text names none of"): an
  // application the decided default leaves unevaluated, because no value is computed for it, held
  // in the run as the application F(Vs) itself. The pattern F(Vs) denotes, in each model, exactly
  // the application's value there, so it may stand in a configuration and in a final one. Unlike
  // the unnamed value it rests on no one-value fact, so it is marked, with its definedness, in the
  // readings the run is under (pResid, section 8): resUnknown where each interpretation gives none
  // or one element (kk:t13-fn-no-equation's rest, rule [t13-rest], section 7), resDefined(Ls) where
  // every class of a decided default's interpretations gives one element, Ls their values (built
  // for no default yet). The mark is set by a fork of one reading, which runs the state again with
  // it (begun, stepAt); apply then gives the residual itself (section 7). The readers that read it:
  //   - stepped (stepValuesWhy): a successor holding a residual of unknown definedness under t03's
  //     applied-blocks denotes nothing exactly where the residual does, and there the rule applies
  //     and gives no successor, so the pattern is the successors in every model and passes; under
  //     undefined-rhs-does-not-block whether the state is final turns on the residual's definedness,
  //     a conditioned end: silentAnswer. A defined residual passes.
  //   - stepped (residsKeptWhy): a step from a configuration holding a residual of unknown
  //     definedness to a successor that does not hold it (a match binding dropped by the right
  //     side) gives a state reached only where the residual has a value: silentAnswer.
  //   - every other reader reads it as the application of a symbol with no one-value fact, so a
  //     match against a left side whose head is another symbol (unnamedApart), a \ceil and an
  //     \equals of it, and an equation's argument fall to their gap or ticket, never to a value.
  syntax ResDef ::= "resUnknown"      [symbol(resUnknown)]
                  | resDefined(List)  [symbol(resDefined)]
  syntax EvRes ::= residual(KoreSymbolId, KorePatterns, ResDef) [function, total, symbol(residual)]
  rule residual(F:KoreSymbolId, Vs:KorePatterns, D:ResDef) => evNeeds(pResid(`kore'App`(F, .KoreSorts, Vs)), ListItem(D))

  // The answer where the run inspects such a value (match, section 4), produced here alone: the end
  // there would be conditioned on which element it is, and waits on the normal form of a
  // conditioned pattern. Never open: no unsettled entry's readings part it. It is also the answer
  // at kk:t13-fn-no-equation's point under its decided default rest (rule [t13-rest], section 7),
  // where the end is conditioned on whether the application has a value and which; and, since
  // KDROWS3, at kk:t409-priority-not-numeral's point on an equation under its decided default
  // unstated, where the classes of the equation's number end differently (rule
  // [t409-unstated-ends], section 8), the end conditioned on the number each interpretation fixes.
  syntax Answer ::= silentAnswer() [function, total, symbol(silentAnswer)]
  rule silentAnswer() => unsupported(ticketSilent())

  // The answer where kore.k knows only a lower bound on the open set (k-rust-a8 with KCore,
  // open-set completeness, ruling (a)), produced here alone: an open point named at the point it
  // is met, without a fork that runs each reading to its end: kk:t397-functional-attribute-alone and
  // kk:t396-ctor-attribute-alone where a fact is missing, and a fork one of whose readings ends in
  // such a silence (endsOf). No id is put in the set because a reading could not be run or compared.
  // (kk:t13-fn-no-equation at an uncovered application was one until KD-DECIDE4; the registry now
  // decides it, rest, rule [t13-rest].)
  syntax Answer ::= partialAnswer() [function, total, symbol(partialAnswer)]
  rule partialAnswer() => unsupported(ticketOpenPartial())

  // The answer where the text has no model at a point the run reaches: a tie of two apart values
  // (kk:t248-owise-beside-prio200, kk:t210-eq-several-owise), a right side of two apart values
  // (kk:t244-eq-many-valued-no-functional), no value where a one-value fact is written
  // (kk:t190-eq-ens-total), a non-executable equation outside the order beside another value
  // (kk:t214-eq-nonexec-owise's outside-order). Every model of the theory would hold the
  // application's value, and no set is that value, so the theory has none (Q1 of the design note).
  // No settled entry states that end for these, so the answer is the interim ticket, produced here
  // alone. Where a settled entry rules the inconsistency (kk:t12-eq-priority-owise, an equality
  // that is no equation axiom against a restricted equation), the end is nomodel(Id) instead
  // (noModelEndAt).
  syntax Answer ::= noModelAnswer() [function, total, symbol(noModelAnswer)]
  rule noModelAnswer() => unsupported(ticketNoModel())

  // ---------------------------------------------------------------- 6. equation axioms
  //
  // An equation axiom has exactly the form kk:t12-eq-priority-owise [ruling.kore] states, read as
  // written (its 2nd bullet), and nothing else counts:
  //   \implies{R}(P, \equals{S, R}(f{}(T1, ..., Tn), Q))
  // the application of f the first operand of \equals, P any pattern (\top{R}() among them), f a
  // symbol that carries function{}() and no sort parameters, and no simplification attribute on
  // the axiom. A bare \equals(f(..), Q), and an \equals whose first operand is no application of
  // f, bare or under \implies, are no equation axioms of f: neither restricted nor ranked, they
  // are sentences of the theory as written (t12, 3rd bullet), read below as equalities. The kompiled shapes (kk:t11-eq-applies, kk:t15-eq-ensures
  // [ruling.kore]) have each Ti a variable Xi, P a conjunction of the requires and the \in
  // conjuncts \in(Xi, Ti'), and Q \and(RHS, Ens) with Ens \top or \equals(e, \dv true); a
  // hand-written text may write a constructor term as Ti' (kk:t425-eq-owise-beside-another-priority,
  // kk:t426-eq-owise-beside-numbered-sibling). P, Ti and Q are read in the forms of section 7.
  // A simplification axiom is a claim and no sentence of the theory (kk:t217-simp-ens,
  // kk:t216-simp-owise; kk:t12-eq-priority-owise [ruling.kore], 6th bullet): it is never evaluated
  // and never competes. It stays stated, which factsOf already skips, and it is left out here,
  // before its marks are read: marksOf reads simplification as unreadNum (section 1), so a number
  // taken of a claim would make the function's every application unsupported.
  // The equation axioms stay in <stated>; factsOf reads none of them as a fact (factOf, [owise]).
  // eqn(I, f, T1..Tn, P, Q, As): I the axiom's place among the stated axioms, which names it.

  syntax EqAx ::= eqn(Int, KoreSymbolId, KorePatterns, KorePattern, KorePattern, List) [symbol(eqn)]
  syntax Map  ::= eqsOf(List, Int, Map, Map) [function, total, symbol(eqsOf)]   // stated, the next place, attributes, f |-> its eqn List
  syntax List ::= eqsAt(Map, KoreSymbolId)   [function, total, symbol(eqsAt)]
  rule eqsAt(E, F:KoreSymbolId) => {E:Map [ F ]}:>List requires F in_keys(E)
  rule eqsAt(E, F:KoreSymbolId) => .List requires notBool F in_keys(E)
  rule eqsOf(.List, _, _, E) => E
  rule eqsOf(ListItem(stated(_, \implies { _:KoreSort } ( P:KorePattern ,
                 \equals { _:KoreSort , _:KoreSort } ( `kore'App`(F:KoreSymbolId, .KoreSorts, Ts:KorePatterns) , Q:KorePattern ) ), As)) L, I, At, E)
    => eqsOf(L, I +Int 1, At, E:Map [ F <- eqsAt(E, F) ListItem(eqn(I, F, Ts, P, Q, As)) ])
    requires symHasNamed(At, F, #token("function", "KoreId"))
             andBool notBool hasNamed(As, #token("simplification", "KoreId"))
  rule eqsOf(ListItem(_) L, I, At, E) => eqsOf(L, I +Int 1, At, E) [owise]

  // The equalities that are no equation axioms (t12, 3rd bullet): a sentence of the theory as
  // written, read for each function symbol f it equates an application of, where f(T1..Tn) is an
  // operand of the \equals:
  //   \equals{S, R}(f(T1..Tn), Q) or \equals{S, R}(Q, f(T1..Tn)), bare: f(T1..Tn) and Q have one
  //     value set at every valuation (introduction-to-matching-logic.tex:880-885);
  //   \implies{R}(P, \equals{S, R}(Q, f(T1..Tn))), the mirrored form under a premise: so where P
  //     holds. An \implies whose \equals has f's application first is f's equation axiom, and an
  //     equality of its other operand where that is an application of a function symbol g.
  // Each is held as an eqn too, P \and{R}() (which holds) where bare: what it states at an
  // application is read as an equation's premise and right side are, and it has no number. No
  // simplification axiom is one.
  syntax Map ::= equalitiesOf(List, Int, Map, Map)                       [function, total, symbol(equalitiesOf)]
               | addEquality(Map, Map, Int, KorePattern, KorePattern, KorePattern, List, KoreSort) [function, total, symbol(addEquality)]
  rule equalitiesOf(.List, _, _, E) => E
  rule equalitiesOf(ListItem(stated(_, \equals { _:KoreSort , R:KoreSort } ( A:KorePattern , B:KorePattern ), As)) L, I, At, E)
    => equalitiesOf(L, I +Int 1, At, addEquality(addEquality(E, At, I, \and { R } ( .KorePatterns ), A, B, As, R),
                                                 At, I, \and { R } ( .KorePatterns ), B, A, As, R))
    requires notBool hasNamed(As, #token("simplification", "KoreId"))
  rule equalitiesOf(ListItem(stated(_, \implies { R:KoreSort } ( P:KorePattern , \equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ) ), As)) L, I, At, E)
    => equalitiesOf(L, I +Int 1, At, addEquality(E, At, I, P, B, A, As, R))
    requires notBool hasNamed(As, #token("simplification", "KoreId"))
  rule equalitiesOf(ListItem(_) L, I, At, E) => equalitiesOf(L, I +Int 1, At, E) [owise]
  // addEquality(E, At, I, P, X, Q, As, R): X = Q under P, held for f where X applies f.
  rule addEquality(E, At, I, P:KorePattern, `kore'App`(F:KoreSymbolId, .KoreSorts, Ts:KorePatterns), Q:KorePattern, As, _)
    => E:Map [ F <- eqsAt(E, F) ListItem(eqn(I, F, Ts, P, Q, As)) ]
    requires symHasNamed(At, F, #token("function", "KoreId"))
  rule addEquality(E, _, _, _, _, _, _, _) => E [owise]

  // The sentences this definition does not read that apply a symbol: each stated axiom that is
  // no equation axiom, no equality above, no fact factOf reads (section 3) and no simplification
  // axiom (a claim, kk:t217-simp-ens); the symbols each applies. An uncovered application of such
  // a symbol is unsupported(KK-EQ-OFF-FORM): the sentence may state something of it.
  syntax Set ::= unreadSyms(List, Map)        [function, total, symbol(unreadSyms)]   // stated, attributes
               | symsIn(KorePattern)          [function, total, symbol(symsIn)]
               | symsInAll(List)              [function, total, symbol(symsInAll)]
  syntax Bool ::= readAxiom(KorePattern, Map) [function, total, symbol(readAxiom)]
                | fnApp(KorePattern, Map)     [function, total, symbol(fnApp)]
  rule unreadSyms(.List, _) => .Set
  rule unreadSyms(ListItem(stated(_, P:KorePattern, As)) L, At) => unreadSyms(L, At)
    requires hasNamed(As, #token("simplification", "KoreId")) orBool readAxiom(P, At)
  rule unreadSyms(ListItem(stated(_, P:KorePattern, As)) L, At) => symsIn(P) |Set unreadSyms(L, At)
    requires notBool hasNamed(As, #token("simplification", "KoreId")) andBool notBool readAxiom(P, At)
  rule unreadSyms(ListItem(_) L, At) => unreadSyms(L, At) [owise]
  rule readAxiom(\implies { _:KoreSort } ( _:KorePattern , \equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ) ), At)
    => fnApp(A, At) orBool fnApp(B, At)
  rule readAxiom(\equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ), At)
    => fnApp(A, At) orBool fnApp(B, At)
  rule readAxiom(P:KorePattern, _) => factOf(noFacts(), P) =/=K noFacts() [owise]
  rule fnApp(`kore'App`(F:KoreSymbolId, .KoreSorts, _:KorePatterns), At) => symHasNamed(At, F, #token("function", "KoreId"))
  rule fnApp(_, _) => false [owise]
  syntax Facts ::= noFacts() [function, total, symbol(noFacts)]
  rule noFacts() => facts(.Set, .Set, .Set, .Map, .Map)
  rule symsIn(`kore'App`(F:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => SetItem(F) |Set symsInAll(patList(Ps))
  rule symsIn(P:KorePattern) => symsInAll(subPatterns(P)) [owise]
  rule symsInAll(.List) => .Set
  rule symsInAll(ListItem(P:KorePattern) L) => symsIn(P) |Set symsInAll(L)

  // The evaluation's context: the facts (section 3, which hold the attributes and the symbols),
  // each function symbol's equation axioms, its equalities, and the symbols sentences not read
  // apply.
  syntax Ctx ::= ectx(Facts, Map, Map, Set) [symbol(ectx)]
  syntax Ctx ::= ctxOf(List, Map, Map) [function, total, symbol(ctxOf)]   // stated, attributes, symbols
  rule ctxOf(St, At, Sy)
    => ectx(factsOf(St, facts(.Set, .Set, .Set, At, Sy)), eqsOf(St, 0, At, .Map), equalitiesOf(St, 0, At, .Map), unreadSyms(St, At))
  syntax Facts ::= cxFa(Ctx) [function, total, symbol(cxFa)]
  syntax Map   ::= cxAt(Ctx) [function, total, symbol(cxAt)]
                 | cxSy(Ctx) [function, total, symbol(cxSy)]
  syntax List  ::= cxEqs(Ctx, KoreSymbolId)        [function, total, symbol(cxEqs)]
                 | cxEqualities(Ctx, KoreSymbolId) [function, total, symbol(cxEqualities)]
  syntax Bool  ::= cxUnread(Ctx, KoreSymbolId)     [function, total, symbol(cxUnread)]
  rule cxFa(ectx(Fa, _, _, _)) => Fa
  rule cxAt(ectx(facts(_, _, _, At, _), _, _, _)) => At
  rule cxSy(ectx(facts(_, _, _, _, Sy), _, _, _)) => Sy
  rule cxEqs(ectx(_, E, _, _), F:KoreSymbolId) => eqsAt(E, F)
  rule cxEqualities(ectx(_, _, Q, _), F:KoreSymbolId) => eqsAt(Q, F)
  rule cxUnread(ectx(_, _, _, U), F:KoreSymbolId) => F in U

  // A function symbol the evaluation reads: declared with no sort parameters and not hooked,
  // carrying function and no hook attribute. A term the step and the start read applies these and
  // the symbols ctorSym reads (section 2).
  syntax Bool ::= fnSym(Map, Map, KoreSymbolId)          [function, total, symbol(fnSym)]
                | fnTerm(Map, Map, KorePattern, Bool)     [function, total, symbol(fnTerm)]   // variables allowed
                | fnTerms(Map, Map, KorePatterns, Bool)   [function, total, symbol(fnTerms)]
  rule fnSym(Sy, At, F:KoreSymbolId)
    => isPlainSym({Sy:Map [ F ]}:>SymDecl)
       andBool symHasNamed(At, F, #token("function", "KoreId"))
       andBool notBool symHasNamed(At, F, #token("hook", "KoreId"))
    requires F in_keys(Sy)
  rule fnSym(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule fnTerm(_, _, `kore'ElemVar`(_:KoreId, _:KoreSort), B) => B
  rule fnTerm(Sy, At, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns), B)
    => ((ctorSym(Sy, At, F) orBool fnSym(Sy, At, F)) andBool fnTerms(Sy, At, Ps, B)) orBool hookTerm(Sy, At, F, Ps, B)
  // \bottom in a rule's right side, at its top or under applications (KDSIDE): it denotes nothing
  // (kk:t127-rule-rhs-bottom [ruling] (1); kk:t308-rule-rhs-bottom-inside [ruling] (1), an
  // application to an argument that denotes nothing denoting nothing, kk:t10-fn-innermost (2)). ev
  // gives it no value (section 7), and an application holding it none either, whatever its other
  // arguments answer; so the rule matches, applies and gives the configuration no successor, which
  // still exists (t127 (2), t308 (2) and (3): the result restriction, kk:t02-step-successors
  // [ruling.kore] (3)). Whether such a rule blocks a larger one is kk:t03-applied-rule-blocks's
  // point, which the step reads at stepEmpty (section 5) by its decided default. Read on a rule's
  // side alone (B true): a start holding \bottom is no rule's right side, and stays on its ticket.
  rule [t127-rhs-bottom-read]: fnTerm(_, _, \bottom { _:KoreSort } ( ), B) => B
  rule fnTerm(Sy, At, P:KorePattern, B) => fnOther(Sy, At, P, B) [owise]   // an injection (section 16), a \dv of a domain the hooks read (section 11)
  rule fnTerms(_, _, .KorePatterns, _) => true
  rule fnTerms(Sy, At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), B)
    => fnTerm(Sy, At, P, B) andBool fnTerms(Sy, At, Ps, B)

  // An equation's number is read from its marks exactly as a rule's is (kk:t12-eq-priority-owise
  // [ruling.kore], 5th bullet: "as kk:t02-step-successors [ruling.kore] (1) reads a rule's"):
  // owise{}() 200, priority{}("N") N, neither 50. numOf, marksOf and numOfMarks are shared with the
  // rules (section 1), so a mutation of those reaches the equations too.
  syntax Num  ::= eqNum(EqAx)           [function, total, symbol(eqNum)]
  syntax Bool ::= anyEqNum(List, Num)   [function, total, symbol(anyEqNum)]
                | anyEqOpen(List)       [function, total, symbol(anyEqOpen)]
                | isNonExec(EqAx)       [function, total, symbol(isNonExec)]
  rule eqNum(eqn(_, _, _, _, _, As)) => numOf(As)
  rule anyEqNum(.List, _) => false
  rule anyEqNum(ListItem(E:EqAx) Es, M) => eqNum(E) ==K M orBool anyEqNum(Es, M)
  // Marks that state two or more numbers: the number is open among the candidates (t12, 5th
  // bullet; kk:t410-two-priority-attributes, kk:t425-eq-owise-beside-another-priority).
  rule anyEqOpen(.List) => false
  rule anyEqOpen(ListItem(E:EqAx) Es) => size(candsOf(eqNum(E))) >=Int 2 orBool anyEqOpen(Es)
  rule isNonExec(eqn(_, _, _, _, _, As)) => hasNamed(As, #token("non-executable", "KoreId"))

  // The number an equation has in the run: the reading Sg gives it where its number is open
  // (pNum, section 8), else its one candidate, or the decided default's candidate (eqDecidedNum).
  syntax Int ::= eqNumber(EqAx, Map) [function, total, symbol(eqNumber)]
  rule eqNumber(eqn(I, _, _, _, _, As), Sg)
    => {Sg[pNum(I, numEntryOf(As))] orDefault eqDecidedNum(numOf(As))}:>Int
  // The decided defaults (KDEFAULTS, k-rust-a8's ruling (A), 2026-11-27). Marks that state two or
  // more numbers leave an equation's number open among them (t12, 5th bullet); two entries rule
  // the two forms, one each, and the registry decides both, so no number of either form is open
  // and the run forks on none (numOpen). Section 1 builds the two forms apart (numOfMarks), so
  // the three rules below hold disjoint Nums: withOwise; nums of two or more numbers; any other.
  //
  // kk:t410-two-priority-attributes, parameter rule-with-two-priorities, default priority-smaller,
  // whose form is a rewrite or equation axiom whose priority attributes state two or more numbers
  // (KCore's extension of the form to equation axioms, approved by k-rust-a8, 2026-11-27): "The
  // smaller of the stated numbers holds, whatever the order of the attributes". An equation's
  // number restricts its premise as a rule's restricts its left side (kk:t12-eq-priority-owise
  // [ruling.kore]), so the one default serves both; the span's least is the least stated number
  // whatever the order of the attributes (section 1, joinSpan). owise{}() beside two or more
  // numbers is of this form with 200 among the candidates (numOfMarks adds it to the Set, as for
  // rules, kk:t424-rewrite-owise-beside-another-priority (6)). The rule [t410-priority-default-
  // equation] is ruleNum's [t410-priority-default] for equations. The alternative priority-larger
  // (mutation t410-priority-larger-taken-equation: the span's largest).
  //
  // kk:t425-eq-owise-beside-another-priority, parameter equation-owise-beside-priority, policy
  // least-candidate, picks priority-attribute (N < 200) and priority-owise (N > 200): owise{}()
  // beside priority attributes that state one number N (withOwise), whose candidates are N and
  // owise's 200. The least is N, priority-attribute's ("the priority attribute's number holds"),
  // where N < 200, and 200, priority-owise's ("owise's number holds"), where N > 200; at N = 200
  // the two agree (and numOfMarks builds no withOwise). The alternatives, each at the instances
  // where it is not the policy's pick: priority-attribute at N > 200 (mutation
  // t425-priority-attribute-taken: N) and priority-owise at N < 200 (mutation
  // t425-priority-owise-taken: 200).
  //
  // A number of one candidate is that candidate, the least of its span, with no choice to make
  // (the [owise] rule, unlabelled as ruleNum's is); t409's form (badNum) is set by class before it is
  // read here (numOpen, numNeedBy's classVals). No hypothesis of t410 or t425 is read (section 14).
  syntax Int ::= eqDecidedNum(Num) [function, total, symbol(eqDecidedNum)]
  rule [t425-least-candidate-owise-pair]: eqDecidedNum(withOwise(_, Sp)) => leastOf(joinSpan(Sp, span(200, 200)))
  rule [t410-priority-default-equation]: eqDecidedNum(nums(N, _, Sp)) => leastOf(Sp) requires size(N) >=Int 2
  rule eqDecidedNum(M) => leastOf(spanOf(M)) [owise]
  // An equation whose number is open: a priority attribute of kk:t409-priority-not-numeral's form
  // (widened to equation axioms, its reason (6)). Marks stating two or more numbers
  // (kk:t410-two-priority-attributes's form, kk:t425-eq-owise-beside-another-priority's) leave none
  // open (eqDecidedNum).
  syntax Bool ::= numOpen(EqAx) [function, total, symbol(numOpen)]
  rule numOpen(E:EqAx) => eqNum(E) ==K badNum
  syntax String ::= numEntryOf(List) [function, total, symbol(numEntryOf)]   // an equation's attributes
  rule numEntryOf(As) => #if numOf(As) ==K badNum #then priorityNotNumeral() #else eqOwiseBeside() #fi
  syntax Param ::= numParam(EqAx) [function, total, symbol(numParam)]
  rule numParam(eqn(I, _, _, _, _, As)) => pNum(I, numEntryOf(As))

  // ---------------------------------------------------------------- 7. evaluation
  //
  // ev(Cx, Sg, Stk, Th, P): the value of the pattern P at the valuation Th (a Map from element
  // variables to values), under the readings Sg (section 8), with Stk the applications being
  // evaluated around it. A value is a ground term the step reads, built by constructor-like
  // symbols (ctorSym) and unnamed values, applications of function symbols whose one element no
  // equation names (unnamedValue, uncovered below). The result:
  //   vals(Vs): the elements P denotes are those of the terms of Vs: none for .List, or those of
  //     one term. Whether a term denotes exactly one element is read from the one-value facts
  //     (termsValuesWhy), where a verdict needs it: a value is never assumed defined;
  //   evStop(A): the value is not known, for the answer A (an open point, or unsupported);
  //   evNoModel: the theory has no model at this application (noModelAnswer).
  // An application one of whose arguments denotes nothing denotes nothing (kk:t10-fn-innermost
  // (2), kk:t07-undefined-initial-term (2)): an argument that is empty decides the application,
  // whatever another argument answers, as a failing conjunct decides an \and.
  // The right sides read: a term over bound variables, constructor-like or function symbols;
  // \bottom, which is empty (kk:t128-eq-rhs-bottom); \and of a term and a predicate (the ensures,
  // kk:t15-eq-ensures [ruling.kore]: the term's value where the predicate holds, empty where it
  // fails); \or, the union (kk:t244-eq-many-valued-no-functional (1)). Anything else is
  // unsupported(KK-EQ-S1).

  //   evNoModelAt(Id): the same, ruled by the settled entry Id;
  //   evNeeds(Pm, Rds): the value rests on the parameter Pm, which no reading of Sg fixes yet; Rds
  //     are its readings (section 8), and the run forks there;
  //   evNoMember: within apply only, no equation states a value (section 7, the walk).
  syntax EvRes ::= vals(List)             [symbol(vals)]
                 | evStop(Answer)         [symbol(evStop)]
                 | "evNoModel"            [symbol(evNoModel)]
                 | evNoModelAt(String)    [symbol(evNoModelAt)]
                 | evNeeds(Param, List)   [symbol(evNeeds)]
                 | "evNoMember"           [symbol(evNoMember)]
  syntax Bool ::= isValue(EvRes) [function, total, symbol(isValue)]
                | isNeeds(EvRes) [function, total, symbol(isNeeds)]
  rule isValue(vals(_)) => true
  rule isValue(_) => false [owise]
  rule isNeeds(evNeeds(_, _)) => true
  rule isNeeds(_) => false [owise]
  syntax Int ::= sizeOfVals(EvRes) [function, total, symbol(sizeOfVals)]
  rule sizeOfVals(vals(L)) => size(L)::Int
  rule sizeOfVals(_) => 0 [owise]

  // The combination of two answers that are no value, as commuting operands give them (k-rust-a8
  // with KCore: opens combine as a union, with no ranking). Case by case:
  //   - a parameter to fork on comes first: the run forks there, each reading evaluates both
  //     operands again, and the combination is made under each; two forks keep the first, and
  //     the other is met again in each branch;
  //   - an unsupported answer beside anything else is unsupported: the other operand's answer,
  //     open or no model, may not stand where a construct is not read (beside an open: ruled);
  //     two unsupported give the lesser ticket, either being true, so the result is one whatever
  //     the order;
  //   - no model beside an open is no model: each operand is evaluated under the same readings
  //     Sg, so the no-model operand's value does not rest on the open point's readings, and the
  //     theory has no model there under each of them; a settled no-model (nomodel(Id)) before the
  //     interim, and two settled ones the lesser id;
  //   - two opens give the union of their sets (openAt), each a lower bound (outAnswer); the union
  //     commutes.
  // The stops of t409's live classes combine by the same cases (stopsOfClasses, below).
  syntax Int ::= evRank(EvRes) [function, total, symbol(evRank)]
  rule evRank(evNeeds(_, _)) => 7
  rule evRank(evStop(A:Answer)) => #if isUnsupported(A) #then 5 #else 1 +Int whyRank(why(A)) #fi
  rule evRank(evNoModel) => 4
  rule evRank(evNoModelAt(_)) => 4
  rule evRank(_) => 0 [owise]
  syntax Bool ::= isUnsupported(Answer) [function, total, symbol(isUnsupported)]
  rule isUnsupported(unsupported(_)) => true
  rule isUnsupported(_) => false [owise]
  syntax EvRes ::= worseEv(EvRes, EvRes) [function, total, symbol(worseEv)]
  rule worseEv(E1, E2) => E1 requires evRank(E1) >Int evRank(E2)
  rule worseEv(E1, E2) => E2 requires evRank(E1) <Int evRank(E2)
  rule worseEv(evStop(unsupported(T1)), evStop(unsupported(T2))) => evStop(unsupported(T1)) requires notBool T2 <String T1
  rule worseEv(evStop(unsupported(T1)), evStop(unsupported(T2))) => evStop(unsupported(T2)) requires T2 <String T1
  rule worseEv(evStop(openAt(S1)), evStop(openAt(S2))) => evStop(openAt(S1 |Set S2))
  rule worseEv(evNoModelAt(T1), evNoModelAt(T2)) => evNoModelAt(T1) requires notBool T2 <String T1
  rule worseEv(evNoModelAt(T1), evNoModelAt(T2)) => evNoModelAt(T2) requires T2 <String T1
  rule worseEv(evNoModelAt(T), evNoModel) => evNoModelAt(T)
  rule worseEv(evNoModel, evNoModelAt(T)) => evNoModelAt(T)
  rule worseEv(E1, _) => E1 [owise]

  syntax EvRes ::= ev(Ctx, Map, List, Map, KorePattern) [function, total, symbol(ev)]
  rule ev(_, _, _, Th, `kore'ElemVar`(X:KoreId, S:KoreSort)) => vals(ListItem(Th:Map [ `kore'ElemVar`(X, S) ]))
    requires `kore'ElemVar`(X, S) in_keys(Th)
  // kk:t405-hook-attribute (A): a symbol declared hook{}("H") at a passing signature is H's
  // operation, a sentence of the theory that names no place, so it is applied wherever the
  // application stands: the start, a rule's right side or requires, an equation's premise or right
  // side (INTB2; before, only where Stk was empty, else KK-EQ-S1).
  rule [t405-hook-anywhere]: ev(Cx, Sg, Stk, Th, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => evAppAt(h1Sym(cxSy(Cx), cxAt(Cx), F), symKind(cxSy(Cx), cxAt(Cx), F), Cx, Sg, Stk, Th, F, Ps)
  rule ev(_, _, _, _, \bottom { _:KoreSort } ( )) => vals(.List)
  rule ev(Cx, Sg, Stk, Th, \and { _:KoreSort } ( `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)) ))
    => evAnd(Cx, Sg, Stk, Th, A, B)
    requires isPred(B)
  rule ev(Cx, Sg, Stk, Th, \and { _:KoreSort } ( `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)) ))
    => evAnd(Cx, Sg, Stk, Th, B, A)
    requires isPred(A) andBool notBool isPred(B)
  rule ev(Cx, Sg, Stk, Th, \or { _:KoreSort } ( Ps:KorePatterns )) => evOr(Cx, Sg, Stk, Th, Ps)
  rule ev(Cx, Sg, Stk, Th, P:KorePattern) => evParam(Cx, Sg, Stk, Th, P) [owise]   // an injection (section 16), a \dv (section 11), else KK-EQ-S1

  // The term T where the predicate E holds, empty where it fails (kk:t15-eq-ensures [ruling.kore]).
  // The predicate is judged first: where it fails the value is empty whatever T answers. Where it
  // answers no verdict, an empty T still decides.
  syntax EvRes ::= evAnd(Ctx, Map, List, Map, KorePattern, KorePattern) [function, total, symbol(evAnd)]
                 | andJd(Jd, EvRes)                                     [function, total, symbol(andJd)]
  rule evAnd(Cx, Sg, Stk, Th, T:KorePattern, E:KorePattern) => andJd(jdg(Cx, Sg, Stk, Th, E), ev(Cx, Sg, Stk, Th, T))
  rule andJd(jFails, _) => vals(.List)
  rule andJd(jHolds, V) => V
  rule andJd(jStop(_), vals(.List)) => vals(.List)
  rule andJd(jStop(X), V) => worseEv(X, V) requires notBool isValue(V)
  rule andJd(jStop(X), V) => X requires isValue(V) andBool V =/=K vals(.List)

  // The union of the operands' values.
  syntax EvRes ::= evOr(Ctx, Map, List, Map, KorePatterns) [function, total, symbol(evOr)]
                 | unionEv(EvRes, EvRes)                   [function, total, symbol(unionEv)]
  rule evOr(_, _, _, _, .KorePatterns) => vals(.List)
  rule evOr(Cx, Sg, Stk, Th, `kore'Patterns`(P:KorePattern, Ps:KorePatterns))
    => unionEv(ev(Cx, Sg, Stk, Th, P), evOr(Cx, Sg, Stk, Th, Ps))
  // evNoMember (a member that fixes no value, section 7) adds nothing to a union.
  rule unionEv(vals(L1), vals(L2)) => vals(L1 L2)
  rule unionEv(evNoMember, E) => E
  rule unionEv(E, evNoMember) => E requires E =/=K evNoMember
  rule unionEv(E1, E2) => worseEv(E1, E2)
    requires notBool isValue(E1) andBool notBool isValue(E2) andBool E1 =/=K evNoMember andBool E2 =/=K evNoMember
  rule unionEv(E1, E2) => E1 requires notBool isValue(E1) andBool isValue(E2) andBool E1 =/=K evNoMember
  rule unionEv(E1, E2) => E2 requires isValue(E1) andBool notBool isValue(E2) andBool E2 =/=K evNoMember

  // The arguments of an application, each evaluated: argVals(Vs) where each has one term,
  // argNone where one is empty, argStop(E) otherwise.
  syntax EvArgs ::= argVals(KorePatterns) [symbol(argVals)]
                  | "argNone"             [symbol(argNone)]
                  | argStop(EvRes)        [symbol(argStop)]
  syntax EvArgs ::= evArgs(Ctx, Map, List, Map, KorePatterns) [function, total, symbol(evArgs)]
                  | consArg(EvRes, EvArgs)                    [function, total, symbol(consArg)]
  rule evArgs(_, _, _, _, .KorePatterns) => argVals(.KorePatterns)
  rule evArgs(Cx, Sg, Stk, Th, `kore'Patterns`(P:KorePattern, Ps:KorePatterns))
    => consArg(ev(Cx, Sg, Stk, Th, P), evArgs(Cx, Sg, Stk, Th, Ps))
  rule consArg(vals(.List), _) => argNone
  rule consArg(vals(ListItem(V:KorePattern)), argVals(Vs)) => argVals(`kore'Patterns`(V, Vs))
  rule consArg(vals(ListItem(_:KorePattern)), argNone) => argNone
  rule consArg(vals(ListItem(_:KorePattern)), argStop(E)) => argStop(E)
  rule consArg(vals(ListItem(_) ListItem(_) _), A) => consArg(evStop(unsupported(ticketEqS1())), A)
  rule consArg(E, argNone) => argNone requires notBool isValue(E)
  rule consArg(E, argVals(_)) => argStop(E) requires notBool isValue(E)
  rule consArg(E1, argStop(E2)) => argStop(worseEv(E1, E2)) requires notBool isValue(E1)

  // An application: of a constructor-like symbol (ctorSym), the term of its arguments' values; of
  // a function symbol (fnSym), its value (apply); of any other symbol, unsupported. ctorSym and
  // fnSym exclude each other (function), and one test chooses.
  syntax SymKind ::= "ctorKind"  [symbol(ctorKind)]
                   | "fnKind"    [symbol(fnKind)]
                   | "otherKind" [symbol(otherKind)]
  syntax SymKind ::= symKind(Map, Map, KoreSymbolId) [function, total, symbol(symKind)]
  rule symKind(Sy, At, F:KoreSymbolId)
    => #if ctorSym(Sy, At, F) #then ctorKind #else #if fnSym(Sy, At, F) #then fnKind #else otherKind #fi #fi
  syntax EvRes ::= evApp(SymKind, Ctx, Map, List, KoreSymbolId, EvArgs) [function, total, symbol(evApp)]
  rule evApp(ctorKind, Cx, _, _, F:KoreSymbolId, A) => evUnit(unitOf(cxSy(Cx), cxAt(Cx), F), cxSy(Cx), cxAt(Cx), F, A)
  rule evApp(fnKind, Cx, Sg, Stk, F:KoreSymbolId, A) => evFnUnit(unitOf(cxSy(Cx), cxAt(Cx), F), Cx, Sg, Stk, F, A)
  // The unit law (kk:t100-ctor-unit [ruling.kore] (2); "the unit law", section "axiom kinds"). At a
  // constructor c with unitLaw(e), c(V, e()) is V and c(e(), V) is V; where neither argument is
  // e() and one is an unnamed value (an application of a function symbol, section 7), which
  // element it is decides whether the law applies, and the end would be conditioned on it
  // (silentAnswer, as a match that inspects one).
  syntax EvRes ::= evUnit(UnitLaw, Map, Map, KoreSymbolId, EvArgs)            [function, total, symbol(evUnit)]
                 | unitVal(Map, Map, KoreSymbolId, KoreSymbolId, KorePatterns) [function, total, symbol(unitVal)]
                 | evFnUnit(UnitLaw, Ctx, Map, List, KoreSymbolId, EvArgs)    [function, total, symbol(evFnUnit)]
  rule evUnit(noUnit, _, _, F:KoreSymbolId, A) => evCtor(F, A)
  rule evUnit(unitOther, _, _, _, _) => evStop(unsupported(ticketUnitShape()))
  rule evUnit(unitUndeclared, _, _, _, _) => evStop(unsupported(ticketUnitUndeclared()))
  rule evUnit(unitLaw(E:KoreSymbolId), Sy, At, F:KoreSymbolId, argVals(Vs)) => unitVal(Sy, At, E, F, Vs)
  rule evUnit(unitLaw(_), _, _, _, argNone) => vals(.List)
  rule evUnit(unitLaw(_), _, _, _, argStop(X)) => X
  rule unitVal(_, _, E:KoreSymbolId, _, `kore'Patterns`(V1:KorePattern, `kore'Patterns`(V2:KorePattern, .KorePatterns)))
    => vals(ListItem(V1)) requires V2 ==K `kore'App`(E, .KoreSorts, .KorePatterns)
  rule unitVal(_, _, E:KoreSymbolId, _, `kore'Patterns`(V1:KorePattern, `kore'Patterns`(V2:KorePattern, .KorePatterns)))
    => vals(ListItem(V2)) requires V2 =/=K `kore'App`(E, .KoreSorts, .KorePatterns) andBool V1 ==K `kore'App`(E, .KoreSorts, .KorePatterns)
  rule unitVal(Sy, At, E:KoreSymbolId, _, `kore'Patterns`(V1:KorePattern, `kore'Patterns`(V2:KorePattern, .KorePatterns)))
    => evStop(silentAnswer())
    requires V1 =/=K `kore'App`(E, .KoreSorts, .KorePatterns) andBool V2 =/=K `kore'App`(E, .KoreSorts, .KorePatterns)
             andBool (unnamedVal(Sy, At, V1) orBool unnamedVal(Sy, At, V2))
  rule unitVal(_, _, _, F:KoreSymbolId, Vs:KorePatterns) => vals(ListItem(`kore'App`(F, .KoreSorts, Vs))) [owise]
  syntax Bool ::= unnamedVal(Map, Map, KorePattern) [function, total, symbol(unnamedVal)]
  rule unnamedVal(Sy, At, `kore'App`(G:KoreSymbolId, _:KoreSorts, _:KorePatterns)) => fnSym(Sy, At, G)
  rule unnamedVal(_, _, _) => false [owise]
  rule evFnUnit(noUnit, Cx, Sg, Stk, F:KoreSymbolId, A) => evApply(Cx, Sg, Stk, F, A)
  rule evFnUnit(unitLaw(_), _, _, _, _, _) => evStop(unsupported(ticketUnitFn()))
  rule evFnUnit(unitOther, _, _, _, _, _) => evStop(unsupported(ticketUnitShape()))
  rule evFnUnit(unitUndeclared, _, _, _, _, _) => evStop(unsupported(ticketUnitUndeclared()))
  rule evApp(otherKind, _, _, _, _, _) => evStop(unsupported(ticketEqS1()))
  syntax EvRes ::= evCtor(KoreSymbolId, EvArgs)                    [function, total, symbol(evCtor)]
                 | evApply(Ctx, Map, List, KoreSymbolId, EvArgs)   [function, total, symbol(evApply)]
  rule evCtor(F:KoreSymbolId, argVals(Vs)) => vals(ListItem(`kore'App`(F, .KoreSorts, Vs)))
  rule evCtor(_, argNone) => vals(.List)
  rule evCtor(_, argStop(E)) => E
  rule evApply(Cx, Sg, Stk, F:KoreSymbolId, argVals(Vs)) => apply(Cx, Sg, Stk, F, Vs)
  rule evApply(_, _, _, _, argNone) => vals(.List)
  rule evApply(_, _, _, _, argStop(E)) => E

  // A predicate, as a right side's \and reads its operands: a pattern whose value is the whole
  // carrier or empty at every valuation.
  syntax Bool ::= isPred(KorePattern)   [function, total, symbol(isPred)]
                | allPred(KorePatterns) [function, total, symbol(allPred)]
  rule isPred(\top { _:KoreSort } ( )) => true
  rule isPred(\bottom { _:KoreSort } ( )) => true
  rule isPred(\equals { _:KoreSort , _:KoreSort } ( _:KorePattern , _:KorePattern )) => true
  rule isPred(\in { _:KoreSort , _:KoreSort } ( _:KorePattern , _:KorePattern )) => true
  rule isPred(\ceil { _:KoreSort , _:KoreSort } ( _:KorePattern )) => true
  rule isPred(\floor { _:KoreSort , _:KoreSort } ( _:KorePattern )) => true
  rule isPred(\not { _:KoreSort } ( P:KorePattern )) => isPred(P)
  rule isPred(\and { _:KoreSort } ( Ps:KorePatterns )) => allPred(Ps)
  rule isPred(\or { _:KoreSort } ( Ps:KorePatterns )) => allPred(Ps)
  rule isPred(\implies { _:KoreSort } ( P:KorePattern , Q:KorePattern )) => isPred(P) andBool isPred(Q)
  rule isPred(\exists { _:KoreSort } ( _:KoreElemVar , P:KorePattern )) => isPred(P)
  rule isPred(_) => false [owise]
  rule allPred(.KorePatterns) => true
  rule allPred(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => isPred(P) andBool allPred(Ps)

  // ---- applying a function symbol
  //
  // apply(Cx, Sg, Stk, f, Vs): the value of f at the values Vs, each of which must denote one
  // element (termsValuesWhy, as the step asks of a term it steps). M(Vs) is the set of f's
  // equation axioms whose written premise holds at Vs under some matching (kk:t12-eq-priority-owise
  // [ruling.kore], bullets 2 to 4: A_p reads written premises, never restricted ones). An equation
  // states its value at Vs exactly when it is in M(Vs) and no member of M(Vs) has a smaller number;
  // the value at Vs is the union of the right-side values of the least-numbered members.
  // Laziness, by number: the equations are judged in increasing number, and the walk stops at the
  // first number that has a member. Past it an equation states nothing at Vs under every reading,
  // whatever its premise denotes, because its conjunct \not(A_p) is empty there; so its premise
  // bears on no consequence and is not judged (as kk:c46-prio-nonterm-requires settles for rules).
  // All the equations of one number are judged: each member of the least number states its value.
  // A premise with no verdict at a number at or below the stopping one leaves the value unknown.
  syntax EvRes ::= apply(Ctx, Map, List, KoreSymbolId, KorePatterns) [function, total, symbol(apply)]
                 | applyEqs(Ctx, Map, List, KoreSymbolId, KorePatterns, List) [function, total, symbol(applyEqs)]
  rule apply(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns)
    => applyBy(`kore'App`(F, .KoreSorts, Vs) in Stk, termsValuesWhy(cxFa(Cx), patList(Vs)), Cx, Sg, Stk, F, Vs)
    requires notBool pResid(`kore'App`(F, .KoreSorts, Vs)) in_keys(Sg)
  // A residual the readings mark (residual, beside unnamedValue; [t13-rest]) is the application
  // itself: its value was decided once, at the fork that set the mark.
  rule apply(_, Sg, _, F:KoreSymbolId, Vs:KorePatterns) => vals(ListItem(`kore'App`(F, .KoreSorts, Vs)))
    requires pResid(`kore'App`(F, .KoreSorts, Vs)) in_keys(Sg)
  // Dispatch by rule: no test that reads the context stands where a backend may skip it.
  syntax EvRes ::= applyBy(Bool, Why, Ctx, Map, List, KoreSymbolId, KorePatterns) [function, total, symbol(applyBy)]
  rule applyBy(true, _, _, _, _, _, _) => evStop(unsupported(ticketCycle()))
  rule applyBy(false, why(A:Answer), _, _, _, _, _) => evStop(A)
  rule applyBy(false, noWhy, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns)
    => applyEqs(Cx, Sg, Stk ListItem(`kore'App`(F, .KoreSorts, Vs)), F, Vs, cxEqs(Cx, F))

  // The equations' marks first: an unread number (an escape, owise of another form, anywhere) is
  // unsupported. Then the parameter the value rests on, forked on where no reading of Sg fixes it
  // yet (section 8): an equation whose number is open (numOpen: t409's form; two such at once are
  // unsupported, KK-EQ-S1). Fork whenever f has such an equation: the end comparison of section 8
  // removes the forks that do not bear, and none that bears is missed. A non-executable equation
  // (kk:t214-eq-nonexec-owise) is no fork since KD-DECIDE4: the registry decides its point, and
  // valued takes the default (nonExecInOrder, below).
  rule applyEqs(_, _, _, _, _, Es) => evStop(unsupported(ticketEqS1()))
    requires anyEqNum(Es, unreadNum)
  rule applyEqs(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es) => numNeed(Cx, Sg, Stk, F, Vs, Es, openOf(Es, .List))
    requires notBool anyEqNum(Es, unreadNum)

  // The equations of Es whose number is open.
  syntax List ::= openOf(List, List) [function, total, symbol(openOf)]
  rule openOf(.List, A) => A
  rule openOf(ListItem(E:EqAx) Es, A) => openOf(Es, #if numOpen(E) #then A ListItem(E) #else A #fi)

  syntax EvRes ::= numNeed(Ctx, Map, List, KoreSymbolId, KorePatterns, List, List)  [function, total, symbol(numNeed)]
  rule numNeed(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, .List) => valued(Cx, Sg, Stk, F, Vs, Es)
  rule numNeed(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, ListItem(E:EqAx))
    => numNeedBy(numParam(E) in_keys(Sg), (Sg[pAnyNum] orDefault placeOf(E)) =/=K placeOf(E), Cx, Sg, Stk, F, Vs, Es, E)
  rule numNeed(_, _, _, _, _, _, ListItem(_) ListItem(_) _) => evStop(unsupported(ticketEqS1()))
  // Dispatch by rule (memberValBy): read already, another open number read, or each class valued (classesAt).
  syntax EvRes ::= numNeedBy(Bool, Bool, Ctx, Map, List, KoreSymbolId, KorePatterns, List, EqAx) [function, total, symbol(numNeedBy)]
  rule numNeedBy(true, _, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, _) => valued(Cx, Sg, Stk, F, Vs, Es)
  rule numNeedBy(false, true, _, _, _, _, _, _, _) => evStop(unsupported(ticketEqS1()))
  rule numNeedBy(false, false, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, E:EqAx)
    => classesAt(Cx, F, Vs, E, liveParam(E) in_keys(Sg), liveOf(E, Es, Sg),
                 classVals(Cx, Sg, Stk, F, Vs, Es, numParam(E), liveOf(E, Es, Sg)))
  syntax Int ::= placeOf(EqAx) [function, total, symbol(placeOf)]
  rule placeOf(eqn(I, _, _, _, _, _)) => I

  // kk:t409-priority-not-numeral's decided default at the application (KDROWS3; k-rust-a8's
  // ruling for t409 at an equation; numReadings's rule [t409-unstated], section 8): the classes of
  // e's number are interpretations of one reading, so the value of f at Vs is the one theory's.
  // Each class N is evaluated once, valued under the readings with e's number N (the walk reads
  // it, eqNumber, and an application of f inside reads it again, numNeedBy's first rule, so one
  // class fixes e's number for the whole evaluation; a second open number is KK-EQ-S1, pAnyNum).
  // The classes the run is under are the live ones (pLive, section 8): every class at the first
  // application of f, and after it those under which every application of f so far has a model.
  // The combination, in this order:
  //   - a class whose evaluation forks (evNeeds: a mark it sets, as [t13-rest]'s residual) gives
  //     the fork, and the state runs again under the mark;
  //   - a class under which the value is no model holds no model of the text, and is left out
  //     (it is out of every later application too: the narrowing, below); where every class is no
  //     model, the value is no model, its id kept by NOMODEL's rule (keptEnd, section 8): the one
  //     settled id where every class reaches no model under it, else none;
  //   - a live class that stops (an unsupported construct, a named silence) gives its stop, two
  //     combined as worseEv combines;
  //   - the live classes are marked in the readings (pLive) by a fork of one reading wherever they
  //     are not yet marked or fewer than the marked ones, so that no later application of f, nor
  //     a second open number (pAnyNum), runs under a class this one left out; the state runs again
  //     under the mark, and this combination is made again with the classes marked;
  //   - where every live class gives the same value, that value: in every model of the text, f(Vs)
  //     denotes it;
  //   - where two differ, f(Vs) stays unevaluated (residual, section 7): the application itself,
  //     which denotes in each model exactly the value there, so the end holds it as a pattern,
  //     exact in every model of the union of the classes (../SCHEMA.md 2.3, "A value the text names
  //     none of"). It is resDefined(Ls), Ls the live classes' values, where every live class gives
  //     one element; where some live class gives none, it is not known to be defined (each
  //     interpretation gives none or one), resUnknown, as [t13-rest]'s.
  // Values are told the same by being one term (==K); two terms that are not one may still denote
  // one element, and then the residual stands where a common value exists, still exact. Before the
  // residual value (KDROWS3b) the run forked on the classes and combined their ends (endsOf),
  // answering KK-EQ-SILENT where two ended differently.
  syntax Param ::= liveParam(EqAx) [function, total, symbol(liveParam)]
  rule liveParam(eqn(I, _, _, _, _, As)) => pLive(I, numEntryOf(As))
  syntax List ::= liveOf(EqAx, List, Map) [function, total, symbol(liveOf)]
  rule liveOf(E:EqAx, _, Sg) => {Sg[liveParam(E)] orDefault .List}:>List requires liveParam(E) in_keys(Sg)
  rule liveOf(E:EqAx, Es, Sg) => numReadings(E, Es, Sg) [owise]
  syntax ClassEv ::= cls(KItem, EvRes) [symbol(cls)]   // a class's number and the value under it
  syntax List ::= classVals(Ctx, Map, List, KoreSymbolId, KorePatterns, List, Param, List) [function, total, symbol(classVals)]
  rule classVals(_, _, _, _, _, _, _, .List) => .List
  rule classVals(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, Pm, ListItem(N) Ns)
    => ListItem(cls(N, valued(Cx, withParam(Sg, Pm, N), Stk, F, Vs, Es))) classVals(Cx, Sg, Stk, F, Vs, Es, Pm, Ns)
  syntax EvRes ::= classesAt(Ctx, KoreSymbolId, KorePatterns, EqAx, Bool, List, List) [function, total, symbol(classesAt)]
                 | classesLive(KoreSymbolId, KorePatterns, EqAx, Bool, List, List, List) [function, total, symbol(classesLive)]
                 | classesBy(KoreSymbolId, KorePatterns, List)     [function, total, symbol(classesBy)]
                 | needsOf(List)                                   [function, total, symbol(needsOf)]
                 | stopsOfClasses(List)                            [function, total, symbol(stopsOfClasses)]
                 | evOfEnd(RunEnd)                                 [function, total, symbol(evOfEnd)]
  syntax List ::= liveClasses(List)  [function, total, symbol(liveClasses)]
                | classNums(List)    [function, total, symbol(classNums)]
                | classValues(List)  [function, total, symbol(classValues)]
                | classEnds(List)    [function, total, symbol(classEnds)]
  syntax Bool ::= anyNeeds(List)     [function, total, symbol(anyNeeds)]
                | anyStopClass(List) [function, total, symbol(anyStopClass)]
                | sameVals(List)     [function, total, symbol(sameVals)]
                | allOneVal(List)    [function, total, symbol(allOneVal)]
  rule classesAt(_, _, _, _, _, _, Rs) => needsOf(Rs) requires anyNeeds(Rs)
  // Every class no model: the value is no model, its id NOMODEL's (keptEnd).
  rule classesAt(_, _, _, _, _, _, ListItem(cls(N, R1:EvRes)) Rs) => evOfEnd(keptEnd(endOfEv(R1), classEnds(Rs)))
    requires notBool anyNeeds(ListItem(cls(N, R1)) Rs) andBool liveClasses(ListItem(cls(N, R1)) Rs) ==K .List
  rule classesAt(_, F:KoreSymbolId, Vs:KorePatterns, E:EqAx, Marked, L, Rs) => classesLive(F, Vs, E, Marked, L, Rs, liveClasses(Rs))
    requires notBool anyNeeds(Rs) andBool liveClasses(Rs) =/=K .List
  rule classesAt(_, _, _, _, _, _, .List) => evStop(unsupported(ticketEndsUndecided()))   // no class: numReadings gives 0 always
  rule classesLive(_, _, _, _, _, _, Ls) => stopsOfClasses(Ls) requires anyStopClass(Ls)
  // The mark carries the left-out classes' no-model ends, so that where the run under the live
  // classes ends in no model too, the end's id is NOMODEL's over every class (pNarrow, section 8).
  rule classesLive(_, _, E:EqAx, Marked, L, Rs, Ls) => evNeeds(narrowParam(E, classEnds(deadClasses(Rs))), ListItem(classNums(Ls)))
    requires notBool anyStopClass(Ls) andBool (notBool Marked orBool classNums(Ls) =/=K L)
  rule [t409-unstated-ends]: classesLive(F:KoreSymbolId, Vs:KorePatterns, _, true, L, _, Ls) => classesBy(F, Vs, Ls)
    requires notBool anyStopClass(Ls) andBool classNums(Ls) ==K L
  rule classesBy(_, _, ListItem(cls(N, V:EvRes)) Ls) => V requires sameVals(ListItem(cls(N, V)) Ls)
  // allOneVal gives atMostOneVal (one value is at most one); the first rule states it, so the
  // three rules are told apart by their literals.
  rule classesBy(F:KoreSymbolId, Vs:KorePatterns, Ls) => residual(F, Vs, resDefined(distinct(classValues(Ls), .List)))
    requires notBool sameVals(Ls) andBool allOneVal(Ls) andBool atMostOneVal(Ls)
  rule classesBy(F:KoreSymbolId, Vs:KorePatterns, Ls) => residual(F, Vs, resUnknown)
    requires notBool sameVals(Ls) andBool notBool allOneVal(Ls) andBool atMostOneVal(Ls)
  rule classesBy(_, _, Ls) => evStop(unsupported(ticketEqS1()))   // several values where one is due
    requires notBool sameVals(Ls) andBool notBool atMostOneVal(Ls)
  rule anyNeeds(.List) => false
  rule anyNeeds(ListItem(cls(_, R:EvRes)) Rs) => isNeeds(R) orBool anyNeeds(Rs)
  rule anyNeeds(ListItem(_) Rs) => anyNeeds(Rs) [owise]
  rule needsOf(ListItem(cls(_, R:EvRes)) _) => R requires isNeeds(R)
  rule needsOf(ListItem(_) Rs) => needsOf(Rs) [owise]
  rule needsOf(.List) => evStop(unsupported(ticketEndsUndecided()))   // reached only where anyNeeds holds: never
  rule liveClasses(.List) => .List
  rule liveClasses(ListItem(cls(N, R:EvRes)) Rs) => #if isNoModelEnd(endOfEv(R)) #then liveClasses(Rs) #else ListItem(cls(N, R)) liveClasses(Rs) #fi
  rule liveClasses(ListItem(_) Rs) => liveClasses(Rs) [owise]
  syntax List ::= deadClasses(List) [function, total, symbol(deadClasses)]
  rule deadClasses(.List) => .List
  rule deadClasses(ListItem(cls(N, R:EvRes)) Rs) => #if isNoModelEnd(endOfEv(R)) #then ListItem(cls(N, R)) deadClasses(Rs) #else deadClasses(Rs) #fi
  rule deadClasses(ListItem(_) Rs) => deadClasses(Rs) [owise]
  syntax Param ::= narrowParam(EqAx, List) [function, total, symbol(narrowParam)]
  rule narrowParam(eqn(I, _, _, _, _, As), Ds) => pNarrow(I, numEntryOf(As), Ds)
  rule classEnds(.List) => .List
  rule classEnds(ListItem(cls(_, R:EvRes)) Rs) => ListItem(endOfEv(R)) classEnds(Rs)
  rule classEnds(ListItem(_) Rs) => classEnds(Rs) [owise]
  rule evOfEnd(noModelEnd) => evNoModel
  rule evOfEnd(noModelEndAt(Id)) => evNoModelAt(Id)
  rule evOfEnd(_) => evStop(unsupported(ticketEndsUndecided())) [owise]   // keptEnd of no-model ends is one
  rule anyStopClass(.List) => false
  rule anyStopClass(ListItem(cls(_, R:EvRes)) Rs) => notBool isValue(R) orBool anyStopClass(Rs)
  rule anyStopClass(ListItem(_) Rs) => anyStopClass(Rs) [owise]
  rule stopsOfClasses(.List) => vals(.List)
  rule stopsOfClasses(ListItem(cls(_, R:EvRes)) Rs) => #if isValue(R) #then stopsOfClasses(Rs) #else worseEv(R, stopsOfClasses(Rs)) #fi
  rule stopsOfClasses(ListItem(_) Rs) => stopsOfClasses(Rs) [owise]
  rule classNums(.List) => .List
  rule classNums(ListItem(cls(N, _)) Rs) => ListItem(N) classNums(Rs)
  rule classNums(ListItem(_) Rs) => classNums(Rs) [owise]
  rule classValues(.List) => .List
  rule classValues(ListItem(cls(_, vals(ListItem(V:KorePattern)))) Rs) => ListItem(V) classValues(Rs)
  rule classValues(ListItem(_) Rs) => classValues(Rs) [owise]
  rule sameVals(.List) => true
  rule sameVals(ListItem(cls(_, _)) .List) => true
  rule sameVals(ListItem(cls(N, V:EvRes)) ListItem(cls(_, W:EvRes)) Rs) => V ==K W andBool sameVals(ListItem(cls(N, V)) Rs)
  rule sameVals(_) => false [owise]
  rule allOneVal(.List) => true
  rule allOneVal(ListItem(cls(_, V:EvRes)) Rs) => sizeOfVals(V) ==Int 1 andBool isValue(V) andBool allOneVal(Rs)
  rule allOneVal(ListItem(_) Rs) => allOneVal(Rs) [owise]
  syntax Bool ::= atMostOneVal(List) [function, total, symbol(atMostOneVal)]
  rule atMostOneVal(.List) => true
  rule atMostOneVal(ListItem(cls(_, V:EvRes)) Rs) => sizeOfVals(V) <=Int 1 andBool atMostOneVal(Rs)
  rule atMostOneVal(ListItem(_) Rs) => atMostOneVal(Rs) [owise]

  // The value of f at Vs under the readings of Sg.
  //   - In order (kk:t214-eq-nonexec-owise's decided default in-order, nonExecInOrder): the walk
  //     over every equation, a non-executable one numbered as any. Outside the order (t214's
  //     outside-order, which only the mutation t214-outside-order-taken reaches): the walk over the
  //     executable ones, and each non-executable equation whose premise holds states its right
  //     side's value beside the walk's, neither restricted nor restricting; an axiom like any, it
  //     is taken together with them as the members of one number are (meetEv, below). Without a non-executable equation the
  //     two are one walk.
  //   - The terms once each, one at most (oneOf).
  //   - The equalities of f that apply at Vs, each a sentence as written: the value they state
  //     is the value (equalities).
  //   - No member and no equality: the uncovered point (uncovered). No value where f's one-value
  //     fact is written: no model (kk:t190-eq-ens-total).
  syntax EvRes ::= valued(Ctx, Map, List, KoreSymbolId, KorePatterns, List)    [function, total, symbol(valued)]
                 | outside(Ctx, Map, List, KorePatterns, List, EvRes)          [function, total, symbol(outside)]
                 | oneOf(Ctx, EvRes)                                           [function, total, symbol(oneOf)]
                 | settled(Ctx, KoreSymbolId, KorePatterns, EvRes)             [function, total, symbol(settled)]
  // kk:t214-eq-nonexec-owise's decided default (KDEFAULTS, KD-DECIDE4; k-rust-a8's ruling (A) of
  // 2026-11-27: the no-hypothesis run is the decision): parameter
  // equation-nonexecutable-beside-owise, default in-order. non-executable{}() is an attribute about
  // a backend's use, and no sentence gives it meaning in the theory, so kk:t12-eq-priority-owise
  // [ruling.kore]'s restriction reaches a non-executable equation by its number as it reaches any
  // other; under outside-order the owise equation's premise would skip it, and t214's text has no
  // model at choose(b, a) (t214 reason (3)). Computed in every run, the strict run included; no
  // hypothesis of t214 is read. The alternative is one edit of this rule (t214-outside-order-taken).
  syntax Bool ::= nonExecInOrder() [function, total, symbol(nonExecInOrder)]
  rule [t214-in-order]: nonExecInOrder() => true
  syntax List ::= execOnly(List) [function, total, symbol(execOnly)]
                | nonExecOnly(List) [function, total, symbol(nonExecOnly)]
  rule execOnly(.List) => .List
  rule execOnly(ListItem(E:EqAx) Es) => #if isNonExec(E) #then execOnly(Es) #else ListItem(E) execOnly(Es) #fi
  rule nonExecOnly(.List) => .List
  rule nonExecOnly(ListItem(E:EqAx) Es) => #if isNonExec(E) #then ListItem(E) nonExecOnly(Es) #else nonExecOnly(Es) #fi
  rule valued(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es)
    => settled(Cx, F, Vs, withEqualities(Cx, Sg, Stk, Vs, cxEqualities(Cx, F), oneOf(Cx, ordered(nonExecInOrder(), Cx, Sg, Stk, F, Vs, Es))))
  syntax EvRes ::= ordered(Bool, Ctx, Map, List, KoreSymbolId, KorePatterns, List) [function, total, symbol(ordered)]
  rule ordered(true, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es) => walk(Cx, Sg, Stk, F, Vs, Es, noLeast)
  rule ordered(false, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es)
    => outside(Cx, Sg, Stk, Vs, nonExecOnly(Es), walk(Cx, Sg, Stk, F, Vs, execOnly(Es), noLeast))
  rule outside(_, _, _, _, .List, R) => R
  rule outside(Cx, Sg, Stk, Vs:KorePatterns, ListItem(E:EqAx) Es, R)
    => outside(Cx, Sg, Stk, Vs, Es, meetEv(Cx, R, eqValue(Cx, Sg, Stk, E, jdgEq(Cx, Sg, Stk, E, Vs))))
  syntax EvRes ::= eqValue(Ctx, Map, List, EqAx, EqJd) [function, total, symbol(eqValue)]
  rule eqValue(Cx, Sg, Stk, eqn(_, _, _, _, Q:KorePattern, _), eqHolds(Th)) => memberVals(Cx, Sg, Stk, ListItem(mem(Th, Q)))
  rule eqValue(_, _, _, _, eqFails) => evNoMember
  rule eqValue(_, _, _, _, eqStop(X)) => X
  rule oneOf(Cx, vals(L)) => onlyValue(Cx, distinct(L, .List))
  rule oneOf(_, E) => E requires notBool isValue(E)
  rule settled(Cx, F:KoreSymbolId, Vs:KorePatterns, evNoMember) => uncovered(Cx, F, Vs)
  rule settled(Cx, F:KoreSymbolId, _, vals(.List)) => #if oneValueWhy(cxFa(Cx), F) ==K noWhy #then evNoModel #else vals(.List) #fi
  rule settled(_, _, _, E) => E [owise]

  // The equalities of f at Vs (section 6), each judged as an equation is (jdgEq), against the
  // value R the equations give. An equality that applies states that its right side's value set
  // is f's at Vs. Beside a value the restricted equations state, a different one is no model,
  // ruled by kk:t12-eq-priority-owise [ruling.kore] (3rd bullet; kk:t401-inj-ctor-distinct
  // [ruling.kore] (7)): nomodel(kk:t12-eq-priority-owise). Where no equation states a value, the
  // first equality that applies does, and another that differs from it is no model by no entry
  // (noModelAnswer).
  syntax EvRes ::= withEqualities(Ctx, Map, List, KorePatterns, List, EvRes)   [function, total, symbol(withEqualities)]
                 | equalities(Ctx, Map, List, KorePatterns, List, EvRes, Bool) [function, total, symbol(equalities)]   // .., whether R is the equations'
                 | against(Ctx, EvRes, EvRes, Bool)                       [function, total, symbol(against)]
                 | agreed(Jd, EvRes, Bool)                                [function, total, symbol(agreed)]
  rule withEqualities(Cx, Sg, Stk, Vs:KorePatterns, Qs, R) => equalities(Cx, Sg, Stk, Vs, Qs, R, R =/=K evNoMember)
  rule equalities(_, _, _, _, .List, R, _) => R
  rule equalities(Cx, Sg, Stk, Vs:KorePatterns, ListItem(E:EqAx) Es, R, B)
    => equalities(Cx, Sg, Stk, Vs, Es, against(Cx, R, oneOf(Cx, eqValue(Cx, Sg, Stk, E, jdgEq(Cx, Sg, Stk, E, Vs))), B), B)
  rule against(_, R, evNoMember, _) => R
  rule against(_, evNoMember, U, _) => U requires U =/=K evNoMember
  rule against(Cx, vals(W), vals(U), Ruled) => agreed(sameSets(cxFa(Cx), vals(W), vals(U)), vals(W), Ruled)
  rule against(_, R, U, _) => worseEv(R, U)
    requires R =/=K evNoMember andBool U =/=K evNoMember andBool (notBool isValue(R) orBool notBool isValue(U))
  rule agreed(jHolds, R, _) => R
  rule agreed(jFails, _, true) => evNoModelAt(eqPriorityOwise())
  rule agreed(jFails, _, false) => evNoModel
  rule agreed(jStop(X), _, _) => X

  // The walk by number. Lo is the number last judged (noLeast before the first).
  syntax Least ::= nextAbove(List, Map, Least, Least) [function, total, symbol(nextAbove)]   // equations, readings, Lo, the least found
  syntax Bool  ::= above(Int, Least)                  [function, total, symbol(above)]
  syntax List  ::= eqsNumbered(List, Map, Int)        [function, total, symbol(eqsNumbered)]
  rule above(_, noLeast) => true
  rule above(N, least(L)) => numLess(L, N)
  rule nextAbove(.List, _, _, B) => B
  rule nextAbove(ListItem(E:EqAx) Es, Sg, Lo, noLeast) => nextAbove(Es, Sg, Lo, least(eqNumber(E, Sg)))
    requires above(eqNumber(E, Sg), Lo)
  rule nextAbove(ListItem(E:EqAx) Es, Sg, Lo, least(B)) => nextAbove(Es, Sg, Lo, least(eqNumber(E, Sg)))
    requires above(eqNumber(E, Sg), Lo) andBool numLess(eqNumber(E, Sg), B)
  rule nextAbove(ListItem(_) Es, Sg, Lo, B) => nextAbove(Es, Sg, Lo, B) [owise]
  rule eqsNumbered(.List, _, _) => .List
  rule eqsNumbered(ListItem(E:EqAx) Es, Sg, N) => ListItem(E) eqsNumbered(Es, Sg, N) requires eqNumber(E, Sg) ==Int N
  rule eqsNumbered(ListItem(_) Es, Sg, N) => eqsNumbered(Es, Sg, N) [owise]

  // The members found at a number (mem(Th, Q): the valuation under which the premise holds, the
  // right side), and the verdict on the others: jHolds where every other failed, jStop where one
  // has no verdict.
  syntax Mem ::= mem(Map, KorePattern) [symbol(mem)]
  syntax Lv  ::= lv(List, Jd)          [symbol(lv)]
  syntax EqJd ::= eqHolds(Map) [symbol(eqHolds)]
                | "eqFails"    [symbol(eqFails)]
                | eqStop(EvRes) [symbol(eqStop)]
  syntax EvRes ::= walk(Ctx, Map, List, KoreSymbolId, KorePatterns, List, Least)      [function, total, symbol(walk)]
                 | walkAt(Ctx, Map, List, KoreSymbolId, KorePatterns, List, Least)    [function, total, symbol(walkAt)]
                 | levelDone(Ctx, Map, List, KoreSymbolId, KorePatterns, List, Int, Lv) [function, total, symbol(levelDone)]
  syntax Lv ::= judgeLevel(Ctx, Map, List, KorePatterns, List, Lv) [function, total, symbol(judgeLevel)]
              | addLv(Lv, EqAx, EqJd)                             [function, total, symbol(addLv)]
  rule walk(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, Lo) => walkAt(Cx, Sg, Stk, F, Vs, Es, nextAbove(Es, Sg, Lo, noLeast))
  rule walkAt(_, _, _, _, _, _, noLeast) => evNoMember
  rule walkAt(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, least(N))
    => levelDone(Cx, Sg, Stk, F, Vs, Es, N, judgeLevel(Cx, Sg, Stk, Vs, eqsNumbered(Es, Sg, N), lv(.List, jHolds)))
  rule levelDone(_, _, _, _, _, _, _, lv(_, jStop(E))) => E
  rule levelDone(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, N, lv(Ms, jHolds)) => levelValue(Cx, Sg, Stk, F, Vs, Es, N, memberVals(Cx, Sg, Stk, Ms))
    requires Ms =/=K .List
  // The value the members of the least number state. A member applied, so the walk stops at its
  // number whatever its value, an empty one included: an equation whose ensures is false still
  // applies and blocks its larger siblings (kk:t15-eq-ensures (3)).
  syntax EvRes ::= levelValue(Ctx, Map, List, KoreSymbolId, KorePatterns, List, Int, EvRes) [function, total, symbol(levelValue)]
  rule levelValue(_, _, _, _, _, _, _, vals(.List)) => vals(.List)
  rule levelValue(_, _, _, _, _, _, _, E) => E [owise]
  rule levelDone(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, N, lv(.List, jHolds)) => walk(Cx, Sg, Stk, F, Vs, Es, least(N))
  rule levelDone(_, _, _, _, _, _, _, _) => evStop(unsupported(ticketEqS1())) [owise]   // no Lv is built with jFails

  rule judgeLevel(_, _, _, _, .List, A) => A
  rule judgeLevel(Cx, Sg, Stk, Vs:KorePatterns, ListItem(E:EqAx) Es, A)
    => judgeLevel(Cx, Sg, Stk, Vs, Es, addLv(A, E, jdgEq(Cx, Sg, Stk, E, Vs)))
  rule addLv(lv(Ms, J), eqn(_, _, _, _, Q:KorePattern, _), eqHolds(Th)) => lv(Ms ListItem(mem(Th, Q)), J)
  rule addLv(A, _, eqFails) => A
  rule addLv(lv(Ms, J), _, eqStop(X)) => lv(Ms, jAnd(J, jStop(X)))

  // One equation at Vs: its argument patterns matched against Vs (each Ti a term of
  // constructor-like symbols and variables; a function symbol there is unsupported), then its
  // premise judged with the valuation matching gives. An argument apart from its pattern, or a
  // variable matched twice at two apart values, makes the premise fail, whatever another argument
  // answers. The matcher is the step's (section 4), with its fact-based verdicts.
  syntax EqJd ::= jdgEq(Ctx, Map, List, EqAx, KorePatterns)       [function, total, symbol(jdgEq)]
                | argsJd(Ctx, Map, List, KorePattern, Acc)        [function, total, symbol(argsJd)]
                | eqOf(PJ)                                        [function, total, symbol(eqOf)]
  rule jdgEq(Cx, Sg, Stk, eqn(_, _, Ts:KorePatterns, P:KorePattern, _, _), Vs:KorePatterns)
    => argsJd(Cx, Sg, Stk, P, matchArgs(cxFa(Cx), Ts, Vs, acc(.Map, false, false, noWhy)))
    requires ctorTerms(cxSy(Cx), cxAt(Cx), Ts, true)
  rule jdgEq(_, _, _, _, _) => eqStop(evStop(unsupported(ticketEqS1()))) [owise]
  rule argsJd(_, _, _, _, acc(_, B, C, _)) => eqFails requires B orBool C
  rule argsJd(_, _, _, _, acc(_, false, false, why(A:Answer))) => eqStop(evStop(A))
  rule argsJd(Cx, Sg, Stk, P:KorePattern, acc(Th, false, false, noWhy)) => eqOf(conj(Cx, Sg, Stk, Th, conjOf(P)))
  rule eqOf(pj(Th, jHolds)) => eqHolds(Th)
  rule eqOf(pj(_, jFails)) => eqFails
  rule eqOf(pj(_, jStop(E))) => eqStop(E)

  // The value at Vs: the members' right-side values at their valuations, taken together (meetEv).
  // Each member is an axiom of its own, f(Vs) = Qi under its premise, and the axioms of a theory
  // conjoin: where the premises of members Qi and Qj hold at Vs, every model has f(Vs) denote Qi's
  // value set and Qj's, so the two sets are one set in it (k-rust-a8's ruling, KDROWS3). Two
  // empty sets are one; an empty set beside a term that denotes an element is no model, as
  // twoValues answers two apart elements (sameSets reads that term's existence, someIn); two
  // non-empty sets are put together and read once each by oneOf below, where the bound of
  // function{}() and the conjunction ask the same: one element, the same in both. Before KDROWS3
  // memberVals took the union, under which an empty member beside a valued one gave the valued
  // one's value.
  // A member whose right side is exactly an application being evaluated (Stk), as f(a) = f(a) or
  // the cycle f(a) = g(a), g(a) = f(a), applies (kk:t11-eq-applies) and restricts its siblings, as
  // every member does, but fixes no value: it states an equality of the application with one
  // whose value is the one sought. It adds nothing (evNoMember); where every member is such, no
  // value is named, and the point is the uncovered one (kk:t13-fn-no-equation,
  // kk:t14-total-no-equation: an application whose applying equations fix no value is the same
  // point, an unnamed value where its one-value fact is written). A re-entry under a context (f(a) = s(f(a))) or through a premise is
  // unsupported(KK-EQ-CYCLE) (apply).
  // The terms, once each, are one element at most, by the bound function{}() carries
  // (kk:t244-eq-many-valued-no-functional [ruling.kore] (5)) (oneOf): two terms must each denote
  // one element (termsValuesWhy), and where they are apart the bound is broken and the theory has
  // no model there (kk:t248-owise-beside-prio200, kk:t210-eq-several-owise,
  // kk:t244-eq-many-valued-no-functional). Whether two terms are apart is read from the apart
  // facts, never from their spelling; a missing fact gives its answer, as matching does
  // (section 4).
  syntax EvRes ::= memberVals(Ctx, Map, List, List)            [function, total, symbol(memberVals)]
                 | memberVal(Ctx, Map, List, Map, KorePattern) [function, total, symbol(memberVal)]
                 | onlyValue(Ctx, List)                        [function, total, symbol(onlyValue)]
                 | twoValues(Why, Match)                       [function, total, symbol(twoValues)]
  rule memberVals(_, _, _, .List) => evNoMember
  rule memberVals(Cx, Sg, Stk, ListItem(mem(Th, Q:KorePattern)) Ms) => meetEv(Cx, memberVal(Cx, Sg, Stk, Th, Q), memberVals(Cx, Sg, Stk, Ms))
  // Two members' values together. evNoMember (a member that fixes no value) adds nothing; an
  // answer that is no value stands as in a union (unionEv), the operands' order changing nothing.
  syntax EvRes ::= meetEv(Ctx, EvRes, EvRes) [function, total, symbol(meetEv)]
                 | meetJd(Jd)                [function, total, symbol(meetJd)]
  rule meetEv(_, evNoMember, E) => E
  rule meetEv(_, E, evNoMember) => E requires E =/=K evNoMember
  rule meetEv(_, vals(.List), vals(.List)) => vals(.List)
  rule meetEv(_, vals(L1), vals(L2)) => vals(L1 L2) requires L1 =/=K .List andBool L2 =/=K .List
  rule meetEv(Cx, vals(.List), vals(L)) => meetJd(sameSets(cxFa(Cx), vals(.List), vals(L))) requires L =/=K .List
  rule meetEv(Cx, vals(L), vals(.List)) => meetJd(sameSets(cxFa(Cx), vals(.List), vals(L))) requires L =/=K .List
  rule meetEv(_, E1, E2) => worseEv(E1, E2)
    requires notBool isValue(E1) andBool notBool isValue(E2) andBool E1 =/=K evNoMember andBool E2 =/=K evNoMember
  rule meetEv(_, E1, E2) => E1 requires notBool isValue(E1) andBool isValue(E2) andBool E1 =/=K evNoMember
  rule meetEv(_, E1, E2) => E2 requires isValue(E1) andBool notBool isValue(E2) andBool E2 =/=K evNoMember
  // The empty set against the other member's: equal, the value is empty; apart, no model; not
  // told, the missing fact's answer.
  rule meetJd(jHolds) => vals(.List)
  rule meetJd(jFails) => evNoModel
  rule meetJd(jStop(E)) => E
  rule meetJd(_) => evStop(unsupported(ticketEqS1())) [owise]
  rule memberVal(Cx, Sg, Stk, Th, Q:KorePattern)
    => memberValBy(selfRef(Cx, Stk, bareRhs(Q), evArgsOf(Cx, Sg, Stk, Th, bareRhs(Q))), Cx, Sg, Stk, Th, Q)
  // Dispatch by rule, not #if: a branch holding the context is never left for a backend to skip.
  syntax EvRes ::= memberValBy(Bool, Ctx, Map, List, Map, KorePattern) [function, total, symbol(memberValBy)]
  rule memberValBy(true, _, _, _, _, _) => evNoMember
  rule memberValBy(false, Cx, Sg, Stk, Th, Q:KorePattern) => ev(Cx, Sg, Stk, Th, Q)
  // The right side without an ensures of \top, and whether it is exactly an application of a
  // function symbol whose arguments' values make an application on the stack.
  syntax KorePattern ::= bareRhs(KorePattern) [function, total, symbol(bareRhs)]
  rule bareRhs(\and { _:KoreSort } ( `kore'Patterns`(P:KorePattern, `kore'Patterns`(\top { _:KoreSort } ( ), .KorePatterns)) )) => P
  rule bareRhs(P:KorePattern) => P [owise]
  syntax EvArgs ::= evArgsOf(Ctx, Map, List, Map, KorePattern) [function, total, symbol(evArgsOf)]
  rule evArgsOf(Cx, Sg, Stk, Th, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns)) => evArgs(Cx, Sg, Stk, Th, Ps)
    requires fnSym(cxSy(Cx), cxAt(Cx), G)
  rule evArgsOf(_, _, _, _, _) => argNone [owise]
  syntax Bool ::= selfRef(Ctx, List, KorePattern, EvArgs) [function, total, symbol(selfRef)]
  rule selfRef(_, Stk, `kore'App`(G:KoreSymbolId, .KoreSorts, _:KorePatterns), argVals(Ws)) => `kore'App`(G, .KoreSorts, Ws) in Stk
  rule selfRef(_, _, _, _) => false [owise]
  rule onlyValue(_, .List) => vals(.List)
  rule onlyValue(_, ListItem(V:KorePattern)) => vals(ListItem(V))
  rule onlyValue(Cx, ListItem(V1:KorePattern) ListItem(V2:KorePattern) _)
    => twoValues(termsValuesWhy(cxFa(Cx), ListItem(V1) ListItem(V2)), match(cxFa(Cx), V1, V2))
  rule twoValues(why(A:Answer), _) => evStop(A)
  rule twoValues(noWhy, apart) => evNoModel
  rule twoValues(noWhy, undecided(A:Answer)) => evStop(A)
  rule twoValues(noWhy, matched(_)) => evStop(unsupported(ticketEqS1()))   // two distinct ground terms never match

  syntax List ::= distinct(List, List) [function, total, symbol(distinct)]   // the terms once each, in order
  rule distinct(.List, Acc) => Acc
  rule distinct(ListItem(V) L, Acc) => distinct(L, Acc ListItem(V)) requires notBool V in Acc
  rule distinct(ListItem(V) L, Acc) => distinct(L, Acc) requires V in Acc

  // An application at which no equation states a value and no equality applies, in this order:
  //   - a sentence this definition does not read applies f (unreadSyms): it may state something
  //     here, and open would claim that the readings alone decide the end, so unsupported
  //     (KK-EQ-OFF-FORM);
  //   - f's one-value fact is written: a value exists and the text names none
  //     (kk:t14-total-no-equation). The value is the unnamed application itself (unnamedValue),
  //     which the run carries; a match that reads which element it is answers silentAnswer
  //     (section 4);
  //   - f carries functional{}() and oneValueWhy gives no one-value fact: the attribute adds nothing
  //     more here, and the tests below decide (rule [t397-functional-uncovered]). Under
  //     kk:t397-functional-attribute-alone's default functional-axiom, which kore.k computes
  //     (section 3, "the decided defaults"), oneValueWhy gives the fact wherever f carries the
  //     attribute, so the second test holds first and this rule is not reached; under the
  //     alternative stated-laws-only (mutation t397-stated-laws-only-taken) the attribute states
  //     nothing, and f is read as if it did not carry it. (Before KDEFAULTS this answered
  //     openAt of t397.);
  //   - f carries total{}() and no fact is written: no entry rules it (KK-EQ-TOTAL-ATTR);
  //   - otherwise f(Vs) denotes at most one element (function{}()), and whether none or which is
  //     kk:t13-fn-no-equation's point, which the registry decides (rule [t13-rest], below).
  // kk:t13-fn-no-equation's decided default (KDEFAULTS, KD-DECIDE4; k-rust-a8's ruling (A) of
  // 2026-11-27): parameter function-application-without-equation, default rest. No sentence closes
  // f's graph to its equations and none gives the application a value, so in each interpretation
  // f(Vs) is none or one element, as that interpretation gives, and the text holds only what holds
  // under every choice. Rest computes nothing there (k-rust-a8, KDROWS3): the application stays
  // unevaluated, a residual of unknown definedness (residual, beside unnamedValue), which denotes in each
  // model exactly the value that model gives. Where the run inspects it (a left side matched
  // against it), the end is conditioned on a term fact, and the answer there is silentAnswer's
  // (unnamedApart, section 4) until kore.k's end writer writes the conditioned normal form
  // (../SCHEMA.md 2.3). Computed in every run, the strict run included; no hypothesis of t13 is
  // read. The alternatives are edits of the rule: closure-none (no value, t13-closure-none-taken)
  // and any-member (the one unnamed element, t13-any-member-taken). Before KD-DECIDE4 this answered
  // openAt of t13, KK-EQ-OPEN-SET-PARTIAL; from KD-DECIDE4 to KDROWS3, silentAnswer at the point.
  syntax EvRes ::= uncovered(Ctx, KoreSymbolId, KorePatterns) [function, total, symbol(uncovered)]
  rule uncovered(Cx, F:KoreSymbolId, Vs:KorePatterns)
    => uncoveredBy(F, Vs, cxUnread(Cx, F), oneValueWhy(cxFa(Cx), F) ==K noWhy,
                   symHas(cxAt(Cx), F, #token("functional", "KoreId")), symHas(cxAt(Cx), F, #token("total", "KoreId")))
  // Each test is made, and the first that holds decides (dispatch by rule, not #if).
  syntax EvRes ::= uncoveredBy(KoreSymbolId, KorePatterns, Bool, Bool, Bool, Bool) [function, total, symbol(uncoveredBy)]
  rule uncoveredBy(_, _, true, _, _, _) => evStop(unsupported(ticketOffForm()))
  rule uncoveredBy(F:KoreSymbolId, Vs:KorePatterns, false, true, _, _) => unnamedValue(F, Vs)
  rule [t397-functional-uncovered]: uncoveredBy(F:KoreSymbolId, Vs:KorePatterns, false, false, true, T:Bool)
    => uncoveredBy(F, Vs, false, false, false, T)
  rule uncoveredBy(_, _, false, false, false, true) => evStop(unsupported(ticketTotalAttr()))
  rule [t13-rest]: uncoveredBy(F:KoreSymbolId, Vs:KorePatterns, false, false, false, false) => residual(F, Vs, resUnknown)

  // ---- premises
  //
  // A premise is judged by evaluation, to jHolds (the full carrier), jFails (empty) or jStop(E),
  // no verdict. A function application inside it is evaluated as above. The connectives read:
  // \top, \bottom, \and, \or, \not, \implies; \equals, which holds iff its two sides' value sets
  // are equal (introduction-to-matching-logic.tex:880-885, quoted in kk:t11-eq-applies
  // [ruling.kore]), so two empty sets are equal, and \equals(e, true) with e empty fails: an
  // undefined requires means the equation does not apply (kk:c14-fn-undef-requires); \in(X, T),
  // X's value matched against T, which binds T's variables where it stands as a conjunct, and
  // otherwise holds iff the two sides share the one element; \ceil, which holds iff its operand's
  // set is not empty (tex:840-845); \floor of a predicate, which is the predicate; \exists x. B,
  // only where x is bound by an \in conjunct of B (the kompiled owise premise). \and and \or
  // commute (NORTH-STAR, canonical forms): a failing conjunct decides an \and and a holding
  // disjunct an \or, whatever the other operands answer; otherwise the worse no-value answer.
  syntax Jd ::= "jHolds"     [symbol(jHolds)]
              | "jFails"     [symbol(jFails)]
              | jStop(EvRes) [symbol(jStop)]
  syntax Jd ::= jAnd(Jd, Jd) [function, total, symbol(jAnd)]
              | jOr(Jd, Jd)  [function, total, symbol(jOr)]
              | jNot(Jd)     [function, total, symbol(jNot)]
  rule jAnd(jFails, _) => jFails
  rule jAnd(J, jFails) => jFails requires J =/=K jFails
  rule jAnd(jHolds, J) => J requires J =/=K jFails
  rule jAnd(jStop(E), jHolds) => jStop(E)
  rule jAnd(jStop(E1), jStop(E2)) => jStop(worseEv(E1, E2))
  rule jOr(jHolds, _) => jHolds
  rule jOr(J, jHolds) => jHolds requires J =/=K jHolds
  rule jOr(jFails, J) => J requires J =/=K jHolds
  rule jOr(jStop(E), jFails) => jStop(E)
  rule jOr(jStop(E1), jStop(E2)) => jStop(worseEv(E1, E2))
  rule jNot(jHolds) => jFails
  rule jNot(jFails) => jHolds
  rule jNot(jStop(E)) => jStop(E)

  // A conjunction, with its \in conjuncts binding: pj(Th, J), the valuation the \in conjuncts
  // extend Th to, and the verdict. Each \in(X, T) whose X is bound and whose T is a term of
  // constructor-like symbols and variables binds T's variables by matching T against X's value
  // (apart: it fails; a variable already bound at an apart value: it fails); every other conjunct
  // is judged after, at the valuation the bindings give.
  syntax PJ ::= pj(Map, Jd) [symbol(pj)]
  syntax PJ ::= conj(Ctx, Map, List, Map, List)               [function, total, symbol(conj)]
              | bindIns(Ctx, Map, List, Map, List, List, Jd)  [function, total, symbol(bindIns)]   // .., Th, to read, the rest, verdict
              | bindTo(Ctx, Map, List, List, List, PJ)        [function, total, symbol(bindTo)]
              | merged(Facts, Map, Map, List, Jd)             [function, total, symbol(merged)]
              | judgeRest(Ctx, Map, List, List, PJ)           [function, total, symbol(judgeRest)]
  syntax List ::= conjOf(KorePattern)  [function, total, symbol(conjOf)]
                | conjAll(KorePatterns) [function, total, symbol(conjAll)]
  rule conjOf(\and { _:KoreSort } ( Ps:KorePatterns )) => conjAll(Ps)
  rule conjOf(P:KorePattern) => ListItem(P) [owise]
  rule conjAll(.KorePatterns) => .List
  rule conjAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => conjOf(P) conjAll(Ps)

  rule conj(Cx, Sg, Stk, Th, Cs) => bindIns(Cx, Sg, Stk, Th, Cs, .List, jHolds)
  rule bindIns(Cx, Sg, Stk, Th, .List, Rest, J) => judgeRest(Cx, Sg, Stk, Rest, pj(Th, J))
  rule bindIns(Cx, Sg, Stk, Th, ListItem(\in { S1:KoreSort , S2:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , T:KorePattern )) Cs, Rest, J)
    => bindBy(`kore'ElemVar`(X, S) in_keys(Th), ctorTerm(cxSy(Cx), cxAt(Cx), T, true), Cx, Sg, Stk, Th,
              \in { S1 , S2 } ( `kore'ElemVar`(X, S) , T ), Cs, Rest, J)
  rule bindIns(Cx, Sg, Stk, Th, ListItem(C) Cs, Rest, J) => bindIns(Cx, Sg, Stk, Th, Cs, Rest ListItem(C), J) [owise]
  // Dispatch by rule (applyBy): an \in conjunct that binds, or one judged after.
  syntax PJ ::= bindBy(Bool, Bool, Ctx, Map, List, Map, KorePattern, List, List, Jd) [function, total, symbol(bindBy)]
  rule bindBy(true, true, Cx, Sg, Stk, Th, \in { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , T:KorePattern ), Cs, Rest, J)
    => bindTo(Cx, Sg, Stk, Cs, Rest, boundBy(cxFa(Cx), Th, match(cxFa(Cx), T, {Th:Map [ `kore'ElemVar`(X, S) ]}:>KorePattern), J))
  rule bindBy(_, _, Cx, Sg, Stk, Th, C:KorePattern, Cs, Rest, J) => bindIns(Cx, Sg, Stk, Th, Cs, Rest ListItem(C), J) [owise]
  rule bindTo(Cx, Sg, Stk, Cs, Rest, pj(Th, J)) => bindIns(Cx, Sg, Stk, Th, Cs, Rest, J)

  syntax PJ ::= boundBy(Facts, Map, Match, Jd) [function, total, symbol(boundBy)]
  rule boundBy(Fa, Th, matched(Th2), J) => merged(Fa, Th, Th2, keys_list(Th2), J)
  rule boundBy(_, Th, apart, J) => pj(Th, jAnd(J, jFails))
  rule boundBy(_, Th, undecided(A:Answer), J) => pj(Th, jAnd(J, jStop(evStop(A))))
  // The bindings added; a variable bound before at another value compared with it. The verdict
  // is a conjunction, so the order of the keys does not change it.
  rule merged(_, Th, _, .List, J) => pj(Th, J)
  rule merged(Fa, Th, Th2, ListItem(V) Vs, J) => merged(Fa, Th:Map [ V <- Th2:Map [ V ] ], Th2, Vs, J)
    requires notBool V in_keys(Th)
  rule merged(Fa, Th, Th2, ListItem(V) Vs, J) => merged(Fa, Th, Th2, Vs, J)
    requires V in_keys(Th) andBool Th:Map [ V ] ==K Th2:Map [ V ]
  rule merged(Fa, Th, Th2, ListItem(V) Vs, J)
    => merged(Fa, Th, Th2, Vs, jAnd(J, sameOne(match(Fa, {Th:Map [ V ]}:>KorePattern, {Th2:Map [ V ]}:>KorePattern))))
    requires V in_keys(Th) andBool Th:Map [ V ] =/=K Th2:Map [ V ]
  syntax Jd ::= sameOne(Match) [function, total, symbol(sameOne)]
  rule sameOne(apart) => jFails
  rule sameOne(undecided(A:Answer)) => jStop(evStop(A))
  rule sameOne(matched(_)) => jHolds

  rule judgeRest(_, _, _, .List, R) => R
  rule judgeRest(Cx, Sg, Stk, ListItem(C:KorePattern) Cs, pj(Th, J)) => judgeRest(Cx, Sg, Stk, Cs, pj(Th, jAnd(J, jdg(Cx, Sg, Stk, Th, C))))

  syntax Jd ::= jdg(Ctx, Map, List, Map, KorePattern)       [function, total, symbol(jdg)]
              | jdgOr(Ctx, Map, List, Map, KorePatterns)    [function, total, symbol(jdgOr)]
              | jdOf(PJ)                                    [function, total, symbol(jdOf)]
  rule jdOf(pj(_, J)) => J
  rule jdg(_, _, _, _, \top { _:KoreSort } ( )) => jHolds
  rule jdg(_, _, _, _, \bottom { _:KoreSort } ( )) => jFails
  rule jdg(Cx, Sg, Stk, Th, \and { S:KoreSort } ( Ps:KorePatterns )) => jdOf(conj(Cx, Sg, Stk, Th, conjOf(\and { S } ( Ps ))))
  rule jdg(Cx, Sg, Stk, Th, \or { _:KoreSort } ( Ps:KorePatterns )) => jdgOr(Cx, Sg, Stk, Th, Ps)
  rule jdg(Cx, Sg, Stk, Th, \not { _:KoreSort } ( P:KorePattern )) => jNot(jdg(Cx, Sg, Stk, Th, P))
  rule jdg(Cx, Sg, Stk, Th, \implies { _:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => jOr(jNot(jdg(Cx, Sg, Stk, Th, P)), jdg(Cx, Sg, Stk, Th, Q))
  rule jdg(Cx, Sg, Stk, Th, \equals { _:KoreSort , _:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => sameSets(cxFa(Cx), ev(Cx, Sg, Stk, Th, P), ev(Cx, Sg, Stk, Th, Q))
  rule jdg(Cx, Sg, Stk, Th, \in { _:KoreSort , _:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => inSets(cxFa(Cx), ev(Cx, Sg, Stk, Th, P), ev(Cx, Sg, Stk, Th, Q))
  rule jdg(Cx, Sg, Stk, Th, \ceil { _:KoreSort , _:KoreSort } ( P:KorePattern )) => ceilOf(cxFa(Cx), ev(Cx, Sg, Stk, Th, P))
  rule jdg(Cx, Sg, Stk, Th, \floor { _:KoreSort , _:KoreSort } ( P:KorePattern )) => jdg(Cx, Sg, Stk, Th, P)
    requires isPred(P)
  rule jdg(Cx, Sg, Stk, Th, \exists { _:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , B:KorePattern ))
    => jdOf(conj(Cx, Sg, Stk, removeAll(Th, SetItem(`kore'ElemVar`(X, S))), conjOf(B)))
  rule jdg(_, _, _, _, _) => jStop(evStop(unsupported(ticketEqS1()))) [owise]
  rule jdgOr(_, _, _, _, .KorePatterns) => jFails
  rule jdgOr(Cx, Sg, Stk, Th, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => jOr(jdg(Cx, Sg, Stk, Th, P), jdgOr(Cx, Sg, Stk, Th, Ps))

  // Two value sets compared. Each term must denote one element where the verdict rests on it
  // (termsValuesWhy); two terms are one element where they match (the same ground term), two
  // where they are apart (section 4).
  syntax Jd ::= sameSets(Facts, EvRes, EvRes)  [function, total, symbol(sameSets)]
              | inSets(Facts, EvRes, EvRes)    [function, total, symbol(inSets)]
              | ceilOf(Facts, EvRes)           [function, total, symbol(ceilOf)]
              | sameTerms(Facts, KorePattern, KorePattern) [function, total, symbol(sameTerms)]
              | someOf(Why)                    [function, total, symbol(someOf)]
              | noneOf(Why)                    [function, total, symbol(noneOf)]
  rule sameSets(_, E1, E2) => jStop(worseEv(E1, E2)) requires notBool isValue(E1) andBool notBool isValue(E2)
  rule sameSets(_, E1, E2) => jStop(E1) requires notBool isValue(E1) andBool isValue(E2)
  rule sameSets(_, E1, E2) => jStop(E2) requires isValue(E1) andBool notBool isValue(E2)
  rule sameSets(_, vals(.List), vals(.List)) => jHolds
  // Against the empty set only V's existence is read (someIn, section 3; KDEFAULTS's t464 rule).
  rule sameSets(Fa, vals(.List), vals(ListItem(V:KorePattern))) => noneOf(someIn(Fa, V))
  rule sameSets(Fa, vals(ListItem(V:KorePattern)), vals(.List)) => noneOf(someIn(Fa, V))
  rule sameSets(Fa, vals(ListItem(V1:KorePattern)), vals(ListItem(V2:KorePattern))) => sameTerms(Fa, V1, V2)
  rule sameSets(_, _, _) => jStop(evStop(unsupported(ticketEqS1()))) [owise]
  rule inSets(Fa, E1, E2) => sameSets(Fa, E1, E2) requires notBool isValue(E1) orBool notBool isValue(E2)
  rule inSets(_, vals(.List), vals(_)) => jFails
  rule inSets(_, vals(ListItem(_)), vals(.List)) => jFails
  rule inSets(Fa, vals(ListItem(V1:KorePattern)), vals(ListItem(V2:KorePattern))) => sameTerms(Fa, V1, V2)
  rule inSets(_, _, _) => jStop(evStop(unsupported(ticketEqS1()))) [owise]
  rule ceilOf(_, E) => jStop(E) requires notBool isValue(E)
  rule ceilOf(_, vals(.List)) => jFails
  rule ceilOf(Fa, vals(ListItem(V:KorePattern))) => someOf(someIn(Fa, V))   // existence only (someIn)
  rule ceilOf(_, _) => jStop(evStop(unsupported(ticketEqS1()))) [owise]
  rule sameTerms(_, V1:KorePattern, V2:KorePattern) => jHolds requires V1 ==K V2
  rule sameTerms(Fa, V1:KorePattern, V2:KorePattern) => gateJd(termsValuesWhy(Fa, ListItem(V1) ListItem(V2)), sameOne(match(Fa, V1, V2)))
    requires V1 =/=K V2
  // A term known to denote one element is not empty (someOf holds, noneOf fails); otherwise the
  // verdict rests on the missing fact. gateJd(W, J): J where the terms are known to be one element
  // each, the missing fact's answer otherwise.
  rule someOf(noWhy) => jHolds
  rule someOf(why(A:Answer)) => jStop(evStop(A))
  rule noneOf(noWhy) => jFails
  rule noneOf(why(A:Answer)) => jStop(evStop(A))
  syntax Jd ::= gateJd(Why, Jd) [function, total, symbol(gateJd)]
  rule gateJd(noWhy, J) => J
  rule gateJd(why(A:Answer), _) => jStop(evStop(A))

  // ---------------------------------------------------------------- 8. readings and ends
  //
  // An open point is open only where its readings give different ends (../SCHEMA.md 2.3,
  // `open`). The run forks on no open point's readings: a fork (fork, branch) is of one reading,
  // a mark the rest of the run is under (pResid, pNarrow; evNeeds is made by these alone, section
  // 7), and its end is the end (endsOf).
  // The parameters:
  //   pNum(I, Id): the number of the equation axiom at place I, whose marks leave it open:
  //     Id kk:t409-priority-not-numeral (a priority attribute of another form; its readings
  //     unread-is-50, unstated and as-integer, kk:t409 [ruling.kore], read of the equation by its
  //     reason (6)). Its values are numbers, one of each class (numReadings), each set in turn
  //     while the application is valued (classVals, section 7), not forked on. Marks stating two or more numbers
  //     (kk:t410-two-priority-attributes, kk:t425-eq-owise-beside-another-priority) take the
  //     registry's decided defaults, the least candidate, and fork on none (eqDecidedNum, section 6);
  //   (pNonExec, kk:t214-eq-nonexec-owise's fork, is gone since KD-DECIDE4: the registry decides
  //     the point, in-order, and valued computes it, nonExecInOrder, section 7;)
  //   pBlocks: kk:t03-applied-rule-blocks's applied-blocks (true) or undefined-rhs-does-not-block
  //     (false), one reading for the text. Only a hypothesis fixes it (section 14); with none the
  //     run takes the registry's decided default, applied-blocks (blocksDefault, at the step's
  //     stepEmpty), and no fork is made on it.
  syntax Param ::= pNum(Int, String) [symbol(pNum)]
                 | "pBlocks"         [symbol(pBlocks)]
  // pResid(T) is no open point: it marks the application T as a residual (section 7, residual),
  // its one reading the residual's definedness. It is set by a fork of one reading, the one way an
  // evaluation passes a fact up to the readings the rest of the run is under.
                 | pResid(KorePattern) [symbol(pResid)]
  // pLive(I, Id) is no parameter: the readings hold under it the List of the classes of the number
  // of the equation at place I (Id kk:t409-priority-not-numeral) under which the run so far has a
  // model (section 7, [t409-unstated-ends]). pNarrow(I, Id, Ds) is no open point either: a fork of
  // one reading, as pResid's, whose reading is that List; it sets pLive(I, Id), and pAnyNum, so
  // that a second open number is KK-EQ-S1 as before. Ds are the no-model ends of the classes it
  // leaves out: where the run under the live classes ends in no model too, every class has none,
  // and the end's id is NOMODEL's over all of them (keptEnd), the left-out classes' first, in the
  // order the classes were evaluated.
                 | pLive(Int, String)  [symbol(pLive)]
                 | pNarrow(Int, String, List) [symbol(pNarrow)]
  // pAnyNum is no parameter: the readings hold under it the place of the equation whose number a
  // reading fixed, so that a second open number is told without reading the keys in an order
  // (keys_list's order is the implementation's).
                 | "pAnyNum"         [symbol(pAnyNum)]
  // The decided defaults (section 3, KDEFAULTS): no fork reads these; a hypothesis naming the
  // default fixes them (section 14), so a second reading of the point is a clash.
                 | "pTotalAttr"      [symbol(pTotalAttr)]
                 | "pInjectiveAttr"  [symbol(pInjectiveAttr)]
                 | "pCtorAttr"       [symbol(pCtorAttr)]
  syntax Map ::= withParam(Map, Param, KItem) [function, total, symbol(withParam)]
  rule withParam(Sg, pNum(I, Id), R) => (Sg:Map [ pNum(I, Id) <- R ])::Map [ pAnyNum <- I ]
  rule withParam(Sg, pNarrow(I, Id, _), R) => (Sg:Map [ pLive(I, Id) <- R ])::Map [ pAnyNum <- I ]
  rule withParam(Sg, Pm, R) => Sg:Map [ Pm <- R ] [owise]
  syntax String ::= entryOf(Param) [function, total, symbol(entryOf)]
  rule entryOf(pNum(_, Id)) => Id
  rule entryOf(pBlocks) => appliedBlocks()
  rule entryOf(pTotalAttr) => "kk:t464-total-attribute-alone"
  rule entryOf(pInjectiveAttr) => "kk:t493-injective-attribute-alone"
  rule entryOf(pCtorAttr) => ctorAlone()
  rule entryOf(pResid(_)) => "kk:t13-fn-no-equation"   // a residual's entry is the run's mark, not read
  rule entryOf(pLive(_, Id)) => Id
  rule entryOf(pNarrow(_, Id, _)) => Id

  syntax KItem ::= withReading(KItem, Param, KItem) [function, symbol(withReading)]
  rule withReading(begin(Cx, Rs, Sg, P:KorePattern), Pm, R) => begin(Cx, Rs, withParam(Sg, Pm, R), P)
  rule withReading(explore(Cx, Rs, Sg, Q, Seen, Fs, FL), Pm, R) => explore(Cx, Rs, withParam(Sg, Pm, R), Q, Seen, Fs, FL)

  // The numbers an equation's open number may have, as far as they part the run. The value of f
  // reads an equation's number only through its order against the numbers of f's other equation
  // axioms (the walk, section 7; kk:t12-eq-priority-owise [ruling.kore]: only f's own equations
  // restrict), so one number of each class of that order stands for the class. The one open form
  // is t409's (numOpen; t410's and t425's take their decided defaults, eqDecidedNum, section 6).
  //
  // kk:t409-priority-not-numeral's decided default (KDROWS3; k-rust-a8's ruling (A), 2026-11-27:
  // the no-hypothesis run is the decision): parameter priority-not-a-numeral, reading
  // kk:t409-priority-not-numeral#unstated. An attribute indicating a priority that states no
  // natural number gives its axiom a number no sentence names, and each interpretation fixes one;
  // a rank is a natural number (kk:t02-step-successors [ruling.kore] (1)). So the numbers the
  // equation may have are every natural number, and one of each class of the order against f's
  // other numbers stands for the class: below the least sibling number q1 (q1 - 1, where q1 is
  // above 0), each sibling number, one between two that leave a gap, and one above the largest;
  // and 0, the least natural number, which is of the first class or q1 itself, so that an equation
  // with no sibling still has one number to run at. These are interpretations of one reading, not
  // readings: their values combine at the application (rule [t409-unstated-ends], section 7),
  // never as the readings of an open point. Computed in every run, the strict run included; no hypothesis
  // of t409 is read. The alternatives are edits of this rule: unread-is-50 (50, or 200 where
  // owise{}() stands; t409-unread-is-50-taken) and as-integer (the signed integer the argument
  // states, which may lie below 0, where it states one; t409-as-integer-taken, which asIntOf
  // serves, read by no rule of kore.k as written).
  syntax List ::= numReadings(EqAx, List, Map)  [function, total, symbol(numReadings)]
                | addInt(List, Int)             [function, total, symbol(addInt)]
                | siblingNums(EqAx, List, Map)  [function, total, symbol(siblingNums)]
                | sortInts(List, List)          [function, total, symbol(sortInts)]
                | insertInt(Int, List)          [function, total, symbol(insertInt)]
                | classes(List)                 [function, total, symbol(classes)]
                | between(List)                 [function, total, symbol(between)]
                | asIntOf(List)                 [function, total, symbol(asIntOf)]
                | signedInt(String)             [function, total, symbol(signedInt)] | signedIntOf(String, String) [function, total, symbol(signedIntOf)]
                | allInts(List, List)           [function, total, symbol(allInts)]
  rule [t409-unstated]: numReadings(eqn(I, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, As), Es, Sg)
    => allInts(classes(sortInts(siblingNums(eqn(I, F, Ts, P, Q, As), Es, Sg), .List)) ListItem(0), .List)
  rule addInt(Acc, I) => #if I in Acc #then Acc #else Acc ListItem(I) #fi
  rule allInts(.List, Acc) => Acc
  rule allInts(ListItem(I:Int) L, Acc) => allInts(L, addInt(Acc, I))
  rule allInts(ListItem(_) L, Acc) => allInts(L, Acc) [owise]
  rule siblingNums(_, .List, _) => .List
  rule siblingNums(E:EqAx, ListItem(E2:EqAx) Es, Sg) => siblingNums(E, Es, Sg) requires placeOf(E2) ==Int placeOf(E)
  rule siblingNums(E:EqAx, ListItem(E2:EqAx) Es, Sg) => ListItem(eqNumber(E2, Sg)) siblingNums(E, Es, Sg) requires placeOf(E2) =/=Int placeOf(E)
  rule siblingNums(E:EqAx, ListItem(_) Es, Sg) => siblingNums(E, Es, Sg) [owise]
  rule sortInts(.List, Acc) => Acc
  rule sortInts(ListItem(I:Int) L, Acc) => sortInts(L, insertInt(I, Acc))
  rule sortInts(ListItem(_) L, Acc) => sortInts(L, Acc) [owise]
  rule insertInt(I, .List) => ListItem(I)
  rule insertInt(I, ListItem(J:Int) L) => #if I <Int J #then ListItem(I) ListItem(J) L
                                          #else #if I ==Int J #then ListItem(J) L #else ListItem(J) insertInt(I, L) #fi #fi
  rule insertInt(I, ListItem(J) L) => ListItem(J) insertInt(I, L) [owise]
  rule classes(.List) => .List
  rule classes(ListItem(Q:Int) Qs) => #if Q >Int 0 #then ListItem(Q -Int 1) #else .List #fi between(ListItem(Q) Qs)
  rule classes(ListItem(_) Qs) => classes(Qs) [owise]
  rule between(.List) => .List
  rule between(ListItem(Q:Int)) => ListItem(Q) ListItem(Q +Int 1)
  rule between(ListItem(Q:Int) ListItem(R:Int) Rs)
    => ListItem(Q) #if Q +Int 1 <Int R #then ListItem(Q +Int 1) #else .List #fi between(ListItem(R) Rs)
  rule between(_) => .List [owise]
  // as-integer's number: one priority attribute whose argument is a sign and digits.
  rule asIntOf(ListItem(`kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(S:KoreString, .KorePatterns))) L)
    => signedInt(unquote(kstring(S))) asIntOf(L)
    requires F ==K #token("priority", "KoreId")
  rule asIntOf(ListItem(_) L) => asIntOf(L) [owise]
  rule asIntOf(.List) => .List
  rule signedInt(S) => signedIntOf(substrString(S, 0, 1), substrString(S, 1, lengthString(S))) requires lengthString(S) >=Int 2 andBool digitsOnly(substrString(S, 1, lengthString(S)))
  rule signedInt(_) => .List [owise]   // H0b: one #if over the same tests before, dispatched by rule so no String2Int stands in an operand a backend may skip
  rule signedIntOf(C, D) => ListItem(0 -Int String2Int(D)) requires C ==String "-"   // reached only from signedInt's guard, D digits only
  rule signedIntOf(C, D) => ListItem(String2Int(D)) requires C ==String "+"
  rule signedIntOf(_, _) => .List [owise]

  // The end of a fork (section 5, fork, branch): the end of the run under the parameter's one
  // reading. Every fork is of one reading (evNeeds is made by residual's pResid and by
  // classesLive's pNarrow, section 7, each with one reading), so no fork compares ends: t409's
  // classes are interpretations of one reading, combined at the application (numNeedBy,
  // classesAt, rule [t409-unstated-ends], section 7), and no other point forks (the registry
  // decides t410, t425, t214, t03). Before KDRESID3 endsOf also combined the ends of several
  // readings (endsBy, constEnds, and their comparison by what the ends denote); no run reached it
  // once t409's fork was gone (KDROWS3c), and it was deleted; its Facts argument, which only that
  // comparison read, went with branch's rule for a second reading (KDRESID4). The classes of a t409
  // rule's number are compared by a comparison of their own, local to orderEnds (section 5).
  // No model is an end (../SCHEMA.md 2.3, nomodel); the id a kept no model carries is the common
  // one of every class, else none (NOMODEL).
  syntax RunEnd ::= endsOf(Param, List)              [function, total, symbol(endsOf)]
  // A residual's mark (pResid, section 7, residual) is one reading, no open point: the run under
  // it is the run, and its end the end.
  rule endsOf(pResid(_), ListItem(E:RunEnd)) => E
  rule endsOf(pNarrow(_, _, Ds), ListItem(E:RunEnd)) => narrowEnd(E, Ds)
  // The [owise] rule is no reading, a totality guard; no decided input reaches it. endsOf's one
  // caller is branch's rule (section 5), which passes the fork's Pm and endsInOrder of one RunEnd,
  // a List of one RunEnd (endInOrder is total at RunEnd), since that rule matches only where no
  // reading is left. Pm is that of an evNeeds(Pm, _) the run stopped at (begun, stepAt), and an
  // evNeeds is made in two places alone: residual, whose Pm is pResid(..), and classesLive, whose
  // Pm is narrowParam(E, ..) at E:EqAx, whose one constructor is eqn, so pNarrow(..). Every other
  // rule (needsOf, worseEv, classesAt, the evaluation's combinations) passes an evNeeds on as it
  // is. So the two rules above cover every input; a fork of two or more readings stops at branch
  // before endsOf, and a Param of another kind would need an evNeeds no rule makes.
  rule endsOf(_, _) => stopEnd(unsupported(ticketEndsUndecided())) [owise]
  syntax RunEnd ::= narrowEnd(RunEnd, List) [function, total, symbol(narrowEnd)]
  rule narrowEnd(E, ListItem(D:RunEnd) Ds) => keptEnd(D, Ds ListItem(E)) requires isNoModelEnd(E)
  rule narrowEnd(E, _) => E [owise]
  syntax Bool ::= isNoModelEnd(RunEnd) [function, total, symbol(isNoModelEnd)]
  rule isNoModelEnd(noModelEnd) => true
  rule isNoModelEnd(noModelEndAt(_)) => true
  rule isNoModelEnd(_) => false [owise]

  // ---------------------------------------------------------------- NOMODEL
  // k-rust-a8's ruling (a), 2026-11-25. Where every class of t409's number ends in no model (at
  // the application, classesAt, or the left-out classes beside the live ones', narrowEnd), the
  // end kept is no model. Its id is a function of the set of the classes' ends, not of the order
  // they ran in: nomodel(Id) where every class reaches no model under the one settled id Id
  // (noModelEndAt(Id)); otherwise, the ids differing or some class's no model named by no settled
  // entry (noModelEnd), the interim KK-EQ-NO-MODEL (noModelAnswer). keptEnd of another end is it.
  syntax RunEnd ::= keptEnd(RunEnd, List)       [function, total, symbol(keptEnd)]
                  | noModelKept(String, List)   [function, total, symbol(noModelKept)]
  rule keptEnd(noModelEndAt(Id), L) => noModelKept(Id, L)
  rule keptEnd(E, _) => E [owise]
  rule noModelKept(Id, .List) => noModelEndAt(Id)
  rule noModelKept(Id, ListItem(noModelEndAt(Id2)) L) => noModelKept(Id, L) requires Id ==String Id2
  rule noModelKept(_, _) => noModelEnd [owise]

  // ================================================================ 9. hooks: the INT and BOOL hooks (H0, H1, H2)
  //
  // native/HOOK-PLAN.md section 4 (a), (b) and (e), slice H1, which widens H0's INT.add (section 3).
  // A right side or the start may write a \dv of a sort declared with the sort hook INT.Int or
  // BOOL.Bool, and may apply a symbol that is one of the total INT and BOOL hooks (the table,
  // hookSig, section 11) at the sorts K's text states it at. The application's value is the hook's
  // at its arguments' values, written back as a \dv of the symbol's result sort in its one spelling.
  // A \dv of another sort (a left side's too, H3), any other hooked symbol and a hook at a failing
  // signature stay unsupported at the gate (fnTerm, section 6), each with its construct's ticket
  // (section 10). Since INTB2 a hook is applied, and a \dv read as a value, wherever it stands, an
  // equation's premise and right side included (rules t405-hook-anywhere, section 7, and
  // t405-dv-anywhere, section 16): t405 (A) and (D) name no place. The partial INT hooks by the same table, guarded (section
  // 11, "H2", INT.powmod by t203's statement); KEQUAL.eq and .ne (section 11, "H3"); KEQUAL.ite at an instance (KEQSLICE, section 16). INT.rand and INT.srand are world-dependent hooks, read by their decision (KKWORLD, section 11).
  //
  // By attribute, never by name (kk:t405-hook-attribute [ruling.kore] (1) to (3)):
  //   - a symbol is the hook H where its declaration carries hook{}("H"), whichever keyword declares
  //     it (hooked-symbol or symbol), and every hook attribute it carries says so (hookIs, hookOf);
  //   - a sort is a domain's where its declaration carries the domain's sort hook, hook{}("INT.Int")
  //     or hook{}("BOOL.Bool"), whichever keyword declares it, and it has no sort parameter
  //     (domainSort). The reader keeps each sort's attributes beside each symbol's, by name, in
  //     <attrs> (sortAttrs): a valid text gives no sort and symbol one name (kk:t414).
  // A hook string with an escape is not decoded, so it names no hook read here.
  // The signature, t405 [ruling.kore] (2)'s test: the declaration has no sort parameter, and each
  // argument sort and the result sort is of the domain K's text states H at (hookSig: INT.le at
  // (Int, Int) : Bool, BOOL.not at (Bool) : Bool), h1Sym. A hook at other sorts is
  // kk:t207-hook-result-sort's point and keeps the answer it had (ticketAddSig for INT.add,
  // ticketHook for the others, at the gate). A sentence of the text that applies the symbol (an
  // equation axiom, an equality, a sentence this definition does not read: kk:t193-hook-eq-user's
  // and kk:t341-hook-eq-owise's points) is not read beside the hook: unsupported (eqTicket).
  //
  // A \dv{S}(L) of a domain is read (HOOK-PLAN 4 (a); t405 reasons (11), (13)), before any host call:
  //   - kstring(L) is its text, with its quotes (unquote); a backslash begins an escape, which no
  //     decoder here reads (litOf, dvLitEsc);
  //   - Int: an optional + or - and one or more of the digits 0 to 9, the digits' value in base ten,
  //     negated after - (intLit; String2Int read on the digits alone, inside the domain digitsOnly
  //     guards, section 1, domains.md:1820-1822): "7", "07", "+7" and "+007" are the one value 7;
  //   - Bool: exactly "true" or "false" (domains.md:1084, 1093-1094);
  //   - any other text has no denotation K's text states (dvLitNone): no fact of it is stated.
  // A hook's value is its operation's at the values (hookValue, section 11, by domains.md's prose):
  // INT.not, INT.and, INT.xor and INT.or at every Int (kk:t452-int-bitwise-twos-complement), and
  // andThenBool and orElseBool andBool's and orBool's where every argument has a value. It is written
  // back as \dv{R}("<Int2String(I)>"), \dv{R}("true") or \dv{R}("false"), R the symbol's result sort:
  // one spelling per value (domains.md:1822-1823), so a value is one pattern in a configuration and
  // in an end, built by string2token at KoreString (koreString) from KoreString's lexical syntax.

  syntax KoreString ::= koreString(String) [function, total, hook(STRING.string2token), symbol(koreString)]

  // The attributes of each sort in scope, by name, added to the symbols' (symAttrs, "the theory of
  // $MODULE"): a List of KoreApp, read by the hook tests below.
  syntax Map ::= sortAttrs(List, Map) [function, total, symbol(sortAttrs)]   // a List of KoreSentence
  rule sortAttrs(.List, At) => At
  rule sortAttrs(ListItem(sort N:KoreId { _:KoreSortVars } `kore'Attrs`(Al:KoreAppList)) L, At)
    => sortAttrs(L, At:Map [ N <- attrList(Al) ])
  rule sortAttrs(ListItem(hooked-sort N:KoreId { _:KoreSortVars } `kore'Attrs`(Al:KoreAppList)) L, At)
    => sortAttrs(L, At:Map [ N <- attrList(Al) ])
  rule sortAttrs(ListItem(_) L, At) => sortAttrs(L, At) [owise]

  // hookIs(At, N, H): the declaration of the name N carries hook{}("H"), and every hook attribute it
  // carries is that one.
  syntax Bool ::= hookIs(Map, KoreSymbolId, String) [function, total, symbol(hookIs)]
                | hooksAre(List, String, Bool)      [function, total, symbol(hooksAre)]   // attributes, H, one seen
                | hookAttrIs(KoreApp, String)       [function, total, symbol(hookAttrIs)]
  rule hookIs(At, N:KoreSymbolId, H) => hooksAre({At:Map [ N ]}:>List, H, false) requires N in_keys(At)
  rule hookIs(At, N:KoreSymbolId, _) => false requires notBool N in_keys(At)
  rule hooksAre(.List, _, B) => B
  rule hooksAre(ListItem(A:KoreApp) L, H, _) => hookAttrIs(A, H) andBool hooksAre(L, H, true)
    requires attrNamed(A, #token("hook", "KoreId"))
  rule hooksAre(ListItem(A:KoreApp) L, H, B) => hooksAre(L, H, B)
    requires notBool attrNamed(A, #token("hook", "KoreId"))
  rule hookAttrIs(`kore'App`(_:KoreSymbolId, .KoreSorts, `kore'Patterns`(S:KoreString, .KorePatterns)), H)
    => unquote(kstring(S)) ==String H
  rule hookAttrIs(_, _) => false [owise]

  // A sort of the domain whose sort hook is D (INT.Int, BOOL.Bool), and a symbol that is an H1 hook
  // at t405 (2)'s signature: its hook by its attribute (hookOf), its sorts by the table (hookSig).
  syntax Bool ::= domainSort(Map, KoreSort, String)                    [function, total, symbol(domainSort)]
                | h1Sym(Map, Map, KoreSymbolId)                        [function, total, symbol(h1Sym)]
                | sigPasses(Map, SymDecl, HookSig)                     [function, total, symbol(sigPasses)]
                | hookTerm(Map, Map, KoreSymbolId, KorePatterns, Bool) [function, total, symbol(hookTerm)]
  rule domainSort(At, `kore'Sort'App`(N:KoreId, .KoreSorts), D) => hookIs(At, N, D) requires D =/=String "MINT.MInt"
  rule domainSort(At, `kore'Sort'App`(N:KoreId, `kore'Sorts`(_:KoreSort, .KoreSorts)), D) => hookIs(At, N, D)   // MINTSLICE: MInt{W}, one parameter
    requires D ==String "MINT.MInt"
  rule domainSort(_, _, _) => false [owise]
  rule h1Sym(Sy, At, F:KoreSymbolId) => sigPasses(At, {Sy:Map [ F ]}:>SymDecl, hookSig(hookOf(At, F))) orBool c1Sym(Sy, At, F) orBool undSym(Sy, At, F) orBool worldSym(Sy, At, F)   // C1's hooks too (section 12); an undescribed hook, no signature tested (section 11, HOOK-UNDESCRIBED); a world-dependent hook (section 11, KKWORLD)
    requires F in_keys(Sy)
  rule h1Sym(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule sigPasses(At, sym(.KoreSortVars, As:KoreSorts, R:KoreSort, _), hsig(Ds, D))
    => sigSort(At, R, D) andBool sortsAre(At, As, Ds)
  rule sigPasses(_, _, _) => false [owise]
  // The gate (fnTerm): an H1 hook at a passing signature, its arguments read as fnTerm reads any (a
  // \dv of a domain read, a variable on a rule's side, an application the gate reads). A \dv's sort
  // is the argument sort, by validity (pattern condition 1b).
  rule hookTerm(Sy, At, F:KoreSymbolId, Ps:KorePatterns, B) => h1Sym(Sy, At, F) andBool fnTerms(Sy, At, Ps, B)
  // (H0's intAddTerm read INT.add at two arguments written as \dv only; H1 evaluates them, ev.)

  // An application in ev: an H1 hook wherever it stands (t405-hook-anywhere), its arguments
  // evaluated and the hook applied (hookApp); else as before, its arguments evaluated and the
  // symbol's kind applied (evApp). Dispatch by rule, so that each branch is taken alone.
  syntax EvRes ::= evAppAt(Bool, SymKind, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(evAppAt)]
  rule evAppAt(true, _, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => hookAt(c1Hook(hookOf(cxAt(Cx), F)), Cx, Sg, Stk, Th, F, Ps)   // H1's: hookApp (section 12)
  rule evAppAt(false, K:SymKind, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => evApp(K, Cx, Sg, Stk, F, evArgs(Cx, Sg, Stk, Th, Ps))

  // A literal of Int, from a decoded text (litOf): its value, or none (no literal of Int).
  syntax IntLit ::= intVal(Int)  [symbol(intVal)]
                  | "noIntLit"   [symbol(noIntLit)]
  syntax IntLit ::= intLit(String)            [function, total, symbol(intLit)]
                  | signedLit(String, String) [function, total, symbol(signedLit)]   // the first character, the rest
                  | digitsLit(String, Bool)   [function, total, symbol(digitsLit)] | escLit(Bool, String) [function, total, symbol(escLit)]   // the digits, negated; whether a backslash stands, the text
  rule escLit(true, _) => noIntLit    // a backslash of the decoded text (from \\): no character of an Int literal
  rule intLit(S) => noIntLit requires S ==String ""   // H0b: tested before findString, whose index 0 is off an empty string's domain
  rule escLit(false, S) => signedLit(substrString(S, 0, 1), substrString(S, 1, lengthString(S)))   // no escape
  rule intLit(S) => escLit(findString(S, "\\", 0) >=Int 0, S) requires S =/=String ""   // escLit(B, S): S holds a backslash
  rule signedLit(C, D) => digitsLit(D, false) requires C ==String "+"
  rule signedLit(C, D) => digitsLit(D, true) requires C ==String "-"
  rule signedLit(C, D) => digitsLit(C +String D, false) requires C =/=String "+" andBool C =/=String "-"
  rule digitsLit(D, false) => intVal(String2Int(D)) requires digitsOnly(D)
  rule digitsLit(D, true) => intVal(0 -Int String2Int(D)) requires digitsOnly(D)
  rule digitsLit(D, _) => noIntLit requires notBool digitsOnly(D)

  // An H1 hook F at its arguments' values: the hook's value where no sentence of the text applies F
  // and each value is a literal of its domain; else the hook's ticket (section 11): eqTicket where a
  // sentence applies F (tested first, as H0 did), argTicket where a value is no \dv, litTicket where
  // a \dv holds a backslash or no literal. An argument with no value leaves none (kk:t10-fn-innermost).
  syntax EvRes ::= hookApp(Ctx, KoreSymbolId, EvArgs)         [function, total, symbol(hookApp)]
                 | hookBy(Bool, String, KoreSort, HArgs)      [function, total, symbol(hookBy)]
  syntax KoreSort ::= resultOf(SymDecl) [function, total, symbol(resultOf)]
  rule resultOf(sym(_, _, R:KoreSort, _)) => R
  rule resultOf(ali(_, _, R:KoreSort)) => R
  rule hookApp(Cx, F:KoreSymbolId, argVals(Vs:KorePatterns))
    => hookRestBy(F, Vs, hookBy(notBool cxUnread(Cx, F) andBool cxEqs(Cx, F) ==K .List andBool cxEqualities(Cx, F) ==K .List,
              hookOf(cxAt(Cx), F), resultOf({cxSy(Cx)::Map [ F ]}:>SymDecl),
              unnTotal(oneValueWhy(cxFa(Cx), F) ==K noWhy, hookArgs(cxFa(Cx), hookOf(cxAt(Cx), F), Vs))))
    requires F in_keys(cxSy(Cx))
  // A hook's point decided rest (h2Rest, section 11): F(Vs) is none or one element, as each
  // interpretation gives, and the run carries the application itself, a residual of unknown
  // definedness, as [t13-rest] does at an uncovered function (section 7). The marker evHookRest never
  // leaves hookApp. The fork that residual asks for marks the application (pResid in Sg), and on the
  // rerun hookAtBy (section 11) gives it as its own value before the hook is asked again, as apply
  // does for a function (section 7).
  syntax EvRes ::= "evHookRest" [symbol(evHookRest)]
                 | hookRestBy(KoreSymbolId, KorePatterns, EvRes) [function, total, symbol(hookRestBy)]
  rule hookRestBy(F:KoreSymbolId, Vs:KorePatterns, evHookRest) => residual(F, Vs, resUnknown)
  // A hook's value the text states as one element and names no datum of (FLOATSLICE's hUnnamed):
  // the application itself, the unnamed value (unnamedValue, kk:t14-total-no-equation's shape). The
  // marker evHookUnnamed never leaves hookApp either.
  syntax EvRes ::= "evHookUnnamed" [symbol(evHookUnnamed)]
  rule hookRestBy(F:KoreSymbolId, Vs:KorePatterns, evHookUnnamed) => unnamedValue(F, Vs)
  rule hookRestBy(_, _, E) => E [owise]
  rule hookApp(_, _, argNone) => vals(.List)
  rule hookBy(true, H, R:KoreSort, hargs(L)) => encodeH(R, hookValue(H, L))
  rule hookBy(false, H, _, _) => evStop(unsupported(eqTicket(H)))
  // An Int value written back: \dv{R}("<Int2String(I)>"), its one spelling.
  syntax KorePattern ::= intDv(KoreSort, Int) [function, total, symbol(intDv)]
  rule intDv(R:KoreSort, I) => \dv { R } ( koreString("\"" +String Int2String(I) +String "\"") )

  // ================================================================ 10. the tickets of a construct not read (H0b)
  //
  // A construct this definition does not read yet answers unsupported(T), with T the construct's
  // own ticket (k-rust-a8, ticket H0b, decision 1): one whole name per construct, each produced
  // here alone (H1's three hook tickets in section 11, C1's two in 12). Before H0b all answered KK-WAVE0-S2, now
  // their family and no answer. native/TICKETS.toml declares each ticket's family, its construct
  // and a line of prose; whatever groups tickets reads that table. A ticket is a whole String: it is
  // compared only by ==String, and where two meet as commuting operands the lesser by <String is
  // kept, one of the two whatever their order (andCheck, worse, worseEv, andGate below).
  syntax String ::= ticketFixpoint()  [function, total, symbol(ticketFixpoint)]   // \mu, \nu
                  | ticketAssoc()     [function, total, symbol(ticketAssoc)]      // \left-assoc, \right-assoc
                  | ticketString()    [function, total, symbol(ticketString)]     // a string literal as a pattern
                  | ticketAlias()     [function, total, symbol(ticketAlias)]      // an alias at the head of assoc sugar (KK-ALIAS: section 15, with -REC and -CAPTURE)
                  | ticketClaim()     [function, total, symbol(ticketClaim)]      // a claim sentence
                  | ticketSortVar()   [function, total, symbol(ticketSortVar)]    // retired by KDCOREA: no rule produces it (section 2, t02-sort-instance)
                  | ticketAttr()      [function, total, symbol(ticketAttr)]       // a rule attribute not read (unreadNum, section 1)
                  | ticketPrioPair()  [function, total, symbol(ticketPrioPair)]   // two forms whose candidates order each other
                  | ticketDv()        [function, total, symbol(ticketDv)]         // a \dv not read: another sort, or an escape
                  | ticketDvLhs()     [function, total, symbol(ticketDvLhs)]      // a \dv in a left side, not read: another sort (H3)
                  | ticketHookLhs()   [function, total, symbol(ticketHookLhs)]    // a hooked symbol in a left side
                  | ticketFnLhs()     [function, total, symbol(ticketFnLhs)]      // a function symbol in a left side
                  | ticketHook()      [function, total, symbol(ticketHook)]       // a hooked symbol no row of the table reads (H1, H2, H3), no C1 hook
                  | ticketParam()     [function, total, symbol(ticketParam)]      // an application with sort parameters
                  | ticketSide()      [function, total, symbol(ticketSide)]       // another form in a side or the start
                  | ticketRhsVar()    [function, total, symbol(ticketRhsVar)]     // a right side's variable its left side lacks
                  | ticketNonGround() [function, total, symbol(ticketNonGround)]  // a start that is not ground
                  | ticketAddArg()    [function, total, symbol(ticketAddArg)]     // INT.add at a value that is no \dv
                  | ticketAddSig()    [function, total, symbol(ticketAddSig)]     // INT.add at a failing signature
                  | ticketAddLit()    [function, total, symbol(ticketAddLit)]     // INT.add at a text with a backslash or no literal
                  | ticketAddEq()     [function, total, symbol(ticketAddEq)]      // INT.add applied by a sentence of the text
                  | ticketDvMatch()   [function, total, symbol(ticketDvMatch)]    // a \dv matched against an application
                  | ticketUnbuilt()   [function, total, symbol(ticketUnbuilt)]    // a case no rule builds
  rule ticketFixpoint()  => "KK-WAVE0-S2-FIXPOINT"
  rule ticketAssoc()     => "KK-WAVE0-S2-ASSOC"
  rule ticketString()    => "KK-WAVE0-S2-STRING"
  rule ticketAlias()     => "KK-WAVE0-S2-ALIAS"
  rule ticketClaim()     => "KK-WAVE0-S2-CLAIM"
  rule ticketSortVar()   => "KK-WAVE0-S2-SORTVAR"
  rule ticketAttr()      => "KK-WAVE0-S2-ATTR"
  rule ticketPrioPair()  => "KK-WAVE0-S2-PRIO-PAIR"
  rule ticketDv()        => "KK-WAVE0-S2-DV"
  rule ticketDvLhs()     => "KK-WAVE0-S2-DV-LHS"
  rule ticketHookLhs()   => "KK-WAVE0-S2-HOOK-LHS"
  rule ticketFnLhs()     => "KK-WAVE0-S2-FN-LHS"
  rule ticketHook()      => "KK-WAVE0-S2-HOOK"
  rule ticketParam()     => "KK-WAVE0-S2-PARAM"
  // FFI.free where section 11's KKWORLD does not read it (worldDecl): at a signature other than K's
  // (SortKItem{}) : SortK{}, or in a text that declares no dotk{}() : SortK{}. K's text states #free's
  // value, .K, at K's sorts only (kk:t778-ffi-hooks-ffitype (2)); what a hook is at other sorts is
  // kk:t207-hook-result-sort's point, which kore.k does not read for FFI.free: its ticket, named
  // under t207 (hookTicket, given to the gate's symGate where it names a hooked symbol).
  syntax String ::= ticketFreeSig()             [function, total, symbol(ticketFreeSig)]
                  | hookTicket(Map, KoreSymbolId) [function, total, symbol(hookTicket)]
  rule ticketFreeSig() => "KK-T207-FFI-FREE-SIG"
  rule hookTicket(At, F:KoreSymbolId) => #if hookIs(At, F, "FFI.free") #then ticketFreeSig() #else ticketHook() #fi
  rule ticketSide()      => "KK-WAVE0-S2-SIDE"
  rule ticketRhsVar()    => "KK-WAVE0-S2-RHS-VAR"
  rule ticketNonGround() => "KK-WAVE0-S2-NONGROUND"
  rule ticketAddArg()    => "KK-WAVE0-S2-ADD-ARG"
  rule ticketAddSig()    => "KK-WAVE0-S2-ADD-SIG"
  rule ticketAddLit()    => "KK-WAVE0-S2-ADD-LIT"
  rule ticketAddEq()     => "KK-WAVE0-S2-ADD-EQ"
  rule ticketDvMatch()   => "KK-WAVE0-S2-DV-MATCH"
  rule ticketUnbuilt()   => "KK-WAVE0-S2-UNBUILT"
  // SUBSTSLICE (section 16): a SUBSTITUTION hook's argument holding a value the substitution walk does
  // not read (an unnamed or residual application, a collection term, a binder of other than two
  // arguments, kk:t796-binder-middle-nonterminals), or a KVar it cannot decide.
  syntax String ::= ticketSubstUnread() [function, total, symbol(ticketSubstUnread)]
  rule ticketSubstUnread() => "KK-WAVE0-S2-SUBST-UNREAD"

  // Which construct the gate reads out. allFormed (prepareAt, section 2) and fnTerm at the start
  // (groundChecked, section 5) are Bool, and kore.k decides by them as before; on their false
  // branch alone, this walk names the construct. It reads the forms the gate reads, the same way:
  // a left side as ctorTerm (element variables, applications of the symbols ctorSym reads, and
  // conjunctions of two patterns), a
  // right side and the start as fnTerm (those, the symbols fnSym reads, an H1 hook at a passing
  // signature, a \dv of a domain read; a variable only on a rule's side), and a right side's variables.
  // Where a symbol is read its arguments are walked; where it is not, its construct is named and
  // its arguments are not walked. The constructs met in several rules, sides or arguments are
  // combined as commuting operands (&&G, the lesser ticket), so the ticket does not depend on the
  // order of the rules or of a term's arguments. formed: no construct met; notRead(T): T's.
  syntax Gate ::= "formed"        [symbol(formed)]
                | notRead(String) [symbol(notRead)]
  syntax Gate ::= Gate "&&G" Gate [function, total, left, symbol(andGate)]
  rule formed &&G G => G
  rule notRead(T) &&G formed => notRead(T)
  rule notRead(T1) &&G notRead(T2) => notRead(T1) requires notBool T2 <String T1
  rule notRead(T1) &&G notRead(T2) => notRead(T2) requires T2 <String T1
  // The gate's false branch has met some construct, so formed is no case the two build together.
  syntax String ::= gateTicket(Gate) [function, total, symbol(gateTicket)]
  rule gateTicket(notRead(T)) => T
  rule gateTicket(formed) => ticketUnbuilt()

  syntax Gate ::= rulesGate(Map, Map, List)                                   [function, total, symbol(rulesGate)]   // nrule items
                | varsGate(Bool)                                              [function, total, symbol(varsGate)]
                | lhsGate(Map, Map, KorePattern)                              [function, total, symbol(lhsGate)]
                | lhsGates(Map, Map, KorePatterns)                            [function, total, symbol(lhsGates)]
                | lhsAppGate(Bool, Map, Map, KoreSymbolId, KorePatterns)      [function, total, symbol(lhsAppGate)]
                | rhsGate(Map, Map, KorePattern, Bool)                        [function, total, symbol(rhsGate)]     // variables allowed
                | rhsGates(Map, Map, KorePatterns, Bool)                      [function, total, symbol(rhsGates)]
                | rhsAppGate(Bool, Bool, Bool, Map, Map, KoreSymbolId, KorePatterns, Bool) [function, total, symbol(rhsAppGate)]
                | addGate(Bool, Map, Map, KoreSymbolId)                       [function, total, symbol(addGate)]
                | symGate(Map, Map, KoreSymbolId, String, String)             [function, total, symbol(symGate)]
                | declGate(Bool, Bool, SymDecl, String, String)               [function, total, symbol(declGate)]
  rule rulesGate(_, _, .List) => formed
  rule rulesGate(Sy, At, ListItem(nrule(_, L:KorePattern, R:KorePattern)) Rs)
    => lhsGate(Sy, At, lhsTerm(side(L))) &&G reqGate(Sy, At, lhsReq(side(L)), lhsTerm(side(L))) &&G rhsGate(Sy, At, side(R), true)
       &&G varsGate(freeVars(side(R), .Set) <=Set freeVars(side(L), .Set)) &&G rulesGate(Sy, At, Rs)
  // A rule's requires, as reqRead reads it (section 2): \equals of two terms walked as a right side's,
  // its variables the term part's; another predicate, or a variable the term part lacks, -SIDE.
  syntax Gate ::= reqGate(Map, Map, Req, KorePattern) [function, total, symbol(reqGate)]
                | reqVarsGate(Bool)                   [function, total, symbol(reqVarsGate)]
  rule reqGate(_, _, noReq, _) => formed
  rule reqGate(_, _, req(\top { _:KoreSort } ( )), _) => formed
  rule reqGate(Sy, At, req(\equals { S1:KoreSort , S2:KoreSort } ( A:KorePattern , B:KorePattern )), P:KorePattern)
    => rhsGate(Sy, At, A, true) &&G rhsGate(Sy, At, B, true)
       &&G reqVarsGate(freeVars(\equals { S1 , S2 } ( A , B ), .Set) <=Set freeVars(P, .Set))
  rule reqGate(_, _, _, _) => notRead(ticketSide()) [owise]
  rule reqVarsGate(true) => formed
  rule reqVarsGate(false) => notRead(ticketSide())
  rule rulesGate(Sy, At, ListItem(_) Rs) => rulesGate(Sy, At, Rs) [owise]
  rule varsGate(true) => formed
  rule varsGate(false) => notRead(ticketRhsVar())

  // A left side (ctorTerm, B true).
  rule lhsGate(_, _, `kore'ElemVar`(_:KoreId, _:KoreSort)) => formed
  rule lhsGate(Sy, At, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns)) => lhsAppGate(ctorSym(Sy, At, F), Sy, At, F, Ps)
  rule lhsGate(Sy, At, `kore'App`(F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts), Ps:KorePatterns)) => lhsParamGate(Sy, At, `kore'App`(F, `kore'Sorts`(S, Ss), Ps))
  rule lhsGate(_, At, \dv { S:KoreSort } ( _:KoreString )) => dvLhsGate(dvRead(At, S))   // H3: a \dv of a domain read
  // A conjunction of two patterns, as ctorTerm reads it (rule t234-lhs-and-read): both operands walked.
  rule lhsGate(Sy, At, \and { _:KoreSort } ( `kore'Patterns`(P1:KorePattern, `kore'Patterns`(P2:KorePattern, .KorePatterns)) ))
    => lhsGate(Sy, At, P1) &&G lhsGate(Sy, At, P2)
  rule lhsGate(_, _, \top { _:KoreSort } ( )) => formed   // as ctorTerm reads it (rule t124-lhs-top-read)
  rule lhsGate(_, _, _) => notRead(ticketSide()) [owise]
  rule lhsGates(_, _, .KorePatterns) => formed
  rule lhsGates(Sy, At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => lhsGate(Sy, At, P) &&G lhsGates(Sy, At, Ps)
  rule lhsAppGate(true, Sy, At, _, Ps:KorePatterns) => lhsGates(Sy, At, Ps)
  rule lhsAppGate(false, Sy, At, F:KoreSymbolId, _) => symGate(Sy, At, F, ticketHookLhs(), ticketFnLhs())

  // A right side, and the start with B false (fnTerm). The tests are the arguments of a dispatch
  // by rule (rhsAppGate, addGate), so no test is left in an operand a backend may skip.
  rule rhsGate(_, _, `kore'ElemVar`(_:KoreId, _:KoreSort), true) => formed
  rule rhsGate(_, _, `kore'ElemVar`(_:KoreId, _:KoreSort), false) => notRead(ticketNonGround())
  rule rhsGate(Sy, At, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns), B)
    => rhsAppGate(h1Sym(Sy, At, F), ctorSym(Sy, At, F), fnSym(Sy, At, F), Sy, At, F, Ps, B)
  rule rhsGate(Sy, At, `kore'App`(F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts), Ps:KorePatterns), B) => rhsParamGate(Sy, At, `kore'App`(F, `kore'Sorts`(S, Ss), Ps), B)
  rule rhsGate(_, At, \dv { S:KoreSort } ( _:KoreString ), _) => dvGate(dvRead(At, S))
  rule rhsGate(_, _, \bottom { _:KoreSort } ( ), true) => formed   // a rule's right side, as fnTerm reads it (rule t127-rhs-bottom-read)
  rule rhsGate(_, _, _, _) => notRead(ticketSide()) [owise]
  rule rhsGates(_, _, .KorePatterns, _) => formed
  rule rhsGates(Sy, At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), B) => rhsGate(Sy, At, P, B) &&G rhsGates(Sy, At, Ps, B)
  rule rhsAppGate(true, _, _, Sy, At, _, Ps:KorePatterns, B) => rhsGates(Sy, At, Ps, B)   // an H1 hook at a passing signature
  rule rhsAppGate(false, true, _, Sy, At, _, Ps:KorePatterns, B) => rhsGates(Sy, At, Ps, B)
  rule rhsAppGate(false, false, true, Sy, At, _, Ps:KorePatterns, B) => rhsGates(Sy, At, Ps, B)
  rule rhsAppGate(false, false, false, Sy, At, F:KoreSymbolId, _, _)
    => addGate(hookIs(At, F, "INT.add"), Sy, At, F)
  // INT.add by its attribute and no H1 hook: its signature fails t405 (2)'s test, H0's answer kept.
  // Another symbol, an H1 hook at a failing signature among them, is named by its declaration
  // (symGate). (H0's argument not written as a \dv, ticketAddArg here, is evaluated since H1.)
  rule addGate(true, _, _, _) => notRead(ticketAddSig())
  rule addGate(false, Sy, At, F:KoreSymbolId) => symGate(Sy, At, F, hookTicket(At, F), ticketParam())

  // A symbol the gate does not read, by its declaration and attributes, the first that holds:
  // hooked (the hooked-symbol keyword, or a hook attribute), H; carrying function, Fn; declared
  // with sort parameters; an alias (which the reader answers before the step, ticketAlias).
  rule symGate(Sy, At, F:KoreSymbolId, H, Fn)
    => declGate(symHasNamed(At, F, #token("hook", "KoreId")), symHasNamed(At, F, #token("function", "KoreId")), {Sy:Map [ F ]}:>SymDecl, H, Fn)
    requires F in_keys(Sy)
  rule symGate(Sy, _, F:KoreSymbolId, _, _) => notRead(ticketUnbuilt()) requires notBool F in_keys(Sy)
  rule declGate(true, _, _, H, _) => notRead(H)
  rule declGate(false, _, sym(_, _, _, true), H, _) => notRead(H)
  rule declGate(false, true, sym(_, _, _, false), _, Fn) => notRead(Fn)
  rule declGate(false, false, sym(_, _, _, false), _, _) => notRead(ticketParam())
  rule declGate(false, _, ali(_, _, _), _, _) => notRead(ticketAlias())

  // ================================================================ 11. hooks: the H1 table, the values of a domain, the literal facts (H1)
  //
  // native/HOOK-PLAN.md section 4 (a), (b) and (e), slice H1 (section 9 holds the gate and the
  // application). Here: the tickets of the H1 hooks other than INT.add, the hooks a symbol may be
  // (hookOf) with the sorts K's text states each at (hookSig) and its value (hookValue), the reading
  // of a \dv of a domain (litOf), a bare \dv as a value (evOther), and the facts the step reads of
  // such values, kk:t405-hook-attribute [ruling.kore] (3)'s literal sentences:
  //   one value: each literal one element (valuesIn, dvValuesWhy);
  //   apart:     literals of different values apart (match, dvMatch);
  //   one:       two literals of one value one element (dvMatch: matched).
  // A \dv whose text is no literal of its domain has none of these sentences (t405 reasons (11),
  // (13)): it is held as written, an opaque pattern, and where the step needs a fact of it the
  // answer is the missing fact's, KK-WAVE0-L3-UNSTATED (HOOK-PLAN 4 (a), "A \dv with no literal";
  // README.md, "The step", Matching). A \dv whose text holds a backslash is a literal no decoder here
  // reads, so where its fact is needed it answers ticketDv, the \dv not read. The facts are added
  // where a right side's or the start's value meets a comparison the step already makes (two values
  // matched: a variable met twice, two ends, two values of one application, a premise's \equals
  // and \in; since H3 a left side's \dv, and an equation's, too); a \dv against an application stays
  // ticketDvMatch (an application at a hooked sort is kk:t103-ctor-hooked-sort's question).
  // valuesIn's folds (section 3) now also meet a \dv's two tickets, both of rank 3; worse keeps the
  // lesser of two tickets, so the fold is still one Why whatever the order.

  // The tickets of an H1 hook other than INT.add. INT.add keeps H0's (section 10: ticketAddLit,
  // ticketAddArg, ticketAddEq; ticketAddSig at the gate), so the answers H0 gave stand; the other
  // hooks answer their own (native/TICKETS.toml). The choice reads the hook string whole.
  syntax String ::= ticketHookLit() [function, total, symbol(ticketHookLit)]   // an H1 or H2 hook but INT.add at a \dv with a backslash or no literal
                  | ticketHookArg() [function, total, symbol(ticketHookArg)]   // an H1 or H2 hook but INT.add at a value that is no \dv
                  | ticketHookEq()  [function, total, symbol(ticketHookEq)]    // an H1 or H2 hook but INT.add applied by a sentence of the text
  rule ticketHookLit() => "KK-WAVE0-S2-HOOK-LIT"
  rule ticketHookArg() => "KK-WAVE0-S2-HOOK-ARG"
  rule ticketHookEq()  => "KK-WAVE0-S2-HOOK-EQ"
  syntax String ::= litTicket(String) [function, total, symbol(litTicket)]
                  | argTicket(String) [function, total, symbol(argTicket)]
                  | eqTicket(String)  [function, total, symbol(eqTicket)]
  rule litTicket(H) => ticketAddLit() requires H ==String "INT.add"
  rule litTicket(H) => ticketHookLit() requires H =/=String "INT.add"
  rule argTicket(H) => ticketAddArg() requires H ==String "INT.add"
  rule argTicket(H) => ticketHookArg() requires H =/=String "INT.add"
  rule eqTicket(H) => ticketAddEq() requires H ==String "INT.add"
  rule eqTicket(H) => ticketHookEq() requires H =/=String "INT.add"

  // The hook a symbol is by its attribute: the string of its first hook attribute of the form
  // hook{}("H"), where every hook attribute it carries is that one (hookIs); "" otherwise, which no
  // row of the table names.
  syntax String ::= hookOf(Map, KoreSymbolId) [function, total, symbol(hookOf)]
                  | hookOfBy(Bool, String)    [function, total, symbol(hookOfBy)]
                  | hookCand(List)            [function, total, symbol(hookCand)]   // the attributes
  rule hookOf(At, F:KoreSymbolId) => hookOfBy(hookIs(At, F, hookCand({At:Map [ F ]}:>List)), hookCand({At:Map [ F ]}:>List))
    requires F in_keys(At)
  rule hookOf(At, F:KoreSymbolId) => "" requires notBool F in_keys(At)
  rule hookOfBy(true, H) => H
  rule hookOfBy(false, _) => ""
  rule hookCand(.List) => ""
  rule hookCand(ListItem(`kore'App`(N:KoreSymbolId, .KoreSorts, `kore'Patterns`(S:KoreString, .KorePatterns))) _) => unquote(kstring(S))
    requires N ==K #token("hook", "KoreId")
  rule hookCand(ListItem(_) L) => hookCand(L) [owise]

  // The table: each total hook of INT and BOOL (HOOK-PLAN 4 (b), the rows marked total), keyed by
  // the hook's whole string, with the sorts K's text states it at: the sort hooks of its argument
  // sorts' domains and of its result's (domains.md:1120-1129, 1248-1293, 1328-1333). H2's rows: "H2".
  syntax HookSig ::= hsig(List, String) [symbol(hsig)]   // the argument sorts' sort hooks, the result's
                   | "noSig"            [symbol(noSig)]
  syntax HookSig ::= hookSig(String) [function, total, symbol(hookSig)]
  rule hookSig("INT.not")      => hsig(ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.mul")      => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.add")      => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.sub")      => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.and")      => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.xor")      => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.or")       => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.min")      => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.max")      => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.abs")      => hsig(ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.le")       => hsig(ListItem("INT.Int") ListItem("INT.Int"), "BOOL.Bool")
  rule hookSig("INT.lt")       => hsig(ListItem("INT.Int") ListItem("INT.Int"), "BOOL.Bool")
  rule hookSig("INT.ge")       => hsig(ListItem("INT.Int") ListItem("INT.Int"), "BOOL.Bool")
  rule hookSig("INT.gt")       => hsig(ListItem("INT.Int") ListItem("INT.Int"), "BOOL.Bool")
  rule hookSig("INT.eq")       => hsig(ListItem("INT.Int") ListItem("INT.Int"), "BOOL.Bool")
  rule hookSig("INT.ne")       => hsig(ListItem("INT.Int") ListItem("INT.Int"), "BOOL.Bool")
  rule hookSig("BOOL.not")     => hsig(ListItem("BOOL.Bool"), "BOOL.Bool")
  rule hookSig("BOOL.and")     => hsig(ListItem("BOOL.Bool") ListItem("BOOL.Bool"), "BOOL.Bool")
  rule hookSig("BOOL.andThen") => hsig(ListItem("BOOL.Bool") ListItem("BOOL.Bool"), "BOOL.Bool")
  rule hookSig("BOOL.xor")     => hsig(ListItem("BOOL.Bool") ListItem("BOOL.Bool"), "BOOL.Bool")
  rule hookSig("BOOL.or")      => hsig(ListItem("BOOL.Bool") ListItem("BOOL.Bool"), "BOOL.Bool")
  rule hookSig("BOOL.orElse")  => hsig(ListItem("BOOL.Bool") ListItem("BOOL.Bool"), "BOOL.Bool")
  rule hookSig("BOOL.implies") => hsig(ListItem("BOOL.Bool") ListItem("BOOL.Bool"), "BOOL.Bool")
  rule hookSig("BOOL.eq")      => hsig(ListItem("BOOL.Bool") ListItem("BOOL.Bool"), "BOOL.Bool")
  rule hookSig("BOOL.ne")      => hsig(ListItem("BOOL.Bool") ListItem("BOOL.Bool"), "BOOL.Bool")
  rule hookSig(_) => noSig [owise]
  syntax Bool ::= sortsAre(Map, KoreSorts, List) [function, total, symbol(sortsAre)]   // the argument sorts, their sort hooks
  rule sortsAre(_, .KoreSorts, .List) => true
  rule sortsAre(At, `kore'Sorts`(S:KoreSort, Ss:KoreSorts), ListItem(D:String) Ds) => sigSort(At, S, D) andBool sortsAre(At, Ss, Ds)
  rule sortsAre(_, _, _) => false [owise]

  // A hook's value at the values of its arguments, each the operation domains.md's prose states:
  // ~Int the complement, -X - 1, and &Int, xorInt and |Int bitwise over the width-free bits, at
  // every Int (kk:t452-int-bitwise-twos-complement); andThenBool and orElseBool, whose short circuit
  // is a remark on evaluation order, andBool's and orBool's where every argument has a value
  // (HOOK-PLAN 4 (b)). hNone answers no row, which no application at a passing signature reaches.
  syntax HVal ::= hInt(Int)   [symbol(hInt)]
                | hBool(Bool) [symbol(hBool)]
                | "hNone"     [symbol(hNone)]
  syntax HVal ::= hookValue(String, List) [function, total, symbol(hookValue)]   // the hook, the HVal arguments
  rule hookValue("INT.not", ListItem(hInt(X))) => hInt(~Int X)
  rule hookValue("INT.mul", ListItem(hInt(X)) ListItem(hInt(Y))) => hInt(X *Int Y)
  rule hookValue("INT.add", ListItem(hInt(X)) ListItem(hInt(Y))) => hInt(X +Int Y)
  rule hookValue("INT.sub", ListItem(hInt(X)) ListItem(hInt(Y))) => hInt(X -Int Y)
  rule hookValue("INT.and", ListItem(hInt(X)) ListItem(hInt(Y))) => hInt(X &Int Y)
  rule hookValue("INT.xor", ListItem(hInt(X)) ListItem(hInt(Y))) => hInt(X xorInt Y)
  rule hookValue("INT.or", ListItem(hInt(X)) ListItem(hInt(Y))) => hInt(X |Int Y)
  rule hookValue("INT.min", ListItem(hInt(X)) ListItem(hInt(Y))) => hInt(minInt(X, Y))
  rule hookValue("INT.max", ListItem(hInt(X)) ListItem(hInt(Y))) => hInt(maxInt(X, Y))
  rule hookValue("INT.abs", ListItem(hInt(X))) => hInt(absInt(X))
  rule hookValue("INT.le", ListItem(hInt(X)) ListItem(hInt(Y))) => hBool(X <=Int Y)
  rule hookValue("INT.lt", ListItem(hInt(X)) ListItem(hInt(Y))) => hBool(X <Int Y)
  rule hookValue("INT.ge", ListItem(hInt(X)) ListItem(hInt(Y))) => hBool(X >=Int Y)
  rule hookValue("INT.gt", ListItem(hInt(X)) ListItem(hInt(Y))) => hBool(X >Int Y)
  rule hookValue("INT.eq", ListItem(hInt(X)) ListItem(hInt(Y))) => hBool(X ==Int Y)
  rule hookValue("INT.ne", ListItem(hInt(X)) ListItem(hInt(Y))) => hBool(X =/=Int Y)
  rule hookValue("BOOL.not", ListItem(hBool(X))) => hBool(notBool X)
  rule hookValue("BOOL.and", ListItem(hBool(X)) ListItem(hBool(Y))) => hBool(X andBool Y)
  rule hookValue("BOOL.andThen", ListItem(hBool(X)) ListItem(hBool(Y))) => hBool(X andBool Y)
  rule hookValue("BOOL.xor", ListItem(hBool(X)) ListItem(hBool(Y))) => hBool(X xorBool Y)
  rule hookValue("BOOL.or", ListItem(hBool(X)) ListItem(hBool(Y))) => hBool(X orBool Y)
  rule hookValue("BOOL.orElse", ListItem(hBool(X)) ListItem(hBool(Y))) => hBool(X orBool Y)
  rule hookValue("BOOL.implies", ListItem(hBool(X)) ListItem(hBool(Y))) => hBool(X impliesBool Y)
  rule hookValue("BOOL.eq", ListItem(hBool(X)) ListItem(hBool(Y))) => hBool(X ==Bool Y)
  rule hookValue("BOOL.ne", ListItem(hBool(X)) ListItem(hBool(Y))) => hBool(X =/=Bool Y)
  rule hookValue(_, _) => hNone [owise]

  // The arguments' values read (hookApp, section 9): hargs of their values where each is a \dv
  // holding a literal; hargsNoDv where one is no \dv (a constructor at a hooked sort, t103's
  // question, or an unnamed value), before hargsNoLit where one is a \dv whose text is no escape of
  // KORE's or no literal. Either is decided by whether some argument is so, whatever the order of the arguments.
  syntax HArgs ::= hargs(List)  [symbol(hargs)]
                 | "hargsNoDv"  [symbol(hargsNoDv)]
                 | "hargsNoLit" [symbol(hargsNoLit)]
  syntax HArgs ::= argsOf(Map, KorePatterns)      [function, total, symbol(argsOf)]
                 | argOf(Map, KorePattern, HArgs) [function, total, symbol(argOf)]
                 | litArg(DvLit, HArgs)           [function, total, symbol(litArg)]
  rule argsOf(_, .KorePatterns) => hargs(.List)
  rule argsOf(At, `kore'Patterns`(V:KorePattern, Vs:KorePatterns)) => argOf(At, V, argsOf(At, Vs))
  rule argOf(At, \dv { S:KoreSort } ( L:KoreString ), A) => litArg(litOf(At, S, L), A)
  rule argOf(_, _, _) => hargsNoDv [owise]
  rule litArg(_, hargsNoDv) => hargsNoDv
  rule litArg(dvLitInt(I), hargs(L)) => hargs(ListItem(hInt(I)) L)
  rule litArg(dvLitBool(B), hargs(L)) => hargs(ListItem(hBool(B)) L)
  rule litArg(_, _) => hargsNoLit [owise]
  // hookApp's and hookBy's other cases (section 9).
  rule hookApp(_, _, argStop(E)) => E
  rule hookApp(_, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // a symbol not declared: none reaches it
  rule hookBy(true, H, _, hargsNoDv) => evStop(unsupported(argTicket(H)))
  rule hookBy(true, H, _, hargsNoLit) => evStop(unsupported(litTicket(H)))
  // The value written back at the symbol's result sort R, in its one spelling.
  syntax EvRes ::= encodeH(KoreSort, HVal) [function, total, symbol(encodeH)]
  rule encodeH(R:KoreSort, hInt(I)) => vals(ListItem(intDv(R, I)))
  rule encodeH(R:KoreSort, hBool(B)) => vals(ListItem(boolDv(R, B)))
  rule encodeH(_, hNone) => evStop(unsupported(ticketUnbuilt()))
  syntax KorePattern ::= boolDv(KoreSort, Bool) [function, total, symbol(boolDv)]
  rule boolDv(R:KoreSort, true) => \dv { R } ( koreString("\"true\"") )
  rule boolDv(R:KoreSort, false) => \dv { R } ( koreString("\"false\"") )

  // A \dv{S}(L) of a domain, read: its value, an escape, or no literal (section 9's list). The text
  // is tested for "" before findString is applied at its index 0, as intLit does (H0b).
  syntax DvLit ::= dvLitInt(Int)   [symbol(dvLitInt)]
                 | dvLitBool(Bool) [symbol(dvLitBool)]
                 | "dvLitEsc"      [symbol(dvLitEsc)]
                 | "dvLitNone"     [symbol(dvLitNone)]
  // The literal is read from the string its text decodes to under KORE's escapes (decodeLit,
  // STRSLICE; kore-syntax.md:17-77), as a String literal is: \dv{N}("\x37") is the literal 7
  // (kk:t405-hook-attribute reason (11), [ruling.kore] (3)). A text that is no escape of KORE's
  // (decBad) is not read: dvLitEsc.
  syntax DvLit ::= litOf(Map, KoreSort, KoreString)     [function, total, symbol(litOf)]
                 | litDec(DecLit, Bool, Bool)           [function, total, symbol(litDec)]    // the decoded text, Int's domain, Bool's
                 | litText(Bool, Bool, String)          [function, total, symbol(litText)]   // Int's domain, Bool's, the decoded text
                 | litOfInt(IntLit)                     [function, total, symbol(litOfInt)]
  // No reader tests a \dv's text for a backslash: its literal (litOf) and its place in SCHEMA 2.3's
  // order (ordText, section 13) are both read from its decoded string, and every text kore-syntax.k
  // lexes as a KoreString decodes, so decBad (dvLitEsc) is kept for totality and reached by none.
  rule litOf(At, S:KoreSort, L:KoreString)
    => litDec(decodeLit(unquote(kstring(L))), domainSort(At, S, "INT.Int"), domainSort(At, S, "BOOL.Bool"))
    requires notBool domainSort(At, S, "MINT.MInt")   // an MInt literal: mintDec (MINTSLICE, below)
  rule litDec(decOk(T), I, B) => litText(I, B, T)
  rule litDec(decBad, _, _) => dvLitEsc
  rule litText(true, _, T) => litOfInt(intLit(T))
  rule litText(false, true, T) => dvLitBool(true) requires T ==String "true"
  rule litText(false, true, T) => dvLitBool(false) requires T ==String "false"
  rule litText(false, true, T) => dvLitNone requires T =/=String "true" andBool T =/=String "false"
  rule litText(false, false, _) => dvLitNone
  rule litOfInt(intVal(I)) => dvLitInt(I)
  rule litOfInt(noIntLit) => dvLitNone

  // A \dv as a value (ev's other forms, section 7): wherever it stands (t405-dv-anywhere, the Bool
  // always true since INTB2), a literal of Int is written in its one spelling (t405 [ruling.kore] (3): "07" and "7" are
  // one element, so the value is one pattern); a Bool literal likewise, "true" or "false" (a text
  // with an escape, as "\x74rue", decodes to one of them); any other \dv is held as written. Every
  // other form is KK-EQ-S1 as before.
  syntax EvRes ::= evOther(Ctx, Bool, KorePattern)     [function, total, symbol(evOther)]
                 | dvValue(DvLit, KoreSort, KoreString) [function, total, symbol(dvValue)]
  rule evOther(Cx, true, \dv { S:KoreSort } ( L:KoreString )) => dvValue(litOf(cxAt(Cx), S, L), S, L)
  rule evOther(_, _, _) => evStop(unsupported(ticketEqS1())) [owise]
  rule dvValue(dvLitInt(I), S:KoreSort, _) => vals(ListItem(intDv(S, I)))
  rule dvValue(dvLitBool(B), S:KoreSort, _) => vals(ListItem(boolDv(S, B)))
  rule dvValue(_, S:KoreSort, L:KoreString) => vals(ListItem(\dv { S } ( L ))) [owise]

  // The gate's \dv (fnTerm's other forms, section 6; rhsGate, section 10): a \dv of a domain read.
  syntax Bool ::= dvRead(Map, KoreSort)     [function, total, symbol(dvRead)]
                | dvTerm(Map, KorePattern)  [function, total, symbol(dvTerm)]
  rule dvRead(At, S:KoreSort) => domainSort(At, S, "INT.Int") orBool domainSort(At, S, "BOOL.Bool") orBool domainSort(At, S, "MINT.MInt")
  rule dvTerm(At, \dv { S:KoreSort } ( _:KoreString )) => dvRead(At, S)
  rule dvTerm(_, _) => false [owise]
  syntax Gate ::= dvGate(Bool) [function, total, symbol(dvGate)]
  rule dvGate(true) => formed
  rule dvGate(false) => notRead(ticketDv())

  // The one-value fact of a \dv (valuesIn, section 3): a literal is one element; a text that is no
  // escape of KORE's is not read (ticketDv); a \dv that is no literal has no stated fact.
  syntax Why ::= dvValuesWhy(Facts, KorePattern) [function, total, symbol(dvValuesWhy)]
               | litWhy(DvLit)                   [function, total, symbol(litWhy)]
  rule dvValuesWhy(facts(_, _, _, At, _), \dv { S:KoreSort } ( L:KoreString )) => litWhy(litOf(At, S, L))
  rule dvValuesWhy(_, _) => noWhy [owise]
  rule litWhy(dvLitInt(_)) => noWhy
  rule litWhy(dvLitBool(_)) => noWhy
  rule litWhy(dvLitEsc) => why(unsupported(ticketDv()))
  rule litWhy(dvLitNone) => why(unsupported(ticketUnstated()))

  // Two \dv values of one sort matched (match, section 4): one term is matched, as two equal ground
  // terms are; else the literal facts decide, where both are literals: one value matched (one
  // element), two values apart; a missing fact gives its answer (worse, the lesser ticket). A \dv
  // against anything else stays ticketDvMatch.
  syntax Match ::= dvMatch(Facts, KorePattern, KorePattern) [function, total, symbol(dvMatch)]
                 | dvMatchBy(Bool, DvLit, DvLit)            [function, total, symbol(dvMatchBy)]
                 | litMatch(Why, DvLit, DvLit)              [function, total, symbol(litMatch)]
  rule dvMatch(facts(_, _, _, At, _), \dv { S1:KoreSort } ( L1:KoreString ), \dv { S2:KoreSort } ( L2:KoreString ))
    => dvMatchBy(L1 ==K L2, litOf(At, S1, L1), litOf(At, S2, L2))
    requires S1 ==K S2
  rule dvMatch(_, _, _) => undecided(unsupported(ticketDvMatch())) [owise]
  rule dvMatchBy(true, _, _) => matched(.Map)
  rule dvMatchBy(false, X:DvLit, Y:DvLit) => litMatch(worse(litWhy(X), litWhy(Y)), X, Y)
  rule litMatch(why(A:Answer), _, _) => undecided(A)
  rule litMatch(noWhy, X:DvLit, Y:DvLit) => #if X ==K Y #then matched(.Map) #else apart #fi requires notBool widthsPart(X, Y)
  rule litMatch(noWhy, X:DvLit, Y:DvLit) => undecided(unsupported(ticketMIntWidth())) requires widthsPart(X, Y)   // MINTSLICE

  // ---------------------------------------------------------------- H2: partial INT hooks
  //
  // native/HOOK-PLAN.md section 4 (b) and (e), slice H2: the INT hooks K's text does not declare
  // total, each read through H1's table (hookSig, hookValue; section 9's gate, application and
  // tickets unchanged) and guarded by the domain its entry rules (HOOK-PLAN section 1, rule 2): one
  // domain predicate per hook, decided before any host call, so that the host's behaviour off the
  // domain is never read (h2Value applies the host at h2In alone). A predicate answers
  //   h2In       inside the domain: the operation's value, as the entry states it;
  //   h2None     where the entry states no value (#False: kk:t31-int-division reason (3)): the
  //              application denotes nothing, vals(.List) (encodeH), as an argument with no value
  //              does (hookApp at argNone), and the existing machinery takes over: an empty right
  //              side (kk:t02-step-successors (3), kk:t03-applied-rule-blocks's fork), an empty start
  //              (kk:t07-undefined-initial-term), an empty argument (kk:t10-fn-innermost);
  //   h2Open(T)  at a point an unsettled entry leaves open, its construct ticket T (slice H4's,
  //              which widens that hook's one predicate and nothing else);
  //   h2Val(V)   at a point where the registry's decided default states the value V (KDEFAULTS:
  //              INT.pow and INT.powmod at B < 0, below), which is never the host's answer there.
  // INT.powmod is read by kk:t203-int-powmod's own statement, (A ^Int B) %Int C, the power and the
  // t-division remainder composed (the rows INT.pow and INT.tmod read), never by a host powmod: the
  // value t203 states at (-2) ^%Int 3 5 is -3, the remainder's sign the power's.
  // The domains, each the complement of the points its entry states no value at or leaves open:
  //   INT.tdiv, tmod, ediv, emod: a divisor not 0 (kk:t31-int-division; divDom);
  //   INT.shr, shl: N >= 0 (kk:t200-int-shift-log2; shiftDom); INT.log2: X > 0 (t200; log2Dom);
  //   INT.bitRange: IDX >= 0 and LEN >= 0; INT.signExtendBitRange: IDX >= 0 and LEN >= 1, by the
  //     equations at domains.md:1438 and 1440, a shift by a negative amount having no value
  //     (kk:t201-int-bitrange; bitRangeDom, sextDom);
  //   INT.pow: B >= 0, the integer power (domains.md:1228; what every reading of
  //     kk:t202-int-pow-negative shares, its (1)); B < 0 is t202's, unsettled in the text and
  //     decided by the registry's int-pow-negative (powDom, powNeg);
  //   INT.powmod: C not 0 and B >= 0 (t203); at C = 0 no value whatever A and B (t203 (4)), and
  //     B < 0 at C not 0 is kk:t208-int-powmod-negative's, unsettled in the text and decided by the
  //     registry's int-powmod-negative (powmodDom, powmodNeg).
  // Every other point of a passing signature is in its domain (each predicate's owise rule); a list
  // of another shape is no passing signature's, and h2Value's owise answers it (hNone).

  // H2: the rows of H1's table (hookSig, hookValue) for the partial INT hooks
  // (domains.md:1250-1270, 1304, 1318-1319): each argument and the result at INT.Int; each value
  // read through its predicate.
  rule hookSig("INT.pow")                => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.powmod")             => hsig(ListItem("INT.Int") ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.tdiv")               => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.tmod")               => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.ediv")               => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.emod")               => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.shr")                => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.shl")                => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.log2")               => hsig(ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.bitRange")           => hsig(ListItem("INT.Int") ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.signExtendBitRange") => hsig(ListItem("INT.Int") ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookValue("INT.pow", L)                => h2Value(powDom(L), "INT.pow", L)
  rule hookValue("INT.powmod", L)             => h2Value(powmodDom(L), "INT.powmod", L)
  rule hookValue("INT.tdiv", L)               => h2Value(divDom(L), "INT.tdiv", L)
  rule hookValue("INT.tmod", L)               => h2Value(divDom(L), "INT.tmod", L)
  rule hookValue("INT.ediv", L)               => h2Value(divDom(L), "INT.ediv", L)
  rule hookValue("INT.emod", L)               => h2Value(divDom(L), "INT.emod", L)
  rule hookValue("INT.shr", L)                => h2Value(shiftDom(L), "INT.shr", L)
  rule hookValue("INT.shl", L)                => h2Value(shiftDom(L), "INT.shl", L)
  rule hookValue("INT.log2", L)               => h2Value(log2Dom(L), "INT.log2", L)
  rule hookValue("INT.bitRange", L)           => h2Value(bitRangeDom(L), "INT.bitRange", L)
  rule hookValue("INT.signExtendBitRange", L) => h2Value(sextDom(L), "INT.signExtendBitRange", L)

  // The predicates, one per hook (the four of kk:t31-int-division share its one domain, and the two
  // shifts t200's). Each decides by its arguments' values alone, applying no partial operation.
  syntax HDom ::= "h2In"         [symbol(h2In)]
                | "h2None"       [symbol(h2None)]
                | h2Open(String) [symbol(h2Open)]
                | h2Val(Int)     [symbol(h2Val)]
                | "h2Rest"       [symbol(h2Rest)]   // a point whose decided default is rest: the application stays, a residual
                | h2From(Int, HDom) [symbol(h2From)]   // the answer D at the index J in place of the third argument's
  syntax HDom ::= divDom(List)      [function, total, symbol(divDom)]
                | shiftDom(List)    [function, total, symbol(shiftDom)]
                | log2Dom(List)     [function, total, symbol(log2Dom)]
                | bitRangeDom(List) [function, total, symbol(bitRangeDom)]
                | sextDom(List)     [function, total, symbol(sextDom)]
                | powDom(List)      [function, total, symbol(powDom)]
                | powmodDom(List)   [function, total, symbol(powmodDom)]
  // t31: at B = 0 none of the four has a value.
  rule divDom(ListItem(hInt(_)) ListItem(hInt(B))) => h2None requires B ==Int 0
  rule divDom(_) => h2In [owise]
  // t200: shifting by a negative quantity has no value.
  rule shiftDom(ListItem(hInt(_)) ListItem(hInt(N))) => h2None requires N <Int 0
  rule shiftDom(_) => h2In [owise]
  // t200: log2Int of zero or a negative number has no value.
  rule log2Dom(ListItem(hInt(X))) => h2None requires X <=Int 0
  rule log2Dom(_) => h2In [owise]
  // t201: (I >>Int IDX) modInt (1 <<Int LEN) has none at IDX < 0 or LEN < 0.
  rule bitRangeDom(ListItem(hInt(_)) ListItem(hInt(IDX)) ListItem(hInt(LEN))) => h2None requires IDX <Int 0 orBool LEN <Int 0
  rule bitRangeDom(_) => h2In [owise]
  // t201: the equation at 1440 applies 1 <<Int (LEN -Int 1) too, so none at LEN <= 0.
  rule sextDom(ListItem(hInt(_)) ListItem(hInt(IDX)) ListItem(hInt(LEN))) => h2None requires IDX <Int 0 orBool LEN <=Int 0
  rule sextDom(_) => h2In [owise]
  // t202 at B < 0: the registry's decided default (powNeg, below).
  rule powDom(ListItem(hInt(A)) ListItem(hInt(B))) => powNeg(A, B) requires B <Int 0
  rule powDom(_) => h2In [owise]
  // t203: at C = 0 no value, at every B (tested first); t208 at B < 0 and C not 0: the registry's
  // decided default (powmodNeg, below), read from int-pow-negative's answer at the same A and B.
  rule powmodDom(ListItem(hInt(_)) ListItem(hInt(_)) ListItem(hInt(C))) => h2None requires C ==Int 0
  rule powmodDom(ListItem(hInt(A)) ListItem(hInt(B)) ListItem(hInt(C))) => powmodNeg(powNeg(A, B), C) requires C =/=Int 0 andBool B <Int 0
  rule powmodDom(_) => h2In [owise]

  // ---- the decided defaults at INT.pow and INT.powmod (KDEFAULTS, k-rust-a8's ruling (A), 2026-11-27)
  //
  // K's text leaves A ^Int B at B < 0 open (kk:t202-int-pow-negative, unsettled) and with it
  // A ^%Int B C at B < 0 and C not 0 (kk:t208-int-powmod-negative). The registry decides both, and
  // kore.k computes the decided default in every run, the strict run included. Each pick is one
  // rule, whose comment names the registry row (parameter) and the reading id it implements, so that
  // taking another reading is an edit of that rule in place (MUTATIONS.toml, the "-taken"
  // mutations). No hypothesis of either entry is read (section 14).
  //
  // kk:t202-int-pow-negative, parameter int-pow-negative, policy stated-value-else-none, picks
  // integer-power at |A| = 1 and no-value elsewhere. At B < 0:
  // - |A| = 1: integer-power's statement, "the power where it is an integer, at |A| = 1". The power
  //   of A at B is the inverse of A's power at -B > 0; that power is 1 or -1, its own inverse, so
  //   the value is A ^Int (0 -Int B), the integer power at a positive exponent (h2Val), and the
  //   host's operation is not asked at B < 0;
  // - |A| > 1 and A = 0: no integer is the power, and the pick no-value gives no value (h2None:
  //   the application denotes nothing).
  // The alternatives, each taken at the whole point: rest (t202-rest-taken: at every B < 0 the
  // text states no value and no absence, each interpretation giving A ^Int B its own value or
  // none, so the application stays a residual of unknown definedness, h2Rest); integer-power
  // (t202-integer-power-taken: at |A| not 1 it states nothing, as rest, so that rule answers
  // h2Rest); no-value (t202-no-value-taken: no value at |A| = 1 too).
  syntax HDom ::= powNeg(Int, Int) [function, total, symbol(powNeg)]
  // int-pow-negative's pick at |A| = 1: kk:t202-int-pow-negative#integer-power.
  rule [t202-pow-negative-integer-power]: powNeg(A, B) => h2Val(A ^Int (0 -Int B)) requires absInt(A) ==Int 1
  // int-pow-negative's pick at |A| > 1 and at A = 0: kk:t202-int-pow-negative#no-value.
  rule [t202-pow-negative-no-value]: powNeg(A, _) => h2None requires absInt(A) =/=Int 1
  //
  // kk:t208-int-powmod-negative, parameter int-powmod-negative, policy stated-value-else-none,
  // picks integer-power and no-value, by int-pow-negative's pick at the same A and B. Every
  // reading keeps A ^%Int B C equal in value to (A ^Int B) %Int C (t208 (1)), and at C not 0 that
  // is the t-division remainder where the power has a value and nothing where it has none (t208
  // (2)): so powmodNeg reads powNeg's answer at A and B. The alternatives: rest (t208-rest-taken:
  // both rules answer h2Rest, the application A ^%Int B C a residual, which in each
  // interpretation is (A ^Int B) %Int C there or nothing); integer-power
  // (t208-integer-power-taken: where the power states no value, integer-power states nothing, so
  // that rule answers h2Rest); no-value (t208-no-value-taken: no value where the power is stated
  // too).
  syntax HDom ::= powmodNeg(HDom, Int) [function, total, symbol(powmodNeg)]
  // int-powmod-negative's pick where the power V is stated (|A| = 1):
  // kk:t208-int-powmod-negative#integer-power, its remainder by C.
  rule [t208-powmod-negative-integer-power]: powmodNeg(h2Val(V), C) => h2Val(V %Int C)
  // int-powmod-negative's pick where the power has no value (|A| > 1, A = 0):
  // kk:t208-int-powmod-negative#no-value.
  rule [t208-powmod-negative-no-value]: powmodNeg(h2None, _) => h2None
  // Another answer of powNeg, h2Rest under a t202 mutation, is carried as it is: the residual is
  // then the application A ^%Int B C, which in each interpretation is (A ^Int B) %Int C or nothing.
  rule powmodNeg(D, _) => D [owise]

  // The value: the host operation at h2In alone (domains.md's prose and the entries' statements):
  // /Int and %Int by t-division, divInt and modInt by Euclidean division (t31); >>Int the arithmetic
  // right shift and <<Int the left shift, log2Int the index of the highest bit set (t200);
  // bitRangeInt and signExtendBitRangeInt the bits read unsigned and signed (t201); ^Int the power.
  // h2None is no value, h2Open its ticket, h2Val the value a decided default states.
  // h2Rest is a point the registry decides rest (KDSTRLAG): the text fixes no value and no absence
  // there, each interpretation gives the application its own value or none, and what holds under
  // every interpretation is the application itself, unevaluated: a residual of unknown definedness,
  // as [t13-rest] leaves an application no equation covers (section 7). hRest carries that to
  // hookApp, which alone holds the symbol and the values (hookRestBy, section 9). h2From(J, D) is
  // the answer D read at the index J in place of the third argument's (a reading that moves the
  // index, as t184-from-start-taken does); no rule of kore.k as written produces it.
  syntax HVal ::= "hNoValue"     [symbol(hNoValue)]
                | hTicket(String) [symbol(hTicket)]
                | "hRest"        [symbol(hRest)]
  syntax HVal ::= h2Value(HDom, String, List) [function, total, symbol(h2Value)]
  rule h2Value(h2In, "INT.pow", ListItem(hInt(A)) ListItem(hInt(B))) => hInt(A ^Int B)
  rule h2Value(h2In, "INT.powmod", ListItem(hInt(A)) ListItem(hInt(B)) ListItem(hInt(C))) => hInt((A ^Int B) %Int C)   // t203's statement
  rule h2Value(h2In, "INT.tdiv", ListItem(hInt(A)) ListItem(hInt(B))) => hInt(A /Int B)
  rule h2Value(h2In, "INT.tmod", ListItem(hInt(A)) ListItem(hInt(B))) => hInt(A %Int B)
  rule h2Value(h2In, "INT.ediv", ListItem(hInt(A)) ListItem(hInt(B))) => hInt(A divInt B)
  rule h2Value(h2In, "INT.emod", ListItem(hInt(A)) ListItem(hInt(B))) => hInt(A modInt B)
  rule h2Value(h2In, "INT.shr", ListItem(hInt(A)) ListItem(hInt(N))) => hInt(A >>Int N)
  rule h2Value(h2In, "INT.shl", ListItem(hInt(A)) ListItem(hInt(N))) => hInt(A <<Int N)
  rule h2Value(h2In, "INT.log2", ListItem(hInt(X))) => hInt(log2Int(X))
  rule h2Value(h2In, "INT.bitRange", ListItem(hInt(I)) ListItem(hInt(IDX)) ListItem(hInt(LEN))) => hInt(bitRangeInt(I, IDX, LEN))
  rule h2Value(h2In, "INT.signExtendBitRange", ListItem(hInt(I)) ListItem(hInt(IDX)) ListItem(hInt(LEN))) => hInt(signExtendBitRangeInt(I, IDX, LEN))
  rule h2Value(h2None, _, _) => hNoValue
  rule h2Value(h2Open(T), _, _) => hTicket(T)
  rule h2Value(h2Val(V), _, _) => hInt(V)
  rule h2Value(h2Rest, _, _) => hRest
  rule h2Value(h2From(J, D), H, ListItem(A) ListItem(B) ListItem(hInt(_))) => h2Value(D, H, ListItem(A) ListItem(B) ListItem(hInt(J)))
  rule h2Value(_, _, _) => hNone [owise]
  // encodeH's other cases (section 11): no value is the empty value; a ticket stops the evaluation;
  // rest is hookApp's marker, which hookRestBy turns into the residual.
  rule encodeH(_, hNoValue) => vals(.List)
  rule encodeH(_, hTicket(T)) => evStop(unsupported(T))
  rule encodeH(_, hRest) => evHookRest

  // The tickets of the two points while their readings could not all be run (native/TICKETS.toml).
  // Since KDEFAULTS no rule of kore.k as written produces either, and since INTB2 no mutation does:
  // the "-taken" mutations of rest (and of integer-power where it states nothing) answer h2Rest,
  // the reading's own meaning (powNeg, powmodNeg). The functions stay, total, for the rows.
  syntax String ::= ticketPowNeg()    [function, total, symbol(ticketPowNeg)]      // INT.pow at B < 0 (kk:t202-int-pow-negative)
                  | ticketPowmodNeg() [function, total, symbol(ticketPowmodNeg)]   // INT.powmod at B < 0, C not 0 (kk:t208-int-powmod-negative)
  rule ticketPowNeg()    => "KK-WAVE0-S2-POW-NEG"
  rule ticketPowmodNeg() => "KK-WAVE0-S2-POWMOD-NEG"

  // ---------------------------------------------------------------- MINTSLICE: machine integers, MInt{W}
  //
  // native/HOOK-PLAN.md section 6.2, MINT. The sort: a sort application with one argument whose sort
  // is declared with hook{}("MINT.MInt") is MInt at that instance (domainSort, above; t405 [ruling.kore]
  // (1), the key is the attribute; kk:t454-sort-parametric-hook-signature, MInt{N} the sort of width
  // N, the test per instance). Which width a KORE sort argument writes is not ruled (t454 (6),
  // kk:t427-mint-literal-width (4)), so no width is read from the sort: a value's width is its
  // literal's suffix (t427 (4)).
  //
  // The values (t427 (1)): MInt{N}'s values are the machine integers of N bits, each read as one
  // unsigned and one signed integer (MInt2Unsigned, MInt2Signed; domains.md:2911-2915). A value is held
  // as dvLitMInt(N, U): N the width, U its unsigned reading, 0 <= U < 2^N, which names it among the
  // machine integers of N bits; its signed reading is the host's MInt2Signed (below).
  //
  // The literals (t427 (2), (3)): a \dv's decoded string is read as MInt's token, an Int literal V
  // (an optional sign and decimal digits, read as intLit reads one: t405 reason (11)) then p or P
  // then the width's decimal digits N (domains.md:2878-2882, 2890-2891). Any other string is no
  // literal (dvLitNone, as at Int). Where 0 <= V and 2V < 2^N the signed and the unsigned reading
  // both give V (t427 (2)), so the literal is the machine integer whose unsigned reading is V under
  // every reading. Elsewhere (V < 0, or 2V >= 2^N) the literal is out of range under at least one
  // account of "value": kk:t427-mint-literal-width's point, decided by the registry (parameter
  // mint-literal-out-of-range, default residue): the machine integer whose unsigned reading is V
  // modulo 2^N. Under the account under which a half-range literal (-1p8, 255p8) is in range, its
  // machine integer is that residue too, so one rule serves the whole point.
  // The facts (t427 (2): each literal one machine integer): a literal is one element; two literals of
  // one width are one element where their residues agree and apart where they differ (dvMatch,
  // litMatch). Two literals of different widths at one sort are t427 (4)'s unruled point (a \dv whose
  // suffix differs from its sort's width): ticketMIntWidth (widthsPart).
  // The way back writes one spelling per value: "<U>p<N>", U's decimal numeral and a lowercase p
  // (mintDv); any spelling of the value is a literal of it.
  syntax DvLit ::= dvLitMInt(Int, Int)  [symbol(dvLitMInt)]    // the width N, the unsigned reading U
                 | dvLitTicket(String)  [symbol(dvLitTicket)]  // a literal whose point answers a ticket
  syntax DvLit ::= mintDec(DecLit)                  [function, total, symbol(mintDec)]
                 | mintLit(String)                  [function, total, symbol(mintLit)]
                 | mintLitAt(Int, String)           [function, total, symbol(mintLitAt)]   // the suffix's index, the text
                 | mintLitOf(IntLit, String)        [function, total, symbol(mintLitOf)]   // V read, the width's digits
                 | mintIn(Int, Int)                 [function, total, symbol(mintIn)]      // the width N, V
  rule litOf(At, S:KoreSort, L:KoreString) => mintDec(decodeLit(unquote(kstring(L)))) requires domainSort(At, S, "MINT.MInt")
  rule mintDec(decOk(T)) => mintLit(T)
  rule mintDec(decBad) => dvLitEsc
  rule mintLit(T) => dvLitNone requires T ==String ""   // tested before findString at index 0 (H0b)
  rule mintLit(T) => mintLitAt(#if findString(T, "p", 0) >=Int 0 #then findString(T, "p", 0) #else findString(T, "P", 0) #fi, T)
    requires T =/=String ""
  rule mintLitAt(K, _) => dvLitNone requires K <Int 0
  rule mintLitAt(K, T) => mintLitOf(intLit(substrString(T, 0, K)), substrString(T, K +Int 1, lengthString(T))) requires K >=Int 0
  rule mintLitOf(intVal(V), D) => mintIn(String2Int(D), V) requires D =/=String "" andBool digitsOnly(D)
  rule mintLitOf(_, _) => dvLitNone [owise]
  // In range under both readings of "value" (t427 (2)): the machine integer whose unsigned reading is V.
  rule mintIn(N, V) => dvLitMInt(N, V) requires V >=Int 0 andBool 2 *Int V <Int 2 ^Int N
  // mint-literal-out-of-range's pick, out of range under some reading: kk:t427-mint-literal-width#residue.
  rule [t427-mint-literal-residue]: mintIn(N, V) => dvLitMInt(N, V modInt (2 ^Int N)) requires notBool (V >=Int 0 andBool 2 *Int V <Int 2 ^Int N)
  syntax KorePattern ::= mintDv(KoreSort, Int, Int) [function, total, symbol(mintDv)]
  rule mintDv(R:KoreSort, N, U) => \dv { R } ( koreString("\"" +String Int2String(U) +String "p" +String Int2String(N) +String "\"") )
  syntax Bool ::= widthsPart(DvLit, DvLit) [function, total, symbol(widthsPart)]
  rule widthsPart(dvLitMInt(N, _), dvLitMInt(M, _)) => N =/=Int M
  rule widthsPart(_, _) => false [owise]
  rule litWhy(dvLitMInt(_, _)) => noWhy
  rule litWhy(dvLitTicket(T)) => why(unsupported(T))
  rule dvValue(dvLitMInt(N, U), S:KoreSort, _) => vals(ListItem(mintDv(S, N, U)))
  rule litArg(dvLitMInt(N, U), hargs(L)) => hargs(ListItem(hMInt(N, U)) L)
  syntax HVal ::= hMInt(Int, Int) [symbol(hMInt)]   // the width, the unsigned reading
  rule encodeH(R:KoreSort, hMInt(N, U)) => vals(ListItem(mintDv(R, N, U)))

  // The hooks' signatures (t454): each MINT hook at {Width} is stated at every instance, so a
  // declaration passes where its sorts are an instance of the library's (domains.md:2906-3041): each
  // place the library writes MInt{Width} a sort hooked MINT.MInt with one argument, all of them one
  // sort (one instance, t454 (4)), each other place by its sort hook (msig, mintOne). A declaration
  // with sort parameters, or an application written with them, is not read here (the gate's
  // ticketParam).
  syntax HookSig ::= msig(List, String) [symbol(msig)]
  rule sigPasses(At, sym(.KoreSortVars, As:KoreSorts, R:KoreSort, _), msig(Ds, D))
    => domainSort(At, R, D) andBool sortsAre(At, As, Ds) andBool size(mintSorts(At, `kore'Sorts`(R, As))) <=Int 1
  syntax Set ::= mintSorts(Map, KoreSorts) [function, total, symbol(mintSorts)]
  rule mintSorts(_, .KoreSorts) => .Set
  rule mintSorts(At, `kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => SetItem(S) mintSorts(At, Ss) requires domainSort(At, S, "MINT.MInt") andBool notBool S in mintSorts(At, Ss)
  rule mintSorts(At, `kore'Sorts`(_:KoreSort, Ss:KoreSorts)) => mintSorts(At, Ss) [owise]
  rule hookSig("MINT.bitwidth") => msig(ListItem("MINT.MInt"), "INT.Int")
  rule hookSig("MINT.svalue")   => msig(ListItem("MINT.MInt"), "INT.Int")
  rule hookSig("MINT.uvalue")   => msig(ListItem("MINT.MInt"), "INT.Int")
  rule hookSig("MINT.and")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.xor")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.or")       => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.udiv")     => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.urem")     => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.sdiv")     => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.srem")     => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.eq")       => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "BOOL.Bool")
  rule hookSig("MINT.ne")       => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "BOOL.Bool")
  rule hookSig("MINT.ult")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "BOOL.Bool")
  rule hookSig("MINT.ule")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "BOOL.Bool")
  rule hookSig("MINT.ugt")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "BOOL.Bool")
  rule hookSig("MINT.uge")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "BOOL.Bool")
  rule hookSig("MINT.slt")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "BOOL.Bool")
  rule hookSig("MINT.sle")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "BOOL.Bool")
  rule hookSig("MINT.sgt")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "BOOL.Bool")
  rule hookSig("MINT.sge")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "BOOL.Bool")

  // The values (domains.md:2903-2915, 2975-2997, 3024-3041) are the host's: kore.k imports MINT and
  // applies each hook's own K operation inside one application (HOOK-PLAN section 1, rule 5): the
  // held arguments are made host MInts at their width, the operation is applied, and its result is
  // read back at once (an MInt by MInt2Unsigned into hMInt; an Int or a Bool as it is). No host MInt
  // leaves the application. kore.k computes none of these operations in K: no catalogue entry shows a
  // convention dispute inside bitwidth, the two readings, &MInt, xorMInt, |MInt, the comparisons or
  // the four divisions where K's text states their value (a8, 2026-11-28: a function is computed in
  // K only where its entry shows such a dispute).
  //
  // The widths: an implementation limit of kore.k's, not a point of the theory. The host call needs
  // the width written as a sort: a host MInt is at a sort MInt{N} written in kore.k's own text, and a
  // rule over {Width} is instantiated only at the sorts written there, never at a width read at run
  // time. So the host is applied at the widths kore.k writes as sorts: 8, the width of domains.md's
  // example (2882), and 64 and 256, the widths its remarks name (2931, 2980); the kompiled catalogue
  // cases and the controls apply MInt at no other width (a8, 2026-11-28: every width the corpus
  // uses). At any other width the application answers ticketMIntHostWidth, which is open work, never
  // coverage: one more instance per width closes it there, never a K computation and never a wider
  // width's. Where kdparam's walk reads the width from the sort argument (t454's instance, SortM{W}),
  // the width it reads selects the instance.
  //
  // The bridge. A held value is (N, U), U its unsigned reading. Its host value is Int2MInt(U) at width
  // N, taken only where MInt2Unsigned of it is U (mint1, mint2): by MInt2Unsigned's statement
  // (2911-2915) the one machine integer of N bits whose unsigned reading is U is the value held, so
  // the bridge rests on that sentence, not on what Int2MInt's states of an Int at or above 2^(N-1)
  // (kk:t427-mint-literal-width (9) rules no such literal).
  //
  // The guards, each before any host call (rule 2): two values of different widths at one sort are
  // t427 (4)'s point (ticketMIntWidth); the four divisions at a zero divisor are
  // kk:t441-mint-division-by-zero's point, the registry's decided default (mintDivZero, below), so no
  // host division is applied at 0; /sMInt and %sMInt at a negative operand are t441's "not ruled
  // here", the rounding and the sign (ticketMIntSignedNeg), so the host's signed division is applied
  // only where both signed readings, the host's MInt2Signed, are at least 0.
  // +MInt, -MInt, *MInt, ~MInt, --MInt, the shifts and Int2MInt are not read yet (MINTSLICE
  // increment 2): they answer the gate's ticketHook. ^MInt, the min/max, roundMInt, signExtendMInt
  // and the Bytes conversions are hooks krust's backend does not evaluate (e1's E4 inventory): each
  // is a kore.k ticket at its hook, KK-WAVE0-S2-MINT-HOST-UNEVALUATED-<HOOK> (native/TICKETS.toml),
  // which closes when krust evaluates that hook. ^MInt and the min/max answer theirs (mintGap, given
  // the hook's ticket), and roundMInt and MInt2Bytes theirs at their signatures (two widths, a Bytes
  // place; MInt2Bytes off width 256 is one unnamed Bytes, below). No sentence describes signExtendMInt
  // or Bytes2MInt (domains.md:3057-3067 describe roundMInt alone; kk:t473-mint-bytes-conversion (3),
  // kk:t563-mint-sext (3)): they are read as HOOK-UNDESCRIBED's (section 11, after the unnamed values),
  // with no host call, at the library's own {Width1, Width2} and {Width} declarations too (section 16,
  // KDPARAM), since their value is the same at every instance.
  rule hookValue("MINT.bitwidth", ListItem(hMInt(N, U))) => mint1("MINT.bitwidth", N, U)
  rule hookValue("MINT.uvalue", ListItem(hMInt(N, U))) => mint1("MINT.uvalue", N, U)
  rule hookValue("MINT.svalue", ListItem(hMInt(N, U))) => mint1("MINT.svalue", N, U)
  rule hookValue("MINT.and", L) => mintBin("MINT.and", L)
  rule hookValue("MINT.xor", L) => mintBin("MINT.xor", L)
  rule hookValue("MINT.or", L)  => mintBin("MINT.or", L)
  rule hookValue("MINT.udiv", L) => mintBin("MINT.udiv", L)
  rule hookValue("MINT.urem", L) => mintBin("MINT.urem", L)
  rule hookValue("MINT.sdiv", L) => mintBin("MINT.sdiv", L)
  rule hookValue("MINT.srem", L) => mintBin("MINT.srem", L)
  rule hookValue("MINT.eq", L)  => mintBin("MINT.eq", L)
  rule hookValue("MINT.ne", L)  => mintBin("MINT.ne", L)
  rule hookValue("MINT.ult", L) => mintBin("MINT.ult", L)
  rule hookValue("MINT.ule", L) => mintBin("MINT.ule", L)
  rule hookValue("MINT.ugt", L) => mintBin("MINT.ugt", L)
  rule hookValue("MINT.uge", L) => mintBin("MINT.uge", L)
  rule hookValue("MINT.slt", L) => mintBin("MINT.slt", L)
  rule hookValue("MINT.sle", L) => mintBin("MINT.sle", L)
  rule hookValue("MINT.sgt", L) => mintBin("MINT.sgt", L)
  rule hookValue("MINT.sge", L) => mintBin("MINT.sge", L)
  rule hookValue("MINT.pow", L)  => mintGap(ticketMIntUnevaluatedPow(), L)
  rule hookValue("MINT.smax", L) => mintGap(ticketMIntUnevaluatedSmax(), L)
  rule hookValue("MINT.smin", L) => mintGap(ticketMIntUnevaluatedSmin(), L)
  rule hookValue("MINT.umax", L) => mintGap(ticketMIntUnevaluatedUmax(), L)
  rule hookValue("MINT.umin", L) => mintGap(ticketMIntUnevaluatedUmin(), L)
  rule hookSig("MINT.pow")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.smax")     => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.smin")     => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.umax")     => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.umin")     => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  // roundMInt, {Width1, Width2} MInt{Width1} ::= roundMInt(MInt{Width2}) (domains.md:3059-3066): two
  // width parameters, so its argument and its result are each MInt at an instance of its own (t454,
  // per instance), one sort or two (hsig: each place by its sort hook). It is read at one held MInt.
  // Its value, the argument's low-order bits truncated or zero-extended to the result's width
  // (3059-3063), is the host's MINT.round, which krust's backend, kore.k's host, does not evaluate
  // (e1's E4 inventory): the hook's host ticket, never a value computed in K. Closing it also needs
  // the result's width, which no literal writes and no sentence says how a KORE sort writes (t454
  // (6), t427 (4)); kdparam's walk reading it from the sort argument would select it.
  rule hookSig("MINT.round") => hsig(ListItem("MINT.MInt"), "MINT.MInt")
  rule hookValue("MINT.round", ListItem(hMInt(_, _))) => hTicket(ticketMIntUnevaluatedRound())
  // MInt2Bytes, {Width} Bytes ::= MInt2Bytes(MInt{Width}) (2933), total, read at one held MInt, its
  // width its literal's suffix (t427 (4)). kk:t473-mint-bytes-conversion (settled): at width 256 its
  // value is the 32 bytes of the word, most significant first (the format clause, 2931), the host's
  // MINT.MInt2bytes, which krust does not evaluate: the hook's host ticket. At any other width it is
  // one Bytes no sentence names (t473 (2)), which kore.k does not carry, decided before any host call.
  rule hookSig("MINT.MInt2bytes") => msig(ListItem("MINT.MInt"), "BYTES.Bytes")
  rule hookValue("MINT.MInt2bytes", ListItem(hMInt(N, _))) => hTicket(ticketMIntUnevaluatedMInt2bytes()) requires N ==Int 256
  rule hookValue("MINT.MInt2bytes", ListItem(hMInt(N, _))) => hTicket(ticketBytesUnnamed()) requires N =/=Int 256
  syntax HVal ::= mintBin(String, List)          [function, total, symbol(mintBin)]
                | mintOp(String, Int, Int, Int)  [function, total, symbol(mintOp)]   // the hook, the width, the two unsigned readings
                | mintGap(String, List)          [function, total, symbol(mintGap)]  // a hook the host does not evaluate (its ticket), past the width guard
  rule mintBin(H, ListItem(hMInt(N, X)) ListItem(hMInt(M, Y))) => mintOp(H, N, X, Y) requires N ==Int M
  rule mintBin(_, ListItem(hMInt(N, _)) ListItem(hMInt(M, _))) => hTicket(ticketMIntWidth()) requires N =/=Int M
  rule mintBin(_, _) => hNone [owise]
  rule mintGap(_, ListItem(hMInt(N, _)) ListItem(hMInt(M, _))) => hTicket(ticketMIntWidth()) requires N =/=Int M
  rule mintGap(T, ListItem(hMInt(N, _)) ListItem(hMInt(M, _))) => hTicket(T) requires N ==Int M
  rule mintGap(_, _) => hNone [owise]
  rule mintOp(H, N, X, Y) => mintDivZero(H, N, X) requires isMintDiv(H) andBool Y ==Int 0
  rule mintOp(H, N, X, Y) => mint2(H, N, X, Y) requires notBool (isMintDiv(H) andBool Y ==Int 0)
  syntax Bool ::= isMintDiv(String) [function, total, symbol(isMintDiv)]
  rule isMintDiv(H) => H ==String "MINT.udiv" orBool H ==String "MINT.urem" orBool H ==String "MINT.sdiv" orBool H ==String "MINT.srem"

  // The instances: Int2MInt at each width kore.k writes as a sort (the bridge, above), and each
  // operation applied there. A width written as no sort here, or a bridge that does not give the held
  // value, answers ticketMIntHostWidth (the host call needs the width written as a sort).
  syntax MInt{8}   ::= mi8(Int)   [function, total, symbol(mi8)]
  syntax MInt{64}  ::= mi64(Int)  [function, total, symbol(mi64)]
  syntax MInt{256} ::= mi256(Int) [function, total, symbol(mi256)]
  rule mi8(U) => Int2MInt(U)
  rule mi64(U) => Int2MInt(U)
  rule mi256(U) => Int2MInt(U)
  syntax HVal ::= mint1(String, Int, Int)       [function, total, symbol(mint1)]   // the hook, the width, the unsigned reading
                | mint2(String, Int, Int, Int)  [function, total, symbol(mint2)]   // the hook, the width, the two unsigned readings
  rule mint1(H, 8, U) => mintAt8(H, mi8(U), mi8(U)) requires MInt2Unsigned(mi8(U)) ==Int U
  rule mint1(H, 64, U) => mintAt64(H, mi64(U), mi64(U)) requires MInt2Unsigned(mi64(U)) ==Int U
  rule mint1(H, 256, U) => mintAt256(H, mi256(U), mi256(U)) requires MInt2Unsigned(mi256(U)) ==Int U
  rule mint1(_, _, _) => hTicket(ticketMIntHostWidth()) [owise]
  rule mint2(H, 8, X, Y) => mintAt8(H, mi8(X), mi8(Y)) requires MInt2Unsigned(mi8(X)) ==Int X andBool MInt2Unsigned(mi8(Y)) ==Int Y
  rule mint2(H, 64, X, Y) => mintAt64(H, mi64(X), mi64(Y)) requires MInt2Unsigned(mi64(X)) ==Int X andBool MInt2Unsigned(mi64(Y)) ==Int Y
  rule mint2(H, 256, X, Y) => mintAt256(H, mi256(X), mi256(Y)) requires MInt2Unsigned(mi256(X)) ==Int X andBool MInt2Unsigned(mi256(Y)) ==Int Y
  rule mint2(_, _, _, _) => hTicket(ticketMIntHostWidth()) [owise]
  // A unary hook reads its first operand (mint1 passes the one value twice).
  syntax HVal ::= mintAt8(String, MInt{8}, MInt{8})       [function, total, symbol(mintAt8)]
                | mintAt64(String, MInt{64}, MInt{64})    [function, total, symbol(mintAt64)]
                | mintAt256(String, MInt{256}, MInt{256}) [function, total, symbol(mintAt256)]
  rule mintAt8("MINT.bitwidth", A, _) => hInt(bitwidthMInt(A))
  rule mintAt8("MINT.uvalue", A, _)   => hInt(MInt2Unsigned(A))
  rule mintAt8("MINT.svalue", A, _)   => hInt(MInt2Signed(A))
  rule mintAt8("MINT.and", A, B)  => hMInt(8, MInt2Unsigned(A &MInt B))
  rule mintAt8("MINT.xor", A, B)  => hMInt(8, MInt2Unsigned(A xorMInt B))
  rule mintAt8("MINT.or", A, B)   => hMInt(8, MInt2Unsigned(A |MInt B))
  rule mintAt8("MINT.eq", A, B)   => hBool(A ==MInt B)
  rule mintAt8("MINT.ne", A, B)   => hBool(A =/=MInt B)
  rule mintAt8("MINT.ult", A, B)  => hBool(A <uMInt B)
  rule mintAt8("MINT.ule", A, B)  => hBool(A <=uMInt B)
  rule mintAt8("MINT.ugt", A, B)  => hBool(A >uMInt B)
  rule mintAt8("MINT.uge", A, B)  => hBool(A >=uMInt B)
  rule mintAt8("MINT.slt", A, B)  => hBool(A <sMInt B)
  rule mintAt8("MINT.sle", A, B)  => hBool(A <=sMInt B)
  rule mintAt8("MINT.sgt", A, B)  => hBool(A >sMInt B)
  rule mintAt8("MINT.sge", A, B)  => hBool(A >=sMInt B)
  rule mintAt8("MINT.udiv", A, B) => hMInt(8, MInt2Unsigned(A /uMInt B))
  rule mintAt8("MINT.urem", A, B) => hMInt(8, MInt2Unsigned(A %uMInt B))
  rule mintAt8("MINT.sdiv", A, B) => hMInt(8, MInt2Unsigned(A /sMInt B)) requires MInt2Signed(A) >=Int 0 andBool MInt2Signed(B) >=Int 0
  rule mintAt8("MINT.srem", A, B) => hMInt(8, MInt2Unsigned(A %sMInt B)) requires MInt2Signed(A) >=Int 0 andBool MInt2Signed(B) >=Int 0
  rule mintAt8(H, A, B) => hTicket(ticketMIntSignedNeg()) requires (H ==String "MINT.sdiv" orBool H ==String "MINT.srem") andBool notBool (MInt2Signed(A) >=Int 0 andBool MInt2Signed(B) >=Int 0)
  rule mintAt8(_, _, _) => hNone [owise]
  rule mintAt64("MINT.bitwidth", A, _) => hInt(bitwidthMInt(A))
  rule mintAt64("MINT.uvalue", A, _)   => hInt(MInt2Unsigned(A))
  rule mintAt64("MINT.svalue", A, _)   => hInt(MInt2Signed(A))
  rule mintAt64("MINT.and", A, B)  => hMInt(64, MInt2Unsigned(A &MInt B))
  rule mintAt64("MINT.xor", A, B)  => hMInt(64, MInt2Unsigned(A xorMInt B))
  rule mintAt64("MINT.or", A, B)   => hMInt(64, MInt2Unsigned(A |MInt B))
  rule mintAt64("MINT.eq", A, B)   => hBool(A ==MInt B)
  rule mintAt64("MINT.ne", A, B)   => hBool(A =/=MInt B)
  rule mintAt64("MINT.ult", A, B)  => hBool(A <uMInt B)
  rule mintAt64("MINT.ule", A, B)  => hBool(A <=uMInt B)
  rule mintAt64("MINT.ugt", A, B)  => hBool(A >uMInt B)
  rule mintAt64("MINT.uge", A, B)  => hBool(A >=uMInt B)
  rule mintAt64("MINT.slt", A, B)  => hBool(A <sMInt B)
  rule mintAt64("MINT.sle", A, B)  => hBool(A <=sMInt B)
  rule mintAt64("MINT.sgt", A, B)  => hBool(A >sMInt B)
  rule mintAt64("MINT.sge", A, B)  => hBool(A >=sMInt B)
  rule mintAt64("MINT.udiv", A, B) => hMInt(64, MInt2Unsigned(A /uMInt B))
  rule mintAt64("MINT.urem", A, B) => hMInt(64, MInt2Unsigned(A %uMInt B))
  rule mintAt64("MINT.sdiv", A, B) => hMInt(64, MInt2Unsigned(A /sMInt B)) requires MInt2Signed(A) >=Int 0 andBool MInt2Signed(B) >=Int 0
  rule mintAt64("MINT.srem", A, B) => hMInt(64, MInt2Unsigned(A %sMInt B)) requires MInt2Signed(A) >=Int 0 andBool MInt2Signed(B) >=Int 0
  rule mintAt64(H, A, B) => hTicket(ticketMIntSignedNeg()) requires (H ==String "MINT.sdiv" orBool H ==String "MINT.srem") andBool notBool (MInt2Signed(A) >=Int 0 andBool MInt2Signed(B) >=Int 0)
  rule mintAt64(_, _, _) => hNone [owise]
  rule mintAt256("MINT.bitwidth", A, _) => hInt(bitwidthMInt(A))
  rule mintAt256("MINT.uvalue", A, _)   => hInt(MInt2Unsigned(A))
  rule mintAt256("MINT.svalue", A, _)   => hInt(MInt2Signed(A))
  rule mintAt256("MINT.and", A, B)  => hMInt(256, MInt2Unsigned(A &MInt B))
  rule mintAt256("MINT.xor", A, B)  => hMInt(256, MInt2Unsigned(A xorMInt B))
  rule mintAt256("MINT.or", A, B)   => hMInt(256, MInt2Unsigned(A |MInt B))
  rule mintAt256("MINT.eq", A, B)   => hBool(A ==MInt B)
  rule mintAt256("MINT.ne", A, B)   => hBool(A =/=MInt B)
  rule mintAt256("MINT.ult", A, B)  => hBool(A <uMInt B)
  rule mintAt256("MINT.ule", A, B)  => hBool(A <=uMInt B)
  rule mintAt256("MINT.ugt", A, B)  => hBool(A >uMInt B)
  rule mintAt256("MINT.uge", A, B)  => hBool(A >=uMInt B)
  rule mintAt256("MINT.slt", A, B)  => hBool(A <sMInt B)
  rule mintAt256("MINT.sle", A, B)  => hBool(A <=sMInt B)
  rule mintAt256("MINT.sgt", A, B)  => hBool(A >sMInt B)
  rule mintAt256("MINT.sge", A, B)  => hBool(A >=sMInt B)
  rule mintAt256("MINT.udiv", A, B) => hMInt(256, MInt2Unsigned(A /uMInt B))
  rule mintAt256("MINT.urem", A, B) => hMInt(256, MInt2Unsigned(A %uMInt B))
  rule mintAt256("MINT.sdiv", A, B) => hMInt(256, MInt2Unsigned(A /sMInt B)) requires MInt2Signed(A) >=Int 0 andBool MInt2Signed(B) >=Int 0
  rule mintAt256("MINT.srem", A, B) => hMInt(256, MInt2Unsigned(A %sMInt B)) requires MInt2Signed(A) >=Int 0 andBool MInt2Signed(B) >=Int 0
  rule mintAt256(H, A, B) => hTicket(ticketMIntSignedNeg()) requires (H ==String "MINT.sdiv" orBool H ==String "MINT.srem") andBool notBool (MInt2Signed(A) >=Int 0 andBool MInt2Signed(B) >=Int 0)
  rule mintAt256(_, _, _) => hNone [owise]

  // ---- the decided default at a zero divisor (kk:t441-mint-division-by-zero, unsettled in the text)
  //
  // Parameter mint-division-by-zero, policy stated-value-else-none, picks modulus-dividend at %sMInt
  // and %uMInt and no-value at /sMInt and /uMInt. At %sMInt and %uMInt the modulus by 0, taken as the
  // residue modulo 0, is the dividend: its own N bits (t441 (6)). At /sMInt and /uMInt no integer is
  // a quotient by 0, and the pick names no MInt no sentence names (the four are function and not
  // total): the application denotes nothing (hNoValue). The alternatives, each a "-taken" mutation:
  // rest (t441-rest-taken: all four answer ticketMIntDivZero), some-value (t441-some-value-taken: all
  // four have a value no sentence names, ticketMIntUnnamed), no-value at the moduli too
  // (t441-no-value-taken), modulus-dividend at the quotients, which leaves them as rest does
  // (t441-modulus-dividend-taken: ticketMIntDivZero).
  syntax HVal ::= mintDivZero(String, Int, Int) [function, total, symbol(mintDivZero)]   // the hook, the width, the dividend
  // mint-division-by-zero's pick at %sMInt and %uMInt: kk:t441-mint-division-by-zero#modulus-dividend.
  rule [t441-mint-rem-zero-dividend]: mintDivZero(H, N, X) => hMInt(N, X) requires H ==String "MINT.urem" orBool H ==String "MINT.srem"
  // mint-division-by-zero's pick at /sMInt and /uMInt: kk:t441-mint-division-by-zero#no-value.
  rule [t441-mint-div-zero-no-value]: mintDivZero(H, _, _) => hNoValue requires H ==String "MINT.udiv" orBool H ==String "MINT.sdiv"
  rule mintDivZero(_, _, _) => hNone [owise]

  // The tickets of MINTSLICE's points (native/TICKETS.toml).
  syntax String ::= ticketMIntWidth()     [function, total, symbol(ticketMIntWidth)]      // two widths at one sort (t427 (4))
                  | ticketMIntSignedNeg() [function, total, symbol(ticketMIntSignedNeg)]  // /sMInt, %sMInt at a negative operand (t441, not ruled)
                  | ticketMIntLitRange()  [function, total, symbol(ticketMIntLitRange)]   // t427's point under rest (t427-rest-taken)
                  | ticketMIntDivZero()   [function, total, symbol(ticketMIntDivZero)]    // t441's point under rest (t441-rest-taken)
                  | ticketMIntUnnamed()   [function, total, symbol(ticketMIntUnnamed)]    // t441's point under some-value (t441-some-value-taken)
                  | ticketMIntHostWidth() [function, total, symbol(ticketMIntHostWidth)]  // the host call needs the width written as a sort
                  // a MINT hook krust's backend does not evaluate, one ticket per hook
                  | ticketMIntUnevaluatedPow()  [function, total, symbol(ticketMIntUnevaluatedPow)]   // ^MInt
                  | ticketMIntUnevaluatedSmax() [function, total, symbol(ticketMIntUnevaluatedSmax)]  // sMaxMInt
                  | ticketMIntUnevaluatedSmin() [function, total, symbol(ticketMIntUnevaluatedSmin)]  // sMinMInt
                  | ticketMIntUnevaluatedUmax() [function, total, symbol(ticketMIntUnevaluatedUmax)]  // uMaxMInt
                  | ticketMIntUnevaluatedUmin() [function, total, symbol(ticketMIntUnevaluatedUmin)]  // uMinMInt
                  | ticketMIntUnevaluatedRound() [function, total, symbol(ticketMIntUnevaluatedRound)]  // roundMInt
                  | ticketMIntUnevaluatedMInt2bytes() [function, total, symbol(ticketMIntUnevaluatedMInt2bytes)]  // MInt2Bytes at width 256
  rule ticketMIntHostWidth() => "KK-WAVE0-S2-MINT-HOST-WIDTH"
  rule ticketMIntUnevaluatedRound() => "KK-WAVE0-S2-MINT-HOST-UNEVALUATED-ROUND"
  rule ticketMIntUnevaluatedMInt2bytes() => "KK-WAVE0-S2-MINT-HOST-UNEVALUATED-MINT2BYTES"
  rule ticketMIntUnevaluatedPow()  => "KK-WAVE0-S2-MINT-HOST-UNEVALUATED-POW"
  rule ticketMIntUnevaluatedSmax() => "KK-WAVE0-S2-MINT-HOST-UNEVALUATED-SMAX"
  rule ticketMIntUnevaluatedSmin() => "KK-WAVE0-S2-MINT-HOST-UNEVALUATED-SMIN"
  rule ticketMIntUnevaluatedUmax() => "KK-WAVE0-S2-MINT-HOST-UNEVALUATED-UMAX"
  rule ticketMIntUnevaluatedUmin() => "KK-WAVE0-S2-MINT-HOST-UNEVALUATED-UMIN"
  rule ticketMIntWidth()     => "KK-WAVE0-S2-MINT-WIDTH"
  rule ticketMIntSignedNeg() => "KK-WAVE0-S2-MINT-SIGNED-NEG"
  rule ticketMIntLitRange()  => "KK-WAVE0-S2-MINT-LIT-RANGE"
  rule ticketMIntDivZero()   => "KK-WAVE0-S2-MINT-DIV-ZERO"
  rule ticketMIntUnnamed()   => "KK-WAVE0-S2-MINT-UNNAMED"

  // ---------------------------------------------------------------- H3: KEQUAL and left-side literals
  //
  // native/HOOK-PLAN.md section 4 (a), (b) ("==K and apartness") and (e), slice H3.
  //
  // Left sides. A rule's left side, and an equation's argument pattern (written as an argument, or as
  // the pattern of an \in conjunct that binds), may hold a \dv of a sort declared with the sort hook
  // INT.Int or BOOL.Bool (ctorTerm's other forms, section 2, through dvTerm; lhsGate, section 10,
  // through dvLhsGate). It is matched as a value is (match, section 4; dvMatch, above), by
  // kk:t405-hook-attribute [ruling.kore] (3)'s literal sentences: two literals of one value are one
  // element, so \dv{S}("07") matches \dv{S}("7"), and literals of different values are apart. A left
  // side is not evaluated, so its \dv keeps the spelling the text writes; the value it meets is in its
  // one spelling (ev), and dvMatch decides by value, not by spelling. A \dv of another sort in a left
  // side stays unsupported (ticketDvLhs). A \dv is read by its decoded text (litOf, STRSLICE); one with
  // no literal has no stated fact, and a match that needs one answers as dvMatch does (KK-WAVE0-L3-UNSTATED).
  //
  // KEQUAL.eq and KEQUAL.ne (kk:t32-keq-ite): at arguments A and B that each denote one element,
  // A ==K B is true where they denote the same element and false where they denote different ones,
  // and A =/=K B is notBool (A ==K B); neither has a value where an argument has none
  // (kk:t30-hooks-strict; hookApp's argNone, section 9). Which elements the arguments denote is read
  // only from the facts the matcher reads (section 3, dvMatch), never from the arguments' spelling:
  // first the one-value facts that each denotes one element (valuesIn), then match(A, B), a ground
  // term against a ground term:
  //   matched: every element of B is in A, and each is one element, so they are one: true;
  //   apart: no element of B is in A, so the two elements differ: false. The apart facts are the
  //     literals of different values (t405 (3), dvMatch), the written constructor facts (section 3),
  //     and a symbol's written one-way fact above an apart argument;
  //   undecided(Ans): no fact decides, and the answer is the matcher's missing-fact answer, Ans.
  // A host ==K of the two patterns is never the meaning. kk:t231-generated-symbol-definition (2)(b)'s
  // apart fact, one-item K sequences at a projected sort, is not read: it is kseq's one-way fact in
  // its first argument at the tail dotk alone, a form the matcher's facts (one way in every argument)
  // do not hold, so a verdict that needs it gets the missing-fact answer.
  // The signature, t405 [ruling.kore] (2)'s test as it names the sorts today: each argument sort is
  // SortK{}, by the whole name, since K's text states ==K and =/=K at K (domains.md:2325-2326), and
  // the result sort is declared with BOOL.Bool's sort hook. The sort hooks K.K and K.KItem add no
  // sentence there, and the test reads SortK{} by its whole name, whatever its attributes
  // (kk:t453-k-kitem-sort-hooks, settling G2); a sort of another name with those hooks is not ruled
  // (t453 (4)). KEQUAL.ite, sort-parametric, is read per instance (KEQSLICE, section 16; G14).

  // H3: the KEQUAL rows of the table (hookSig and hookValue, section 11). A sort told by its whole
  // name is sortNamed(N), beside the sort hooks the other rows list.
  syntax SortName ::= sortNamed(KoreId) [symbol(sortNamed)]
  rule hookSig("KEQUAL.eq") => hsig(ListItem(sortNamed(#token("SortK", "KoreId"))) ListItem(sortNamed(#token("SortK", "KoreId"))), "BOOL.Bool")
  rule hookSig("KEQUAL.ne") => hsig(ListItem(sortNamed(#token("SortK", "KoreId"))) ListItem(sortNamed(#token("SortK", "KoreId"))), "BOOL.Bool")
  rule sortsAre(At, `kore'Sorts`(S:KoreSort, Ss:KoreSorts), ListItem(sortNamed(N:KoreId)) Ds)
    => S ==K `kore'Sort'App`(N, .KoreSorts) andBool sortsAre(At, Ss, Ds)
  syntax HVal ::= hEqK(Bool) [symbol(hEqK)]   // whether the two arguments are one element
  rule hookValue("KEQUAL.eq", ListItem(hEqK(B))) => hBool(B)
  rule hookValue("KEQUAL.ne", ListItem(hEqK(B))) => hBool(notBool B)

  // The arguments of a hook, read (hookApp, section 9): a KEQUAL hook's by the matcher's facts
  // (keqArgs), any other's as argsOf reads them.
  syntax HArgs ::= hargsStop(Answer) [symbol(hargsStop)]   // the facts leave the verdict to this answer
  syntax HArgs ::= hookArgs(Facts, String, KorePatterns) [function, total, symbol(hookArgs)]
                 | keqArgs(Facts, KorePatterns)          [function, total, symbol(keqArgs)]
                 | keqBy(Why, Match)                     [function, total, symbol(keqBy)]   // one value of both, their match
  syntax Bool ::= isKequal(String) [function, total, symbol(isKequal)]
  rule isKequal(H) => H ==String "KEQUAL.eq" orBool H ==String "KEQUAL.ne"
  rule hookArgs(facts(Fu, Di, In, At, Sy), H, Vs:KorePatterns) => unnArgs(facts(Fu, Di, In, At, Sy), Vs, unnReads(facts(Fu, Di, In, At, Sy), H, Vs, argsOf(At, Vs))) requires notBool isKequal(H) andBool notBool undescribedHook(H) andBool notBool worldHook(H)
  rule hookArgs(Fa, H, Vs:KorePatterns) => keqArgs(Fa, Vs) requires isKequal(H) andBool notBool undescribedHook(H) andBool notBool worldHook(H)
  rule hookArgs(Fa, H, Vs:KorePatterns) => undArgs(valuesInAll(Fa, Vs)) requires undescribedHook(H)   // HOOK-UNDESCRIBED, below
  rule hookArgs(Fa, H, Vs:KorePatterns) => worldArgs(valuesInAll(Fa, Vs)) requires worldHook(H) andBool notBool undescribedHook(H)   // KKWORLD, below
  rule keqArgs(Fa, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)))
    => keqUnnBy(unnHeld(Fa, A) orBool unnHeld(Fa, B), worse(valuesIn(Fa, A), valuesIn(Fa, B)), match(Fa, A, B))
  rule keqArgs(_, _) => hargsStop(unsupported(ticketUnbuilt())) [owise]   // two arguments, by the signature: none reaches it
  rule keqBy(noWhy, matched(_)) => hargs(ListItem(hEqK(true)))
  rule keqBy(noWhy, apart) => hargs(ListItem(hEqK(false)))
  rule keqBy(why(A:Answer), matched(_)) => hargsStop(A)
  rule keqBy(why(A:Answer), apart) => hargsStop(A)
  rule keqBy(W, undecided(A:Answer)) => hargsStop(whyAnswer(worse(W, why(A))))
  rule hookBy(true, _, _, hargsStop(A:Answer)) => evStop(A)

  // An application at an unnamed value (KDUNNAMED; k-rust-a8's ruling of 2026-11-29 on the NaN
  // slice). An unnamed value is the application itself of a hook whose value at its arguments the
  // text states as one element and names no datum of (hUnnamed: a decided row's value some, as
  // t143-nan-sign-after-negation-rest gives --Float at a NaN literal, or kk:t296-total-silent-hook's
  // value, as t296-range-sign-unnamed gives signFloat at a past-range literal). It is read as such
  // where hookUnnamedAt (section 12, "the decided row's one value") reads its head's one value from
  // that same answer, never from its spelling (unnamedArg). A residual of unknown definedness (rest,
  // t13-rest) is no unnamed value: its head's value is no hUnnamed, so it keeps argTicket below and
  // the arguments of sections 8 and 12 (residsKeptWhy, keptOf: every H1 hook but KEQUAL needs \dv
  // arguments or unnamed values, one element each, and a residual is neither) stand unchanged.
  //   A hook F at arguments each a literal of its domain or an unnamed value, one at least unnamed
  // (hargsUnnamed): t296's reasoning applied to F's own application. Where F's one value is stated
  // (oneValueWhy, the functional axiom kompile writes for a symbol declared total; t296 (1)), F at
  // these arguments denotes exactly one element; which one depends on the unnamed argument's datum,
  // which no sentence names, so where F's value is not the same at every datum the argument may be,
  // no sentence names it either (t296 (5) rules only where none does), and the value is the unnamed
  // application F(Vs) itself (unnValue: hUnnamed, which hookApp writes and headGuard reads as one
  // element). Where F's one value is not stated (unnTotal: no functional axiom), nothing is ruled
  // and F keeps its ticket. The hooks read so (unnamedThrough) are those whose value differs between
  // the data an unnamed argument kore.k builds may be: FLOAT.sign (no unnamed Float's sign is
  // stated: neg-nan's NaN, t143's zero of either sign, t90's past-range datum, t145's datum of
  // either format), and FLOAT.neg and BOOL.not, one-to-one in their one argument. Any other hook
  // keeps argTicket: there a sentence may name the value at an unnamed argument whatever its datum
  // (FLOAT.precision and exponentBits read the format alone, which neg-nan states; isNaN is true at
  // neg-nan's NaN and false at t143's zero; a comparison is false at a NaN, t144 (2); absFloat of
  // either zero is the positive zero, abs-zero; andBool at false, orBool at true), and kore.k does not
  // read which unnamed argument it is.
  //   ==K (and =/=K) at two arguments of one value each (valuesIn) whose match the matcher's facts
  // leave undecided, where an unnamed value is held in either (unnHeld): KEQUAL.eq is a function
  // declared total (domains.md:2325), so its application is one element, true or false; the facts
  // decide neither, and the unnamed value's datum, which no sentence names, is what an equality of
  // it would need. The value is the unnamed application of ==K (rule t296-keq-unnamed). It is read
  // only where the matcher's undecided answer is one an unnamed value gives (unnLeafAnswer: ticketDvMatch
  // against a \dv, silentAnswer against another head, unnamedApart); any other answer (an open point,
  // a missing fact) stands, as where ==K's one value is not stated (unnTotal: the matcher's answer).
  // The matcher does not read which data an unnamed value may be, so where a sentence decides the
  // equality through them (neg-nan's NaN against a number, false) the answer is the unnamed
  // application too, a weaker end. A match the facts decide (matched, apart) is read as before (keqBy).
  syntax HArgs ::= "hargsUnnamed" [symbol(hargsUnnamed)]   // each argument a literal or an unnamed value, one at least unnamed
                 | hargsUnnKeq(Answer) [symbol(hargsUnnKeq)]   // ==K over an unnamed value the facts leave undecided, the matcher's answer
  syntax Bool ::= unnLeafAnswer(Answer) [function, total, symbol(unnLeafAnswer)]
  syntax HArgs ::= unnArgs(Facts, KorePatterns, HArgs)  [function, total, symbol(unnArgs)]
                 | unnTotal(Bool, HArgs)                [function, total, symbol(unnTotal)]   // F's one value stated, its arguments read
                 | keqUnnBy(Bool, Why, Match)           [function, total, symbol(keqUnnBy)]   // an unnamed value held, one value of both, their match
  syntax Bool ::= unnAll(Facts, KorePatterns)    [function, total, symbol(unnAll)]
                | unnOne(Facts, KorePattern)     [function, total, symbol(unnOne)]
                | unnamedArg(Facts, KorePattern) [function, total, symbol(unnamedArg)]
                | unnHeld(Facts, KorePattern)    [function, total, symbol(unnHeld)]
                | unnHeldIn(Facts, KorePattern)  [function, total, symbol(unnHeldIn)]
                | unnHeldAll(Facts, KorePatterns) [function, total, symbol(unnHeldAll)]
                | hargsRead(HArgs)               [function, total, symbol(hargsRead)]
                | unnamedThrough(String)         [function, total, symbol(unnamedThrough)]
  syntax HVal ::= unnValue(String) [function, total, symbol(unnValue)]
  rule unnArgs(Fa, Vs:KorePatterns, hargsNoDv) => #if unnAll(Fa, Vs) #then hargsUnnamed #else hargsNoDv #fi
  rule unnArgs(_, _, A) => A [owise]
  rule unnAll(_, .KorePatterns) => true
  rule unnAll(Fa, `kore'Patterns`(V:KorePattern, Vs:KorePatterns)) => unnOne(Fa, V) andBool unnAll(Fa, Vs)
  rule unnOne(facts(Fu, Di, In, At, Sy), V:KorePattern)
    => unnamedArg(facts(Fu, Di, In, At, Sy), V) orBool hargsRead(argsOf(At, `kore'Patterns`(V, .KorePatterns)))
  rule hargsRead(hargs(_)) => true
  rule hargsRead(_) => false [owise]
  rule unnamedArg(facts(Fu, Di, In, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => hookUnnamedAt(h1Sym(Sy, At, G), facts(Fu, Di, In, At, Sy), G, Ps)
  rule unnamedArg(_, _) => false [owise]
  rule unnHeld(Fa, P:KorePattern) => unnamedArg(Fa, P) orBool unnHeldIn(Fa, P)
  rule unnHeldIn(Fa, `kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => unnHeldAll(Fa, Ps)
  rule unnHeldIn(_, _) => false [owise]
  rule unnHeldAll(_, .KorePatterns) => false
  rule unnHeldAll(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => unnHeld(Fa, P) orBool unnHeldAll(Fa, Ps)
  rule unnTotal(false, hargsUnnamed) => hargsNoDv
  rule unnTotal(false, hargsUnnKeq(A:Answer)) => hargsStop(A)   // ==K's one value not stated: the matcher's answer, as keqBy gives it
  rule unnTotal(true, hargsUnnKeq(_)) => hargsUnnamed
  rule unnTotal(_, A) => A [owise]
  rule unnamedThrough(H) => H ==String "FLOAT.sign" orBool H ==String "FLOAT.neg" orBool H ==String "BOOL.not" orBool isKequal(H)
  rule hookBy(true, H, R:KoreSort, hargsUnnamed) => encodeH(R, unnValue(H))
  rule [t296-hook-arg-unnamed]: unnValue(H) => hUnnamed requires unnamedThrough(H) andBool notBool isKequal(H)
  rule [t296-keq-unnamed]: unnValue(H) => hUnnamed requires isKequal(H)
  rule unnValue(H) => hTicket(argTicket(H)) requires notBool unnamedThrough(H)
  rule keqUnnBy(true, noWhy, undecided(A:Answer)) => hargsUnnKeq(A) requires unnLeafAnswer(A)
  rule keqUnnBy(_, W, M) => keqBy(W, M) [owise]
  rule unnLeafAnswer(A:Answer) => A ==K unsupported(ticketDvMatch()) orBool A ==K silentAnswer()
  //   An unnamed value read back as an argument (FLOATZERO, section 15): where the text states of an
  // unnamed value what a hook H's value at it depends on, H reads that and not the unnamed value
  // (unnReads, before unnArgs). The fact is read from the argument's head's value as hookApp computes
  // it (headHVal: its hook at its own arguments, read as hookArgs reads them), never from its
  // spelling, so a mutation of that value changes the reading at once, as hookUnnamedAt's fact does
  // (section 12). unnReadAs(H, V) is the argument H reads for the head's value V, hNoRead where H
  // reads none (every hook and value but those section 15 names); readsUnn(H) the hooks that read
  // some. An argument not read so keeps argsOf's reading.
  syntax HVal ::= "hNoRead" [symbol(hNoRead)]
                | unnReadAs(String, HVal)                       [function, total, symbol(unnReadAs)]
                | headHVal(Facts, KorePattern)                  [function, total, symbol(headHVal)]
                | headHValAt(Bool, Facts, KoreSymbolId, KorePatterns) [function, total, symbol(headHValAt)]
                | hookHValBy(String, HArgs)                     [function, total, symbol(hookHValBy)]
  syntax Bool ::= readsUnn(String)  [function, total, symbol(readsUnn)]
                | isUnnHVal(HVal)   [function, total, symbol(isUnnHVal)]   // a value hookApp writes as the unnamed application
  syntax HArgs ::= unnReads(Facts, String, KorePatterns, HArgs) [function, total, symbol(unnReads)]
                 | unnReadAll(Facts, String, KorePatterns)      [function, total, symbol(unnReadAll)]
                 | unnReadBy(HVal, HArgs, HArgs)                [function, total, symbol(unnReadBy)]   // H's reading, argsOf's, the rest's
  rule unnReadAs(_, _) => hNoRead [owise]
  rule readsUnn(_) => false [owise]
  rule isUnnHVal(hUnnamed) => true
  rule isUnnHVal(_) => false [owise]
  rule unnReads(Fa, H, Vs:KorePatterns, hargsNoDv) => unnReadAll(Fa, H, Vs) requires readsUnn(H)
  rule unnReads(_, _, _, A) => A [owise]
  rule unnReadAll(_, _, .KorePatterns) => hargs(.List)
  rule unnReadAll(facts(Fu, Di, In, At, Sy), H, `kore'Patterns`(V:KorePattern, Vs:KorePatterns))
    => unnReadBy(unnReadAs(H, headHVal(facts(Fu, Di, In, At, Sy), V)),
                 argOf(At, V, unnReadAll(facts(Fu, Di, In, At, Sy), H, Vs)),
                 unnReadAll(facts(Fu, Di, In, At, Sy), H, Vs))
  rule unnReadBy(hNoRead, A, _) => A
  rule unnReadBy(V, _, hargs(L)) => hargs(ListItem(V) L) requires V =/=K hNoRead
  rule unnReadBy(_, A, _) => A [owise]
  rule headHVal(facts(Fu, Di, In, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => headHValAt(h1Sym(Sy, At, G), facts(Fu, Di, In, At, Sy), G, Ps)
  rule headHVal(_, _) => hNoRead [owise]
  rule headHValAt(true, facts(Fu, Di, In, At, Sy), G:KoreSymbolId, Ps:KorePatterns)
    => hookHValBy(hookOf(At, G), unnTotal(oneValueWhy(facts(Fu, Di, In, At, Sy), G) ==K noWhy, hookArgs(facts(Fu, Di, In, At, Sy), hookOf(At, G), Ps)))
  rule headHValAt(false, _, _, _) => hNoRead
  rule hookHValBy(H, hargs(L)) => hookValue(H, L)
  rule hookHValBy(H, hargsUnnamed) => unnValue(H)
  rule hookHValBy(_, _) => hNoRead [owise]

  // ---------------------------------------------------------------- HOOK-UNDESCRIBED: hooks K's text describes nowhere
  //
  // kk:t405-hook-attribute reason (14) (KKUNDESC). A symbol declared with hook{}("H"), where no
  // sentence of K's text describes H, is at every argument of t405 B's third kind: the attribute
  // states nothing there, and at the written text t405 [ruling.kore] (2)'s symbol convention adds
  // nothing, no sort being one at which K's text states H. So no signature is tested (undSym, read by
  // h1Sym beside sigPasses and c1Sym, section 9): the declaration's own attributes and sentences are
  // all that constrain the application. Two cases, by the Bool hookApp gives unnTotal (oneValueWhy: a
  // written one-value fact, as the functional axiom kompile writes for a symbol declared total; the
  // attribute total{}() alone is not read):
  //   one value stated: exactly one value, which no sentence names (kk:t296-total-silent-hook;
  //     kk:t473-mint-bytes-conversion (3), kk:t563-mint-sext (3)): the unnamed application, hUnnamed
  //     (rule t296-undescribed-unnamed), one element, as section 11's unnamed values are;
  //   none stated, the symbol a function: at most one value, and whether it has one is
  //     kk:t468-rand-uuid-results's point, decided rest by the registry (parameter
  //     random-and-uuid-results), which kk:t792-kreflection-sort-getsymbol and
  //     kk:t793-string-category-results take at their hooks: the application stays a residual of
  //     unknown definedness (hRest, as [t712-chrchar-surrogate-rest]; rules t792-kreflection-rest,
  //     t793-string-category-rest, and t468-undescribed-rest at MINT.sext and MINT.bytes2MInt declared
  //     without a one-value fact in an object text, t405 (14)'s last case).
  // The value is the same at every argument, so the arguments are not read as literals: each must be
  // one element (valuesIn, as keqArgs reads ==K's operands), else valuesIn's answer stops the run
  // (hargsStop). An argument with no value leaves none (hookApp at argNone), and a sentence of the
  // text that applies the symbol is eqTicket's (hookBy), as at every H1 hook.
  //   Which hooks K's text describes nowhere is a fact of the catalogue, not of kore.k's own rules:
  // undClass is its explicit set, copied from t405 reason (14)'s list: the [rules] hooks of
  // kk:t792-kreflection-sort-getsymbol and kk:t793-string-category-results, MINT.sext
  // (kk:t563-mint-sext (3)) and MINT.bytes2MInt (kk:t473-mint-bytes-conversion (3); not that entry's
  // MINT.MInt2bytes, whose format clause describes it at width 256). native/tools/undescribed.ts
  // --check (run by check-documents.sh) compares this set with N1.json's hooksUndescribed by
  // evaluating the compiled kore.k at each of N1's library hooks; a hook string outside N1's
  // library names is not probed. A hook K's text describes and kore.k does not read keeps its ticket (the
  // gate's KK-WAVE0-S2-HOOK; control c994), and so does a hook string that names no hook of K's
  // library, t405 (14)'s other case: kore.k holds no list of the library's hooks to tell it by
  // (KK-HOOK-UNDESCRIBED, native/TICKETS.toml). A declaration with sort parameters (the library's own
  // {Width1, Width2} and {Width} declarations of signExtendMInt and Bytes2MInt) is read at each
  // instance by section 16's KDPARAM (silentParamApp), by these rules, and one without function{}()
  // keeps the gate's ticket: t468's point is of a function (undSym).
  syntax UndClass ::= "undKrefl" [symbol(undKrefl)]   // kk:t792-kreflection-sort-getsymbol's hooks
                    | "undStrCat" [symbol(undStrCat)] // kk:t793-string-category-results's hooks
                    | "undMInt"   [symbol(undMInt)]   // MINT.sext and MINT.bytes2MInt (t563 (3), t473 (3))
                    | "undNone"   [symbol(undNone)]   // no hook of the set
  syntax UndClass ::= undClass(String) [function, total, symbol(undClass)]
  rule undClass("KREFLECTION.sort")      => undKrefl
  rule undClass("KREFLECTION.getKLabel") => undKrefl
  rule undClass("STRING.category")       => undStrCat
  rule undClass("STRING.directionality") => undStrCat
  rule undClass("MINT.sext")             => undMInt
  rule undClass("MINT.bytes2MInt")       => undMInt
  rule undClass(_) => undNone [owise]
  syntax Bool ::= undescribedHook(String)        [function, total, symbol(undescribedHook)]
                | undSym(Map, Map, KoreSymbolId) [function, total, symbol(undSym)]
                | undDecl(SymDecl)               [function, total, symbol(undDecl)]
  rule undescribedHook(H) => undClass(H) =/=K undNone
  rule undSym(Sy, At, F:KoreSymbolId)
    => undescribedHook(hookOf(At, F)) andBool undDecl({Sy:Map [ F ]}:>SymDecl) andBool symHas(At, F, #token("function", "KoreId"))
    requires F in_keys(Sy)
  rule undSym(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule undDecl(sym(.KoreSortVars, _, _, _)) => true
  rule undDecl(_) => false [owise]
  syntax HArgs ::= "hargsUndescribed" [symbol(hargsUndescribed)]   // an undescribed hook's arguments, each one element
                 | "hargsUndOne"      [symbol(hargsUndOne)]        // those, and the symbol's one value stated
                 | "hargsUndRest"     [symbol(hargsUndRest)]       // those, and no one value stated
                 | undArgs(Why)       [function, total, symbol(undArgs)]
  rule undArgs(noWhy) => hargsUndescribed
  rule undArgs(why(A:Answer)) => hargsStop(A)
  rule unnTotal(true, hargsUndescribed) => hargsUndOne
  rule unnTotal(false, hargsUndescribed) => hargsUndRest
  rule hookBy(true, H, R:KoreSort, hargsUndOne) => encodeH(R, undOne(undClass(H)))
  rule hookBy(true, H, R:KoreSort, hargsUndRest) => encodeH(R, undRest(undClass(H)))
  rule hookUnnamedBy(H, hargsUndOne) => undOne(undClass(H)) ==K hUnnamed   // its head's one value (section 12)
  syntax HVal ::= undOne(UndClass)  [function, total, symbol(undOne)]
                | undRest(UndClass) [function, total, symbol(undRest)]
  rule [t296-undescribed-unnamed]: undOne(_) => hUnnamed
  rule [t792-kreflection-rest]: undRest(undKrefl) => hRest
  rule [t793-string-category-rest]: undRest(undStrCat) => hRest
  rule [t468-undescribed-rest]: undRest(undMInt) => hRest
  rule undRest(undNone) => hNone   // no hook of the set: hookArgs gives hargsUndescribed at none

  // ---------------------------------------------------------------- KKWORLD: the world-dependent hooks
  //
  // native/HOOK-PLAN.md section 7 (KKWORLD). A world-dependent hook is one whose prose says what a run
  // reads from or does to something outside the text (a file, the clock, the shell, native memory, the
  // environment, the configuration at a call) and names no element of the theory. Each is declared
  // function, so an application at one argument has at most one value, the same at every occurrence
  // in one model (kk:t468-rand-uuid-results (1), kk:t771-io-world-hooks (1), kk:t775-kreflection-world
  // (2), kk:t781-timer-world (3), kk:t787-io-world-results (1), kk:t788-ffi-world-results (1),
  // kk:t789-unification-world-results (2)); impure is described by no sentence and lifts nothing. No
  // sentence names that element, so kore.k computes none and never asks the host: the arguments are
  // not read as literals, each must be one element (valuesIn, as undArgs reads them), else valuesIn's
  // answer stops the run (hargsStop), an argument with no value leaves none (hookApp at argNone), and a
  // sentence of the text that applies the symbol is eqTicket's (hookBy), as at every H1 hook. The
  // answer, by the decision that rules each hook (worldClass):
  //   a stated value, at K's signature: FFI.free is .K at every KItem (kk:t778-ffi-hooks-ffitype (2),
  //     ffi.md:178), whether or not a one-value fact is written, rule [t778-ffi-free-unit]. .K is the
  //     empty sequence dotk{}() of every text (kk:t104-kseq-attributes; prelude.kore:8-9), written
  //     only where the text declares dotk{}() : SortK{} and #free at (SortKItem{}) : SortK{}, the
  //     sorts at which K's text states the hook (kk:t405-hook-attribute [ruling.kore] (2)): at another
  //     declaration the convention adds no value, and kore.k does not read it (worldDecl), so it keeps
  //     the gate's ticket;
  //   a written one-value fact (oneValueWhy, as section 11's unnTotal reads it) and no stated value:
  //     the unnamed application, hUnnamed (kk:t296-total-silent-hook (1), (3)), at IO.remove, the one
  //     world hook K's text declares total (kk:t771-io-world-hooks (1), (11): .K or an IOError, which
  //     one unnamed; rule [t771-remove-unnamed]), and at any other world hook an object text declares
  //     with that fact (rule [t296-world-unnamed]);
  //   none of these: whether the application has a value is kk:t468-rand-uuid-results's point (its
  //     (5)), which the settled entries leave to it (kk:t771-io-world-hooks (13),
  //     kk:t778-ffi-hooks-ffitype (10), kk:t782-unification-world (3)) and which the family entries
  //     take at their hooks with t468's readings, under the registry row random-and-uuid-results
  //     (kcore/open-points.toml), decided rest: the application stays a residual of unknown definedness
  //     (hRest, as [t468-undescribed-rest]; rule [t468-world-rest]). That is INT.rand, INT.srand and
  //     STRING.uuid (t468 itself), the IO hooks but remove (kk:t787-io-world-results (4)), KREFLECTION's
  //     argv, configuration, fresh, getenv and kompiledDir (kk:t775-kreflection-world (8)), FFI's
  //     address, alloc, bytes_address, call, call_variadic, read and write (kk:t788-ffi-world-results
  //     (4)), TIMER's two (kk:t781-timer-world (5)), and IO.remove declared without its one-value fact
  //     (t771 (13)); UNIFICATION's seven (kk:t789-unification-world-results (5)) the same, by a rule of
  //     their own (rule [t789-unification-rest]).
  // Signatures. Except FFI.free, no signature is tested: K's text states no value of these hooks at
  // any argument, so at the sorts where it states them the symbol convention adds nothing
  // (kk:t405-hook-attribute [ruling.kore] (2), its last sentence), as it adds nothing at any other
  // sort; only the declaration's own attributes and sentences constrain the application, the same
  // answer either way. A declaration with sort parameters (the library's own {Sort} declarations of
  // UNIFICATION.rename and UNIFICATION.freezeVariables) is read at each instance by section 16's
  // KDPARAM (silentParamApp), by these rules; one without function{}() keeps the gate's ticket:
  // t468's point is of a function. FFI.free at another signature, or where the text declares no
  // dotk{}() : SortK{}, is kk:t207-hook-result-sort's point (a hook at sorts where K's text does not
  // state it) and answers its ticket, KK-T207-FFI-FREE-SIG (hookTicket, section 10).
  //   Which hooks are world-dependent is a fact of the catalogue, not of kore.k's rules: worldClass is
  // its explicit set, the 42 hooks N1.json's hook rows class W (n1/N1.json rows[].detail.class), each
  // under the entry N1's row names; native/tools/undescribed.ts --check compares this set with N1's by
  // evaluating the compiled kore.k at each of N1's library hooks, and checks it disjoint from undClass.
  // A hook kore.k does not read is no evidence that it is not world-dependent.
  syntax WorldClass ::= "wRand"   [symbol(wRand)]    // kk:t468-rand-uuid-results's hooks
                      | "wIo"     [symbol(wIo)]      // kk:t787-io-world-results's hooks
                      | "wKrefl"  [symbol(wKrefl)]   // kk:t775-kreflection-world's hooks
                      | "wFfi"    [symbol(wFfi)]     // kk:t788-ffi-world-results's hooks
                      | "wTimer"  [symbol(wTimer)]   // kk:t781-timer-world's hooks
                      | "wUnif"   [symbol(wUnif)]    // kk:t789-unification-world-results's hooks
                      | "wFree"   [symbol(wFree)]    // FFI.free, kk:t778-ffi-hooks-ffitype (2)
                      | "wRemove" [symbol(wRemove)]  // IO.remove, kk:t771-io-world-hooks (11)
                      | "wNone"   [symbol(wNone)]    // no hook of the set
  syntax WorldClass ::= worldClass(String) [function, total, symbol(worldClass)]
  rule worldClass("INT.rand")                    => wRand
  rule worldClass("INT.srand")                   => wRand
  rule worldClass("STRING.uuid")                 => wRand
  rule worldClass("IO.open")                     => wIo
  rule worldClass("IO.tell")                     => wIo
  rule worldClass("IO.seek")                     => wIo
  rule worldClass("IO.seekEnd")                  => wIo
  rule worldClass("IO.getc")                     => wIo
  rule worldClass("IO.read")                     => wIo
  rule worldClass("IO.putc")                     => wIo
  rule worldClass("IO.write")                    => wIo
  rule worldClass("IO.close")                    => wIo
  rule worldClass("IO.lock")                     => wIo
  rule worldClass("IO.unlock")                   => wIo
  rule worldClass("IO.accept")                   => wIo
  rule worldClass("IO.shutdownWrite")            => wIo
  rule worldClass("IO.time")                     => wIo
  rule worldClass("IO.system")                   => wIo
  rule worldClass("IO.mkstemp")                  => wIo
  rule worldClass("IO.remove")                   => wRemove
  rule worldClass("KREFLECTION.argv")            => wKrefl
  rule worldClass("KREFLECTION.configuration")   => wKrefl
  rule worldClass("KREFLECTION.fresh")           => wKrefl
  rule worldClass("KREFLECTION.getenv")          => wKrefl
  rule worldClass("KREFLECTION.kompiledDir")     => wKrefl
  rule worldClass("FFI.address")                 => wFfi
  rule worldClass("FFI.alloc")                   => wFfi
  rule worldClass("FFI.bytes_address")           => wFfi
  rule worldClass("FFI.call")                    => wFfi
  rule worldClass("FFI.call_variadic")           => wFfi
  rule worldClass("FFI.read")                    => wFfi
  rule worldClass("FFI.write")                   => wFfi
  rule worldClass("FFI.free")                    => wFree
  rule worldClass("TIMER.timerStart")            => wTimer
  rule worldClass("TIMER.timerStop")             => wTimer
  rule worldClass("UNIFICATION.freezeVariables") => wUnif
  rule worldClass("UNIFICATION.metaVariables")   => wUnif
  rule worldClass("UNIFICATION.rename")          => wUnif
  rule worldClass("UNIFICATION.renameVariables") => wUnif
  rule worldClass("UNIFICATION.unifiable")       => wUnif
  rule worldClass("UNIFICATION.variables")       => wUnif
  rule worldClass("UNIFICATION.variablesMap")    => wUnif
  rule worldClass(_) => wNone [owise]
  syntax Bool ::= worldHook(String)                       [function, total, symbol(worldHook)]
                | worldSym(Map, Map, KoreSymbolId)        [function, total, symbol(worldSym)]
                | worldDecl(WorldClass, Map, SymDecl)     [function, total, symbol(worldDecl)]
                | freeDecl(SymDecl)                       [function, total, symbol(freeDecl)]
                | dotkDecl(Map)                           [function, total, symbol(dotkDecl)]
                | dotkIs(SymDecl)                         [function, total, symbol(dotkIs)]
  rule worldHook(H) => worldClass(H) =/=K wNone
  rule worldSym(Sy, At, F:KoreSymbolId)
    => worldHook(hookOf(At, F)) andBool worldDecl(worldClass(hookOf(At, F)), Sy, {Sy:Map [ F ]}:>SymDecl) andBool symHas(At, F, #token("function", "KoreId"))
    requires F in_keys(Sy)
  rule worldSym(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule worldDecl(wFree, Sy, D) => freeDecl(D) andBool dotkDecl(Sy)
  rule worldDecl(W, _, D) => undDecl(D) requires W =/=K wFree
  rule freeDecl(sym(.KoreSortVars, `kore'Sorts`(A:KoreSort, .KoreSorts), R:KoreSort, _))
    => A ==K `kore'Sort'App`(#token("SortKItem", "KoreId"), .KoreSorts) andBool R ==K `kore'Sort'App`(#token("SortK", "KoreId"), .KoreSorts)
  rule freeDecl(_) => false [owise]
  rule dotkDecl(Sy) => dotkIs({Sy:Map [ #token("dotk", "KoreId") ]}:>SymDecl) requires #token("dotk", "KoreId") in_keys(Sy)
  rule dotkDecl(Sy) => false requires notBool (#token("dotk", "KoreId") in_keys(Sy))
  rule dotkIs(sym(.KoreSortVars, .KoreSorts, R:KoreSort, _)) => R ==K `kore'Sort'App`(#token("SortK", "KoreId"), .KoreSorts)
  rule dotkIs(_) => false [owise]
  syntax HArgs ::= "hargsWorld"     [symbol(hargsWorld)]       // a world-dependent hook's arguments, each one element
                 | "hargsWorldOne"  [symbol(hargsWorldOne)]    // those, and the symbol's one value stated
                 | "hargsWorldRest" [symbol(hargsWorldRest)]   // those, and no one value stated
                 | worldArgs(Why)   [function, total, symbol(worldArgs)]
  rule worldArgs(noWhy) => hargsWorld
  rule worldArgs(why(A:Answer)) => hargsStop(A)
  rule unnTotal(true, hargsWorld) => hargsWorldOne
  rule unnTotal(false, hargsWorld) => hargsWorldRest
  rule hookBy(true, H, R:KoreSort, hargsWorldOne) => encodeH(R, worldOne(worldClass(H)))
  rule hookBy(true, H, R:KoreSort, hargsWorldRest) => encodeH(R, worldRest(worldClass(H)))
  rule hookUnnamedBy(H, hargsWorldOne) => worldOne(worldClass(H)) ==K hUnnamed   // its head's one value (section 12)
  syntax HVal ::= "hDotK"               [symbol(hDotK)]   // .K, the empty sequence dotk{}() (kk:t104-kseq-attributes)
                | worldOne(WorldClass)  [function, total, symbol(worldOne)]
                | worldRest(WorldClass) [function, total, symbol(worldRest)]
  rule encodeH(_, hDotK) => vals(ListItem(`kore'App`(#token("dotk", "KoreId"), .KoreSorts, .KorePatterns)))
  rule [t771-remove-unnamed]: worldOne(wRemove) => hUnnamed
  rule [t296-world-unnamed]: worldOne(W) => hUnnamed requires W =/=K wRemove andBool W =/=K wFree andBool W =/=K wNone
  rule worldOne(wFree) => worldRest(wFree)   // the stated value, whether or not a one-value fact is written
  rule worldOne(wNone) => hNone
  rule [t778-ffi-free-unit]: worldRest(wFree) => hDotK
  rule [t468-world-rest]: worldRest(W) => hRest requires W =/=K wFree andBool W =/=K wNone andBool W =/=K wUnif
  // UNIFICATION's seven, at a declaration with or without sort parameters (KDPARAM, section 16):
  // kk:t789-unification-world-results (5) takes t468's point with t468's readings, decided rest by
  // t468's registry row; a rule of its own so that each of t789's readings has its own edit.
  rule [t789-unification-rest]: worldRest(wUnif) => hRest
  rule worldRest(wNone) => hNone   // no hook of the set: hookArgs gives hargsWorld at none

  // A \dv in a left side (lhsGate, section 10): of a domain read, as ctorTerm reads it; else its ticket.
  syntax Gate ::= dvLhsGate(Bool) [function, total, symbol(dvLhsGate)]
  rule dvLhsGate(true) => formed
  rule dvLhsGate(false) => notRead(ticketDvLhs())

  // ---------------------------------------------------------------- STRSLICE: STRING values and hooks
  //
  // native/HOOK-PLAN.md section 6.1 (c), slice STRSLICE. A sort declared with the sort hook
  // STRING.String (by its attribute, domainSort) is String's domain (kk:t405-hook-attribute
  // [ruling.kore] (3); reason (12)): a \dv{S}(L) of it is the string L decodes to, each such
  // literal one element, two literals of one decoded string one element, two of different decoded
  // strings apart. The facts and the gate are H1's (litOf, dvMatch, dvValuesWhy, dvRead, lhsGate);
  // this block adds the String case to each, by rules of higher priority where H1's rule is written
  // for INT and BOOL alone, so that H1's rules keep their text.
  //
  // Decoding (decodeLit), from KORE's lexical syntax alone (kore-syntax.md:17-77): a string literal is
  // a sequence of characters between quotes, each a printable ASCII character U+0020 to U+007E but
  // " and \, standing for itself, or an escape: \t, \n, \f, \r, \" and \\ (U+0009, U+000A,
  // U+000C, U+000D, U+0022, U+005C), \xhh, \uhhhh and \Uhhhhhhhh (the code point of the hex digits,
  // either case). A surrogate (U+D800 to U+DFFF) or a number above U+10FFFF in an escape is no
  // escape of KORE's (kore-syntax.md:33-34), and an unknown escape letter none either: the literal
  // is not read (decBad, dvLitEsc, ticketDv). kore-syntax.k's KoreString lexes none, so no text reaches it.
  //
  // Writing (strDv), one spelling per string, so that a String value is one pattern in a
  // configuration and in an end. Which spelling is not kore.k's to choose: an end is compared
  // through the project's canonical form of a pattern (../SCHEMA.md 2.3, "The patterns": k-rust's
  // canonical form; native/tools/expect.ts, CANONICAL_FIXED_POINT: every finals pattern is its own
  // canonical form), and that form writes a \dv's decoded string in one spelling, which an end must
  // therefore be written in for the answer term to equal the finals term: the six code points a
  // letter escape names (U+0009, U+000A, U+000C, U+000D, U+0022, U+005C) as \t, \n, \f, \r, \" and
  // \\ (escLetter); every other character U+0020 to U+007E as itself; every other code point as
  // \xhh at or below U+00FF, \uhhhh at or below U+FFFF, \Uhhhhhhhh above, the hex digits lowercase
  // and of that fixed width. It is built from kore.k's own digits (hexN), never from Base2String
  // (whose letter case is a point of its own, registry row base2string-letter-case, which its
  // mutant moves; the escape's spelling is the canonical form's and moves with no mutant). Any spelling of
  // one string is a literal of the same value (t405 (3)).
  //
  // The hooks (hookSig, hookValue; HOOK-PLAN 6.1 (b)): concat, length and the six comparisons, total
  // and described at every argument (domains.md:1725, 1733, 1865-1872: the comparisons by code point,
  // lexicographically); chr and ord, substr, find, rfind, findChar, rfindChar, replace, replaceAll,
  // replaceFirst and countAllOccurrences, and the conversions String2Int, Int2String, Base2String
  // and String2Base, each guarded by the domain its entries rule, as H2's are (strDom predicates below, h2Value's rows). replace and
  // countAllOccurrences are computed by their library equations (domains.md:1896-1899, 1911-1916;
  // the count only where no two occurrences of the needle overlap, [t733-count-overlap-rest]), the prefix before an occurrence and the rest after it being the described strings, never
  // substrString at an empty range (kk:t171-substr-empty-range's point).
  syntax HVal ::= hStr(String)     [symbol(hStr)]
  syntax DvLit ::= dvLitStr(String) [symbol(dvLitStr)]
  syntax HDom ::= h2Str(String)    [symbol(h2Str)]   // a value stated off the described domain (t171's edges; the -taken mutations)
  rule litArg(dvLitStr(T), hargs(L)) => hargs(ListItem(hStr(T)) L)
  rule encodeH(R:KoreSort, hStr(T)) => vals(ListItem(strDv(R, T)))
  rule dvValue(dvLitStr(T), S:KoreSort, _) => vals(ListItem(strDv(S, T)))
  rule litWhy(dvLitStr(_)) => noWhy
  rule h2Value(h2Str(T), _, _) => hStr(T)

  // The String case of litOf and dvRead (H1's rules read INT and BOOL; these are tried first).
  rule litOf(At, S:KoreSort, L:KoreString) => strLit(decodeLit(unquote(kstring(L))))
    requires domainSort(At, S, "STRING.String") [priority(40)]
  rule dvRead(At, S:KoreSort) => true requires domainSort(At, S, "STRING.String") [priority(40)]
  syntax DecLit ::= decOk(String) [symbol(decOk)]
                  | "decBad"      [symbol(decBad)]
  syntax DvLit ::= strLit(DecLit) [function, total, symbol(strLit)]
  rule strLit(decOk(T)) => dvLitStr(T)
  // decBad and dvLitEsc are reachable by no program. kore-syntax.k's KoreString token (line 44)
  // admits exactly KORE's escapes: \t \n \f \r \" \\, \x with two hex digits, \u with four and
  // \U with eight, \u and \U writing no surrogate and \U nothing above U+10FFFF. So every text the
  // lexer reads decodes, and decodeLit gives decOk at every \dv of a lexed text. The two branches
  // remain only so that decodeLit, strLit and litOf stay total.
  rule strLit(decBad) => dvLitEsc

  // The decoder: the text between the quotes, the index, the decoded prefix.
  syntax DecLit ::= decodeLit(String)                  [function, total, symbol(decodeLit)]
                  | decFrom(String, Int, String)       [function, total, symbol(decFrom)]
                  | decEsc(String, Int, String)        [function, total, symbol(decEsc)]          // the index after the backslash
                  | decAt(String, Int, String, String) [function, total, symbol(decAt)]           // and the escape's letter
                  | decHex(String, Int, Int, String)   [function, total, symbol(decHex)]          // the digits' index, their number
                  | decCode(Int, String, Int, String)  [function, total, symbol(decCode)]         // the number, the index after it
  rule decodeLit(T) => decFrom(T, 0, "")
  rule decFrom(T, I, Acc) => decOk(Acc) requires I >=Int lengthString(T)
  rule decFrom(T, I, Acc) => decFrom(T, I +Int 1, Acc +String substrString(T, I, I +Int 1))
    requires I <Int lengthString(T) andBool substrString(T, I, I +Int 1) =/=String "\\"
  rule decFrom(T, I, Acc) => decEsc(T, I +Int 1, Acc)
    requires I <Int lengthString(T) andBool substrString(T, I, I +Int 1) ==String "\\"
  rule decEsc(T, J, _) => decBad requires J >=Int lengthString(T)
  rule decEsc(T, J, Acc) => decAt(T, J, Acc, substrString(T, J, J +Int 1)) requires J <Int lengthString(T)
  rule decAt(T, J, Acc, C) => decFrom(T, J +Int 1, Acc +String chrChar(escCode(C))) requires escCode(C) >=Int 0
  rule decAt(T, J, Acc, C) => decHex(T, J +Int 1, hexWidth(C), Acc) requires escCode(C) <Int 0 andBool hexWidth(C) >Int 0
  rule decAt(_, _, _, C) => decBad requires escCode(C) <Int 0 andBool hexWidth(C) ==Int 0
  rule decHex(T, K, N, Acc) => decCode(hexVal(substrString(T, K, K +Int N), 0, 0), T, K +Int N, Acc)
    requires K +Int N <=Int lengthString(T)
  rule decHex(T, K, N, _) => decBad requires K +Int N >Int lengthString(T)
  rule decCode(V, T, K, Acc) => decFrom(T, K, Acc +String chrChar(V)) requires scalarValue(V)
  rule decCode(V, _, _, _) => decBad requires notBool scalarValue(V)
  // The code of a one-letter escape, -1 at another letter; the digits a hex escape's letter takes, 0
  // at another.
  syntax Int ::= escCode(String)              [function, total, symbol(escCode)]
               | hexWidth(String)             [function, total, symbol(hexWidth)]
               | hexVal(String, Int, Int)     [function, total, symbol(hexVal)]     // the digits, the index, the value so far; -1 at no hex digit
               | hexValBy(String, Int, Int, Int) [function, total, symbol(hexValBy)]
               | hexDigit(String)             [function, total, symbol(hexDigit)]
               | hexIdx(Int)                  [function, total, symbol(hexIdx)]
  rule escCode(C) => 9  requires C ==String "t"
  rule escCode(C) => 10 requires C ==String "n"
  rule escCode(C) => 12 requires C ==String "f"
  rule escCode(C) => 13 requires C ==String "r"
  rule escCode(C) => 34 requires C ==String "\""
  rule escCode(C) => 92 requires C ==String "\\"
  rule escCode(_) => -1 [owise]
  rule hexWidth(C) => 2 requires C ==String "x"
  rule hexWidth(C) => 4 requires C ==String "u"
  rule hexWidth(C) => 8 requires C ==String "U"
  rule hexWidth(_) => 0 [owise]
  rule hexVal(H, I, V) => V requires I >=Int lengthString(H)
  rule hexVal(H, I, V) => hexValBy(H, I, V, hexDigit(substrString(H, I, I +Int 1))) requires I <Int lengthString(H)
  rule hexValBy(_, _, _, D) => -1 requires D <Int 0
  rule hexValBy(H, I, V, D) => hexVal(H, I +Int 1, V *Int 16 +Int D) requires D >=Int 0
  rule hexDigit(C) => hexIdx(findString("0123456789abcdefABCDEF", C, 0))
  rule hexIdx(X) => X requires X <Int 16
  rule hexIdx(X) => X -Int 6 requires X >=Int 16
  // A Unicode scalar value: a code point, not a surrogate (what a KORE escape may write).
  syntax Bool ::= scalarValue(Int) [function, total, symbol(scalarValue)]
  rule scalarValue(V) => V >=Int 0 andBool V <=Int 1114111 andBool (V <Int 55296 orBool V >Int 57343)

  // The writer: \dv{R}("<the one spelling of T>").
  syntax KorePattern ::= strDv(KoreSort, String) [function, total, symbol(strDv)]
  rule strDv(R:KoreSort, T) => \dv { R } ( koreString("\"" +String encStr(T, 0, "") +String "\"") )
  syntax String ::= encStr(String, Int, String) [function, total, symbol(encStr)]
                  | encChar(Int)                [function, total, symbol(encChar)]
                  | hexN(Int, Int)              [function, total, symbol(hexN)]   // the number, the digits
                  | escLetter(Int)              [function, total, symbol(escLetter)]   // escCode's inverse; "" at another code point
  rule encStr(T, I, Acc) => Acc requires I >=Int lengthString(T)
  rule encStr(T, I, Acc) => encStr(T, I +Int 1, Acc +String encChar(ordChar(substrString(T, I, I +Int 1))))
    requires I <Int lengthString(T)
  rule encChar(V) => "\\" +String escLetter(V) requires escLetter(V) =/=String ""
  rule encChar(V) => chrChar(V) requires escLetter(V) ==String "" andBool V >=Int 32 andBool V <=Int 126
  rule encChar(V) => "\\x" +String hexN(V, 2)
    requires escLetter(V) ==String "" andBool (V <Int 32 orBool V >Int 126) andBool V <=Int 255
  // escLetter(V) is "" above 255 (its letters are at 9 to 92); the \u and \U equations state it, as
  // the two before do, so no V meets the letter equation and another.
  rule encChar(V) => "\\u" +String hexN(V, 4) requires escLetter(V) ==String "" andBool V >Int 255 andBool V <=Int 65535
  rule escLetter(V) => "t"  requires V ==Int 9
  rule escLetter(V) => "n"  requires V ==Int 10
  rule escLetter(V) => "f"  requires V ==Int 12
  rule escLetter(V) => "r"  requires V ==Int 13
  rule escLetter(V) => "\"" requires V ==Int 34
  rule escLetter(V) => "\\" requires V ==Int 92
  rule escLetter(_) => "" [owise]
  rule encChar(V) => "\\U" +String hexN(V, 8) requires escLetter(V) ==String "" andBool V >Int 65535
  rule hexN(_, N) => "" requires N <=Int 0
  rule hexN(V, N) => hexN(V /Int 16, N -Int 1) +String substrString("0123456789abcdef", V %Int 16, (V %Int 16) +Int 1)
    requires N >Int 0

  // STRSLICE: the STRING rows of the table (domains.md:1725-1872).
  rule hookSig("STRING.concat") => hsig(ListItem("STRING.String") ListItem("STRING.String"), "STRING.String")
  rule hookSig("STRING.length") => hsig(ListItem("STRING.String"), "INT.Int")
  rule hookSig("STRING.chr")    => hsig(ListItem("INT.Int"), "STRING.String")
  rule hookSig("STRING.ord")    => hsig(ListItem("STRING.String"), "INT.Int")
  rule hookSig("STRING.substr") => hsig(ListItem("STRING.String") ListItem("INT.Int") ListItem("INT.Int"), "STRING.String")
  rule hookSig("STRING.find")   => hsig(ListItem("STRING.String") ListItem("STRING.String") ListItem("INT.Int"), "INT.Int")
  rule hookSig("STRING.replace") => hsig(ListItem("STRING.String") ListItem("STRING.String") ListItem("STRING.String") ListItem("INT.Int"), "STRING.String")
  rule hookSig("STRING.countAllOccurrences") => hsig(ListItem("STRING.String") ListItem("STRING.String"), "INT.Int")
  rule hookSig("STRING.rfind")     => hsig(ListItem("STRING.String") ListItem("STRING.String") ListItem("INT.Int"), "INT.Int")
  rule hookSig("STRING.findChar")  => hsig(ListItem("STRING.String") ListItem("STRING.String") ListItem("INT.Int"), "INT.Int")
  rule hookSig("STRING.rfindChar") => hsig(ListItem("STRING.String") ListItem("STRING.String") ListItem("INT.Int"), "INT.Int")
  rule hookSig("STRING.replaceAll")   => hsig(ListItem("STRING.String") ListItem("STRING.String") ListItem("STRING.String"), "STRING.String")
  rule hookSig("STRING.replaceFirst") => hsig(ListItem("STRING.String") ListItem("STRING.String") ListItem("STRING.String"), "STRING.String")
  rule hookSig("STRING.eq") => hsig(ListItem("STRING.String") ListItem("STRING.String"), "BOOL.Bool")
  rule hookSig("STRING.ne") => hsig(ListItem("STRING.String") ListItem("STRING.String"), "BOOL.Bool")
  rule hookSig("STRING.lt") => hsig(ListItem("STRING.String") ListItem("STRING.String"), "BOOL.Bool")
  rule hookSig("STRING.le") => hsig(ListItem("STRING.String") ListItem("STRING.String"), "BOOL.Bool")
  rule hookSig("STRING.gt") => hsig(ListItem("STRING.String") ListItem("STRING.String"), "BOOL.Bool")
  rule hookSig("STRING.ge") => hsig(ListItem("STRING.String") ListItem("STRING.String"), "BOOL.Bool")
  rule hookSig("STRING.string2int")  => hsig(ListItem("STRING.String"), "INT.Int")
  rule hookSig("STRING.int2string")  => hsig(ListItem("INT.Int"), "STRING.String")
  rule hookSig("STRING.base2string") => hsig(ListItem("INT.Int") ListItem("INT.Int"), "STRING.String")
  rule hookSig("STRING.string2base") => hsig(ListItem("STRING.String") ListItem("INT.Int"), "INT.Int")
  rule hookValue("STRING.concat", ListItem(hStr(X)) ListItem(hStr(Y))) => hStr(X +String Y)
  rule hookValue("STRING.length", ListItem(hStr(X))) => hInt(lengthString(X))
  rule hookValue("STRING.eq", ListItem(hStr(X)) ListItem(hStr(Y))) => hBool(X ==String Y)
  rule hookValue("STRING.ne", ListItem(hStr(X)) ListItem(hStr(Y))) => hBool(X =/=String Y)
  rule hookValue("STRING.lt", ListItem(hStr(X)) ListItem(hStr(Y))) => hBool(X <String Y)
  rule hookValue("STRING.le", ListItem(hStr(X)) ListItem(hStr(Y))) => hBool(X <=String Y)
  rule hookValue("STRING.gt", ListItem(hStr(X)) ListItem(hStr(Y))) => hBool(X >String Y)
  rule hookValue("STRING.ge", ListItem(hStr(X)) ListItem(hStr(Y))) => hBool(X >=String Y)
  rule hookValue("STRING.chr", L)    => h2Value(chrDom(L), "STRING.chr", L)
  rule hookValue("STRING.ord", L)    => h2Value(ordDom(L), "STRING.ord", L)
  rule hookValue("STRING.substr", L) => h2Value(substrDom(L), "STRING.substr", L)
  rule hookValue("STRING.find", L)   => h2Value(findDom(L), "STRING.find", L)
  rule hookValue("STRING.replace", L) => h2Value(replaceDom(L), "STRING.replace", L)
  rule hookValue("STRING.countAllOccurrences", L) => h2Value(countDom(L), "STRING.countAllOccurrences", L)
  rule hookValue("STRING.rfind", L)        => h2Value(rfindDom(L), "STRING.rfind", L)
  rule hookValue("STRING.findChar", L)     => h2Value(findCharDom(L), "STRING.findChar", L)
  rule hookValue("STRING.rfindChar", L)    => h2Value(rfindCharDom(L), "STRING.rfindChar", L)
  rule hookValue("STRING.replaceAll", L)   => h2Value(replaceAllDom(L), "STRING.replaceAll", L)
  rule hookValue("STRING.replaceFirst", L) => h2Value(replaceFirstDom(L), "STRING.replaceFirst", L)
  rule hookValue("STRING.string2int", L)   => h2Value(string2IntDom(L), "STRING.string2int", L)
  rule hookValue("STRING.int2string", L)   => h2Value(int2StringDom(L), "STRING.int2string", L)
  rule hookValue("STRING.base2string", L)  => h2Value(base2StringDom(L), "STRING.base2string", L)
  rule hookValue("STRING.string2base", L)  => h2Value(string2BaseDom(L), "STRING.string2base", L)

  // The domains, one predicate per hook, each deciding by the arguments' values alone.
  syntax HDom ::= chrDom(List)     [function, total, symbol(chrDom)]
                | ordDom(List)     [function, total, symbol(ordDom)]
                | substrDom(List)  [function, total, symbol(substrDom)]
                | findDom(List)    [function, total, symbol(findDom)]
                | replaceDom(List) [function, total, symbol(replaceDom)]
                | countDom(List)   [function, total, symbol(countDom)]
  // kk:t174-chr-off-range, parameter chr-ord-off-range, decided default no-value: chrChar has no
  // value at a number that is no code point, ordChar none at a string that is not one code point.
  // The alternatives: some-value (t174-some-value-taken: a value no sentence names, which kore.k
  // does not carry, ticketStrUnnamed) and rest (t174-rest-taken: the point's ticket, ticketChrOrd).
  // A surrogate's number is a code point, no point of t174's: chrChar there is kk:t712-chrchar-surrogate's
  // point, parameter chrchar-surrogate-number, decided default rest. Under string-surrogate-code-points'
  // decided scalar-values-only (t405 reason (12)) no String holds a surrogate, so no character has the
  // number, and the text states neither a value nor that there is none: each interpretation gives its
  // own String or none, and the application stays a residual of unknown definedness (h2Rest, as
  // [t494-below-zero-rest]). Alternative: no-value, t712-no-value-taken. surrogate-string stands only
  // with t405's mutant surrogates-are-characters, a String no host value holds (native/UNMUTATED.toml).
  rule [t174-chr-no-value]: chrDom(ListItem(hInt(V))) => h2None requires V <Int 0 orBool V >Int 1114111
  rule [t712-chrchar-surrogate-rest]: chrDom(ListItem(hInt(V))) => h2Rest requires V >=Int 55296 andBool V <=Int 57343
  rule chrDom(_) => h2In [owise]
  rule [t174-ord-no-value]: ordDom(ListItem(hStr(S))) => h2None requires lengthString(S) =/=Int 1
  rule ordDom(_) => h2In [owise]
  // substrString(S, B, E): described at 0 <= B < E <= the length n (domains.md:1751-1755), the host's
  // substr there (h2In). Every other pair is a point of one entry, each decided by a registry row
  // (kcore/open-points.toml; native/DEFAULTS.toml), one labelled rule per row, the four guards apart
  // pairwise by a literal and its negation (B > E, B = E, B < E; then B < 0 or not):
  //   - B > E, at every sign: kk:t170-substr-invalid-indices, row substr-start-after-end, default
  //     empty-string: the interval [B..E) holds no index, "" ([t170-substr-empty-string]).
  //   - B = E, at every sign, but the two edges below: kk:t171-substr-empty-range, row
  //     substr-empty-range-inside, default empty-range: every empty range is "", the empty S's (0, 0)
  //     included ([t171-substr-empty-range]).
  //   - B < E and B < 0, at every E: kk:t183-substr-negative-start, row substr-negative-start,
  //     default characters-in-range: the characters of S at the interval's indices, a negative
  //     startIndex acting as 0, so the first min(E, n) characters, "" where E <= 0, S where E > n
  //     ([t183-substr-negative-start], prefixOf: the host's substr at the valid pair (0, min(E, n))).
  //   - 0 <= B < E and E > n: kk:t182-substr-past-length, row substr-end-past-length, default
  //     characters-in-range: an endIndex past the length acts as the length, so S from B on, "" where
  //     B >= n ([t182-substr-past-length], suffixFrom: the host's substr at the valid pair (B, n)).
  // The alternatives, taken (MUTATIONS.toml): t170-rest-taken, t171-rest-taken, t182-rest-taken and
  // t183-rest-taken (substrString is total, so rest is one string no sentence names, which kore.k
  // does not carry: ticketStrUnnamed); t171-prose-holds-taken (no value inside the string).
  // The edges. At (0, 0) and (n, n) of a non-empty S of length n, t171's reason derives "" under
  // every reading (its "edge empty ranges", decided 2026-11-26): replaceFirst(S, S, "c") is "c" by
  // its description, and its equation (domains.md:1901-1903) makes it substrString(S, 0, 0) +String
  // "c" +String substrString(S, n, n), each one string; so both are "", no reading's choice and no
  // default (substrEdge, h2Str("")). At the empty S, (0, 0) is no edge of that derivation: there
  // the derivation turns on findString("", "", 0), whether the empty string occurs at index 0 = n,
  // which is kk:t245-rfind-direction's length point (searchAtLength, decided rest), so it derives
  // no one string; there t171's decided default gives "" ([t171-substr-empty-range]).
  syntax Bool ::= substrEdge(String, Int) [function, total, symbol(substrEdge)]   // the string, B = E
  rule substrEdge(S, B) => lengthString(S) >Int 0 andBool (B ==Int 0 orBool B ==Int lengthString(S))
  rule [t170-substr-empty-string]: substrDom(ListItem(hStr(_)) ListItem(hInt(B)) ListItem(hInt(E))) => h2Str("") requires B >Int E
  rule [t171-substr-empty-range]: substrDom(ListItem(hStr(S)) ListItem(hInt(B)) ListItem(hInt(E))) => h2Str("") requires B ==Int E andBool notBool substrEdge(S, B)
  rule substrDom(ListItem(hStr(S)) ListItem(hInt(B)) ListItem(hInt(E))) => h2Str("") requires B ==Int E andBool substrEdge(S, B)
  rule [t183-substr-negative-start]: substrDom(ListItem(hStr(S)) ListItem(hInt(B)) ListItem(hInt(E))) => h2Str(prefixOf(S, minInt(E, lengthString(S))))
    requires B <Int E andBool B <Int 0
  rule [t182-substr-past-length]: substrDom(ListItem(hStr(S)) ListItem(hInt(B)) ListItem(hInt(E))) => h2Str(suffixFrom(S, B))
    requires B <Int E andBool notBool B <Int 0 andBool E >Int lengthString(S)
  rule substrDom(_) => h2In [owise]
  // findString(S, T, I): the first occurrence of T in S starting at I, -1 where T is not found
  // (domains.md:1763-1765). The sentence speaks at every index, the index bounding the search, and T
  // occurs in S only at indices from 0 to n, n the length (kk:t185-find-empty-needle (2)). So at
  // I > n no occurrence is at or after I: -1 at every needle, the empty one included
  // (kk:t172-find-out-of-range, settled). These are values, not the host's findString, whose
  // behaviour past the end is no sentence's.
  //   - I = n, T not empty: no occurrence of a non-empty T starts at n, nor after it, so -1 under
  //     every reading of the length.
  //   - I = n, T empty: kk:t245-rfind-direction's length point, whether the empty string occurs at
  //     index n. It is one choice, shared by every application it fixes (searchAtLength, below), not
  //     a silence at each: an interpretation that has "" occur at n for findString and not for
  //     countAllOccurrences breaks the equations relating them (domains.md:1896, 1904, 1915) at
  //     ("", ""). Decided rest (registry row search-at-length; native/DEFAULTS.toml): findString(S,
  //     "", n) is the interpretation's, for every S, ("", "", 0) included.
  //   - I < 0: kk:t184-find-negative-index. The text's reading is from-start: read as a bound, the
  //     first occurrence at or after a negative index is the first from 0. The registry row departs
  //     from it to rest (row find-negative-index, kind depart; native/DEFAULTS.toml): each
  //     interpretation gives its own value or none. Rest asserts no value, so it contradicts no
  //     reading, and the application stays (h2Rest). The alternatives, taken (MUTATIONS.toml):
  //     t184-from-start-taken (the answer at 0, h2From) and t184-no-value-taken (h2None). findChar
  //     takes the same answer through its equation (1891, findCharDom).
  //   - 0 <= I < n, T empty: kk:t185-find-empty-needle, settled: the empty string occurs in S at
  //     every index 0 to n (t185 (2)), so the first occurrence at or after I is at I, and
  //     findString(S, "", I) = I (t185 (3)). A value, not the host's findString: no choice is made.
  rule [t184-find-negative-rest]: findDom(ListItem(hStr(_)) ListItem(hStr(_)) ListItem(hInt(I))) => h2Rest requires I <Int 0
  rule findDom(ListItem(hStr(S)) ListItem(hStr(_)) ListItem(hInt(I))) => h2Val(-1)
    requires I >Int lengthString(S)
  rule findDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I))) => findAtLength(searchAtLength(), I)
    requires I ==Int lengthString(S) andBool T ==String ""
  rule findDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I))) => h2Val(-1)
    requires I ==Int lengthString(S) andBool T =/=String ""
  rule findDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I))) => h2Val(I)
    requires I >=Int 0 andBool I <Int lengthString(S) andBool T ==String ""
  rule findDom(_) => h2In [owise]
  // The length point (kk:t245-rfind-direction (4), (5)), one choice for every application it fixes:
  // whether the empty string occurs at index n, n the length. Its readings: occurs-at-length (the
  // text: "" occurs at every index 0 to n, kk:t185-find-empty-needle (2)), not-at-length ("" occurs
  // at the indices of S alone, 0 to n - 1), un-rebased-offset (findString(S, "", n) is 0 at every S,
  // a value no sentence gives at n > 0), and rest. What each fixes here: findString(S, "", n), n or
  // -1 (0 under un-rebased-offset); rfindString(S, "", I) at I >= n, the last index at or before I
  // where "" occurs (rfind's decided direction), n or n - 1 (which is -1 at the empty S, where ""
  // occurs at no index of S); replaceFirst("", "", R), R where "" occurs at 0 = n in "", else ""
  // (replaceFirstAtLength). Decided rest (registry row search-at-length; native/DEFAULTS.toml): no
  // interpretation's choice is every interpretation's, so each application stays (h2Rest). The
  // readings, taken (MUTATIONS.toml), each one edit of this rule: t245-length-occurs-at-length-taken,
  // t245-length-not-at-length-taken and t245-length-un-rebased-offset-taken (which names no rfind
  // value: rfind stays a residual). countAllOccurrences(S, "") and replace(S, "", R, k) at k > n
  // turn on the same choice, but each has its own registry row (count-empty-needle,
  // replace-empty-needle), decided rest there too, and is read by that row's rule (countDom,
  // replaceEmptyPick), not through this one.
  syntax LenPick ::= "lenOccurs" [symbol(lenOccurs)]
                   | "lenNotAt"  [symbol(lenNotAt)]
                   | "lenOffset" [symbol(lenOffset)]
                   | "lenRest"   [symbol(lenRest)]
  syntax LenPick ::= searchAtLength() [function, total, symbol(searchAtLength)]
  syntax HDom ::= findAtLength(LenPick, Int)  [function, total, symbol(findAtLength)]    // the reading, n
                | rfindAtLength(LenPick, Int) [function, total, symbol(rfindAtLength)]   // the reading, n
                | replaceFirstAtLength(LenPick, String) [function, total, symbol(replaceFirstAtLength)]   // the reading, R
  rule [t245-search-at-length-rest]: searchAtLength() => lenRest
  rule findAtLength(lenOccurs, N) => h2Val(N)
  rule findAtLength(lenNotAt, _) => h2Val(-1)
  rule findAtLength(lenOffset, _) => h2Val(0)
  rule findAtLength(lenRest, _) => h2Rest
  rule rfindAtLength(lenOccurs, N) => h2Val(N)
  rule rfindAtLength(lenNotAt, N) => h2Val(N -Int 1)
  rule rfindAtLength(lenOffset, _) => h2Rest
  rule rfindAtLength(lenRest, _) => h2Rest
  // replaceFirst("", "", R): findString("", "", 0) is the length point's at n = 0, so the first
  // occurrence of "" in "" is at 0 (occurs-at-length, and un-rebased-offset, whose offset at 0 is 0),
  // replaced by R; or there is none (not-at-length), and replaceFirst is "" (1843-1845; 1901-1905).
  rule replaceFirstAtLength(lenOccurs, R) => h2Str(R)
  rule replaceFirstAtLength(lenNotAt, _) => h2Str("")
  rule replaceFirstAtLength(lenOffset, R) => h2Str(R)
  rule replaceFirstAtLength(lenRest, _) => h2Rest
  // kk:t175-replace-negative-count, parameter replace-negative-count, decided default no-value:
  // replace has no value at a negative count. The alternatives: some-value (t175-some-value-taken,
  // ticketStrUnnamed) and rest (t175-rest-taken, ticketReplaceNeg).
  // The empty needle at a count k > 0, S of length n: kk:t186-replace-empty-needle, row
  // replace-empty-needle, policy description-within-length-else-rest (replaceEmpty, below).
  rule [t175-replace-no-value]: replaceDom(ListItem(hStr(_)) ListItem(hStr(_)) ListItem(hStr(_)) ListItem(hInt(N))) => h2None
    requires N <Int 0
  rule replaceDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hStr(R)) ListItem(hInt(N))) => replaceEmpty(S, R, N)
    requires N >Int 0 andBool T ==String ""
  rule replaceDom(_) => h2In [owise]
  // replace(S, "", R, k), k >= 0 (replace's own domain gives k < 0 its value first; replaceAll
  // reaches here at the count, never below 0). At k = 0 both sentences give S (the owise equation,
  // 1915-1916; the prose replaces no occurrence). At k > 0, t186's two readings: description (the
  // prose, 1845: the first k occurrences of "", at 0 to k - 1, or at 0 to n where k > n, each
  // replaced by R, so R before each of the first k characters, and after the last too where
  // k > n) and equation (1911-1916: R repeated k times, then S). They agree at k = 1 (R +String S)
  // and part at k >= 2. The registry's policy (kcore/open-points.toml; native/DEFAULTS.toml) picks,
  // one labelled rule each, the guards apart by k <= n against k > n:
  //   - 1 <= k <= n: description ([t186-replace-empty-description]): the occurrences replaced are
  //     those at 0 to k - 1 whether or not "" occurs at n, so no reading of the length point bears.
  //   - k > n, the empty S at every k >= 1 included: rest ([t186-replace-empty-rest]): description
  //     adds R after the last character, which is the occurrence at n, kk:t245-rfind-direction's
  //     length point (decided rest); replace is not total (1853), and the application stays a
  //     residual of unknown definedness (h2Rest).
  // The alternatives, taken (MUTATIONS.toml), the registry row's departing columns:
  // t186-equation-taken (both rules: R^k then S), t186-description-past-length-taken (k > n: R
  // before each character and after the last), t186-not-past-length-taken (k > n: R before each
  // character, none after the last); and the pick rest at the whole point, t186-rest-taken
  // (1 <= k <= n too). The values of every pick are computed by replaceEmptyBy.
  syntax RepPick ::= "repDescription" [symbol(repDescription)]
                   | "repRest"        [symbol(repRest)]
                   | "repEquation"    [symbol(repEquation)]
                   | "repDescPast"    [symbol(repDescPast)]
                   | "repNotPast"     [symbol(repNotPast)]
  syntax RepPick ::= replaceEmptyPick(String, Int) [function, total, symbol(replaceEmptyPick)]    // S, k
  syntax HDom ::= replaceEmpty(String, String, Int)            [function, total, symbol(replaceEmpty)]     // S, R, k
                | replaceEmptyBy(RepPick, String, String, Int) [function, total, symbol(replaceEmptyBy)]   // the pick, S, R, k
  syntax String ::= beforeEach(String, String, Int) [function, total, symbol(beforeEach)]   // R before each of S's first k characters
                  | repeatStr(String, Int)           [function, total, symbol(repeatStr)]    // R repeated k times
  rule replaceEmpty(S, _, K) => h2Str(S) requires K <=Int 0
  rule replaceEmpty(S, R, K) => replaceEmptyBy(replaceEmptyPick(S, K), S, R, K) requires K >Int 0
  rule [t186-replace-empty-description]: replaceEmptyPick(S, K) => repDescription requires K <=Int lengthString(S)
  rule [t186-replace-empty-rest]: replaceEmptyPick(S, K) => repRest requires K >Int lengthString(S)
  rule replaceEmptyBy(repDescription, S, R, K) => h2Str(beforeEach(S, R, K))
  rule replaceEmptyBy(repRest, _, _, _) => h2Rest
  rule replaceEmptyBy(repEquation, S, R, K) => h2Str(repeatStr(R, K) +String S)
  rule replaceEmptyBy(repDescPast, S, R, _) => h2Str(beforeEach(S, R, lengthString(S)) +String R)
  rule replaceEmptyBy(repNotPast, S, R, _) => h2Str(beforeEach(S, R, lengthString(S)))
  rule beforeEach(S, _, K) => S requires K <=Int 0 orBool S ==String ""
  rule beforeEach(S, R, K) => R +String prefixOf(S, 1) +String beforeEach(suffixFrom(S, 1), R, K -Int 1)
    requires K >Int 0 andBool S =/=String ""
  rule repeatStr(_, K) => "" requires K <=Int 0
  rule repeatStr(R, K) => R +String repeatStr(R, K -Int 1) requires K >Int 0
  // countAllOccurrences(S, ""): kk:t176-count-empty-needle, row count-empty-needle, decided rest
  // (kind depart; native/DEFAULTS.toml). The entry's two sentences part at every S: the prose with
  // the total declaration counts n + 1 occurrences (description), and the second equation states
  // c = 1 + c, which holds only where the application has no value (1898-holds); where "" occurs
  // at n is the length point too, decided rest. Rest asserts no value, so it contradicts no
  // reading, and the application stays a residual ([t176-count-empty-rest], h2Rest). The symbol is
  // total, so under rest it has exactly one value, but the residual hookRestBy builds is of unknown
  // definedness (resUnknown): a weaker claim, which a defined residual would sharpen. The
  // alternatives, taken (MUTATIONS.toml), the registry row's departing columns: t176-description-taken
  // (n + 1), t176-below-length-taken (n, "" counted at each index below n) and t176-1898-holds-taken
  // (no value). None reaches countN, whose recursion meets the empty needle at 0 without end.
  rule [t176-count-empty-rest]: countDom(ListItem(hStr(_)) ListItem(hStr(T))) => h2Rest requires T ==String ""
  // countAllOccurrences(S, T) at a non-empty T two of whose occurrences in S overlap:
  // kk:t733-string-count-overlap, row string-count-overlapping-occurrences, decided rest (kind depart;
  // native/DEFAULTS.toml). T occurs in S at i where S is u T v with u of length i (t733 (2)). The
  // entry's two readings part exactly there: every-index (the prose, each index at which T occurs one
  // time it occurs) counts every occurrence, left-to-right (the equations 1896-1899, each step resuming
  // past the whole occurrence it found) skips each occurrence that overlaps one counted before it. The
  // equations' count is a set of occurrences pairwise apart, so where two overlap it misses one, and
  // where none overlap it misses none, the count both readings give, kk:t732-string-count-replace-
  // ordinary's settled value (h2In, countN). Rest asserts no value, so it contradicts neither reading,
  // and the application stays a residual ([t733-count-overlap-rest], h2Rest). Whether two occurrences
  // overlap is decided on the host strings (overlapIn below): two occurrences at i < j overlap where
  // j < i + |T|, and then T's suffix from j - i is its prefix of length |T| - (j - i), a proper suffix
  // that is a prefix; a needle with no such suffix has no overlapping occurrences in any haystack, and
  // one with such a suffix may have none in S (t732: cnt("aab", "aa") = 1). The alternatives, taken
  // (MUTATIONS.toml), the readings: t733-every-index-taken (countEach, every index) and
  // t733-left-to-right-taken (countN, the equations). replaceAll(S, T, R) at such a needle is not
  // ruled (t733 (6)) and does not pass through this rule (replaceAllDom).
  rule [t733-count-overlap-rest]: countDom(ListItem(hStr(S)) ListItem(hStr(T))) => h2Rest requires T =/=String "" andBool overlapIn(S, T)
  rule countDom(_) => h2In [owise]
  // Whether two occurrences of T in S overlap: the occurrences taken in order, each found by findString
  // one past the first character of the one before it (firstAt), so that an occurrence overlapping it is
  // found; two overlap exactly where some consecutive two do. overlapNext's R is the haystack after the
  // first character of an occurrence, which stood at R's index -1 and so covers R's indices up to
  // |T| - 2, and J the first occurrence of T in R (-1 where none): the next occurrence overlaps that
  // one where J < |T| - 1. Each step drops at least one character, so the recursion ends at every T,
  // the empty one included (firstAt("", T) = -1).
  syntax Bool ::= overlapIn(String, String)          [function, total, symbol(overlapIn)]
                | overlapNext(String, String, Int)   [function, total, symbol(overlapNext)]   // R, T, J
  rule overlapIn(S, T) => false requires firstAt(S, T) <Int 0
  rule overlapIn(S, T) => overlapNext(suffixFrom(S, firstAt(S, T) +Int 1), T, firstAt(suffixFrom(S, firstAt(S, T) +Int 1), T)) requires firstAt(S, T) >=Int 0
  rule overlapNext(_, _, J) => false requires J <Int 0
  rule overlapNext(_, T, J) => true requires J >=Int 0 andBool J <Int lengthString(T) -Int 1
  rule overlapNext(R, T, J) => overlapNext(suffixFrom(R, J +Int 1), T, firstAt(suffixFrom(R, J +Int 1), T))
    requires J >=Int 0 andBool J >=Int lengthString(T) -Int 1
  // every-index's count, the number of indices at which T, not empty, occurs in S: each next search
  // one past the first character of the occurrence found. It is read by t733-every-index-taken only
  // (MUTATIONS.toml); kore.k's own answers never reach it.
  syntax Int ::= countEach(String, String, Int)        [function, total, symbol(countEach)]        // the count so far
               | countEachAt(String, String, Int, Int) [function, total, symbol(countEachAt)]      // S, T, its first occurrence, the count
  rule countEach(S, T, C) => countEachAt(S, T, firstAt(S, T), C)
  rule countEachAt(_, _, I, C) => C requires I <Int 0
  rule countEachAt(S, T, I, C) => countEach(suffixFrom(S, I +Int 1), T, C +Int 1) requires I >=Int 0

  // The second STRING hooks (HOOK-PLAN 6.1 (c), "Left"): rfind, findChar, rfindChar, replaceAll and
  // replaceFirst. Each open point has one rule, shared by every hook that meets it, so that a reading
  // taken is one edit of that rule.
  syntax HDom ::= rfindDom(List)        [function, total, symbol(rfindDom)]
                | findCharDom(List)     [function, total, symbol(findCharDom)]
                | rfindCharDom(List)    [function, total, symbol(rfindCharDom)]
                | replaceAllDom(List)   [function, total, symbol(replaceAllDom)]
                | replaceFirstDom(List) [function, total, symbol(replaceFirstDom)]
                | rfindDir(HDom, Int, Int) [function, total, symbol(rfindDir)]   // the last position, the last at or before the index, the index
  // findChar(S, T, I): by its equations (domains.md:1891-1892), -1 at the empty T at every S and I
  // (1892); else findString of T's characters at I, the least found (1891; findCharEq). So its
  // domain is findString's at I: an index of S, 0 <= I < the length, the needle being one character
  // and never empty. Off it the values are findString's, and findDom gives them: at I >= n, -1, every
  // findString of the equation being -1 at a needle not empty (kk:t172-find-out-of-range (4)); at
  // I < 0, t184's decided rest ([t184-find-negative-rest]): every findString of the equation is at
  // the one negative index, so the point is findString's, and the application stays a residual.
  rule findCharDom(ListItem(hStr(_)) ListItem(hStr(T)) ListItem(hInt(_))) => h2Val(-1) requires T ==String ""
  rule findCharDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I))) => findDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I)))
    requires T =/=String ""
  rule findCharDom(_) => h2In [owise]
  // rfindString(S, T, I) and rfindChar(S, T, I), "the last occurrence ... starting at a certain
  // index" (domains.md:1763-1765, 1774-1776). One phrase serves the first and the last occurrence
  // ("first (respectively, last)"), so the sentence speaks at the same indices for findString and
  // rfindString, and K's text names none of them (kk:t245-rfind-direction (4)). The host's
  // rfindString is never applied: the positions are found by findString at indices of S, and a
  // needle occurs at a position p where S's characters from p on begin with it (overlapping
  // occurrences each a position; lastUpTo). n is the length.
  //   - The direction, t245's point "direction": the last occurrence starting at I is the last at a
  //     position at most I (at-or-before) or at least I (at-or-after); the sentence reads both ways.
  //     Decided at-or-before (registry row rfind-direction; native/DEFAULTS.toml): rule
  //     [t245-direction-at-or-before], one rule for both hooks (rfindDir), at every I >= 0 but the
  //     empty T's I >= n (below). Its alternative, taken (MUTATIONS.toml):
  //     t245-direction-at-or-after-taken. rfindDir's first argument, the last position in S, is
  //     an answer (h2Val of it), since at the empty T it is the length point's.
  //   - I >= n, T not empty: no occurrence starts at n or after it, so the positions at most I are
  //     S's positions, and at-or-before gives the last occurrence in S, -1 where none (the bound
  //     taken at n, and at n - 1 for rfindChar's characters). kk:t494-rfind-out-of-range past the
  //     length is so answered by the direction, and needs no point of its own.
  //   - rfindChar: -1 at the empty T at every S and I (1894), an equation that holds under every
  //     reading; else the positions are those of any character of T (charLastUpTo), by 1893.
  //   - The empty T in rfindString at 0 <= I < n: kk:t185-find-empty-needle (2), settled, places ""
  //     at every index 0 to n, so the last position at most I is I itself, and at-or-before gives I
  //     (rfindDir, B = I). The last position in S is n or n - 1 by the length point (rfindAtLength
  //     at n), which only another direction reads.
  //   - The empty T in rfindString at I >= n: the last index at most I where "" occurs, which is
  //     the length point's (searchAtLength, at findDom): rfindAtLength.
  //   - I < 0, t494's point "below-zero" (rfindString at every T, rfindChar at a T not empty): the
  //     text's reading, under at-or-before, is -1, no occurrence starting at or before a negative
  //     index. The registry row departs from it to rest (row rfind-below-zero, kind depart;
  //     native/DEFAULTS.toml), which asserts no value and so contradicts no reading: one rule for
  //     both hooks ([t494-below-zero-rest], rfindBelowZero), the application stays a residual. Its
  //     alternatives, taken: t494-below-zero-bound-at-or-before-taken (-1),
  //     t494-below-zero-below-zero-no-value-taken (no value) and
  //     t494-below-zero-bound-at-or-after-taken (the last occurrence in S).
  syntax HDom ::= rfindBelowZero() [function, total, symbol(rfindBelowZero)]
  rule rfindDom(ListItem(hStr(_)) ListItem(hStr(_)) ListItem(hInt(I))) => rfindBelowZero() requires I <Int 0
  rule rfindDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I))) => rfindAtLength(searchAtLength(), lengthString(S))
    requires I >=Int lengthString(S) andBool T ==String ""
  rule rfindDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I))) => rfindDir(rfindAtLength(searchAtLength(), lengthString(S)), I, I)
    requires I >=Int 0 andBool I <Int lengthString(S) andBool T ==String ""
  rule rfindDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I)))
    => rfindDir(h2Val(lastUpTo(S, T, lengthString(S))), lastUpTo(S, T, minInt(I, lengthString(S))), I)
    requires I >=Int 0 andBool T =/=String ""
  rule rfindDom(_) => h2In [owise]
  rule rfindCharDom(ListItem(hStr(_)) ListItem(hStr(T)) ListItem(hInt(_))) => h2Val(-1) requires T ==String ""
  rule rfindCharDom(ListItem(hStr(_)) ListItem(hStr(T)) ListItem(hInt(I))) => rfindBelowZero()
    requires T =/=String "" andBool I <Int 0
  rule rfindCharDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I)))
    => rfindDir(h2Val(charLastUpTo(S, T, lengthString(S) -Int 1)), charLastUpTo(S, T, minInt(I, lengthString(S) -Int 1)), I)
    requires T =/=String "" andBool I >=Int 0
  rule rfindCharDom(_) => h2In [owise]
  rule [t494-below-zero-rest]: rfindBelowZero() => h2Rest
  // t245's direction, one rule for both hooks: L the last position in S (an answer), B the last at
  // most I.
  rule [t245-direction-at-or-before]: rfindDir(_, B, _) => h2Val(B)
  // replaceAll(S, T, R) is replace(S, T, R, countAllOccurrences(S, T)) (domains.md:1917): at a
  // non-empty T the count's value, and replace's at it (h2In). Not countDom there: at a needle two of
  // whose occurrences in S overlap the count is [t733-count-overlap-rest]'s rest, but replaceAll at such a
  // needle is not ruled (kk:t733-string-count-overlap (6)), and its answer is unchanged. At the empty T the count is
  // kk:t176-count-empty-needle's point, which t176's reason names replaceAll's too ("shares the
  // point"), so countDom answers, and replaceAllAt carries its answer to replace's at that count:
  // under the decided rest the count is a residual, and replaceAll stays one (h2Rest); a count
  // C that a reading states (t176's mutants) is replace(S, "", R, C), t186's point at C
  // (replaceEmpty); no count, no replacement (h2None).
  syntax HDom ::= replaceAllAt(HDom, String, String) [function, total, symbol(replaceAllAt)]   // the count's answer, S, R
  rule replaceAllDom(ListItem(hStr(_)) ListItem(hStr(T)) ListItem(hStr(_))) => h2In
    requires T =/=String ""
  rule replaceAllDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hStr(R))) => replaceAllAt(countDom(ListItem(hStr(S)) ListItem(hStr(T))), S, R)
    requires T ==String ""
  rule replaceAllDom(_) => h2In [owise]
  rule replaceAllAt(h2Val(C), S, R) => replaceEmpty(S, R, C)
  rule replaceAllAt(D, _, _) => D [owise]
  // replaceFirst(S, T, R) replaces exactly one occurrence, the first (domains.md:1843-1845), by its
  // equations (1901-1905): at a non-empty T, the prefix before T's first occurrence, R and the rest
  // after it, or S where T occurs in S nowhere (replaceN at the count 1, which writes those
  // equations; the empty S holds no occurrence, firstAt). At the empty T and a non-empty S, the
  // first occurrence of "" is at 0 (kk:t185-find-empty-needle, settled): the prose puts R before
  // the character at 0, and the equation gives substrString(S, 0, 0) +String R +String
  // substrString(S, 0, n), "" (t171's edge) then R then S, so R +String S under both sentences,
  // kk:t186-replace-empty-needle (4)'s count 1, which no reading parts. At the empty S, whether ""
  // occurs at 0 = n is the length point: replaceFirstAtLength.
  rule replaceFirstDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hStr(R))) => h2Str(R +String S)
    requires T ==String "" andBool S =/=String ""
  rule replaceFirstDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hStr(R))) => replaceFirstAtLength(searchAtLength(), R)
    requires T ==String "" andBool S ==String ""
  rule replaceFirstDom(_) => h2In [owise]
  // The positions: the last at most B at which T, not empty, occurs in S (-1 where none), by
  // findString at indices of S, each next search one past the last found, so that an occurrence
  // overlapping the last is found; the last position at most P (P below the length) whose character
  // is one of T's, T not empty; and findChar's equations.
  syntax Int ::= lastUpTo(String, String, Int)            [function, total, symbol(lastUpTo)]
               | lastScan(String, String, Int, Int, Int)  [function, total, symbol(lastScan)]       // the index, the last found, B
               | charLastUpTo(String, String, Int)        [function, total, symbol(charLastUpTo)]
               | findCharEq(String, String, Int)          [function, total, symbol(findCharEq)]
               | firstOf(Int, Int)                        [function, total, symbol(firstOf)]        // 1891's choice: the lesser found, -1 where neither is
  rule lastUpTo(S, T, B) => lastScan(S, T, 0, -1, B)
  rule lastScan(S, _, J, P, B) => P requires J >=Int lengthString(S) orBool J >Int B
  rule lastScan(S, T, J, P, B) => P
    requires J <Int lengthString(S) andBool J <=Int B andBool (findString(S, T, J) <Int 0 orBool findString(S, T, J) >Int B)
  rule lastScan(S, T, J, _, B) => lastScan(S, T, findString(S, T, J) +Int 1, findString(S, T, J), B)
    requires J <Int lengthString(S) andBool J <=Int B andBool findString(S, T, J) >=Int 0 andBool findString(S, T, J) <=Int B
  rule charLastUpTo(_, _, P) => -1 requires P <Int 0
  rule charLastUpTo(S, T, P) => P requires P >=Int 0 andBool findString(T, substrString(S, P, P +Int 1), 0) >=Int 0
  rule charLastUpTo(S, T, P) => charLastUpTo(S, T, P -Int 1) requires P >=Int 0 andBool findString(T, substrString(S, P, P +Int 1), 0) <Int 0
  rule findCharEq(_, T, _) => -1 requires T ==String ""
  rule findCharEq(S, T, I) => firstOf(findString(S, prefixOf(T, 1), I), findCharEq(S, suffixFrom(T, 1), I)) requires T =/=String ""
  rule firstOf(A, B) => B requires A ==Int -1
  rule firstOf(A, B) => A requires A =/=Int -1 andBool B ==Int -1
  rule firstOf(A, B) => minInt(A, B) requires A =/=Int -1 andBool B =/=Int -1

  // The values inside the domains.
  rule h2Value(h2In, "STRING.chr", ListItem(hInt(V))) => hStr(chrChar(V))
  rule h2Value(h2In, "STRING.ord", ListItem(hStr(S))) => hInt(ordChar(S))
  rule h2Value(h2In, "STRING.substr", ListItem(hStr(S)) ListItem(hInt(B)) ListItem(hInt(E))) => hStr(substrString(S, B, E))
  rule h2Value(h2In, "STRING.find", ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I))) => hInt(findString(S, T, I))
  rule h2Value(h2In, "STRING.replace", ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hStr(R)) ListItem(hInt(N))) => hStr(replaceN(S, T, R, N))
  rule h2Value(h2In, "STRING.countAllOccurrences", ListItem(hStr(S)) ListItem(hStr(T))) => hInt(countN(S, T, 0))
  rule h2Value(h2In, "STRING.findChar", ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I))) => hInt(findCharEq(S, T, I))
  rule h2Value(h2In, "STRING.replaceAll", ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hStr(R))) => hStr(replaceN(S, T, R, countN(S, T, 0)))
  rule h2Value(h2In, "STRING.replaceFirst", ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hStr(R))) => hStr(replaceN(S, T, R, 1))
  // The first occurrence of a non-empty T in S, -1 where none (the empty S holds none, and holds no
  // index at which findString would start).
  syntax Int ::= firstAt(String, String)       [function, total, symbol(firstAt)]
               | countN(String, String, Int)   [function, total, symbol(countN)]   // the count so far
  syntax String ::= replaceN(String, String, String, Int) [function, total, symbol(replaceN)]
                  | prefixOf(String, Int)                 [function, total, symbol(prefixOf)]   // the first I characters
                  | suffixFrom(String, Int)               [function, total, symbol(suffixFrom)] // from index I on
  rule firstAt(S, _) => -1 requires S ==String ""
  rule firstAt(S, T) => findString(S, T, 0) requires S =/=String ""
  rule prefixOf(_, I) => "" requires I <=Int 0
  rule prefixOf(S, I) => substrString(S, 0, I) requires I >Int 0
  rule suffixFrom(S, I) => "" requires I >=Int lengthString(S)
  rule suffixFrom(S, I) => substrString(S, I, lengthString(S)) requires I <Int lengthString(S)
  // replace's equations (domains.md:1911-1916): the first occurrence replaced and the rest replaced
  // N - 1 times, while N > 0 and T occurs; else S.
  rule replaceN(S, T, R, N) => prefixOf(S, firstAt(S, T)) +String R +String replaceN(suffixFrom(S, firstAt(S, T) +Int lengthString(T)), T, R, N -Int 1)
    requires N >Int 0 andBool firstAt(S, T) >=Int 0
  rule replaceN(S, T, _, N) => S requires N <=Int 0 orBool firstAt(S, T) <Int 0
  // countAllOccurrences's equations (domains.md:1896-1899), left to right without overlap.
  rule countN(S, T, C) => countN(suffixFrom(S, firstAt(S, T) +Int lengthString(T)), T, C +Int 1) requires firstAt(S, T) >=Int 0
  rule countN(S, T, C) => C requires firstAt(S, T) <Int 0

  // The conversions (HOOK-PLAN 6.1 (c), seventh lane): String2Int, Int2String, Base2String and
  // String2Base (domains.md:1820-1837), whose points are kk:t466-string-int-conversions-off-syntax's
  // and kk:t173-string2base-sign's (KDSTR5). t173 is settled, and t466 settles every point in its
  // text column but one, base2string-letter-case, which KCore's registry row of that name decides,
  // lowercase (kcore/open-points.toml; native/DEFAULTS.toml). Each decided answer is one labelled
  // rule. Where a sentence states a domain the arguments fall outside, the prelude's "not defined"
  // (domains.md:14-15) reads as no value, and 16-17 ground no other reading (t466, t173 (1)).
  //   - String2Int(S) at a string of INT's syntax, an optional + or - and one or more digits, is the
  //     integer it writes in base ten (t466 (2): String2Int("+007") = 7, String2Int("-0") = 0), the
  //     host's String2Int on the digits (intLit, t405 (11)). Off it ("abc", "", " 7", "7.0") no value,
  //     t466 (5): 1820-1821 state the strings converted (rule t466-string2int-off-syntax-no-value).
  //   - String2Base(S, N). The radix first: outside 2 to 36 no value, t173 (3), "This radix can be
  //     anywhere between 2 and 36" (1826) stating the radix domain (rule
  //     t173-string2base-radix-no-value). Then the strings converted, on the reach premise t173 (2)
  //     and t466 (8)(b) share (1820-1822's parenthetical carried into the radix paragraph, the
  //     radix's digits, 1826-1828, in place of base ten's): an optional sign, + or -, before a
  //     nonempty sequence of the radix's digits, letters of either case (1828-1829). After the
  //     optional sign, nothing left (the empty string, and a sign alone) is no value, t466 (8)(b)
  //     (rule t466-string2base-empty-no-value); a character that is no digit of the radix (a second
  //     sign among them) no value, t466 (8)(a) (rule t466-string2base-off-digits-no-value). Inside the
  //     domain the value is the host's String2Base at the digits alone (t466 (3): String2Base("ff",
  //     16) = String2Base("FF", 16) = 255), negated after - (t173 (2): String2Base("-10", 2) = -2;
  //     rule t173-string2base-sign-signed), so the host never reads a sign.
  //   - Int2String(I) is the host's Int2String at every integer: it is total (1835), and t466 names
  //     no point inside it, (9) the leading zeros included (no sentence reads either way; the padded
  //     numeral is a probe), so kore.k has nothing of its own to decide there: the host's hook at
  //     arguments where K's text states the value (HOOK-PLAN rule 2, 6.2 (a)).
  //   - Base2String(I, N) outside 2 to 36 no value, t466 (6), the same radix sentence (rule
  //     t466-base2string-radix-no-value); at I < 0 the sign - before the numeral of -I, t466 (7) on the
  //     reach premise (rule t466-base2string-negative-signed), so the host is asked only at I >= 0 and
  //     a radix in 2 to 36. There the value is the host's Base2String(I, N) in the letter case the
  //     registry row base2string-letter-case decides, lowercase (rule t466-base2string-lowercase,
  //     b2sCase, which both rules read, so the case is one choice for every application, as the
  //     consistency clause of 1829-1831 asks; uppercase is the reading mutant). The decision is the
  //     row's; the host is the means: krust's Base2String writes lower-case letters (krust krun of a
  //     scratch definition, KDSTR6: Base2String(255, 16) = "ff", Base2String(10, 11) = "a"), so the
  //     decided case is its result unchanged, and c770 holds that. Leading zeros are no point ((9)).
  //     On kdhostrev the value rules below answer KK-WAVE0-S2-HOST-CHOSEN-WAIT instead, and b2sCase
  //     and its rule are removed (see the note at the rules; kdhostdec restores them).
  //     (intDv, kore.k's one spelling of an Int value in a pattern, is the end writer's, and no value
  //     of this hook.)
  syntax HDom ::= string2IntDom(List)               [function, total, symbol(string2IntDom)]
                | string2IntBy(IntLit)              [function, total, symbol(string2IntBy)]
                | int2StringDom(List)               [function, total, symbol(int2StringDom)]
                | base2StringDom(List)              [function, total, symbol(base2StringDom)]
                | string2BaseDom(List)              [function, total, symbol(string2BaseDom)]
                | string2BaseBy(Int, String, Int)   [function, total, symbol(string2BaseBy)]   // the sign (0 none, 1 +, -1 -), the rest, the radix
  syntax Bool ::= radixIn(Int)              [function, total, symbol(radixIn)]
                | hasSign(String)           [function, total, symbol(hasSign)]
                | allRadix(String, Int)     [function, total, symbol(allRadix)]
  syntax Int ::= digitOf(String)            [function, total, symbol(digitOf)]       // one character's digit value, either case; -1 where none
               | radixSign(String)          [function, total, symbol(radixSign)]     // a sign character's: -1 at -, 1 else
  rule string2IntDom(ListItem(hStr(S))) => string2IntBy(intLit(S))
  rule string2IntDom(_) => h2In [owise]
  rule string2IntBy(intVal(I)) => h2Val(I)
  rule [t466-string2int-off-syntax-no-value]: string2IntBy(noIntLit) => h2None
  rule int2StringDom(_) => h2In
  rule h2Value(h2In, "STRING.int2string", ListItem(hInt(I))) => hStr(Int2String(I))
  rule radixIn(N) => N >=Int 2 andBool N <=Int 36
  rule [t466-base2string-radix-no-value]: base2StringDom(ListItem(hInt(_)) ListItem(hInt(N))) => h2None requires notBool radixIn(N)
  rule base2StringDom(_) => h2In [owise]
  // (kdhostrev, a8's ruling of 2026-11-28, route (c): the host's Base2String is on kink-native's
  // implementation-chosen lists (K_RUST_IMPLEMENTATION_CHOSEN_HOOKS), so until kink honours the
  // decided row the numeral at I >= 0 and a radix in 2 to 36 answers KK-WAVE0-S2-HOST-CHOSEN-WAIT
  // instead of the host's value in the decided case. The radix guard above still gives no value, and
  // the sign rule still writes "-" before the numeral of -I: a ticket there stops the whole answer
  // (encodeH), so the application answers the ticket, never a string of "-" alone. The branch
  // kdhostdec restores the host call, b2sCase and the rule t466-base2string-lowercase.)
  syntax HVal ::= b2sSigned(HVal) [function, total, symbol(b2sSigned)]   // "-" before the numeral of -I, a ticket kept whole
  rule h2Value(h2In, "STRING.base2string", ListItem(hInt(I)) ListItem(hInt(_))) => hTicket(ticketHostChosenWait()) requires I >=Int 0
  rule [t466-base2string-negative-signed]: h2Value(h2In, "STRING.base2string", ListItem(hInt(I)) ListItem(hInt(N))) => b2sSigned(h2Value(h2In, "STRING.base2string", ListItem(hInt(0 -Int I)) ListItem(hInt(N)))) requires I <Int 0
  rule b2sSigned(hStr(S)) => hStr("-" +String S)
  rule b2sSigned(H) => H [owise]
  rule [t173-string2base-radix-no-value]: string2BaseDom(ListItem(hStr(_)) ListItem(hInt(N))) => h2None requires notBool radixIn(N)
  rule string2BaseDom(ListItem(hStr(S)) ListItem(hInt(N))) => string2BaseBy(radixSign(substrString(S, 0, 1)), suffixFrom(S, 1), N) requires radixIn(N) andBool hasSign(S)
  rule string2BaseDom(ListItem(hStr(S)) ListItem(hInt(N))) => string2BaseBy(0, S, N) requires radixIn(N) andBool notBool hasSign(S)
  rule string2BaseDom(_) => h2In [owise]
  rule [t466-string2base-empty-no-value]: string2BaseBy(_, D, _) => h2None requires D ==String ""
  rule [t466-string2base-off-digits-no-value]: string2BaseBy(_, D, N) => h2None requires D =/=String "" andBool notBool allRadix(D, N)
  rule string2BaseBy(G, D, N) => h2Val(String2Base(D, N)) requires G ==Int 0 andBool D =/=String "" andBool allRadix(D, N)
  rule [t173-string2base-sign-signed]: string2BaseBy(G, D, N) => h2Val(G *Int String2Base(D, N)) requires G =/=Int 0 andBool D =/=String "" andBool allRadix(D, N)
  rule hasSign(S) => false requires S ==String ""
  rule hasSign(S) => substrString(S, 0, 1) ==String "+" orBool substrString(S, 0, 1) ==String "-" requires S =/=String ""
  rule radixSign(C) => -1 requires C ==String "-"
  rule radixSign(_) => 1 [owise]
  rule allRadix(D, _) => true requires D ==String ""
  rule allRadix(D, N) => digitOf(substrString(D, 0, 1)) >=Int 0 andBool digitOf(substrString(D, 0, 1)) <Int N
                         andBool allRadix(suffixFrom(D, 1), N)
    requires D =/=String ""
  rule digitOf(C) => maxInt(findString("0123456789abcdefghijklmnopqrstuvwxyz", C, 0), findString("0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ", C, 0))

  // The tickets of the STRING points (native/TICKETS.toml).
  syntax String ::= ticketChrOrd()         [function, total, symbol(ticketChrOrd)]          // t174's point, under its rest
                  | ticketReplaceNeg()     [function, total, symbol(ticketReplaceNeg)]      // t175's point, under its rest
                  | ticketStrUnnamed()     [function, total, symbol(ticketStrUnnamed)]      // a value no sentence names, under some-value
  // KK-WAVE0-S2-STR-SURROGATE is retired (KDDEFCITE): chrChar at a surrogate's number is computed
  // under its decided default rest ([t712-chrchar-surrogate-rest]).
  rule ticketChrOrd()         => "KK-WAVE0-S2-CHR-ORD"
  rule ticketReplaceNeg()     => "KK-WAVE0-S2-REPLACE-NEG"
  rule ticketStrUnnamed()     => "KK-WAVE0-S2-STR-UNNAMED"

  // ---------------------------------------------------------------- BYTESSLICE: BYTES values and hooks
  //
  // native/HOOK-PLAN.md section 6.2, slice BYTESSLICE, increment 2. A sort declared with the sort
  // hook BYTES.Bytes (domainSort) is Bytes's domain: its values are the finite sequences of bytes,
  // the integers 0 to 255, different sequences different elements (kk:t405-hook-attribute [ruling]
  // D, reason (12)). kore.k imports BYTES (k-rust-a8, 2026-11-28): where K's text states a hook's
  // value, the value is the host's BYTES hook, applied inside one application (HOOK-PLAN section 1,
  // rule 5): the arguments read into host Bytes (hBytes), the host hook applied, the result written
  // back. Each call sits behind its domain (rule 2), and every point a catalogue entry rules is a
  // rule of kore.k's own, citing its entry and registry row, decided before any host call. No
  // function of the family is computed in K: no catalogue entry shows a convention dispute inside
  // a value kore.k computes (t461's, Bytes2String's map, is a ticket at every argument, below;
  // kk:t177-bytes-valid-index is settled, one reading, and only guards the calls).
  //
  // The carrier. Between steps a value stands in the term as a \dv of its sort spelled as strDv
  // spells the string of one character per byte, the code point b for the byte b (dvLitBytes), an
  // internal form only kore.k's writer builds. It becomes host Bytes in one application only
  // (litArg: textBytes, by Int2Bytes(1, b, LE) at each byte, kk:t180-int2bytes-length, and +Bytes)
  // and a carrier again in encodeH (bytesText, by lengthBytes and the lookup at each valid index,
  // t177). It never goes through the host's String2Bytes or Bytes2String, whose map is
  // kk:t461-bytes-string-char-map's open point.
  //
  // What is not read, and why.
  //   - A \dv of a Bytes sort written in a text: K's text states no value of a Bytes literal (t405
  //     D, reason (12): "K's text states no value of a Bytes literal"; [ruling.kore] (3) gives no
  //     sentence at BYTES.Bytes). So dvRead stays false at a Bytes sort, and such a \dv answers
  //     KK-WAVE0-S2-DV at the gate, as before. A Bytes value reaches a term only from an operation
  //     (.Bytes, Int2Bytes, and the operations over those).
  //   - A Bytes value in an end: no written form of a Bytes value is given (gap G10, a design item
  //     of D1's kind). The carrier (above) is kore.k's own form between steps (the gate refuses
  //     every written one), read back by litOf. Where an end would hold one, the end is not
  //     written: canonP stops at it with KK-WAVE0-S2-BYTES-END.
  //   - Endianness and Signedness carry no sort hook (domains.md:2038-2054). K's text declares LE,
  //     BE, Signed and Unsigned with the attributes symbol(littleEndianBytes), symbol(bigEndianBytes),
  //     symbol(signedBytes), symbol(unsignedBytes), which a KORE declaration writes as the attribute
  //     symbol'Kywd'{}("..."), and kompile writes the symbol's id from the same argument
  //     (LbllittleEndianBytes). kore.k reads such an argument by both marks, the attribute (kwOf) and
  //     the id (idKw), and accepts any sort without parameters at those two places of the signature
  //     (domainSort's BYTES.Endianness and BYTES.Signedness rows). Which mark carries the hook
  //     convention is kk:t790-hook-constant-recognition's point, decided rest: a symbol both of whose
  //     marks name one constant is that constant; where they part the application has no stated
  //     value, a residual ([t790-marks-part-rest], constMark). Any other argument at those places (a
  //     foreign constructor, neither mark naming a constant: kk:t357-endianness-extended and
  //     kk:t495-bytes-foreign-enum-value, t495 decided described) answers KK-WAVE0-S2-BYTES-ENUM.
  //
  // The hooks (domains.md:2030-2216), each guarded by the domain K's text and its entries state,
  // the host's hook applied inside it: empty, length, concat and reverse, total; substr (#Bottom
  // off 0 <= start <= end <= length, 2136-2139); get and update (#False off a valid index, t177:
  // 0 <= i < length; update also off a value in 0..255, 2101-2105); replaceAt (t178, t447, t448
  // kore.k's own); int2bytes (t180: the length low-order bytes of the integer in two's complement,
  // in the order given; a negative length is one Bytes no sentence names, a ticket); bytes2int
  // (2059-2063: two's complement or unsigned, in the order given; .Bytes is t445's point, kore.k's
  // own). Where no host value is applied: memset, whose points (t449 settled, t179, t447, t450,
  // t459, t460, t478) are kore.k's own and whose value inside them is the host's BYTES.memset,
  // which krust, kore.k's host, does not evaluate (KK-WAVE0-S2-BYTES-HOST-UNEVALUATED-MEMSET);
  // bytes2hex (kk:t477-bytes2hex-letter-case, settled), whose value at a Bytes with no
  // hexadecimal letter digit is the host's BYTES.bytes2hex, which krust does not evaluate either
  // (KK-WAVE0-S2-BYTES-HOST-UNEVALUATED-BYTES2HEX), and at one holding a letter digit is one String
  // no sentence names (KK-WAVE0-S2-STR-UNNAMED). padLeft and padRight (no value at a negative
  // length or a value off 0..255, t181's settled part; elsewhere t181's decided fewest, the host's)
  // and bytes2string and string2bytes (t461's decided latin1, the host's at code points at most
  // 255) are host calls inside kore.k's own guards. The six MInt variants that take an MInt
  // argument (getMInt, updateMInt, substrMInt, replaceAtMInt, padLeftMInt, padRightMInt) are read
  // below (KDBYTES5): each MInt argument by the integer kk:t538-bytes-mint-signedness's decided
  // default names, then the Int variant's points, the host's MInt hook inside them (KDMINTHOOKS).
  // lengthMInt, whose MInt is its result, is not read: no argument carries the result's width, and
  // which width a KORE sort writes is not ruled (t454 (6)).
  syntax HVal ::= hBytes(Bytes) [symbol(hBytes)]    // a host Bytes, inside one application only
                | hEnum(String) [symbol(hEnum)]     // an Endianness or Signedness constructor, by its keyword, both marks naming it (constMark)
  syntax DvLit ::= dvLitBytes(String) [symbol(dvLitBytes)]   // the carrier's text, one character per byte
  syntax HDom ::= h2Bytes(Bytes) [symbol(h2Bytes)]   // a value a rule of kore.k's own states (t178's description)
                | "h2Dest"       [symbol(h2Dest)]    // the value is dest, the first argument, as it is (t478 (2))
  rule litArg(dvLitBytes(T), hargs(L)) => hargs(ListItem(hBytes(textBytes(T, 0))) L)
  rule encodeH(R:KoreSort, hBytes(B)) => vals(ListItem(strDv(R, bytesText(B, 0))))
  rule dvValue(dvLitBytes(T), S:KoreSort, _) => vals(ListItem(strDv(S, T)))
  rule litWhy(dvLitBytes(_)) => noWhy
  rule h2Value(h2Bytes(B), _, _) => hBytes(B)
  rule h2Value(h2Dest, _, ListItem(hBytes(D)) _) => hBytes(D)
  // The carrier's text into host Bytes, and back: each character's code point (at most 255, bytesLit)
  // the one byte Int2Bytes(1, b, LE) gives; each byte at a valid index the character of its value.
  syntax Bytes ::= textBytes(String, Int) [function, total, symbol(textBytes)]   // the text, the index
  syntax String ::= bytesText(Bytes, Int) [function, total, symbol(bytesText)]   // the Bytes, the index
  rule textBytes(T, I) => .Bytes requires I >=Int lengthString(T)
  rule textBytes(T, I) => Int2Bytes(1, ordChar(substrString(T, I, I +Int 1)), LE) +Bytes textBytes(T, I +Int 1)
    requires I <Int lengthString(T)
  rule bytesText(B, I) => "" requires I >=Int lengthBytes(B)
  rule bytesText(B:Bytes, I) => chrChar(B[I]) +String bytesText(B, I +Int 1) requires 0 <=Int I andBool I <Int lengthBytes(B)
  rule bytesText(_, I) => "" requires I <Int 0

  // The carrier read back (litOf): the decoded string, each character a byte. dvRead is not
  // widened, so no \dv a text writes at a Bytes sort reaches this rule. A sort is one domain's by its
  // one sort hook, and a token sort carries none (tokenSort), so a Bytes sort is neither STRING.String's
  // nor a token sort; the last two conjuncts state that, making this equation, STRSLICE's litOf and
  // t440-distinct-elements apart by complementary literals.
  rule litOf(At, S:KoreSort, L:KoreString) => bytesLit(decodeLit(unquote(kstring(L))))
    requires domainSort(At, S, "BYTES.Bytes") andBool notBool domainSort(At, S, "STRING.String")
             andBool notBool tokenSort(At, S) [priority(40)]
  syntax DvLit ::= bytesLit(DecLit) [function, total, symbol(bytesLit)]
  rule bytesLit(decOk(T)) => dvLitBytes(T) requires allBytes(T, 0)
  rule bytesLit(_) => dvLitNone [owise]
  syntax Bool ::= allBytes(String, Int) [function, total, symbol(allBytes)]
  rule allBytes(T, I) => true requires I >=Int lengthString(T)
  rule allBytes(T, I) => ordChar(substrString(T, I, I +Int 1)) <=Int 255 andBool allBytes(T, I +Int 1)
    requires I <Int lengthString(T)

  // No end holds a Bytes value (G10).
  rule canonP(_, At, \dv { S:KoreSort } ( _:KoreString )) => canonStop(ticketBytesEnd())
    requires domainSort(At, S, "BYTES.Bytes")

  // Endianness and Signedness arguments, by their two marks (kk:t790-hook-constant-recognition):
  // the constant the symbol's symbol'Kywd' names (kwOf) and the one its id names (idKw), each one of
  // the four or "" for none. A constant symbol either of whose marks names one of the four is read
  // here (constMark); one neither of whose marks names one is t495's and t357's foreign value, left to
  // argOf's owise (hargsNoDv, KK-WAVE0-S2-BYTES-ENUM), as t790 (10) leaves it.
  rule domainSort(_, `kore'Sort'App`(_:KoreId, .KoreSorts), D) => true
    requires D ==String "BYTES.Endianness" orBool D ==String "BYTES.Signedness" [priority(40)]
  rule argOf(At, `kore'App`(F:KoreSymbolId, .KoreSorts, .KorePatterns), A) => enumArg(constMark(kwOf(At, F), idKw(symString(F))), A)
    requires isEnumKw(kwOf(At, F)) orBool isEnumKw(idKw(symString(F))) [priority(40)]
  syntax HArgs ::= enumArg(HVal, HArgs) [function, total, symbol(enumArg)]
  rule enumArg(V:HVal, hargs(L)) => hargs(ListItem(V) L)
  rule enumArg(_, A) => A [owise]
  // constMark(K, N): K the constant symbol'Kywd' names, N the one the id names, one of them at least
  // one of the four. The marks agree where both name one constant, K and N the same keyword (the id
  // being Lbl followed by the symbol(_) argument that symbol'Kywd' holds, as kompile writes both from
  // that one argument, t790 (2)): that constant, hEnum(K), every reading's value (t790 (4)). Where
  // they part (two constants exchanged, or one mark renamed so that it names none) the registry's
  // decided default is rest (kcore/open-points.toml hook-constant-recognition): the text states the
  // convention at a constant only where both marks name it, so the hook's application at such an
  // argument has no stated value, a residual (hEnumParted, then hRest at the two hooks below).
  // Alternatives: by-kywd, t790-by-kywd-taken (the constant symbol'Kywd' names, K); by-id,
  // t790-by-id-taken (the one the id names, N). At a mark that names none either gives hEnum(""),
  // which the hooks answer KK-WAVE0-S2-BYTES-ENUM, t495's point, as each reading says.
  syntax HVal ::= constMark(String, String) [function, total, symbol(constMark)]   // symbol'Kywd''s constant, the id's
                | "hEnumParted" [symbol(hEnumParted)]                          // a constant symbol whose two marks part
  rule constMark(K, N) => hEnum(K) requires K ==String N
  rule [t790-marks-part-rest]: constMark(K, N) => hEnumParted requires K =/=String N
  // The constant a symbol's id names: the keyword whose id kompile writes, Lbl followed by the
  // symbol(_) argument (user_manual.md:341-344), or "" where the id is none of the four.
  syntax String ::= idKw(String) [function, total, symbol(idKw)]
  rule idKw(S) => "littleEndianBytes" requires S ==String "LbllittleEndianBytes"
  rule idKw(S) => "bigEndianBytes" requires S ==String "LblbigEndianBytes"
  rule idKw(S) => "signedBytes" requires S ==String "LblsignedBytes"
  rule idKw(S) => "unsignedBytes" requires S ==String "LblunsignedBytes"
  rule idKw(S) => "" requires notBool (S ==String "LbllittleEndianBytes" orBool S ==String "LblbigEndianBytes"
                                       orBool S ==String "LblsignedBytes" orBool S ==String "LblunsignedBytes")
  syntax String ::= kwOf(Map, KoreSymbolId) [function, total, symbol(kwOf)]
                  | kwCand(List)            [function, total, symbol(kwCand)]
  rule kwOf(At, F:KoreSymbolId) => kwCand({At:Map [ F ]}:>List) requires F in_keys(At)
  rule kwOf(At, F:KoreSymbolId) => "" requires notBool F in_keys(At)
  rule kwCand(.List) => ""
  rule kwCand(ListItem(`kore'App`(N:KoreSymbolId, .KoreSorts, `kore'Patterns`(S:KoreString, .KorePatterns))) _) => unquote(kstring(S))
    requires N ==K #token("symbol'Kywd'", "KoreId")
  rule kwCand(ListItem(_) L) => kwCand(L) [owise]
  syntax Bool ::= isEnumKw(String) [function, total, symbol(isEnumKw)]
                | isEndian(String) [function, total, symbol(isEndian)]
                | isSign(String)   [function, total, symbol(isSign)]
  rule isEnumKw(K) => isEndian(K) orBool isSign(K)
  rule isEndian(K) => K ==String "littleEndianBytes" orBool K ==String "bigEndianBytes"
  rule isSign(K) => K ==String "signedBytes" orBool K ==String "unsignedBytes"
  // An argument of int2bytes or bytes2int that is no literal and no such constructor: t357's and
  // t495's foreign value, or a value no sentence names.
  rule hookBy(true, H, _, hargsNoDv) => evStop(unsupported(ticketBytesEnum()))
    requires H ==String "BYTES.int2bytes" orBool H ==String "BYTES.bytes2int" [priority(40)]

  // BYTESSLICE: the BYTES rows of the table (domains.md:2030-2216).
  rule hookSig("BYTES.empty")    => hsig(.List, "BYTES.Bytes")
  rule hookSig("BYTES.length")   => hsig(ListItem("BYTES.Bytes"), "INT.Int")
  rule hookSig("BYTES.concat")   => hsig(ListItem("BYTES.Bytes") ListItem("BYTES.Bytes"), "BYTES.Bytes")
  rule hookSig("BYTES.reverse")  => hsig(ListItem("BYTES.Bytes"), "BYTES.Bytes")
  rule hookSig("BYTES.substr")   => hsig(ListItem("BYTES.Bytes") ListItem("INT.Int") ListItem("INT.Int"), "BYTES.Bytes")
  rule hookSig("BYTES.get")      => hsig(ListItem("BYTES.Bytes") ListItem("INT.Int"), "INT.Int")
  rule hookSig("BYTES.update")   => hsig(ListItem("BYTES.Bytes") ListItem("INT.Int") ListItem("INT.Int"), "BYTES.Bytes")
  rule hookSig("BYTES.replaceAt") => hsig(ListItem("BYTES.Bytes") ListItem("INT.Int") ListItem("BYTES.Bytes"), "BYTES.Bytes")
  rule hookSig("BYTES.memset")   => hsig(ListItem("BYTES.Bytes") ListItem("INT.Int") ListItem("INT.Int") ListItem("INT.Int"), "BYTES.Bytes")
  rule hookSig("BYTES.padLeft")  => hsig(ListItem("BYTES.Bytes") ListItem("INT.Int") ListItem("INT.Int"), "BYTES.Bytes")
  rule hookSig("BYTES.padRight") => hsig(ListItem("BYTES.Bytes") ListItem("INT.Int") ListItem("INT.Int"), "BYTES.Bytes")
  rule hookSig("BYTES.bytes2string") => hsig(ListItem("BYTES.Bytes"), "STRING.String")
  rule hookSig("BYTES.string2bytes") => hsig(ListItem("STRING.String"), "BYTES.Bytes")
  rule hookSig("BYTES.bytes2hex") => hsig(ListItem("BYTES.Bytes"), "STRING.String")
  rule hookSig("BYTES.int2bytes") => hsig(ListItem("INT.Int") ListItem("INT.Int") ListItem("BYTES.Endianness"), "BYTES.Bytes")
  rule hookSig("BYTES.bytes2int") => hsig(ListItem("BYTES.Bytes") ListItem("BYTES.Endianness") ListItem("BYTES.Signedness"), "INT.Int")
  rule hookValue("BYTES.empty", .List) => hBytes(.Bytes)
  rule hookValue("BYTES.length", ListItem(hBytes(X))) => hInt(lengthBytes(X)::Int)
  rule hookValue("BYTES.concat", ListItem(hBytes(X)) ListItem(hBytes(Y))) => hBytes(X +Bytes Y)
  rule hookValue("BYTES.reverse", ListItem(hBytes(X))) => hBytes(reverseBytes(X))
  rule hookValue("BYTES.substr", L)    => h2Value(bSubstrDom(L), "BYTES.substr", L)
  rule hookValue("BYTES.get", L)       => h2Value(bGetDom(L), "BYTES.get", L)
  rule hookValue("BYTES.update", L)    => h2Value(bUpdateDom(L), "BYTES.update", L)
  rule hookValue("BYTES.replaceAt", L) => h2Value(replaceAtDom(L), "BYTES.replaceAt", L)
  rule hookValue("BYTES.memset", L)    => h2Value(memsetDom(L), "BYTES.memset", L)
  rule hookValue("BYTES.padLeft", L)   => h2Value(padDom(L), "BYTES.padLeft", L)
  rule hookValue("BYTES.padRight", L)  => h2Value(padDom(L), "BYTES.padRight", L)
  // kk:t461-bytes-string-char-map, decided default latin1 (bytes-string-char-map): a byte b is the
  // code point b. Bytes2String is then the host's at every Bytes, each byte at most 255; String2Bytes
  // the host's at a string each of whose code points is at most 255 (allBytes). Above 255 latin1
  // names no Bytes, and the function is total: one Bytes no sentence names (KK-WAVE0-S2-BYTES-UNNAMED).
  rule [t461-bytes2string-latin1]: hookValue("BYTES.bytes2string", ListItem(hBytes(B))) => hStr(Bytes2String(B))
  rule [t461-string2bytes-latin1]: hookValue("BYTES.string2bytes", ListItem(hStr(T))) => hBytes(String2Bytes(T))
    requires allBytes(T, 0)
  rule hookValue("BYTES.string2bytes", ListItem(hStr(T))) => hTicket(ticketBytesUnnamed())
    requires notBool allBytes(T, 0)
  // Bytes2Hex (kk:t477-bytes2hex-letter-case, settled; domains.md:2091, 2095), total: each byte in
  // order as two hexadecimal digits, the more significant first. At a Bytes none of whose bytes
  // writes a digit a to f (both digits of every byte 0 to 9, .Bytes included) that is the value,
  // the host's BYTES.bytes2hex, which krust, kore.k's host, does not evaluate: the hook's host
  // ticket, never the value computed in K. At a Bytes holding such a digit the value is one String
  // no sentence names (t477 (4): no sentence names the letter case), which kore.k does not carry.
  rule hookValue("BYTES.bytes2hex", ListItem(hBytes(B))) => hTicket(ticketStrUnnamed())
    requires hexLetter(B, 0)
  rule hookValue("BYTES.bytes2hex", ListItem(hBytes(B))) => hTicket(ticketBytes2HexHost())
    requires notBool hexLetter(B, 0)
  // Some byte at index I or after writes a hexadecimal digit of 10 or more, a letter.
  syntax Bool ::= hexLetter(Bytes, Int) [function, total, symbol(hexLetter)]   // the Bytes, the index
  rule hexLetter(B, I) => false requires I >=Int lengthBytes(B)
  rule hexLetter(B:Bytes, I) => (B[I] /Int 16 >=Int 10 orBool B[I] %Int 16 >=Int 10) orBool hexLetter(B, I +Int 1)
    requires 0 <=Int I andBool I <Int lengthBytes(B)
  rule hexLetter(_, I) => false requires I <Int 0
  // Int2Bytes (kk:t180-int2bytes-length, settled): at a length N >= 0 the N low-order bytes of I in
  // two's complement, least significant first under LE, most significant first under BE, the
  // host's int2bytes; at N < 0 one Bytes no sentence names (the function is total), tested before
  // any call.
  rule hookValue("BYTES.int2bytes", ListItem(hInt(N)) ListItem(hInt(I)) ListItem(hEnum(E))) => hBytes(Int2Bytes(N, I, endOf(E)))
    requires N >=Int 0 andBool isEndian(E)
  rule hookValue("BYTES.int2bytes", ListItem(hInt(N)) ListItem(hInt(_)) ListItem(hEnum(E))) => hTicket(ticketBytesUnnamed())
    requires N <Int 0 andBool isEndian(E)
  rule hookValue("BYTES.int2bytes", ListItem(hInt(_)) ListItem(hInt(_)) ListItem(hEnum(E))) => hTicket(ticketBytesEnum())
    requires notBool isEndian(E)
  rule hookValue("BYTES.bytes2int", ListItem(hBytes(B)) ListItem(hEnum(E)) ListItem(hEnum(G))) => b2iVal(B, E, G)
  // An order or signedness argument whose two marks part ([t790-marks-part-rest]): no constant is
  // recognised there, so the application has no stated value whatever the other arguments are (a
  // negative length, .Bytes, a constant of the other sort): hRest, the residual. An argument neither
  // of whose marks names a constant answers KK-WAVE0-S2-BYTES-ENUM first (argsOf, hargsNoDv).
  rule hookValue("BYTES.int2bytes", ListItem(hInt(_)) ListItem(hInt(_)) ListItem(hEnumParted)) => hRest
  rule hookValue("BYTES.bytes2int", ListItem(hBytes(_)) ListItem(hEnumParted) ListItem(_)) => hRest
  rule hookValue("BYTES.bytes2int", ListItem(hBytes(_)) ListItem(hEnum(_)) ListItem(hEnumParted)) => hRest
  syntax HVal ::= b2iVal(Bytes, String, String) [function, total, symbol(b2iVal)]
  rule b2iVal(_, E, G) => hTicket(ticketBytesEnum()) requires notBool (isEndian(E) andBool isSign(G))
  // kk:t445-bytes2int-empty, decided default zero (kcore/open-points.toml bytes-to-int-empty;
  // native/DEFAULTS.toml): Bytes2Int(.Bytes, E, S) = 0 at every order and signedness, never the
  // host's answer there.
  rule [t445-bytes2int-zero]: b2iVal(B, E, G) => hInt(0) requires lengthBytes(B) ==Int 0 andBool isEndian(E) andBool isSign(G)
  rule b2iVal(B, E, G) => hInt(Bytes2Int(B, endOf(E), signOf(G)))
    requires lengthBytes(B) >Int 0 andBool isEndian(E) andBool isSign(G)
  // K's constructors of the two sorts (domains.md:2044, 2054), by the keyword both marks name
  // (kk:t790-hook-constant-recognition, constMark); each applied only behind isEndian or isSign. The
  // identification of LE, BE, Signed and Unsigned (G16) is t790's point, decided rest
  // ([t790-marks-part-rest]); a value neither of whose marks names one is t495's and t357's, still
  // KK-WAVE0-S2-BYTES-ENUM.
  syntax Endianness ::= endOf(String) [function, symbol(endOf)]
  syntax Signedness ::= signOf(String) [function, symbol(signOf)]
  rule endOf(E) => LE requires E ==String "littleEndianBytes"
  rule endOf(E) => BE requires E ==String "bigEndianBytes"
  rule signOf(G) => Signed requires G ==String "signedBytes"
  rule signOf(G) => Unsigned requires G ==String "unsignedBytes"

  // The domains (t177: a valid index of a Bytes of length L is 0 <= i < L).
  syntax HDom ::= bSubstrDom(List)   [function, total, symbol(bSubstrDom)]
                | bGetDom(List)      [function, total, symbol(bGetDom)]
                | bUpdateDom(List)   [function, total, symbol(bUpdateDom)]
                | replaceAtDom(List) [function, total, symbol(replaceAtDom)]
                | memsetDom(List)    [function, total, symbol(memsetDom)]
                | padDom(List)       [function, total, symbol(padDom)]
                | replAtDom(Int, Int, Int, Bytes, Bytes) [function, total, symbol(replAtDom)]   // L, index, N, dest, src
                | msDom(Int, Int, Int, Int)              [function, total, symbol(msDom)]       // L, index, count, v
  rule bSubstrDom(ListItem(hBytes(S)) ListItem(hInt(B)) ListItem(hInt(E))) => h2In
    requires 0 <=Int B andBool B <=Int E andBool E <=Int lengthBytes(S)
  rule bSubstrDom(ListItem(hBytes(S)) ListItem(hInt(B)) ListItem(hInt(E))) => h2None
    requires B <Int 0 orBool E <Int B orBool lengthBytes(S) <Int E
  rule bGetDom(ListItem(hBytes(S)) ListItem(hInt(I))) => h2In requires 0 <=Int I andBool I <Int lengthBytes(S)
  rule bGetDom(ListItem(hBytes(S)) ListItem(hInt(I))) => h2None requires I <Int 0 orBool I >=Int lengthBytes(S)
  rule bUpdateDom(ListItem(hBytes(S)) ListItem(hInt(I)) ListItem(hInt(V))) => h2In
    requires 0 <=Int I andBool I <Int lengthBytes(S) andBool 0 <=Int V andBool V <=Int 255
  rule bUpdateDom(ListItem(hBytes(S)) ListItem(hInt(I)) ListItem(hInt(V))) => h2None
    requires I <Int 0 orBool I >=Int lengthBytes(S) orBool V <Int 0 orBool V >Int 255
  rule replaceAtDom(ListItem(hBytes(D)) ListItem(hInt(I)) ListItem(hBytes(S))) => replAtDom(lengthBytes(D)::Int, I, lengthBytes(S)::Int, D, S)
  // replaceAt(dest, I, src), N the length of src, L of dest (2143-2149): the run inside dest, its
  // end I + N a valid index, is the description's value, the host's replaceAt; past the end, with
  // N >= 1, no value.
  rule replAtDom(L, I, N, _, _) => h2In requires 0 <=Int I andBool I +Int N <Int L
  // kk:t178-replaceat-end-bound, decided default description (replaceat-end-bound): at I + N = L
  // the value the description names, dest's first I bytes then src: the host's substr at
  // 0 <= 0 <= I <= L and its concat, never the host's replaceAt there.
  rule [t178-replaceat-end-bound]: replAtDom(L, I, N, D, S) => h2Bytes(substrBytes(D, 0, I) +Bytes S)
    requires 0 <=Int I andBool I +Int N ==Int L
  // Past the end, I + N > L, written as neither below L nor at it: the run inside dest's guard and
  // t178's then meet this one at a complementary literal each.
  rule replAtDom(L, I, N, _, _) => h2None
    requires 0 <=Int I andBool notBool I +Int N <Int L andBool notBool I +Int N ==Int L andBool N >Int 0
  // kk:t448-replaceat-empty-off-range, decided default rest (replaceat-empty-off-range): an empty src
  // at I < 0 or I > L. The #False sentence gives no value there (letter) and the description dest
  // (the vacuous replacement), and no outcome satisfies both, so the text states nothing: each
  // interpretation gives its own Bytes or none, and the application stays a residual of unknown
  // definedness (h2Rest, as [t494-below-zero-rest]). Alternatives: letter, t448-letter-taken (no
  // value); description, t448-description-taken (dest).
  rule [t448-replaceat-empty-rest]: replAtDom(L, I, N, _, _) => h2Rest requires N ==Int 0 andBool (I <Int 0 orBool I >Int L)
  // kk:t447-replaceat-memset-negative-start, decided default no-value (bytes-negative-start): I < 0
  // whose end I + N is a valid index.
  rule [t447-replaceat-negative-start]: replAtDom(L, I, N, _, _) => h2None
    requires I <Int 0 andBool N >Int 0 andBool 0 <=Int I +Int N andBool I +Int N <Int L
  rule replAtDom(L, I, N, _, _) => h2None
    requires I <Int 0 andBool N >Int 0 andBool (I +Int N <Int 0 orBool I +Int N >=Int L)
  rule memsetDom(ListItem(hBytes(D)) ListItem(hInt(I)) ListItem(hInt(C)) ListItem(hInt(V))) => msDom(lengthBytes(D)::Int, I, C, V)
  // memset(dest, I, count, v) (2158-2164): count bytes of Int2Bytes(1, v, _) from I. A run inside
  // dest at v in -128..127 is the description's value, its end at L included (kk:t449-memset-end-bound,
  // settled): the host's memset's, which kore.k does not apply (h2Value,
  // KK-WAVE0-S2-BYTES-HOST-UNEVALUATED-MEMSET).
  rule msDom(L, I, C, V) => h2In requires C >Int 0 andBool 0 <=Int I andBool I +Int C <=Int L andBool msByte(V)
  // kk:t450-memset-value-range, decided default letter (memset-value-range): v outside -128..127 at
  // a run the description names has no value.
  rule [t450-memset-value-letter]: msDom(L, I, C, V) => h2None
    requires C >Int 0 andBool 0 <=Int I andBool I +Int C <=Int L andBool notBool msByte(V)
  // t447, decided default no-value: I < 0 whose end I + C is a valid index.
  rule [t447-memset-negative-start]: msDom(L, I, C, _) => h2None
    requires C >Int 0 andBool I <Int 0 andBool 0 <=Int I +Int C andBool I +Int C <Int L
  // kk:t179-memset-bounds, decided default no-value (memset-bounds): a run that leaves dest.
  rule [t179-memset-bounds]: msDom(L, I, C, _) => h2None
    requires C >Int 0 andBool (I +Int C >Int L orBool (I <Int 0 andBool (I +Int C <Int 0 orBool I +Int C >=Int L)))
  // The empty run. Inside dest at v in range it is dest under every reading
  // (kk:t478-memset-empty-in-range (2)), kore.k's own rule, its value dest as it is.
  rule msDom(L, I, C, V) => h2Dest requires C ==Int 0 andBool 0 <=Int I andBool I <Int L andBool msByte(V)
  // kk:t478-memset-empty-in-range, decided default letter (memset-empty-value-range): inside dest at
  // v outside -128..127 the range sentence, read by its letter, leaves no value.
  rule [t478-memset-empty-value-letter]: msDom(L, I, C, V) => h2None
    requires C ==Int 0 andBool 0 <=Int I andBool I <Int L andBool notBool msByte(V)
  // kk:t459-memset-empty-off-range, decided policy valid-end-else-none (memset-empty-off-range), at v
  // in range (the entry's scope): at I = L the end I + 0 is at most the length and the pick is
  // description, dest as it is; at I < 0 or I > L the pick is no-value. The two are apart by I ==Int L
  // and its negation.
  rule [t459-memset-empty-end-description]: msDom(L, I, C, V) => h2Dest
    requires C ==Int 0 andBool I ==Int L andBool msByte(V)
  rule [t459-memset-empty-off-no-value]: msDom(L, I, C, V) => h2None
    requires C ==Int 0 andBool notBool I ==Int L andBool (I <Int 0 orBool I >Int L) andBool msByte(V)
  // Off dest (I < 0 or I >= L) with v outside -128..127: t459's and t450's questions together, which
  // no entry rules (HOOK-PLAN.md 6.2 (b), gap G10; t459 (6) and t478 (5) each leave it): the ticket.
  rule msDom(L, I, C, V) => h2Open(ticketMemsetEmptyOff())
    requires C ==Int 0 andBool (I <Int 0 orBool I >=Int L) andBool notBool msByte(V)
  // kk:t460-memset-negative-count, decided default no-value (memset-negative-count): at every index and v.
  rule [t460-memset-negative-count]: msDom(_, _, C, _) => h2None requires C <Int 0
  syntax Bool ::= msByte(Int) [function, total, symbol(msByte)]
  rule msByte(V) => -128 <=Int V andBool V <=Int 127
  // padLeft and padRight (2172-2177): no value at a negative length or a value off 0..255 (the
  // #False sentence, kk:t181-pad-at-least's settled part). Elsewhere how many bytes are added is
  // t181's point, decided default fewest (bytes-pad-added-length): the fewest that reach the length,
  // none where the input already has it, a result of max(length, the input's length) bytes, the
  // host's padLeftBytes and padRightBytes (h2Value, below).
  rule padDom(ListItem(hBytes(_)) ListItem(hInt(N)) ListItem(hInt(V))) => h2None
    requires N <Int 0 orBool V <Int 0 orBool V >Int 255
  rule [t181-pad-fewest]: padDom(ListItem(hBytes(_)) ListItem(hInt(N)) ListItem(hInt(V))) => h2In
    requires N >=Int 0 andBool V >=Int 0 andBool V <=Int 255

  // The values inside the domains: the host's hook at h2In alone. memset's value there is the
  // host's BYTES.memset (2158-2164), which krust, kore.k's host, does not evaluate (its run halts at
  // the application), so kore.k answers that hook's ticket instead of applying it.
  rule h2Value(h2In, "BYTES.substr", ListItem(hBytes(S)) ListItem(hInt(B)) ListItem(hInt(E))) => hBytes(substrBytes(S, B:Int, E:Int))
  rule h2Value(h2In, "BYTES.get", ListItem(hBytes(S:Bytes)) ListItem(hInt(I))) => hInt(S[I:Int])
  rule h2Value(h2In, "BYTES.update", ListItem(hBytes(S:Bytes)) ListItem(hInt(I)) ListItem(hInt(V))) => hBytes(S[I:Int <- V:Int])
  rule h2Value(h2In, "BYTES.replaceAt", ListItem(hBytes(D)) ListItem(hInt(I)) ListItem(hBytes(S))) => hBytes(replaceAtBytes(D, I:Int, S))
  rule h2Value(h2In, "BYTES.memset", _) => hTicket(ticketMemsetHost())
  rule h2Value(h2In, "BYTES.padLeft", ListItem(hBytes(B)) ListItem(hInt(N)) ListItem(hInt(V))) => hBytes(padLeftBytes(B, N:Int, V:Int))
  rule h2Value(h2In, "BYTES.padRight", ListItem(hBytes(B)) ListItem(hInt(N)) ListItem(hInt(V))) => hBytes(padRightBytes(B, N:Int, V:Int))

  // KDBYTES5: the MInt variants (domains.md:2101-2186), {Width} over MInt{Width}, read at an
  // instance (t454): each place the library writes MInt{Width} a sort hooked MINT.MInt, all one sort
  // (msig). Each is "a variant of" its Int operation (2178), taking the same arguments in another
  // sort (kk:t538-bytes-mint-signedness (3)); the remark that only widths 64 and 256 are supported
  // states no value and no absence (t538 (1)), so the reading holds at every width. Two MInt
  // arguments of different widths (their literals' suffixes) are t427 (4)'s point (ticketMIntWidth).
  // Each MInt argument is read as one integer (mintArg, t538's decided default), and the Int
  // variant's points apply at it unchanged (t538 (3): t177, t520, t178, t181 and the memset-free
  // rest of BYTESSLICE's guards, each decided as at the Int arguments). Inside the Int variant's
  // domain (h2In) the value is the host's MInt hook at the MInt arguments (bMIntCall, below), never
  // the Int hook's value at the integer read; krust evaluates the six since e1's
  // krust-bytes-mint-hooks (main 7170951b0a), which retired their host tickets (KDMINTHOOKS).
  rule hookSig("BYTES.getMInt")       => msig(ListItem("BYTES.Bytes") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("BYTES.updateMInt")    => msig(ListItem("BYTES.Bytes") ListItem("MINT.MInt") ListItem("MINT.MInt"), "BYTES.Bytes")
  rule hookSig("BYTES.substrMInt")    => msig(ListItem("BYTES.Bytes") ListItem("MINT.MInt") ListItem("MINT.MInt"), "BYTES.Bytes")
  rule hookSig("BYTES.replaceAtMInt") => msig(ListItem("BYTES.Bytes") ListItem("MINT.MInt") ListItem("BYTES.Bytes"), "BYTES.Bytes")
  rule hookSig("BYTES.padLeftMInt")   => msig(ListItem("BYTES.Bytes") ListItem("MINT.MInt") ListItem("MINT.MInt"), "BYTES.Bytes")
  rule hookSig("BYTES.padRightMInt")  => msig(ListItem("BYTES.Bytes") ListItem("MINT.MInt") ListItem("MINT.MInt"), "BYTES.Bytes")
  rule hookValue("BYTES.getMInt", L)       => bMInt("BYTES.getMInt", L)
  rule hookValue("BYTES.updateMInt", L)    => bMInt("BYTES.updateMInt", L)
  rule hookValue("BYTES.substrMInt", L)    => bMInt("BYTES.substrMInt", L)
  rule hookValue("BYTES.replaceAtMInt", L) => bMInt("BYTES.replaceAtMInt", L)
  rule hookValue("BYTES.padLeftMInt", L)   => bMInt("BYTES.padLeftMInt", L)
  rule hookValue("BYTES.padRightMInt", L)  => bMInt("BYTES.padRightMInt", L)
  syntax HVal ::= bMInt(String, List)         [function, total, symbol(bMInt)]     // the MInt hook, its arguments
                | bMIntAt(String, HDom, List) [function, total, symbol(bMIntAt)]   // the MInt hook, the Int variant's domain, the arguments read
  syntax HDom ::= bIntDom(String, List)       [function, total, symbol(bIntDom)]   // the Int variant's domain
  syntax String ::= bIntOf(String)            [function, total, symbol(bIntOf)]    // the Int variant's hook
  syntax List ::= mintInts(List)              [function, total, symbol(mintInts)]
  syntax Set ::= mintWidths(List)             [function, total, symbol(mintWidths)]
  syntax Int ::= mintArg(Int, Int)            [function, total, symbol(mintArg)]   // the width, the unsigned reading
  rule bMInt(_, L) => hTicket(ticketMIntWidth()) requires size(mintWidths(L)) >Int 1
  rule bMInt(H, L) => bMIntAt(H, bIntDom(bIntOf(H), mintInts(L)), L) requires size(mintWidths(L)) <=Int 1
  rule bMIntAt(H, h2In, L) => bMIntCall(H, L)
  rule bMIntAt(H, D, L) => h2Value(D, bIntOf(H), mintInts(L)) [owise]
  rule mintWidths(.List) => .Set
  rule mintWidths(ListItem(hMInt(N, _)) L) => SetItem(N) |Set mintWidths(L)
  rule mintWidths(ListItem(_) L) => mintWidths(L) [owise]
  rule mintInts(.List) => .List
  rule mintInts(ListItem(hMInt(N, U)) L) => ListItem(hInt(mintArg(N, U))) mintInts(L)
  rule mintInts(ListItem(V) L) => ListItem(V) mintInts(L) [owise]
  // kk:t538-bytes-mint-signedness, decided default unsigned (bytes-mint-argument-signedness): each
  // MInt argument of the six is its unsigned value, MInt2Unsigned's (domains.md:2911-2915), which is
  // the held reading U itself (MINTSLICE's bridge). So a top-bit-1 index, bound, length or byte
  // value is a non-negative integer of 2^(N-1) or more, and the Int variant's points meet it there.
  rule [t538-bytes-mint-unsigned]: mintArg(_, U) => U
  rule bIntOf("BYTES.getMInt")       => "BYTES.get"
  rule bIntOf("BYTES.updateMInt")    => "BYTES.update"
  rule bIntOf("BYTES.substrMInt")    => "BYTES.substr"
  rule bIntOf("BYTES.replaceAtMInt") => "BYTES.replaceAt"
  rule bIntOf("BYTES.padLeftMInt")   => "BYTES.padLeft"
  rule bIntOf("BYTES.padRightMInt")  => "BYTES.padRight"
  rule bIntOf(_) => "" [owise]
  rule bIntDom("BYTES.get", L)       => bGetDom(L)
  rule bIntDom("BYTES.update", L)    => bUpdateDom(L)
  rule bIntDom("BYTES.substr", L)    => bSubstrDom(L)
  rule bIntDom("BYTES.replaceAt", L) => replaceAtDom(L)
  rule bIntDom("BYTES.padLeft", L)   => padDom(L)
  rule bIntDom("BYTES.padRight", L)  => padDom(L)
  rule bIntDom(_, _) => h2None [owise]
  // The host calls (KDMINTHOOKS), inside the Int variant's domain at the integers read: the host's
  // MInt hook at the held arguments, each MInt made a host MInt at its width by MINTSLICE's bridge
  // (Int2MInt(U) at a width kore.k writes as a sort, kept where MInt2Unsigned of it is U), its
  // result read back at once (getMInt's MInt by MInt2Unsigned into hMInt; a Bytes as it is). The
  // host reads each MInt argument as its unsigned value (t538's decided default, the reading
  // kore.k's guards were judged at), so the call and the guards read one integer. At a width
  // kore.k does not write as a sort, ticketMIntHostWidth.
  syntax HVal ::= bMIntCall(String, List) [function, total, symbol(bMIntCall)]   // the MInt hook, the held arguments
  rule bMIntCall("BYTES.getMInt", ListItem(hBytes(B)) ListItem(hMInt(8, I))) => hMInt(8, MInt2Unsigned(B[mi8(I)]))
    requires MInt2Unsigned(mi8(I)) ==Int I
  rule bMIntCall("BYTES.getMInt", ListItem(hBytes(B)) ListItem(hMInt(64, I))) => hMInt(64, MInt2Unsigned(B[mi64(I)]))
    requires MInt2Unsigned(mi64(I)) ==Int I
  rule bMIntCall("BYTES.getMInt", ListItem(hBytes(B)) ListItem(hMInt(256, I))) => hMInt(256, MInt2Unsigned(B[mi256(I)]))
    requires MInt2Unsigned(mi256(I)) ==Int I
  rule bMIntCall("BYTES.updateMInt", ListItem(hBytes(B)) ListItem(hMInt(8, I)) ListItem(hMInt(8, V))) => hBytes(B[mi8(I) <- mi8(V)])
    requires MInt2Unsigned(mi8(I)) ==Int I andBool MInt2Unsigned(mi8(V)) ==Int V
  rule bMIntCall("BYTES.updateMInt", ListItem(hBytes(B)) ListItem(hMInt(64, I)) ListItem(hMInt(64, V))) => hBytes(B[mi64(I) <- mi64(V)])
    requires MInt2Unsigned(mi64(I)) ==Int I andBool MInt2Unsigned(mi64(V)) ==Int V
  rule bMIntCall("BYTES.updateMInt", ListItem(hBytes(B)) ListItem(hMInt(256, I)) ListItem(hMInt(256, V))) => hBytes(B[mi256(I) <- mi256(V)])
    requires MInt2Unsigned(mi256(I)) ==Int I andBool MInt2Unsigned(mi256(V)) ==Int V
  rule bMIntCall("BYTES.substrMInt", ListItem(hBytes(B)) ListItem(hMInt(8, X)) ListItem(hMInt(8, Y))) => hBytes(substrBytes(B, mi8(X), mi8(Y)))
    requires MInt2Unsigned(mi8(X)) ==Int X andBool MInt2Unsigned(mi8(Y)) ==Int Y
  rule bMIntCall("BYTES.substrMInt", ListItem(hBytes(B)) ListItem(hMInt(64, X)) ListItem(hMInt(64, Y))) => hBytes(substrBytes(B, mi64(X), mi64(Y)))
    requires MInt2Unsigned(mi64(X)) ==Int X andBool MInt2Unsigned(mi64(Y)) ==Int Y
  rule bMIntCall("BYTES.substrMInt", ListItem(hBytes(B)) ListItem(hMInt(256, X)) ListItem(hMInt(256, Y))) => hBytes(substrBytes(B, mi256(X), mi256(Y)))
    requires MInt2Unsigned(mi256(X)) ==Int X andBool MInt2Unsigned(mi256(Y)) ==Int Y
  rule bMIntCall("BYTES.replaceAtMInt", ListItem(hBytes(D)) ListItem(hMInt(8, I)) ListItem(hBytes(S))) => hBytes(replaceAtBytes(D, mi8(I), S))
    requires MInt2Unsigned(mi8(I)) ==Int I
  rule bMIntCall("BYTES.replaceAtMInt", ListItem(hBytes(D)) ListItem(hMInt(64, I)) ListItem(hBytes(S))) => hBytes(replaceAtBytes(D, mi64(I), S))
    requires MInt2Unsigned(mi64(I)) ==Int I
  rule bMIntCall("BYTES.replaceAtMInt", ListItem(hBytes(D)) ListItem(hMInt(256, I)) ListItem(hBytes(S))) => hBytes(replaceAtBytes(D, mi256(I), S))
    requires MInt2Unsigned(mi256(I)) ==Int I
  rule bMIntCall("BYTES.padLeftMInt", ListItem(hBytes(B)) ListItem(hMInt(8, N)) ListItem(hMInt(8, V))) => hBytes(padLeftBytes(B, mi8(N), mi8(V)))
    requires MInt2Unsigned(mi8(N)) ==Int N andBool MInt2Unsigned(mi8(V)) ==Int V
  rule bMIntCall("BYTES.padLeftMInt", ListItem(hBytes(B)) ListItem(hMInt(64, N)) ListItem(hMInt(64, V))) => hBytes(padLeftBytes(B, mi64(N), mi64(V)))
    requires MInt2Unsigned(mi64(N)) ==Int N andBool MInt2Unsigned(mi64(V)) ==Int V
  rule bMIntCall("BYTES.padLeftMInt", ListItem(hBytes(B)) ListItem(hMInt(256, N)) ListItem(hMInt(256, V))) => hBytes(padLeftBytes(B, mi256(N), mi256(V)))
    requires MInt2Unsigned(mi256(N)) ==Int N andBool MInt2Unsigned(mi256(V)) ==Int V
  rule bMIntCall("BYTES.padRightMInt", ListItem(hBytes(B)) ListItem(hMInt(8, N)) ListItem(hMInt(8, V))) => hBytes(padRightBytes(B, mi8(N), mi8(V)))
    requires MInt2Unsigned(mi8(N)) ==Int N andBool MInt2Unsigned(mi8(V)) ==Int V
  rule bMIntCall("BYTES.padRightMInt", ListItem(hBytes(B)) ListItem(hMInt(64, N)) ListItem(hMInt(64, V))) => hBytes(padRightBytes(B, mi64(N), mi64(V)))
    requires MInt2Unsigned(mi64(N)) ==Int N andBool MInt2Unsigned(mi64(V)) ==Int V
  rule bMIntCall("BYTES.padRightMInt", ListItem(hBytes(B)) ListItem(hMInt(256, N)) ListItem(hMInt(256, V))) => hBytes(padRightBytes(B, mi256(N), mi256(V)))
    requires MInt2Unsigned(mi256(N)) ==Int N andBool MInt2Unsigned(mi256(V)) ==Int V
  rule bMIntCall(_, _) => hTicket(ticketMIntHostWidth()) [owise]

  // KDBYTES5: encodeBytes and decodeBytes (domains.md:2012-2016), function and neither total.
  //   - An encoding String none of "UTF-8", "UTF-16LE", "UTF-16BE", "UTF-32LE", "UTF-32BE" (codecName):
  //     no value, whatever the other argument (kk:t540-bytes-encoding-unlisted-name, settled).
  //   - encodeBytes at a listed name: the host's encodeBytes (kk:t539-bytes-encode-decode-wellformed,
  //     settled, at a String of scalar values). A String holding a surrogate code point,
  //     kk:t543-encodebytes-surrogate's scope (decided default rest), is no String kore.k holds: a
  //     surrogate escape in a literal is no escape of KORE's and is not read (decodeLit: decBad,
  //     ticketDv), chrChar at a surrogate's number is a residual, never a String value
  //     ([t712-chrchar-surrogate-rest]; t405 (12)'s point, which the registry row string-surrogate-code-points decides
  //     scalar-values-only: no String holds a surrogate), and the host's String holds scalar values
  //     only. So t543's point has no instance here and no rule (native/UNMUTATED.toml).
  //   - decodeBytes at a listed name (decDom): .Bytes is "" (t539), the host's. A length that is no
  //     whole number of the scheme's code units (cuSize) is kk:t542-decodebytes-partial-code-unit's
  //     point, decided default no-value (decodebytes-partial-code-unit). At whole code units, a
  //     sequence that is ill-formed in the encoding form is kk:t541-decodebytes-ill-formed's point,
  //     decided default no-value (decodebytes-ill-formed-input), and a well-formed one is t539's value,
  //     the host's decodeBytes. kore.k decides which, before any call, by a recogniser of the code
  //     units' values (decUnits), as digitsOnly guards String2Int: it decides the domain and computes no
  //     character. It is t539 (10)'s scan, from the rows t539 quotes whole: at UTF-32 a unit is
  //     well-formed where it is a scalar value (D90, t541 external_quote[3]); at UTF-16 (Table 3-5,
  //     t539 external_quote[21]) a unit outside D800..DFFF is one, and a unit of D800..DBFF followed by
  //     one of DC00..DFFF is a pair, and any other unit of D800..DFFF is ill-formed (u16Ok); at UTF-8
  //     the nine rows of Table 3-7 (t539 external_quote[9], [22]), the first byte naming the row
  //     (u8Ok, u8Row). Well-formed goes to the host's hook; every other B of whole code units is
  //     t541's point, no value by rule t541-decodebytes-ill-formed-no-value.
  // Code unit values are the host's Bytes2Int of each unit's bytes in the scheme's order, unsigned.
  rule hookSig("BYTES.decodeBytes") => hsig(ListItem("STRING.String") ListItem("BYTES.Bytes"), "STRING.String")
  rule hookSig("BYTES.encodeBytes") => hsig(ListItem("STRING.String") ListItem("STRING.String"), "BYTES.Bytes")
  rule hookValue("BYTES.encodeBytes", ListItem(hStr(E)) ListItem(hStr(_))) => hNoValue requires notBool codecName(E)
  rule hookValue("BYTES.decodeBytes", ListItem(hStr(E)) ListItem(hBytes(_))) => hNoValue requires notBool codecName(E)
  rule hookValue("BYTES.encodeBytes", ListItem(hStr(E)) ListItem(hStr(T))) => hBytes(encodeBytes(E, T)) requires codecName(E)
  rule hookValue("BYTES.decodeBytes", ListItem(hStr(E)) ListItem(hBytes(B))) => h2Value(decDom(E, B), "BYTES.decodeBytes", ListItem(hStr(E)) ListItem(hBytes(B)))
    requires codecName(E)
  rule h2Value(h2In, "BYTES.decodeBytes", ListItem(hStr(E)) ListItem(hBytes(B))) => hStr(decodeBytes(E, B))
  syntax Bool ::= codecName(String) [function, total, symbol(codecName)]
  rule codecName(E) => E ==String "UTF-8" orBool E ==String "UTF-16LE" orBool E ==String "UTF-16BE"
                       orBool E ==String "UTF-32LE" orBool E ==String "UTF-32BE"
  syntax Int ::= cuSize(String) [function, total, symbol(cuSize)]   // the bytes of one code unit
  rule cuSize(E) => 2 requires E ==String "UTF-16LE" orBool E ==String "UTF-16BE"
  rule cuSize(E) => 4 requires E ==String "UTF-32LE" orBool E ==String "UTF-32BE"
  rule cuSize(_) => 1 [owise]
  syntax Endianness ::= cuEnd(String) [function, total, symbol(cuEnd)]
  rule cuEnd(E) => LE requires E ==String "UTF-16LE" orBool E ==String "UTF-32LE"
  rule cuEnd(_) => BE [owise]
  syntax HDom ::= decDom(String, Bytes)   [function, total, symbol(decDom)]
                | decUnits(String, Bytes) [function, total, symbol(decUnits)]
  rule decDom(_, B) => h2In requires lengthBytes(B) ==Int 0
  // kk:t542-decodebytes-partial-code-unit, decided default no-value (decodebytes-partial-code-unit).
  rule [t542-decodebytes-partial-no-value]: decDom(E, B) => h2None
    requires lengthBytes(B) >Int 0 andBool lengthBytes(B) %Int cuSize(E) =/=Int 0
  rule decDom(E, B) => decUnits(E, B) requires lengthBytes(B) >Int 0 andBool lengthBytes(B) %Int cuSize(E) ==Int 0
  rule decUnits(E, B) => h2In requires cuSize(E) ==Int 1 andBool u8Ok(B, 0)
  rule decUnits(E, B) => h2In requires cuSize(E) ==Int 4 andBool cuAll32(B, cuEnd(E), 0)
  rule decUnits(E, B) => h2In requires cuSize(E) ==Int 2 andBool u16Ok(B, cuEnd(E), 0)
  // kk:t541-decodebytes-ill-formed, decided default no-value (decodebytes-ill-formed-input).
  rule [t541-decodebytes-ill-formed-no-value]: decUnits(E, B) => h2None
    requires (cuSize(E) ==Int 1 andBool notBool u8Ok(B, 0)) orBool (cuSize(E) ==Int 4 andBool notBool cuAll32(B, cuEnd(E), 0))
             orBool (cuSize(E) ==Int 2 andBool notBool u16Ok(B, cuEnd(E), 0))
  // The code unit J of K bytes, by the host's Bytes2Int; -1 at an index off the units, so that every
  // neighbour test is defined.
  syntax Int ::= cuAt(Bytes, Endianness, Int, Int) [function, total, symbol(cuAt)]   // the Bytes, the order, K, J
  rule cuAt(B, En, K, J) => Bytes2Int(substrBytes(B, J *Int K, J *Int K +Int K), En, Unsigned)
    requires 0 <=Int J andBool J *Int K +Int K <=Int lengthBytes(B)
  rule cuAt(B, _, K, J) => -1 requires J <Int 0 orBool J *Int K +Int K >Int lengthBytes(B)
  syntax Bool ::= cuAll32(Bytes, Endianness, Int) [function, total, symbol(cuAll32)]   // every unit from J a scalar value
                | u16Ok(Bytes, Endianness, Int)   [function, total, symbol(u16Ok)]     // the 16-bit units from J partition by Table 3-5
                | u8Ok(Bytes, Int)                [function, total, symbol(u8Ok)]      // the bytes from J partition by Table 3-7
                | u8In(Bytes, Int, Int, Int)      [function, total, symbol(u8In)]      // the byte at J in Lo..Hi
                | cuScalar(Int) [function, total, symbol(cuScalar)]
                | cuSur(Int)    [function, total, symbol(cuSur)]
                | cuHigh(Int)   [function, total, symbol(cuHigh)]
                | cuLow(Int)    [function, total, symbol(cuLow)]
  rule cuAll32(B, _, J) => true requires J *Int 4 >=Int lengthBytes(B)
  rule cuAll32(B, En, J) => cuScalar(cuAt(B, En, 4, J)) andBool cuAll32(B, En, J +Int 1) requires J *Int 4 <Int lengthBytes(B)
  // 0..D7FF and E000..10FFFF; D800..DFFF; D800..DBFF, top six bits 110110; DC00..DFFF, top six bits
  // 110111 (Table 3-5's pair, t539 external_quote[21]).
  rule cuScalar(V) => (0 <=Int V andBool V <=Int 55295) orBool (57344 <=Int V andBool V <=Int 1114111)
  rule cuSur(V)  => 55296 <=Int V andBool V <=Int 57343
  rule cuHigh(V) => 55296 <=Int V andBool V <=Int 56319
  rule cuLow(V)  => 56320 <=Int V andBool V <=Int 57343
  // UTF-16, kk:t539-bytes-encode-decode-wellformed (10): Table 3-5's two rows, scanned from the left.
  // A unit outside D800..DFFF is its own scalar value (row xxxxxxxxxxxxxxxx); a unit of D800..DBFF
  // then one of DC00..DFFF is a pair (row 000uuuuuxxxxxxxxxxxxxxxx, wwww = uuuuu - 1 over all sixteen
  // values); any other unit of D800..DFFF is part of no well-formed subsequence.
  rule u16Ok(B, _, J) => true requires J *Int 2 >=Int lengthBytes(B)
  rule [t539-utf16-unit]: u16Ok(B, En, J) => u16Ok(B, En, J +Int 1)
    requires J *Int 2 <Int lengthBytes(B) andBool notBool cuSur(cuAt(B, En, 2, J))
  rule [t539-utf16-pair]: u16Ok(B, En, J) => u16Ok(B, En, J +Int 2)
    requires J *Int 2 <Int lengthBytes(B) andBool cuHigh(cuAt(B, En, 2, J)) andBool cuLow(cuAt(B, En, 2, J +Int 1))
  rule u16Ok(B, En, J) => false
    requires J *Int 2 <Int lengthBytes(B) andBool cuSur(cuAt(B, En, 2, J))
             andBool notBool (cuHigh(cuAt(B, En, 2, J)) andBool cuLow(cuAt(B, En, 2, J +Int 1)))
  // UTF-8, kk:t539-bytes-encode-decode-wellformed (10): Table 3-7 lists all the well-formed byte
  // sequences (t539 external_quote[9], [22]). No row's first byte is in 80..BF and the first-byte
  // ranges are disjoint, so the byte at J names the one row that can start there; u8Row is that row's
  // length where its later bytes are in its ranges, 0 where no row matches. Byte ranges in decimal.
  syntax Int ::= u8Row(Bytes, Int) [function, total, symbol(u8Row)]
  rule u8Ok(B, J) => true requires J >=Int lengthBytes(B)
  rule u8Ok(B, J) => u8Ok(B, J +Int u8Row(B, J)) requires J <Int lengthBytes(B) andBool u8Row(B, J) >Int 0
  rule u8Ok(B, J) => false requires J <Int lengthBytes(B) andBool u8Row(B, J) ==Int 0
  rule u8In(B, J, Lo, Hi) => Lo <=Int cuAt(B, BE, 1, J) andBool cuAt(B, BE, 1, J) <=Int Hi
  // U+0000..U+007F: 00..7F
  rule [t539-utf8-row-1]: u8Row(B, J) => 1 requires u8In(B, J, 0, 127)
  // U+0080..U+07FF: C2..DF 80..BF
  rule [t539-utf8-row-2]: u8Row(B, J) => 2 requires u8In(B, J, 194, 223) andBool u8In(B, J +Int 1, 128, 191)
  // U+0800..U+0FFF: E0 A0..BF 80..BF
  rule [t539-utf8-row-3]: u8Row(B, J) => 3
    requires u8In(B, J, 224, 224) andBool u8In(B, J +Int 1, 160, 191) andBool u8In(B, J +Int 2, 128, 191)
  // U+1000..U+CFFF: E1..EC 80..BF 80..BF
  rule [t539-utf8-row-4]: u8Row(B, J) => 3
    requires u8In(B, J, 225, 236) andBool u8In(B, J +Int 1, 128, 191) andBool u8In(B, J +Int 2, 128, 191)
  // U+D000..U+D7FF: ED 80..9F 80..BF
  rule [t539-utf8-row-5]: u8Row(B, J) => 3
    requires u8In(B, J, 237, 237) andBool u8In(B, J +Int 1, 128, 159) andBool u8In(B, J +Int 2, 128, 191)
  // U+E000..U+FFFF: EE..EF 80..BF 80..BF
  rule [t539-utf8-row-6]: u8Row(B, J) => 3
    requires u8In(B, J, 238, 239) andBool u8In(B, J +Int 1, 128, 191) andBool u8In(B, J +Int 2, 128, 191)
  // U+10000..U+3FFFF: F0 90..BF 80..BF 80..BF
  rule [t539-utf8-row-7]: u8Row(B, J) => 4
    requires u8In(B, J, 240, 240) andBool u8In(B, J +Int 1, 144, 191) andBool u8In(B, J +Int 2, 128, 191) andBool u8In(B, J +Int 3, 128, 191)
  // U+40000..U+FFFFF: F1..F3 80..BF 80..BF 80..BF
  rule [t539-utf8-row-8]: u8Row(B, J) => 4
    requires u8In(B, J, 241, 243) andBool u8In(B, J +Int 1, 128, 191) andBool u8In(B, J +Int 2, 128, 191) andBool u8In(B, J +Int 3, 128, 191)
  // U+100000..U+10FFFF: F4 80..8F 80..BF 80..BF
  rule [t539-utf8-row-9]: u8Row(B, J) => 4
    requires u8In(B, J, 244, 244) andBool u8In(B, J +Int 1, 128, 143) andBool u8In(B, J +Int 2, 128, 191) andBool u8In(B, J +Int 3, 128, 191)
  rule u8Row(_, _) => 0 [owise]
  syntax String ::= ticketDecodeSubst()     [function, total, symbol(ticketDecodeSubst)]   // only under t541-maximal-subparts-taken
  rule ticketDecodeSubst()     => "KK-WAVE0-S2-DECODEBYTES-SUBST"

  // The BYTES tickets (native/TICKETS.toml).
  syntax String ::= ticketBytesEnd()         [function, total, symbol(ticketBytesEnd)]
                  | ticketBytesEnum()        [function, total, symbol(ticketBytesEnum)]
                  | ticketBytesUnnamed()     [function, total, symbol(ticketBytesUnnamed)]
                  | ticketBytesStringMap()   [function, total, symbol(ticketBytesStringMap)]
                  | ticketPadAtLeast()       [function, total, symbol(ticketPadAtLeast)]
                  | ticketMemsetEmptyValue() [function, total, symbol(ticketMemsetEmptyValue)]
                  | ticketMemsetEmptyOff()   [function, total, symbol(ticketMemsetEmptyOff)]
                  | ticketMemsetNegCount()   [function, total, symbol(ticketMemsetNegCount)]
  // The host tickets (a8's ruling, 2026-11-28): one per BYTES hook whose value K's text states but
  // krust, kore.k's host, does not evaluate, each an implementation limit stated by its condition,
  // open until krust evaluates that hook (native/TICKETS.toml).
                  | ticketMemsetHost()       [function, total, symbol(ticketMemsetHost)]
                  | ticketBytes2HexHost()    [function, total, symbol(ticketBytes2HexHost)]
  // The host-chosen wait (a8's ruling, 2026-11-28, route (c) now, route (a) to come): a value a
  // KCore row decides, at arguments kore.k's guards keep inside the row's domain, where the host hook
  // that computes it is on kink-native's implementation-chosen lists: STRING.base2string alone, a
  // k-rust class, which kink-flow judges per run (a run that reads a class value is excluded). So
  // kore.k answers this ticket there until kink honours the decided row (native/TICKETS.toml; the
  // branch kdhostdec restores the host call). Bytes2String and String2Bytes, judged per run as well
  // since kink's fix at main 74114333b7, are the host's again (t461's rules, BYTESSLICE).
                  | ticketHostChosenWait()   [function, total, symbol(ticketHostChosenWait)]
  rule ticketHostChosenWait()   => "KK-WAVE0-S2-HOST-CHOSEN-WAIT"
  rule ticketMemsetHost()       => "KK-WAVE0-S2-BYTES-HOST-UNEVALUATED-MEMSET"
  rule ticketBytes2HexHost()    => "KK-WAVE0-S2-BYTES-HOST-UNEVALUATED-BYTES2HEX"
  rule ticketBytesEnd()         => "KK-WAVE0-S2-BYTES-END"
  rule ticketBytesEnum()        => "KK-WAVE0-S2-BYTES-ENUM"
  rule ticketBytesUnnamed()     => "KK-WAVE0-S2-BYTES-UNNAMED"
  rule ticketBytesStringMap()   => "KK-WAVE0-S2-BYTES-STRING-MAP"
  rule ticketPadAtLeast()       => "KK-WAVE0-S2-PAD-AT-LEAST"
  rule ticketMemsetEmptyValue() => "KK-WAVE0-S2-MEMSET-EMPTY-VALUE"
  rule ticketMemsetEmptyOff()   => "KK-WAVE0-S2-MEMSET-EMPTY-OFF"
  rule ticketMemsetNegCount()   => "KK-WAVE0-S2-MEMSET-NEG-COUNT"
  // The rest readings of the decided points, which no unmutated rule answers: each is what its
  // point's -taken mutation of rest answers (native/MUTATIONS.toml), the run not being run to one end.
  syntax String ::= ticketReplaceAtEnd()     [function, total, symbol(ticketReplaceAtEnd)]
                  | ticketMemsetBounds()     [function, total, symbol(ticketMemsetBounds)]
                  | ticketBytesNegStart()    [function, total, symbol(ticketBytesNegStart)]
                  | ticketMemsetValue()      [function, total, symbol(ticketMemsetValue)]
                  | ticketBytes2IntEmpty()   [function, total, symbol(ticketBytes2IntEmpty)]
  rule ticketReplaceAtEnd()     => "KK-WAVE0-S2-REPLACEAT-END"
  rule ticketMemsetBounds()     => "KK-WAVE0-S2-MEMSET-BOUNDS"
  rule ticketBytesNegStart()    => "KK-WAVE0-S2-BYTES-NEG-START"
  rule ticketMemsetValue()      => "KK-WAVE0-S2-MEMSET-VALUE"
  rule ticketBytes2IntEmpty()   => "KK-WAVE0-S2-BYTES2INT-EMPTY"

  // ================================================================ 12. collections (C1)
  //
  // native/HOOK-PLAN.md section 5 (a), (b) and (e), slice C1. A right side or the start may apply a
  // symbol that is MAP.unit, MAP.element, MAP.concat or MAP.lookup, or SET.unit, SET.element or
  // SET.concat, by its own hook attribute (hookOf), at the library's signature. A value of Map or Set
  // is the finite map or set kk:t34-collection-values rules: the pairs (items) its unit, element and
  // concatenation terms hold, whatever their order. The values these hooks have:
  //   - the unit and the element are total: the empty collection, the one pair (item);
  //   - M N is the map of the pairs of both where they have no key in common, and has no value where
  //     they have one, whether or not the values there are equal (kk:t36-map-concat); S T is the set
  //     of the items of both where they have no item in common, and has no value where they have one
  //     (nilpotent, kk:t35-set-concat-overlap);
  //   - M[K] is the value M pairs with K where K is a key of M, and has none where K is no key of M
  //     (kk:t37-map-lookup-missing).
  // The LIST hooks are read below (COLLSLICE), choice in section 12b (NDHOOKS), and since lane KKCOLLQ the
  // total MAP and SET operations of kk:t501, t455, t502, t503, t205 and t504 in section 12 (c), and
  // since lane KDCOLLQ2 SET.set2list, MAP.keys_list and MAP.values (kk:t451) in section 12b, through
  // section 12 (c)'s route (queryAt).
  //
  // The signature, kk:t405-hook-attribute [ruling.kore] (2)'s test (cSigOf, c1Sym): no sort parameter;
  // a Map or Set place is a sort with no sort parameter declared with hook{}("MAP.Map") or
  // hook{}("SET.Set") whose element{}() attribute names one symbol, declared at (SortKItem{},
  // SortKItem{}) for a Map and at (SortKItem{}) for a Set; a key, value or item place is SortKItem{}.
  // (2) names that sort itself, so it is told by the whole sort (kitemSort), a whole-value equality
  // that reads nothing inside the name (HOOK-PLAN 4 (c), G2, is whether such sorts are told by their
  // attributes instead). A cell collection's sort, whose element is declared at cell sorts, fails that
  // test; c1Sym admits the unit, element and concatenation at such a sort by kk:t405-hook-attribute
  // [ruling.kore] (5)'s reader's test instead (cellSym, below; slice C3, node COLLSLICE). (5) states
  // those three hooks alone there, so MAP.lookup and every other hook at such a sort stay at the
  // gate's ticketHook (kk:t207-hook-result-sort (7)).
  // Not H1's table: hookSig's test reads the attributes alone (sigPasses has no declarations), and a
  // collection sort's test reads its element symbol's declaration; hookValue's values are host Ints
  // and Bools, and a collection's value is an object pattern. So the table is cSigOf, here; c1Sym joins
  // h1Sym (section 9, in place), so the gate (fnTerm, hookTerm, rhsGate) reads C1's hooks as it reads
  // H1's, and evAppAt (section 9, in place) sends them here (hookAt) before their arguments are
  // evaluated.
  //
  // How a value is computed. A collection argument is read from its object term (dec): its unit,
  // element and concatenation symbols by their hooks, the keys, values and items evaluated as
  // innermost evaluation would evaluate them (evArgs), into a K List of the pairs (items). No host Map
  // or Set is built, and no rule matches a Map or Set pattern. Every pair of keys (items) a
  // concatenation joins is decided before it has a value (HOOK-PLAN 5 (a)), by the facts the matcher
  // reads (keyBy): match and valuesIn, so H1's literal facts (dvMatch, dvValuesWhy: two literals of
  // one value one element, of different values apart) and the written constructor facts. Two keys
  // are one key where they match and each denotes one element; they are two where they are apart;
  // otherwise the pair is undecided, and the answer is the missing fact's. A syntactic difference
  // decides nothing. Of the pairs of a concatenation: one key in common gives no value, whatever the
  // other pairs give (t36's sentence (2) holds at any rest); else an undecided pair gives its answer
  // (worse, the lesser ticket: the same whichever argument comes first); else the union. A lookup
  // finds the one key of its map that is its key (the keys of a map value are pairwise two), else
  // an undecided pair's answer, else no value.
  //
  // Where a value goes. A collection term with a value outside a lookup stands in a configuration,
  // and so in an end, which needs one order of a collection's items (HOOK-PLAN 5 (a), design item
  // D1). D1-SORT wrote that order (section 13), so since INTEG-C (a8's ruling on D1-SORT x C1) such a
  // term stands as its object term, its elements' arguments evaluated (standing, standTerm), which
  // the end writer and a fork's comparison order (section 13); before, it answered the ticket
  // KK-WAVE0-S2-COLL-VALUE, retired then and deleted with its function once no rule produced it.
  // One with no value has none there too. A value that is no collection term (a constructor at a collection
  // sort, kk:t103-ctor-hooked-sort's question, or an unnamed value) is ticketCollArg's. A sentence of
  // the text that applies one of these symbols is kk:t193-hook-eq-user's and kk:t341-hook-eq-owise's
  // point, as for H1's hooks (eqTicket: KK-WAVE0-S2-HOOK-EQ). Since INTB2 these hooks are read in an
  // equation's premise and right side too, as H1's are (t405-hook-anywhere).

  syntax String ::= ticketCollArg()   [function, total, symbol(ticketCollArg)]     // a collection read at a value no unit, element or concatenation term builds
  rule ticketCollArg()   => "KK-WAVE0-S2-COLL-ARG"

  // C1: the hooks and the sorts K's text states each at (domains.md:240-271, 721-737).
  syntax CollSort ::= "collMap"   [symbol(collMap)]
                    | "collSet"   [symbol(collSet)]
                    | "collKItem" [symbol(collKItem)]
                    | "collList"  [symbol(collList)]
                    | "collInt"   [symbol(collInt)]
                    | "collBool"  [symbol(collBool)]
                    | "collMInt"  [symbol(collMInt)]   // lane KDLIST: an MInt index place, a sort hooked MINT.MInt
                    | "collBuf"   [symbol(collBuf)]   // a StringBuffer place (section 12 (e))
                    | "collStr"   [symbol(collStr)]   // a String place (section 12 (e))
  syntax CollSig  ::= csig(List, CollSort) [symbol(csig)]   // the argument places, the result's
                    | "noCSig"             [symbol(noCSig)]
  syntax CollSig  ::= cSigOf(String) [function, total, symbol(cSigOf)]
  rule cSigOf("MAP.unit")    => csig(.List, collMap)
  rule cSigOf("MAP.element") => csig(ListItem(collKItem) ListItem(collKItem), collMap)
  rule cSigOf("MAP.concat")  => csig(ListItem(collMap) ListItem(collMap), collMap)
  rule cSigOf("MAP.lookup")  => csig(ListItem(collMap) ListItem(collKItem), collKItem)
  rule cSigOf("SET.unit")    => csig(.List, collSet)
  rule cSigOf("SET.element") => csig(ListItem(collKItem), collSet)
  rule cSigOf("SET.concat")  => csig(ListItem(collSet) ListItem(collSet), collSet)
  // LIST (domains.md:930-946, 968, 978, 1039): an Int place is a sort declared with INT.Int's sort hook.
  rule cSigOf("LIST.unit")    => csig(.List, collList)
  rule cSigOf("LIST.element") => csig(ListItem(collKItem), collList)
  rule cSigOf("LIST.concat")  => csig(ListItem(collList) ListItem(collList), collList)
  rule cSigOf("LIST.get")     => csig(ListItem(collList) ListItem(collInt), collKItem)
  rule cSigOf("LIST.update")  => csig(ListItem(collList) ListItem(collInt) ListItem(collKItem), collList)
  rule cSigOf("LIST.size")    => csig(ListItem(collList), collInt)
  rule cSigOf("LIST.range")   => csig(ListItem(collList) ListItem(collInt) ListItem(collInt), collList)   // domains.md:1017
  rule cSigOf("LIST.push")    => csig(ListItem(collKItem) ListItem(collList), collList)                  // domains.md:954
  // KDLIST (section 12, LIST's remaining hooks): domains.md:969, 979, 988, 998, 1007, 1026; an MInt
  // place is a sort declared with MINT.MInt's sort hook at one parameter (collMInt).
  rule cSigOf("LIST.make")       => csig(ListItem(collInt) ListItem(collKItem), collList)
  rule cSigOf("LIST.updateAll")  => csig(ListItem(collList) ListItem(collInt) ListItem(collList), collList)
  rule cSigOf("LIST.fill")       => csig(ListItem(collList) ListItem(collInt) ListItem(collInt) ListItem(collKItem), collList)
  rule cSigOf("LIST.getMInt")    => csig(ListItem(collList) ListItem(collMInt), collKItem)
  rule cSigOf("LIST.updateMInt") => csig(ListItem(collList) ListItem(collMInt) ListItem(collKItem), collList)
  rule cSigOf("LIST.in")         => csig(ListItem(collKItem) ListItem(collList), collBool)
  // NDHOOKS (section 12b): choice at (Map) : KItem and at (Set) : KItem (domains.md:393, 804).
  rule cSigOf("MAP.choice")   => csig(ListItem(collMap), collKItem)
  rule cSigOf("SET.choice")   => csig(ListItem(collSet), collKItem)
  // KKCOLLQ (section 12 (c)): the total MAP and SET operations of kk:t501, t455, t502, t503, t205 and
  // t504 (domains.md:311-341, 383, 759-786, 1070); a Bool place is a sort declared with BOOL.Bool's sort hook.
  rule cSigOf("MAP.difference")   => csig(ListItem(collMap) ListItem(collMap), collMap)
  rule cSigOf("MAP.removeAll")    => csig(ListItem(collMap) ListItem(collSet), collMap)
  rule cSigOf("MAP.keys")         => csig(ListItem(collMap), collSet)
  rule cSigOf("MAP.inclusion")    => csig(ListItem(collMap) ListItem(collMap), collBool)
  rule cSigOf("MAP.updateAll")    => csig(ListItem(collMap) ListItem(collMap), collMap)
  rule cSigOf("SET.difference")   => csig(ListItem(collSet) ListItem(collSet), collSet)
  rule cSigOf("SET.intersection") => csig(ListItem(collSet) ListItem(collSet), collSet)
  rule cSigOf("SET.inclusion")    => csig(ListItem(collSet) ListItem(collSet), collBool)
  rule cSigOf("SET.list2set")     => csig(ListItem(collList), collSet)
  // KDCOLLQ2 (section 12b): the listings of kk:t451, at (Set) : List and (Map) : List (domains.md:349, 365, 1069).
  rule cSigOf("SET.set2list")     => csig(ListItem(collSet), collList)
  rule cSigOf("MAP.keys_list")    => csig(ListItem(collMap), collList)
  rule cSigOf("MAP.values")       => csig(ListItem(collMap), collList)
  // BUFFER (section 12 (e)): the three operations at the signatures STRING-BUFFER-HOOKED declares
  // (domains.md:1973-1975); a StringBuffer place is a sort declared with BUFFER.StringBuffer's sort
  // hook (1972), a String place one declared with STRING.String's.
  rule cSigOf("BUFFER.empty")     => csig(.List, collBuf)
  rule cSigOf("BUFFER.concat")    => csig(ListItem(collBuf) ListItem(collStr), collBuf)
  rule cSigOf("BUFFER.toString")  => csig(ListItem(collBuf), collStr)
  rule cSigOf(_) => noCSig [owise]
  syntax Bool ::= c1Hook(String) [function, total, symbol(c1Hook)]
  rule c1Hook(H) => cSigOf(H) =/=K noCSig

  // A C1 hook at t405 (2)'s signature.
  syntax Bool ::= c1Sym(Map, Map, KoreSymbolId)               [function, total, symbol(c1Sym)]
                | c1Sig(Map, Map, SymDecl, CollSig)            [function, total, symbol(c1Sig)]
                | collSortsAre(Map, Map, KoreSorts, List)      [function, total, symbol(collSortsAre)]
                | collSortIs(Map, Map, KoreSort, CollSort)     [function, total, symbol(collSortIs)]
                | collSortBy(Bool, Map, Map, KoreId, CollSort) [function, total, symbol(collSortBy)]
                | elemPasses(Map, ElemOf, CollSort)            [function, total, symbol(elemPasses)]
                | elemDeclPasses(SymDecl, CollSort)            [function, total, symbol(elemDeclPasses)]
  rule c1Sym(Sy, At, F:KoreSymbolId) => c1Or(c1Sig(Sy, At, {Sy:Map [ F ]}:>SymDecl, cSigOf(hookOf(At, F))), Sy, At, F) requires F in_keys(Sy)
  rule c1Sym(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule c1Sig(Sy, At, sym(.KoreSortVars, As:KoreSorts, R:KoreSort, _), csig(Ds, D))
    => collSortIs(Sy, At, R, D) andBool collSortsAre(Sy, At, As, Ds)
  rule c1Sig(_, _, _, _) => false [owise]
  rule collSortsAre(_, _, .KoreSorts, .List) => true
  rule collSortsAre(Sy, At, `kore'Sorts`(S:KoreSort, Ss:KoreSorts), ListItem(D:CollSort) Ds)
    => collSortIs(Sy, At, S, D) andBool collSortsAre(Sy, At, Ss, Ds)
  rule collSortsAre(_, _, _, _) => false [owise]
  rule collSortIs(_, _, S:KoreSort, collKItem) => S ==K kitemSort()
  rule collSortIs(Sy, At, `kore'Sort'App`(N:KoreId, .KoreSorts), D) => collSortBy(hookIs(At, N, collDomain(D)), Sy, At, N, D)
    requires D =/=K collKItem andBool D =/=K collInt andBool D =/=K collBool andBool D =/=K collMInt andBool D =/=K collBuf andBool D =/=K collStr
  rule collSortIs(_, At, S:KoreSort, collInt) => domainSort(At, S, "INT.Int")
  rule collSortIs(_, At, S:KoreSort, collBool) => domainSort(At, S, "BOOL.Bool")
  rule collSortIs(_, At, S:KoreSort, collMInt) => domainSort(At, S, "MINT.MInt")   // MInt{W}, one parameter (domainSort)
  rule collSortIs(_, At, S:KoreSort, collBuf) => domainSort(At, S, "BUFFER.StringBuffer")   // by its sort hook, as a collection's (section 12 (e))
  rule collSortIs(_, At, S:KoreSort, collStr) => domainSort(At, S, "STRING.String")
  rule collSortIs(_, _, _, _) => false [owise]
  rule collSortBy(true, Sy, At, N:KoreId, D) => elemPasses(Sy, elemOf({At:Map [ N ]}:>List, noElem), D) requires N in_keys(At)
  rule collSortBy(_, _, _, _, _) => false [owise]
  rule elemPasses(Sy, elemIs(E:KoreSymbolId), D) => elemDeclPasses({Sy:Map [ E ]}:>SymDecl, D) requires E in_keys(Sy)
  rule elemPasses(_, _, _) => false [owise]
  rule elemDeclPasses(sym(_, As:KoreSorts, _, _), collMap) => As ==K `kore'Sorts`(kitemSort(), `kore'Sorts`(kitemSort(), .KoreSorts))
  rule elemDeclPasses(sym(_, As:KoreSorts, _, _), collSet) => As ==K `kore'Sorts`(kitemSort(), .KoreSorts)
  rule elemDeclPasses(sym(_, As:KoreSorts, _, _), collList) => As ==K `kore'Sorts`(kitemSort(), .KoreSorts)
  rule elemDeclPasses(_, _) => false [owise]
  syntax String ::= collDomain(CollSort) [function, total, symbol(collDomain)]
  rule collDomain(collMap)   => "MAP.Map"
  rule collDomain(collSet)   => "SET.Set"
  rule collDomain(collList)  => "LIST.List"
  rule collDomain(collInt)   => "INT.Int"
  rule collDomain(collBool)  => "BOOL.Bool"
  rule collDomain(collMInt)  => "MINT.MInt"
  rule collDomain(collKItem) => ""
  rule collDomain(collBuf)   => "BUFFER.StringBuffer"
  rule collDomain(collStr)   => "STRING.String"
  // The sort t405 [ruling.kore] (2) names at a collection's elements.
  syntax KoreSort ::= kitemSort() [function, total, symbol(kitemSort)]
  rule kitemSort() => `kore'Sort'App`(#token("SortKItem", "KoreId"), .KoreSorts)

  // A cell collection's unit, element and concatenation (slice C3, node COLLSLICE). By
  // kk:t405-hook-attribute [ruling.kore] (5), a sort S declared with hook{}("SET.Set") or
  // hook{}("MAP.Map") is a cell collection's sort when (a) S is the argument sort of a symbol declared
  // with cell{}() and (b) the symbol S's element{}() attribute names is declared at (C) for SET.Set,
  // at (K, C) for MAP.Map, C the result sort of a symbol declared with cell{}() and K that symbol's
  // first argument sort: instanceSort (section 3, "errata"), over the cell declarations in scope
  // (cellsIn). It reads declarations and attributes alone, never a name. At such an S, (5) states
  // the symbols at S hooked with the unit, element and concatenation hooks of S's own domain: the
  // unit at () : S, the concatenation at (S, S) : S, and the element at S's element's own places,
  // (C) or (K, C), where (2)'s test has SortKItem{}. One predicate, cellSort, read once per symbol,
  // stands for both of (2)'s sites (elemDeclPasses's element at SortKItem{}, collSortIs's collKItem
  // places). A symbol of the other domain's hook, MAP.lookup, or one at another signature fails
  // here: kk:t207-hook-result-sort (7)'s point, which stays at the gate's ticketHook. cellSym is read
  // only where (2)'s test fails (c1Or), so no library collection is read through it.
  syntax Bool ::= c1Or(Bool, Map, Map, KoreSymbolId)               [function, total, symbol(c1Or)]
                | cellSym(Map, Map, KoreSymbolId)                  [function, total, symbol(cellSym)]
                | cellSig(Map, Map, SymDecl, CollRole, CollSort)   [function, total, symbol(cellSig)]
                | cellSort(Map, Map, KoreSort, CollSort)           [function, total, symbol(cellSort)]
                | cellSortBy(Bool, Map, Map, KoreSort)             [function, total, symbol(cellSortBy)]
                | cellElemAt(Map, ElemOf, KoreSorts)               [function, total, symbol(cellElemAt)]
                | declArgsAre(SymDecl, KoreSorts)                  [function, total, symbol(declArgsAre)]
  rule c1Or(true, _, _, _) => true
  rule c1Or(false, Sy, At, F:KoreSymbolId) => cellSym(Sy, At, F)
  rule cellSym(Sy, At, F:KoreSymbolId)
    => cellSig(Sy, At, {Sy:Map [ F ]}:>SymDecl, collRole(collKindOf(hookOf(At, F)), hookOf(At, F)), collKindOf(hookOf(At, F)))
    requires F in_keys(Sy) andBool collKindOf(hookOf(At, F)) =/=K collList   // a List cell collection: t207's point, not (5)'s
  rule cellSym(_, _, _) => false [owise]
  rule cellSig(Sy, At, sym(.KoreSortVars, .KoreSorts, S:KoreSort, _), roleUnit, K) => cellSort(Sy, At, S, K)
  rule cellSig(Sy, At, sym(.KoreSortVars, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)), S:KoreSort, _), roleConcat, K)
    => A ==K S andBool B ==K S andBool cellSort(Sy, At, S, K)
  rule cellSig(Sy, At, sym(.KoreSortVars, As:KoreSorts, `kore'Sort'App`(N:KoreId, .KoreSorts), _), roleElem, K)
    => cellSort(Sy, At, `kore'Sort'App`(N, .KoreSorts), K) andBool cellElemAt(Sy, elemOf({At:Map [ N ]}:>List, noElem), As)
    requires N in_keys(At)
  rule cellSig(_, _, _, _, _) => false [owise]
  rule cellSort(Sy, At, S:KoreSort, K) => cellSortBy(domainSort(At, S, collDomain(K)), Sy, At, S)
  rule cellSortBy(true, Sy, At, S:KoreSort) => instanceSort(Sy, At, cellsIn(At), S) =/=K noSort
  rule cellSortBy(false, _, _, _) => false
  rule cellElemAt(Sy, elemIs(E:KoreSymbolId), As:KoreSorts) => declArgsAre({Sy:Map [ E ]}:>SymDecl, As) requires E in_keys(Sy)
  rule cellElemAt(_, _, _) => false [owise]
  rule declArgsAre(sym(_, Bs:KoreSorts, _, _), As:KoreSorts) => Bs ==K As
  rule declArgsAre(_, _) => false [owise]
  // The cell declarations in scope (cellDecls, section 3), which judge keeps in the attribute map
  // under cellsKey, a key no KORE name is (every other key is a sort's or a symbol's name): the
  // readers of At by a name never meet it, and no order of the map is read.
  syntax KItem ::= "cellsKey" [symbol(cellsKey)]
  syntax List ::= cellsIn(Map) [function, total, symbol(cellsIn)]   // a List of CellDecl
  rule cellsIn(At) => {At:Map [ cellsKey ]}:>List requires cellsKey in_keys(At)
  rule cellsIn(_) => .List [owise]
  // A concatenation at a Set cell collection's sort, as dec crosses it (concatDec, crossed): the
  // CollSort collCellSet stands there alone, so that kk:t207-hook-result-sort (5)'s point has a rule
  // of its own (t207-hook-at-declared-sort, below), apart from the library's t35 rule. Every other reader of a
  // Set cell collection reads it as collSet, as (5) states the Set sort's values there.
  syntax CollSort ::= "collCellSet" [symbol(collCellSet)]
  syntax CollSort ::= concatKind(CollSort, Ctx, KoreSymbolId) [function, total, symbol(concatKind)]
  rule concatKind(collSet, Cx, G:KoreSymbolId) => collCellSet
    requires G in_keys(cxSy(Cx)) andBool notBool c1Sig(cxSy(Cx), cxAt(Cx), {cxSy(Cx)::Map [ G ]}:>SymDecl, cSigOf(hookOf(cxAt(Cx), G)))
             andBool cellSym(cxSy(Cx), cxAt(Cx), G)
  rule concatKind(K, _, _) => K [owise]
  rule collDomain(collCellSet) => "SET.Set"

  // The symbol a sort's element{}() attribute names: one, where every element attribute it carries
  // is element{}(E{}()) of one E (as hookIs reads hook attributes); elemBad otherwise.
  syntax ElemOf ::= "noElem"               [symbol(noElem)]
                  | elemIs(KoreSymbolId)   [symbol(elemIs)]
                  | "elemBad"              [symbol(elemBad)]
  syntax ElemOf ::= elemOf(List, ElemOf)     [function, total, symbol(elemOf)]   // the attributes
                  | elemStep(ElemOf, ElemOf) [function, total, symbol(elemStep)]
                  | elemNamed(KoreApp)       [function, total, symbol(elemNamed)]
  rule elemOf(.List, E) => E
  rule elemOf(ListItem(A:KoreApp) L, E) => elemOf(L, elemStep(E, elemNamed(A))) requires attrNamed(A, #token("element", "KoreId"))
  rule elemOf(ListItem(A:KoreApp) L, E) => elemOf(L, E) requires notBool attrNamed(A, #token("element", "KoreId"))
  rule elemNamed(`kore'App`(_:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(E:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns)))
    => elemIs(E)
  rule elemNamed(_) => elemBad [owise]
  rule elemStep(noElem, X) => X
  rule elemStep(elemIs(E1:KoreSymbolId), elemIs(E2:KoreSymbolId)) => #if E1 ==K E2 #then elemIs(E1) #else elemBad #fi
  rule elemStep(elemIs(_), noElem) => elemBad
  rule elemStep(elemIs(_), elemBad) => elemBad
  rule elemStep(elemBad, _) => elemBad

  // A hook in ev, wherever it stands (evAppAt, section 9; t405-hook-anywhere): H1's, its arguments evaluated and applied
  // (hookApp); C1's, read here. A sentence that applies the symbol is checked first, as hookApp does.
  syntax EvRes ::= hookAt(Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns)   [function, total, symbol(hookAt)]
                 | collAt(String, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(collAt)]
                 | lookupAt(Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(lookupAt)]
                 | standing(Dec, CollSort, Ctx, Map, List, Map, KorePattern)       [function, total, symbol(standing)]
  rule hookAt(false, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => hookAtBy(Cx, Sg, F, evArgs(Cx, Sg, Stk, Th, Ps))
  // An application the readings marked a residual (hookRestBy, section 9) is its own value: its
  // value was decided once, at the fork that set the mark (as apply reads the mark, section 7).
  syntax EvRes ::= hookAtBy(Ctx, Map, KoreSymbolId, EvArgs) [function, total, symbol(hookAtBy)]
  rule hookAtBy(_, Sg, F:KoreSymbolId, argVals(Vs:KorePatterns)) => vals(ListItem(`kore'App`(F, .KoreSorts, Vs)))
    requires pResid(`kore'App`(F, .KoreSorts, Vs)) in_keys(Sg)
  rule hookAtBy(Cx, _, F:KoreSymbolId, A) => hookApp(Cx, F, A) [owise]
  rule hookAt(true, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => collAt(hookOf(cxAt(Cx), F), Cx, Sg, Stk, Th, F, Ps)
  rule collAt("MAP.lookup", Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => lookupAt(plainHook(Cx, F), Cx, Sg, Stk, Th, F, Ps)
  rule collAt(H, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => listAt(H, plainHook(Cx, F), Cx, Sg, Stk, Th, F, Ps) requires listOp(H)
  rule collAt(H, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => choiceAt(H, plainHook(Cx, F), Cx, Sg, Stk, Th, F, Ps) requires choiceOp(H)   // section 12b
  rule collAt("LIST.push", Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => pushAt(plainHook(Cx, F), Cx, Sg, Stk, Th, F, Ps)   // the list is the second place
  rule collAt("LIST.make", Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => makeAt(plainHook(Cx, F), Cx, Sg, Stk, Th, F, Ps)   // no list place (KDLIST)
  rule collAt("LIST.in", Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => inAt(plainHook(Cx, F), Cx, Sg, Stk, Th, F, Ps)       // the list is the second place (KDLIST)
  rule collAt(H, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => queryAt(H, plainHook(Cx, F), Cx, Sg, Stk, Th, F, Ps)
    requires queryOp(H) andBool notBool listOp(H) andBool notBool choiceOp(H)   // section 12 (c); the hook sets are disjoint, written so the pairs with the two rules above are refuted
  rule collAt(H, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => bufAt(H, plainHook(Cx, F), Cx, Sg, Stk, Th, F, Ps)
    requires bufOp(H) andBool notBool queryOp(H) andBool notBool listOp(H) andBool notBool choiceOp(H)   // section 12 (e); disjoint from the hook sets above, as written
  rule collAt(H, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns)
    => standing(dec(collKindOf(H), Cx, Sg, Stk, Th, `kore'App`(F, .KoreSorts, Ps)), collKindOf(H), Cx, Sg, Stk, Th, `kore'App`(F, .KoreSorts, Ps)) [owise]
  rule lookupAt(false, _, _, _, _, _, _) => evStop(unsupported(eqTicket("MAP.lookup")))
  rule lookupAt(true, Cx, Sg, Stk, Th, F:KoreSymbolId, `kore'Patterns`(M:KorePattern, `kore'Patterns`(K:KorePattern, .KorePatterns)))
    => lookupDec(Sg, cxFa(Cx), resultOf({cxSy(Cx)::Map [ F ]}:>SymDecl), dec(collMap, Cx, Sg, Stk, Th, M), evArgs(Cx, Sg, Stk, Th, `kore'Patterns`(K, .KorePatterns)))
    requires F in_keys(cxSy(Cx))
  rule lookupAt(_, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // a symbol not declared: none reaches it
  // A collection term outside a lookup (INTEG-C, a8's ruling on D1-SORT x C1, 2026-11-27, which
  // retired KK-WAVE0-S2-COLL-VALUE here): with a value, it stands as its object term, the unit,
  // element and concatenation symbols as written and each element's arguments evaluated (standTerm).
  // It is not ordered here: the end writer orders each final (endInOrder, section 13), and the ends
  // of a fork's readings are compared in that order (section 5, the fork), so one value written in
  // two orders is one end. A configuration may hold one value in two spellings, which the seen set
  // keeps apart: that costs steps only, and the finals meet in one term when they are written. With
  // none, none. The term is a value: t34 [ruling.kore] (2) makes each such term one element of its
  // sort, and dec gave its items, so every key (item) pair was decided apart.
  rule standing(decItems(_), K, Cx, Sg, Stk, Th, P:KorePattern) => vals(ListItem(standTerm(K, Cx, Sg, Stk, Th, P)))
  rule standing(decNone, _, _, _, _, _, _) => vals(.List)
  rule standing(decStop(E), _, _, _, _, _, _) => E
  // The object term of a collection term dec read to items: the unit as written, an element applied
  // to its arguments' values (as elemDec read them), a concatenation of its operands' terms.
  syntax KorePattern ::= standTerm(CollSort, Ctx, Map, List, Map, KorePattern) [function, total, symbol(standTerm)]
                       | standBy(CollRole, CollSort, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(standBy)]
                       | standArgs(KoreSymbolId, EvArgs, KorePatterns) [function, total, symbol(standArgs)]
  rule standTerm(K, Cx, Sg, Stk, Th, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => standBy(collRole(K, hookOf(cxAt(Cx), G)), K, Cx, Sg, Stk, Th, G, Ps)
  rule standTerm(K, Cx, Sg, Stk, Th, P:KorePattern) => standVal(K, Cx, Sg, Stk, Th, ev(Cx, Sg, Stk, Th, P), P) [owise]
  // An operand that is no unit, element or concatenation term (a variable, a function's application):
  // dec read its one value as the collection term it is (decVal, collTermAt), so that term stands, read
  // as written; dec gave items, so no other value is reached.
  syntax KorePattern ::= standVal(CollSort, Ctx, Map, List, Map, EvRes, KorePattern) [function, total, symbol(standVal)]
  rule standVal(K, Cx, Sg, Stk, Th, vals(ListItem(V:KorePattern)), _) => standTerm(K, Cx, Sg, Stk, Th, V) requires collTermAt(K, Cx, V)
  rule standVal(_, _, _, _, _, _, P:KorePattern) => P [owise]   // dec gave items: none is reached
  rule standBy(roleOther, K, Cx, Sg, Stk, Th, G:KoreSymbolId, Ps:KorePatterns)
    => standVal(K, Cx, Sg, Stk, Th, ev(Cx, Sg, Stk, Th, `kore'App`(G, .KoreSorts, Ps)), `kore'App`(G, .KoreSorts, Ps))
  rule standBy(roleElem, _, Cx, Sg, Stk, Th, G:KoreSymbolId, Ps:KorePatterns) => standArgs(G, evArgs(Cx, Sg, Stk, Th, Ps), Ps)
  rule standBy(roleConcat, K, Cx, Sg, Stk, Th, G:KoreSymbolId, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)))
    => `kore'App`(G, .KoreSorts, `kore'Patterns`(standTerm(K, Cx, Sg, Stk, Th, A), `kore'Patterns`(standTerm(K, Cx, Sg, Stk, Th, B), .KorePatterns)))
  rule standBy(_, _, _, _, _, _, G:KoreSymbolId, Ps:KorePatterns) => `kore'App`(G, .KoreSorts, Ps) [owise]   // the unit
  rule standArgs(G:KoreSymbolId, argVals(Vs:KorePatterns), _) => `kore'App`(G, .KoreSorts, Vs)
  rule standArgs(G:KoreSymbolId, _, Ps:KorePatterns) => `kore'App`(G, .KoreSorts, Ps) [owise]   // dec gave items, so the arguments have values: none is reached

  syntax CollSort ::= collKindOf(String) [function, total, symbol(collKindOf)]   // a unit, element or concatenation hook
  rule collKindOf("SET.unit")    => collSet
  rule collKindOf("SET.element") => collSet
  rule collKindOf("SET.concat")  => collSet
  rule collKindOf(H) => collList requires listOp(H) orBool H ==String "LIST.unit" orBool H ==String "LIST.element" orBool H ==String "LIST.concat" orBool H ==String "LIST.push"
                                     orBool H ==String "LIST.make" orBool H ==String "LIST.in"   // lane KDLIST
  rule collKindOf(_) => collMap [owise]
  // No sentence of the text applies F (hookApp's test, section 9).
  syntax Bool ::= plainHook(Ctx, KoreSymbolId) [function, total, symbol(plainHook)]
  rule plainHook(Cx, F:KoreSymbolId) => notBool cxUnread(Cx, F) andBool cxEqs(Cx, F) ==K .List andBool cxEqualities(Cx, F) ==K .List

  // A collection read from its term: decItems of its pairs (pr(K, V), a Map) or items (a Set), each
  // evaluated; decNone where it has no value; decStop(E) where its value is not known, for E. An
  // argument with no value decides, as evArgs's argNone does.
  syntax Pair ::= pr(KorePattern, KorePattern) [symbol(pr)]
  syntax Dec  ::= decItems(List)  [symbol(decItems)]
                | "decNone"       [symbol(decNone)]
                | decStop(EvRes)  [symbol(decStop)]
  syntax CollRole ::= "roleUnit"   [symbol(roleUnit)]
                    | "roleElem"   [symbol(roleElem)]
                    | "roleConcat" [symbol(roleConcat)]
                    | "roleOther"  [symbol(roleOther)]
  syntax CollRole ::= collRole(CollSort, String) [function, total, symbol(collRole)]
  rule collRole(collMap, "MAP.unit")    => roleUnit
  rule collRole(collMap, "MAP.element") => roleElem
  rule collRole(collMap, "MAP.concat")  => roleConcat
  rule collRole(collSet, "SET.unit")    => roleUnit
  rule collRole(collSet, "SET.element") => roleElem
  rule collRole(collSet, "SET.concat")  => roleConcat
  rule collRole(collList, "LIST.unit")    => roleUnit
  rule collRole(collList, "LIST.element") => roleElem
  rule collRole(collList, "LIST.concat")  => roleConcat
  rule collRole(_, _) => roleOther [owise]
  syntax Dec ::= dec(CollSort, Ctx, Map, List, Map, KorePattern) [function, total, symbol(dec)]
               | decHead(CollSort, CollRole, Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(decHead)]
               | decVal(CollSort, Ctx, Map, List, Map, EvRes)   [function, total, symbol(decVal)]
               | elemDec(CollSort, EvArgs)                      [function, total, symbol(elemDec)]
               | concatDec(Facts, CollSort, Dec, Dec)           [function, total, symbol(concatDec)]
               | crossed(CollSort, KeyV, List, List)            [function, total, symbol(crossed)]
  rule dec(K, Cx, Sg, Stk, Th, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => decHead(K, collRole(K, hookOf(cxAt(Cx), G)), plainHook(Cx, G), Cx, Sg, Stk, Th, G, Ps)
  rule dec(K, Cx, Sg, Stk, Th, P:KorePattern) => decVal(K, Cx, Sg, Stk, Th, ev(Cx, Sg, Stk, Th, P)) [owise]
  rule decHead(K, roleOther, _, Cx, Sg, Stk, Th, G:KoreSymbolId, Ps:KorePatterns) => decVal(K, Cx, Sg, Stk, Th, ev(Cx, Sg, Stk, Th, `kore'App`(G, .KoreSorts, Ps)))
  rule decHead(_, R:CollRole, false, Cx, _, _, _, G:KoreSymbolId, _) => decStop(evStop(unsupported(eqTicket(hookOf(cxAt(Cx), G)))))
    requires R =/=K roleOther
  rule decHead(_, roleUnit, true, _, _, _, _, _, .KorePatterns) => decItems(.List)
  rule decHead(K, roleElem, true, Cx, Sg, Stk, Th, _, Ps:KorePatterns) => elemDec(K, evArgs(Cx, Sg, Stk, Th, Ps))
  rule decHead(K, roleConcat, true, Cx, Sg, Stk, Th, G:KoreSymbolId, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)))
    => concatDec(cxFa(Cx), concatKind(K, Cx, G), dec(K, Cx, Sg, Stk, Th, A), dec(K, Cx, Sg, Stk, Th, B))
  rule decHead(_, _, _, _, _, _, _, _, _) => decStop(evStop(unsupported(ticketUnbuilt()))) [owise]   // the numbers agree: the patterns are valid
  // ev's value at an operand that is no unit, element or concatenation term (a variable, a function's
  // application). One value that is itself a term of K's unit, element or concatenation symbols at
  // c1Sym's signature (standing's, which a match binds or an equation passes on) is read as the
  // written term it is (dec): it denotes one element, the collection of its items, and dec's reading of
  // a term depends on the term alone, so its items are those dec gave where it was built. Any other
  // value (a constructor at a collection sort, kk:t103-ctor-hooked-sort's question; an unnamed value;
  // a term of another collection's symbols) answers ticketCollArg.
  syntax Bool ::= collTermAt(CollSort, Ctx, KorePattern) [function, total, symbol(collTermAt)]
  rule collTermAt(K, Cx, `kore'App`(G:KoreSymbolId, .KoreSorts, _:KorePatterns))
    => c1Sym(cxSy(Cx), cxAt(Cx), G) andBool collRole(K, hookOf(cxAt(Cx), G)) =/=K roleOther
  rule collTermAt(_, _, _) => false [owise]
  rule decVal(_, _, _, _, _, vals(.List)) => decNone
  rule decVal(K, Cx, Sg, Stk, Th, vals(ListItem(V:KorePattern))) => dec(K, Cx, Sg, Stk, Th, V) requires collTermAt(K, Cx, V)
  rule decVal(K, Cx, _, _, _, vals(ListItem(V) Vs)) => decStop(evStop(unsupported(ticketCollArg())))
    requires notBool (Vs ==K .List andBool isKorePattern(V) andBool collTermAt(K, Cx, {V}:>KorePattern))
  rule decVal(_, _, _, _, _, E) => decStop(E) [owise]
  rule elemDec(collMap, argVals(`kore'Patterns`(K:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns)))) => decItems(ListItem(pr(K, V)))
  rule elemDec(collSet, argVals(`kore'Patterns`(E:KorePattern, .KorePatterns))) => decItems(ListItem(E))
  rule elemDec(collList, argVals(`kore'Patterns`(E:KorePattern, .KorePatterns))) => decItems(ListItem(E))
  rule elemDec(_, argNone) => decNone
  rule elemDec(_, argStop(E)) => decStop(E)
  rule elemDec(_, _) => decStop(evStop(unsupported(ticketUnbuilt()))) [owise]
  // A concatenation: an argument with no value decides; else one not known; else the pairs of keys
  // (items) across the two, each pair decided (crossAll).
  rule concatDec(_, _, decNone, _) => decNone
  rule concatDec(_, _, D:Dec, decNone) => decNone requires D =/=K decNone
  rule concatDec(_, _, decStop(E1), decStop(E2)) => decStop(worseEv(E1, E2))
  rule concatDec(_, _, decStop(E), decItems(_)) => decStop(E)
  rule concatDec(_, _, decItems(_), decStop(E)) => decStop(E)
  rule concatDec(Fa, K, decItems(L1), decItems(L2)) => crossed(K, crossAll(Fa, keysOf(K, L1), keysOf(K, L2)), L1, L2) requires K =/=K collList
  // A List's concatenation is total (domains.md:930): the items of the first, then the second's; no
  // pair is crossed, a repeated item being two places of the sequence (kk:t34-collection-values).
  rule concatDec(_, collList, decItems(L1), decItems(L2)) => decItems(L1 L2)
  rule crossed(collMap, kApart, L1, L2) => decItems(L1 L2)
  rule crossed(collMap, kSame, _, _) => decNone   // t36: a key in common, no value
  rule crossed(collSet, kApart, L1, L2) => decItems(L1 L2)
  rule crossed(collSet, kSame, _, _) => decNone   // t35: an item in common, no value
  // Two Set cell collections: with no instance in common, the union (kk:t405-hook-attribute
  // [ruling.kore] (5), at every reading of kk:t207-hook-result-sort); with one, t207 (5)'s open
  // point, at the registry's decided default hook-carries (parameter hook-at-declared-sort;
  // native/DEFAULTS.toml): the Set sort's nilpotence carried to the cell collection's sort, no value.
  rule crossed(collCellSet, kApart, L1, L2) => decItems(L1 L2)
  rule [t207-hook-at-declared-sort]: crossed(collCellSet, kSame, _, _) => decNone
  rule crossed(_, kUndec(why(A:Answer)), _, _) => decStop(evStop(A))
  rule crossed(_, _, _, _) => decStop(evStop(unsupported(ticketUnbuilt()))) [owise]
  syntax List ::= keysOf(CollSort, List) [function, total, symbol(keysOf)]   // the keys of pairs, or the items
  rule keysOf(collSet, L) => L
  rule keysOf(collCellSet, L) => L
  rule keysOf(collMap, .List) => .List
  rule keysOf(collMap, ListItem(pr(K:KorePattern, _)) L) => ListItem(K) keysOf(collMap, L)
  rule keysOf(collMap, ListItem(_) L) => keysOf(collMap, L) [owise]
  rule keysOf(collKItem, _) => .List
  rule keysOf(collList, _) => .List   // never crossed (concatDec)
  rule keysOf(collInt, _) => .List
  rule keysOf(collBool, _) => .List
  rule keysOf(collMInt, _) => .List

  // Two keys (items): kSame, one key; kApart, two; kUndec(W), the facts do not decide, W the
  // answer. Over several pairs (keyJoin): one key in common decides, then an undecided pair (the
  // worse of the Whys), else apart; commutative, so the order of the pairs changes nothing.
  syntax KeyV ::= "kSame"      [symbol(kSame)]
                | "kApart"     [symbol(kApart)]
                | kUndec(Why)  [symbol(kUndec)]
  syntax KeyV ::= crossAll(Facts, List, List)                 [function, total, symbol(crossAll)]
                | crossOne(Facts, KorePattern, List)          [function, total, symbol(crossOne)]
                | keyJoin(KeyV, KeyV)                         [function, total, symbol(keyJoin)]
                | keyBy(Facts, KorePattern, KorePattern)      [function, total, symbol(keyBy)]
                | keyOf(Match, Why)                           [function, total, symbol(keyOf)]
  rule crossAll(_, .List, _) => kApart
  rule crossAll(Fa, ListItem(K:KorePattern) Ks, Bs) => keyJoin(crossOne(Fa, K, Bs), crossAll(Fa, Ks, Bs))
  rule crossAll(Fa, ListItem(_) Ks, Bs) => crossAll(Fa, Ks, Bs) [owise]
  rule crossOne(_, _, .List) => kApart
  rule crossOne(Fa, K:KorePattern, ListItem(B:KorePattern) Bs) => keyJoin(keyBy(Fa, K, B), crossOne(Fa, K, Bs))
  rule crossOne(Fa, K:KorePattern, ListItem(_) Bs) => crossOne(Fa, K, Bs) [owise]
  rule keyJoin(kSame, _) => kSame
  rule keyJoin(kApart, V) => V
  rule keyJoin(kUndec(_), kSame) => kSame
  rule keyJoin(kUndec(W), kApart) => kUndec(W)
  rule keyJoin(kUndec(W1), kUndec(W2)) => kUndec(worse(W1, W2))
  rule keyBy(Fa, K1:KorePattern, K2:KorePattern) => keyOf(match(Fa, K1, K2), worse(valuesIn(Fa, K1), valuesIn(Fa, K2)))
  rule keyOf(matched(_), noWhy) => kSame
  rule keyOf(matched(_), why(A:Answer)) => kUndec(why(A))
  rule keyOf(apart, _) => kApart
  rule keyOf(undecided(A:Answer), _) => kUndec(why(A))

  // The guarded fact (KK-GUARDED-FACT, k-rust-a8's ruling of 2026-11-27). A concatenation term
  // F(A, B), F hooked SET.concat or MAP.concat at t405 [ruling.kore] (2)'s signature (c1Sym), has
  // one value wherever A and B are collections with no item (key) in common: the union
  // (kk:t35-set-concat-overlap [ruling], kk:t36-map-concat [ruling]; the hook gives F that value,
  // one element, kk:t405-hook-attribute [ruling] (A), (B), [ruling.kore] (2) and (4)). It is no
  // written sentence: where A and B share an item the hook gives F no value (t35, t36), so the fact
  // holds only under its guard, and valuesIn asks it only where no written sentence states F's one
  // value (headValueWhy). The guard is proved from the facts kore.k already reads, never from a
  // spelling: the items of A and of B, read through their unit, element and concatenation terms by
  // their hooks (collItems), are crossed pair by pair as a concatenation's are evaluated (crossAll,
  // keyBy: the matcher's apart verdict, so a written apart or one-way fact, or H1's literals of
  // different values, with each item's one value by valuesIn). Every pair apart: the guard holds,
  // noWhy. An undecided pair: its own answer (an open point's openAt(..) or a missing fact's
  // unsupported(..)), which is why the guard is not shown. Any other outcome, an operand no
  // collection term among them: the guard is not shown, and the head's Why stays oneValueWhy's
  // (KK-WAVE0-L3-UNSTATED where F has no functional attribute). Overlap is not the guard's to
  // refuse: valuesIn relies on dec as the single place that refuses it. Every term valuesIn reads
  // in a run is a value the evaluation built, and dec crosses the same item (key) pairs before a
  // concatenation term stands, an item in common giving it no value (crossed, t35 and t36), so no
  // term with a shared item reaches this guard. At a cell collection's sort c1Sym admits the
  // concatenation by kk:t405-hook-attribute [ruling.kore] (5) (cellSym), so the guard reads it
  // there too, where (5) states the union at operands with no instance (key) in common; dec refuses
  // a shared instance there as well (crossed, t207-hook-at-declared-sort). A sentence that applies F is not tested here
  // (plainHook needs the context, not the facts): for the same reason, dec answers such a
  // sentence's ticket before any concatenation term stands (decHead). The operands' own one value
  // is valuesInAll's, beside.
  //
  // The decided row's one value (k-rust-a8's ruling of 2026-11-28). A hook's point that a registry
  // row decides with the value 'some' states exactly one value and names none (../SCHEMA.md 2.2):
  // the operation is a function, so its application there is one element. kore.k writes that
  // decision once, in the hook's value: hookValue answers hUnnamed at the point (section 15's
  // FLOATSLICE: rule t143-zero-result-sign-rest; maxValueFloat's zero, fMaxBy, the text's own
  // statement), and hookApp writes the application itself (hookRestBy, unnamedValue). So the head's
  // one value is read from that same answer, never from a second statement of the row: F an H1 hook
  // at its signature (h1Sym, the dispatch evAppAt takes) whose value at these arguments, read as
  // hookApp reads them (hookArgs), is hUnnamed. A mutation of the row (another value, no value, a
  // residual) changes hookValue's answer, and with it this fact, at once. The fact is F's at this
  // point only: any other arguments (a variable, a value no literal, another point of the hook)
  // read another answer, and the head's Why stays oneValueWhy's. oneValueWhy cannot carry it: it
  // reads a symbol, never its arguments, and the fact holds at the point alone. As for the
  // concatenation's guard, a written sentence wins: where one states F's one value oneValueWhy
  // gives noWhy first (headGuard's first rule); where a sentence applies F, hookApp refuses it
  // (eqTicket, hookBy) before any value is computed, and every term valuesIn and stepValuesIn read
  // in a run is a value the evaluation built, so no application of such an F at the point reaches
  // this case. A concatenation hook (the guard's Bool true) never answers hUnnamed, so the two
  // cases are apart by that Bool.
  syntax Why ::= headValueWhy(Facts, KoreSymbolId, KorePatterns)       [function, total, symbol(headValueWhy)]
               | headGuard(Why, Bool, Facts, KoreSymbolId, KorePatterns) [function, total, symbol(headGuard)]
               | guardBy(Why, KeyV)                                     [function, total, symbol(guardBy)]
               | unnamedBy(Why, Bool)                                   [function, total, symbol(unnamedBy)]
  syntax Bool ::= concatGuarded(Facts, KoreSymbolId)                    [function, total, symbol(concatGuarded)]
                | hookUnnamedAt(Bool, Facts, KoreSymbolId, KorePatterns) [function, total, symbol(hookUnnamedAt)]   // F an H1 hook (h1Sym)
                | hookUnnamedBy(String, HArgs)                          [function, total, symbol(hookUnnamedBy)]
  rule concatGuarded(facts(_, _, _, At, Sy), F:KoreSymbolId)
    => c1Sym(Sy, At, F) andBool (hookOf(At, F) ==String "SET.concat" orBool hookOf(At, F) ==String "MAP.concat")
  rule headValueWhy(Fa, F:KoreSymbolId, Ps:KorePatterns) => headGuard(oneValueWhy(Fa, F), concatGuarded(Fa, F), Fa, F, Ps)
  rule headGuard(noWhy, _, _, _, _) => noWhy
  rule headGuard(W, true, facts(Fu, Di, In, At, Sy), F:KoreSymbolId, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)))
    => guardBy(W, crossItems(facts(Fu, Di, In, At, Sy), collItems(facts(Fu, Di, In, At, Sy), collKindOf(hookOf(At, F)), A),
                                                      collItems(facts(Fu, Di, In, At, Sy), collKindOf(hookOf(At, F)), B)))
    requires W =/=K noWhy
  rule headGuard(W, false, facts(Fu, Di, In, At, Sy), F:KoreSymbolId, Ps:KorePatterns)
    => unnamedBy(W, hookUnnamedAt(h1Sym(Sy, At, F), facts(Fu, Di, In, At, Sy), F, Ps))
    requires W =/=K noWhy
  rule headGuard(W, _, _, _, _) => W [owise]
  rule unnamedBy(_, true) => noWhy
  rule unnamedBy(W, false) => W
  rule hookUnnamedAt(true, facts(Fu, Di, In, At, Sy), F:KoreSymbolId, Ps:KorePatterns)
    => hookUnnamedBy(hookOf(At, F), unnTotal(oneValueWhy(facts(Fu, Di, In, At, Sy), F) ==K noWhy, hookArgs(facts(Fu, Di, In, At, Sy), hookOf(At, F), Ps)))
  rule hookUnnamedAt(false, _, _, _) => false
  rule hookUnnamedBy(H, hargs(L)) => isUnnHVal(hookValue(H, L))   // hUnnamed, or FLOATZERO's hZeroAny and hF2s (section 15)
  rule hookUnnamedBy(H, hargsUnnamed) => unnValue(H) ==K hUnnamed   // at an unnamed argument (KDUNNAMED, section 11)
  rule hookUnnamedBy(_, _) => false [owise]
  rule guardBy(_, kApart) => noWhy
  rule guardBy(_, kUndec(W:Why)) => W
  rule guardBy(W, _) => W [owise]   // the guard not shown, kNoItems among them; no shared item reaches here (dec refuses it)
  // The items of a collection term (the keys of a map's pairs), read by the hooks of its unit,
  // element and concatenation symbols at c1Sym's signature; itemsNone at any other pattern (a
  // variable, an unnamed value, a symbol of another hook), where no item is known.
  syntax ItemsOf ::= itemsOk(List) [symbol(itemsOk)]
                   | "itemsNone"   [symbol(itemsNone)]
  syntax ItemsOf ::= collItems(Facts, CollSort, KorePattern)            [function, total, symbol(collItems)]
                   | itemsBy(Facts, CollSort, CollRole, KorePatterns)   [function, total, symbol(itemsBy)]
                   | itemsJoin(ItemsOf, ItemsOf)                        [function, total, symbol(itemsJoin)]
  syntax KeyV ::= "kNoItems" [symbol(kNoItems)]
  syntax KeyV ::= crossItems(Facts, ItemsOf, ItemsOf) [function, total, symbol(crossItems)]
  rule collItems(facts(Fu, Di, In, At, Sy), K, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => itemsBy(facts(Fu, Di, In, At, Sy), K, collRole(K, hookOf(At, G)), Ps)
    requires c1Sym(Sy, At, G)
  rule collItems(_, _, _) => itemsNone [owise]
  rule itemsBy(_, _, roleUnit, .KorePatterns) => itemsOk(.List)
  rule itemsBy(_, collSet, roleElem, `kore'Patterns`(E:KorePattern, .KorePatterns)) => itemsOk(ListItem(E))
  rule itemsBy(_, collMap, roleElem, `kore'Patterns`(Kk:KorePattern, `kore'Patterns`(_:KorePattern, .KorePatterns))) => itemsOk(ListItem(Kk))
  rule itemsBy(Fa, K, roleConcat, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)))
    => itemsJoin(collItems(Fa, K, A), collItems(Fa, K, B))
  rule itemsBy(_, _, _, _) => itemsNone [owise]
  rule itemsJoin(itemsOk(L1), itemsOk(L2)) => itemsOk(L1 L2)
  rule itemsJoin(_, _) => itemsNone [owise]
  rule crossItems(Fa, itemsOk(L1), itemsOk(L2)) => crossAll(Fa, L1, L2)
  rule crossItems(_, _, _) => kNoItems [owise]

  // A value computed from a collection's items (lane RESID2): LIST.size, LIST.get, LIST.update and
  // LIST.range (listBy), MAP.lookup (lookupDec) and SET.choice and MAP.choice (choiceDec, section
  // 12b). Each reads its collection's items and its other arguments as evaluated values. One of them
  // may be, or hold, a residual of unknown definedness R (t13's rest, a hook's rest; section 8's
  // pResid): one element in some interpretations, none in others. Where R denotes nothing, the
  // element, pair or argument holding it denotes nothing (a symbol applied to the empty set gives the
  // empty set), so the collection, and the hook's application to it, denotes nothing too. A value V
  // that holds R (an application path down to it) denotes nothing exactly there, so V is the
  // application in every model: size's Int, an item get gives that is not R, an update that
  // replaces R, a range that cuts R off, a lookup of another key or a choice of another key does
  // not hold it, and denotes its element also where the application has none. Such a value is
  // conditioned on R's definedness, which kore.k does not write: silentAnswer, as at a step whose
  // successor drops R (residsKeptWhy, section 8, whose allHeldIn this reads). No value (an index off
  // the list, a key no key of the map) is none in every model and passes, as does every stop
  // (the fork that marks R among them). A collection term that stands (standing) and LIST.push hold
  // every item they read, and are not read here. A residual whose definedness is decided
  // (resDefined: one element in every model, section 7's classes) denotes something wherever the
  // application does, and is not read (unknownResids), as at a step.
  // keptOf is the one check (lane RESID3): a value that replaces an application must hold every
  // residual of unknown definedness its arguments' values hold. It is read where a value is chosen
  // from arguments read as values without their one-value facts: the collection hooks above and
  // KEQUAL.ite (iteKept, section 16). Elsewhere it cannot fail, so it is not wired there: a
  // constructor's value is its application to every argument's value, and the unit law drops only
  // the unit constant, which is no residual; an equation's value (apply, section 7), KEQUAL.eq and
  // .ne (keqArgs, section 11) are reached only where valuesIn finds a one-value fact of every
  // application in the arguments, which a residual of unknown definedness has none of (its symbol
  // with one would denote one element in every model); every other H1 hook needs \dv arguments
  // (argTicket), and a residual is none. ev's application rules (t405-hook-anywhere, and evParam
  // for ite at its sorts), where every such value replaces its application, do not hold the
  // arguments' values (a collection hook reads its collection through dec, ite through its own
  // three evaluations), and reading them there again would evaluate each argument twice at every
  // depth. The check is of one application's value, not of the term around it: where the rest of
  // the right side still holds R (r2(ite(true, a, R), R)), the end would carry the condition, and
  // keptOf's silentAnswer there is a weaker claim than the end (accepted as weaker-sound, a8
  // 2026-11-28; the lift is ticket KK-RESID-KEPT-WHOLE-SUCCESSOR). A new C1 or H-class hook, or a
  // new route by which a value replaces an application, must be wired to keptOf, or this argument
  // extended to it, in the same change: otherwise the argument lapses silently.
  syntax EvRes ::= keptOf(List, EvRes)                              [function, total, symbol(keptOf)]
                 | lookupDec(Map, Facts, KoreSort, Dec, EvArgs)      [function, total, symbol(lookupDec)]
  syntax List  ::= itemResids(Map, List)                             [function, total, symbol(itemResids)]
                 | decResids(Map, Dec)                               [function, total, symbol(decResids)]
                 | argResids(Map, EvArgs)                            [function, total, symbol(argResids)]
                 | evResids(Map, EvRes)                              [function, total, symbol(evResids)]
  rule keptOf(Ds, vals(ListItem(V:KorePattern))) => #if allHeldIn(Ds, V) #then vals(ListItem(V)) #else evStop(silentAnswer()) #fi
  rule keptOf(_, E) => E [owise]
  rule evResids(Sg, vals(ListItem(V:KorePattern))) => unknownResids(Sg, V)
  rule evResids(_, _) => .List [owise]
  rule itemResids(_, .List) => .List
  rule itemResids(Sg, ListItem(pr(K:KorePattern, V:KorePattern)) Es) => unknownResids(Sg, K) unknownResids(Sg, V) itemResids(Sg, Es)
  rule itemResids(Sg, ListItem(P:KorePattern) Es) => unknownResids(Sg, P) itemResids(Sg, Es)
  rule itemResids(Sg, ListItem(_) Es) => itemResids(Sg, Es) [owise]
  rule decResids(Sg, decItems(Es)) => itemResids(Sg, Es)
  rule decResids(_, _) => .List [owise]
  rule argResids(Sg, argVals(Vs:KorePatterns)) => unknownResidsAll(Sg, Vs)
  rule argResids(_, _) => .List [owise]
  rule lookupDec(Sg, Fa, R:KoreSort, D, A) => keptOf(decResids(Sg, D) argResids(Sg, A), lookupBy(Fa, R, D, A))

  // M[K] (kk:t37-map-lookup-missing): the value of the pair whose key is one key with K; none where
  // every key is apart from K; an undecided pair's answer otherwise. R is the lookup's result sort.
  syntax LookV ::= lookFound(KorePattern) [symbol(lookFound)]
                 | "lookNone"             [symbol(lookNone)]
                 | lookUndec(Why)         [symbol(lookUndec)]
  syntax LookV ::= lookIn(Facts, List, KorePattern) [function, total, symbol(lookIn)]
                 | lookJoin(LookV, LookV)           [function, total, symbol(lookJoin)]
                 | lookOf(KeyV, KorePattern)        [function, total, symbol(lookOf)]
  syntax EvRes ::= lookupBy(Facts, KoreSort, Dec, EvArgs) [function, total, symbol(lookupBy)]
                 | lookAt(KoreSort, LookV)                [function, total, symbol(lookAt)]
  rule lookupBy(_, _, _, argNone) => vals(.List)
  rule lookupBy(_, _, decNone, A:EvArgs) => vals(.List) requires A =/=K argNone
  rule lookupBy(_, _, decStop(E), argVals(_)) => E
  rule lookupBy(_, _, decStop(E1), argStop(E2)) => worseEv(E1, E2)
  rule lookupBy(_, _, decItems(_), argStop(E)) => E
  rule lookupBy(Fa, R:KoreSort, decItems(Ps), argVals(`kore'Patterns`(K:KorePattern, .KorePatterns))) => lookAt(R, lookIn(Fa, Ps, K))
  rule lookupBy(_, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]
  rule lookIn(_, .List, _) => lookNone
  rule lookIn(Fa, ListItem(pr(Ki:KorePattern, Vi:KorePattern)) Ps, K:KorePattern) => lookJoin(lookOf(keyBy(Fa, Ki, K), Vi), lookIn(Fa, Ps, K))
  rule lookIn(Fa, ListItem(_) Ps, K:KorePattern) => lookIn(Fa, Ps, K) [owise]
  rule lookOf(kSame, V:KorePattern) => lookFound(V)
  rule lookOf(kApart, _) => lookNone
  rule lookOf(kUndec(W), _) => lookUndec(W)
  rule lookJoin(lookFound(V), _) => lookFound(V)
  rule lookJoin(lookNone, L) => L
  rule lookJoin(lookUndec(_), lookFound(V)) => lookFound(V)
  rule lookJoin(lookUndec(W), lookNone) => lookUndec(W)
  rule lookJoin(lookUndec(W1), lookUndec(W2)) => lookUndec(worse(W1, W2))
  rule lookAt(_, lookFound(V:KorePattern)) => vals(ListItem(V))
  rule lookAt(_, lookNone) => vals(.List)   // t37: no key of the map, no value
  rule lookAt(_, lookUndec(why(A:Answer))) => evStop(A)
  rule lookAt(_, _) => evStop(unsupported(ticketUnbuilt())) [owise]

  // LIST (node COLLSLICE, k-rust-a8's order; HOOK-PLAN 5 (b)). A List value is the finite sequence
  // kk:t34-collection-values rules: the items of its unit, element and concatenation terms in their
  // written order (dec, collList), so a nest of the concatenation or a unit among its operands
  // changes no value. The values these hooks have at t405 [ruling.kore] (2)'s signature (cSigOf):
  //   - the unit, the element and the concatenation are total: the empty sequence, the one item, the
  //     items of the first then of the second (domains.md:930-946);
  //   - size(L) is the number of L's items, an Int (1039);
  //   - L[I] is the item at I, 0-indexed from the front where I >= 0 and -1-indexed from the end where
  //     I < 0 (960-963); L[I <- V] is L with the item at I replaced by V, at 0 <= I < size(L) (974-975).
  // At an index off the list, and at L[I <- V] with a negative I within the list's length, K's text
  // states nothing: kk:t356-list-off-range's points, read at the registry's decided default no-value
  // (parameter list-off-range; native/DEFAULTS.toml), each in a labelled rule of its own: L[I] off
  // the list (t356-list-get-off-range), L[I <- V] off the list (t356-list-update-off-range), and
  // L[I <- V] at -size(L) <= I < 0 (t356-list-update-from-back), where the reading from-back-update
  // gives the item at size(L) + I replaced. The index is read as a literal of Int (litOf, t405
  // [ruling.kore] (3)); another value is the hook's literal or argument ticket, as at H1's hooks.
  // L[I <- V]'s value is written as L's own term, its element at I applied to V (replAt), so a
  // result sort other than L's is not read (the gate's ticket). A sentence that applies the symbol is
  // KK-WAVE0-S2-HOOK-EQ's, as at MAP.lookup.
  syntax Bool ::= listOp(String) [function, total, symbol(listOp)]
  rule listOp(H) => H ==String "LIST.get" orBool H ==String "LIST.update" orBool H ==String "LIST.size" orBool H ==String "LIST.range"
                    orBool H ==String "LIST.updateAll" orBool H ==String "LIST.fill" orBool H ==String "LIST.getMInt" orBool H ==String "LIST.updateMInt"   // lane KDLIST, below
  syntax IdxOf ::= idx(Int)        [symbol(idx)]
                 | idxStop(EvRes)  [symbol(idxStop)]
  syntax IdxOf ::= idxOf(Map, String, KorePattern) [function, total, symbol(idxOf)]
                 | idxLit(String, DvLit)            [function, total, symbol(idxLit)]
  rule idxOf(At, H, \dv { S:KoreSort } ( L:KoreString )) => idxLit(H, litOf(At, S, L))
  rule idxOf(_, H, _) => idxStop(evStop(unsupported(argTicket(H)))) [owise]
  rule idxLit(_, dvLitInt(I)) => idx(I)
  rule idxLit(H, _) => idxStop(evStop(unsupported(litTicket(H)))) [owise]
  syntax EvRes ::= listAt(String, Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns)               [function, total, symbol(listAt)]
                 | listBy(String, Ctx, Map, List, Map, KoreSymbolId, KorePattern, Dec, EvArgs)         [function, total, symbol(listBy)]
                 | listVal(String, Ctx, Map, List, Map, KoreSymbolId, KorePattern, List, KorePatterns) [function, total, symbol(listVal)]
                 | getAt(IdxOf, List)                                                                  [function, total, symbol(getAt)]
                 | updAt(IdxOf, List, Map, KorePattern, KorePattern)                                   [function, total, symbol(updAt)]
  rule listAt(H, false, _, _, _, _, _, _) => evStop(unsupported(eqTicket(H)))
  rule listAt(H, true, Cx, Sg, Stk, Th, F:KoreSymbolId, `kore'Patterns`(L:KorePattern, Ps:KorePatterns))
    => listBy(H, Cx, Sg, Stk, Th, F, L, dec(collList, Cx, Sg, Stk, Th, L), evArgs(Cx, Sg, Stk, Th, Ps))
  rule listAt(_, _, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // one list argument, by the signature: none reaches it
  rule listBy(_, _, _, _, _, _, _, _, argNone) => vals(.List)
  rule listBy(_, _, _, _, _, _, _, decNone, A:EvArgs) => vals(.List) requires A =/=K argNone
  rule listBy(_, _, _, _, _, _, _, decStop(E), argVals(_)) => E
  rule listBy(_, _, _, _, _, _, _, decStop(E1), argStop(E2)) => worseEv(E1, E2)
  rule listBy(_, _, _, _, _, _, _, decItems(_), argStop(E)) => E
  rule listBy(H, Cx, Sg, Stk, Th, F:KoreSymbolId, L:KorePattern, decItems(Es), argVals(Vs:KorePatterns))
    => keptOf(itemResids(Sg, Es) unknownResidsAll(Sg, Vs), listVal(H, Cx, Sg, Stk, Th, F, L, Es, Vs))
  rule listBy(_, _, _, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]
  rule listVal("LIST.size", Cx, _, _, _, F:KoreSymbolId, _, Es, .KorePatterns) => vals(ListItem(intDv(resultOf({cxSy(Cx)::Map [ F ]}:>SymDecl), size(Es)::Int)))
    requires F in_keys(cxSy(Cx))
  rule listVal("LIST.get", Cx, _, _, _, _, _, Es, `kore'Patterns`(I:KorePattern, .KorePatterns)) => getAt(idxOf(cxAt(Cx), "LIST.get", I), Es)
  rule listVal("LIST.update", Cx, Sg, Stk, Th, F:KoreSymbolId, L:KorePattern, Es, `kore'Patterns`(I:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns)))
    => updAt(idxOf(cxAt(Cx), "LIST.update", I), Es, cxAt(Cx), standTerm(collList, Cx, Sg, Stk, Th, L), V)
    requires F in_keys(cxSy(Cx)) andBool sameAsFirst({cxSy(Cx)::Map [ F ]}:>SymDecl)
  rule listVal("LIST.update", Cx, _, _, _, F:KoreSymbolId, _, _, `kore'Patterns`(_:KorePattern, `kore'Patterns`(_:KorePattern, .KorePatterns)))
    => evStop(unsupported(ticketHook()))   // a result sort other than the list's
    requires notBool (F in_keys(cxSy(Cx)) andBool sameAsFirst({cxSy(Cx)::Map [ F ]}:>SymDecl))
  rule listVal("LIST.range", Cx, Sg, Stk, Th, F:KoreSymbolId, L:KorePattern, Es, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)))
    => rangeAt(idxOf(cxAt(Cx), "LIST.range", A), idxOf(cxAt(Cx), "LIST.range", B), size(Es), Cx, resultAt(cxSy(Cx), F), standTerm(collList, Cx, Sg, Stk, Th, L))
    requires sameFirstAt(cxSy(Cx), F)
  rule listVal("LIST.range", Cx, _, _, _, F:KoreSymbolId, _, _, `kore'Patterns`(_:KorePattern, `kore'Patterns`(_:KorePattern, .KorePatterns)))
    => evStop(unsupported(ticketHook()))   // a result sort other than the list's, as at LIST.update
    requires notBool sameFirstAt(cxSy(Cx), F)
  rule listVal(_, _, _, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]
  rule getAt(idxStop(E), _) => E
  rule getAt(idx(I), Es) => vals(ListItem(Es:List [ I:Int ])) requires 0 <=Int I andBool I <Int size(Es)
  rule getAt(idx(I), Es) => vals(ListItem(Es:List [ size(Es) +Int I ])) requires I <Int 0 andBool 0 <=Int size(Es) +Int I
  // Off the list: from the front past its end, or from the back past its start. Each case names
  // I's sign, as the two equations before do, so the three are told apart by their literals; as a
  // size is never negative, it is the same as size(Es) <=Int I orBool size(Es) +Int I <Int 0.
  rule [t356-list-get-off-range]: getAt(idx(I), Es) => vals(.List) requires (0 <=Int I andBool size(Es) <=Int I) orBool (I <Int 0 andBool size(Es) +Int I <Int 0)
  rule updAt(idxStop(E), _, _, _, _) => E
  rule updAt(idx(I), Es, At, T:KorePattern, V:KorePattern) => vals(ListItem(replOut(replAt(At, T, I, V)))) requires 0 <=Int I andBool I <Int size(Es)
  rule [t356-list-update-from-back]: updAt(idx(I), Es, _, _, _) => vals(.List) requires I <Int 0 andBool 0 <=Int size(Es) +Int I
  rule [t356-list-update-off-range]: updAt(idx(I), Es, _, _, _) => vals(.List) requires (0 <=Int I andBool size(Es) <=Int I) orBool (I <Int 0 andBool size(Es) +Int I <Int 0)   // as getAt's
  syntax Bool ::= sameAsFirst(SymDecl) [function, total, symbol(sameAsFirst)]
  rule sameAsFirst(sym(_, `kore'Sorts`(A:KoreSort, _:KoreSorts), R:KoreSort, _)) => A ==K R
  rule sameAsFirst(_) => false [owise]
  // A list term with the element at index N (counted over its items in order) applied to V: repl(T, M),
  // M what is left of N after T's items (negative once the element is met).
  syntax Repl ::= repl(KorePattern, Int) [symbol(repl)]
  syntax Repl ::= replAt(Map, KorePattern, Int, KorePattern)                         [function, total, symbol(replAt)]
                | replBy(CollRole, Map, KoreSymbolId, KorePatterns, Int, KorePattern) [function, total, symbol(replBy)]
                | replCat(KoreSymbolId, Repl, Map, KorePattern, KorePattern)          [function, total, symbol(replCat)]
                | replJoin(KoreSymbolId, KorePattern, Repl)                           [function, total, symbol(replJoin)]
  syntax KorePattern ::= replOut(Repl) [function, total, symbol(replOut)]
  rule replAt(At, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns), N, V:KorePattern) => replBy(collRole(collList, hookOf(At, G)), At, G, Ps, N, V)
  rule replAt(_, P:KorePattern, N, _) => repl(P, N) [owise]
  rule replBy(roleElem, _, G:KoreSymbolId, _, 0, V:KorePattern) => repl(`kore'App`(G, .KoreSorts, `kore'Patterns`(V, .KorePatterns)), -1)
  rule replBy(roleElem, _, G:KoreSymbolId, Ps:KorePatterns, N, _) => repl(`kore'App`(G, .KoreSorts, Ps), N -Int 1) requires N =/=Int 0
  rule replBy(roleConcat, At, G:KoreSymbolId, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)), N, V:KorePattern)
    => replCat(G, replAt(At, A, N, V), At, B, V)
  rule replBy(_, _, G:KoreSymbolId, Ps:KorePatterns, N, _) => repl(`kore'App`(G, .KoreSorts, Ps), N) [owise]   // the unit
  rule replCat(G:KoreSymbolId, repl(A:KorePattern, N), At, B:KorePattern, V:KorePattern) => replJoin(G, A, replAt(At, B, N, V))
  rule replCat(_, R, _, _, _) => R [owise]
  rule replJoin(G:KoreSymbolId, A:KorePattern, repl(B:KorePattern, N)) => repl(`kore'App`(G, .KoreSorts, `kore'Patterns`(A, `kore'Patterns`(B, .KorePatterns))), N)
  rule replJoin(_, A:KorePattern, _) => repl(A, -1) [owise]
  rule replOut(repl(P:KorePattern, _)) => P

  // LIST.range and LIST.push (domains.md:949-956, 1010-1018), at t405 [ruling.kore] (2)'s signature
  // (cSigOf), the result at the list's own sort (sameFirstAt, sameSecondAt; another result sort is
  // the gate's ticket, as at LIST.update).
  //   - range(L, A, B) removes A items from the front of L and B from the back (1012-1014): at
  //     0 <= A, 0 <= B and A + B <= size(L), the items of L at the indices A to size(L) - B - 1. Else
  //     there are not A and B items to remove, or a negative number of them, and the sentence
  //     describes no list: kk:t356-list-off-range (1)'s range points, read at the registry's decided
  //     default no-value (parameter list-off-range; native/DEFAULTS.toml), rule
  //     [t356-list-range-off-range]. from-back-update states nothing of range (t356's reading: each
  //     of the other points is what the interpretation gives), as rest.
  //   - pushList(K, L) adds K to the front of L (951), total (954): the sequence K then L's items.
  // Each value is written in the list sort's own symbols, as L[I <- V]'s is: range's as L's term with
  // the items outside the kept indices cut away (cutAt), a concatenation that keeps one operand's items
  // alone written as that operand; push's as the concatenation of the element at K and L's term. Where
  // no item is kept, the empty sequence is written as the unit the sort's unit{}() attribute names; the
  // concatenation and element are those its concat{}() and element{}() attributes name. Each is read
  // by its declaration and hook, never a name: one symbol named by the attribute, at c1Sym's signature
  // with the role of its hook, and the sort as result (listSym). Where the sort names none, the value
  // has no writing in the text's symbols, KK-WAVE0-S2-LIST-UNWRITTEN.
  syntax String ::= ticketListUnwritten() [function, total, symbol(ticketListUnwritten)]   // a List value the sort names no unit, element or concatenation to write
  rule ticketListUnwritten() => "KK-WAVE0-S2-LIST-UNWRITTEN"
  syntax Bool ::= sameFirstAt(Map, KoreSymbolId)  [function, total, symbol(sameFirstAt)]
                | sameSecondAt(Map, KoreSymbolId) [function, total, symbol(sameSecondAt)]
                | sameSecond(SymDecl)             [function, total, symbol(sameSecond)]
  rule sameFirstAt(Sy, F:KoreSymbolId) => sameAsFirst({Sy:Map [ F ]}:>SymDecl) requires F in_keys(Sy)
  rule sameFirstAt(_, _) => false [owise]
  rule sameSecondAt(Sy, F:KoreSymbolId) => sameSecond({Sy:Map [ F ]}:>SymDecl) requires F in_keys(Sy)
  rule sameSecondAt(_, _) => false [owise]
  rule sameSecond(sym(_, `kore'Sorts`(_:KoreSort, `kore'Sorts`(B:KoreSort, _:KoreSorts)), R:KoreSort, _)) => B ==K R
  rule sameSecond(_) => false [owise]
  syntax KoreSort ::= resultAt(Map, KoreSymbolId) [function, total, symbol(resultAt)]
  rule resultAt(Sy, F:KoreSymbolId) => resultOf({Sy:Map [ F ]}:>SymDecl) requires F in_keys(Sy)
  rule resultAt(_, _) => kitemSort() [owise]   // F is declared wherever it is applied: none reaches it

  // The symbol a List sort's attribute Nm (unit, element or concat) names, as elemOf reads element{}():
  // one symbol, at c1Sym's signature, hooked with the role R in collList, its result the sort S.
  syntax ElemOf ::= attrSymOf(List, KoreId, ElemOf) [function, total, symbol(attrSymOf)]
  rule attrSymOf(.List, _, E) => E
  rule attrSymOf(ListItem(A:KoreApp) L, Nm:KoreId, E) => attrSymOf(L, Nm, elemStep(E, elemNamed(A))) requires attrNamed(A, Nm)
  rule attrSymOf(ListItem(_) L, Nm:KoreId, E) => attrSymOf(L, Nm, E) [owise]
  syntax ElemOf ::= listSym(Ctx, KoreSort, KoreId, CollRole) [function, total, symbol(listSym)]
                  | listSymBy(Ctx, KoreSort, CollRole, ElemOf) [function, total, symbol(listSymBy)]
  rule listSym(Cx, `kore'Sort'App`(N:KoreId, .KoreSorts), Nm:KoreId, R) => listSymBy(Cx, `kore'Sort'App`(N, .KoreSorts), R, attrSymOf({cxAt(Cx)::Map [ N ]}:>List, Nm, noElem))
    requires N in_keys(cxAt(Cx))
  rule listSym(_, _, _, _) => noElem [owise]
  rule listSymBy(Cx, S:KoreSort, R, elemIs(G:KoreSymbolId)) => elemIs(G)
    requires c1Sym(cxSy(Cx), cxAt(Cx), G) andBool collRole(collList, hookOf(cxAt(Cx), G)) ==K R andBool resultAt(cxSy(Cx), G) ==K S
  rule listSymBy(_, _, _, _) => noElem [owise]

  // range: the indices' literals, then the point.
  syntax EvRes ::= rangeAt(IdxOf, IdxOf, Int, Ctx, KoreSort, KorePattern) [function, total, symbol(rangeAt)]
                 | rangeOut(Ctx, KoreSort, Cut)                           [function, total, symbol(rangeOut)]
                 | listUnitOut(ElemOf)                                    [function, total, symbol(listUnitOut)]
  rule rangeAt(idxStop(E), _, _, _, _, _) => E
  rule rangeAt(idx(_), idxStop(E), _, _, _, _) => E
  rule rangeAt(idx(A), idx(B), N, Cx, S:KoreSort, T:KorePattern) => rangeOut(Cx, S, cutAt(cxAt(Cx), T, A, N -Int B))
    requires 0 <=Int A andBool 0 <=Int B andBool A +Int B <=Int N
  rule [t356-list-range-off-range]: rangeAt(idx(A), idx(B), N, _, _, _) => vals(.List) requires A <Int 0 orBool B <Int 0 orBool N <Int A +Int B
  rule rangeOut(_, _, cutR(slTerm(P:KorePattern), _)) => vals(ListItem(P))
  rule rangeOut(Cx, S:KoreSort, cutR(slNone, _)) => listUnitOut(listSym(Cx, S, #token("unit", "KoreId"), roleUnit))
  rule rangeOut(_, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // standTerm gave a list term: none reaches it
  rule listUnitOut(elemIs(U:KoreSymbolId)) => vals(ListItem(`kore'App`(U, .KoreSorts, .KorePatterns)))
  rule listUnitOut(_) => evStop(unsupported(ticketListUnwritten())) [owise]
  // A list term with only its items at the indices Lo to Hi - 1 (counted over its items in order)
  // kept: cutR(S, M), S the kept part (slNone where no item of the term is kept) and M the term's
  // number of items.
  syntax Slice ::= slTerm(KorePattern) [symbol(slTerm)]
                 | "slNone"            [symbol(slNone)]
                 | "slBad"             [symbol(slBad)]
  syntax Cut ::= cutR(Slice, Int) [symbol(cutR)]
  syntax Cut ::= cutAt(Map, KorePattern, Int, Int)                             [function, total, symbol(cutAt)]
               | cutBy(CollRole, Map, KoreSymbolId, KorePatterns, Int, Int)    [function, total, symbol(cutBy)]
               | cutCat(KoreSymbolId, Cut, Map, KorePattern, Int, Int)         [function, total, symbol(cutCat)]
               | cutJoin(KoreSymbolId, Slice, Int, Cut)                        [function, total, symbol(cutJoin)]
  rule cutAt(At, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns), Lo, Hi) => cutBy(collRole(collList, hookOf(At, G)), At, G, Ps, Lo, Hi)
  rule cutAt(_, _, _, _) => cutR(slBad, 0) [owise]
  rule cutBy(roleUnit, _, _, _, _, _) => cutR(slNone, 0)
  rule cutBy(roleElem, _, G:KoreSymbolId, Ps:KorePatterns, Lo, Hi) => cutR(slTerm(`kore'App`(G, .KoreSorts, Ps)), 1) requires Lo <=Int 0 andBool 0 <Int Hi
  rule cutBy(roleElem, _, _, _, Lo, Hi) => cutR(slNone, 1) requires 0 <Int Lo orBool Hi <=Int 0
  rule cutBy(roleConcat, At, G:KoreSymbolId, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)), Lo, Hi)
    => cutCat(G, cutAt(At, A, Lo, Hi), At, B, Lo, Hi)
  rule cutBy(_, _, _, _, _, _) => cutR(slBad, 0) [owise]
  rule cutCat(G:KoreSymbolId, cutR(S1, N1), At, B:KorePattern, Lo, Hi) => cutJoin(G, S1, N1, cutAt(At, B, Lo -Int N1, Hi -Int N1)) requires S1 =/=K slBad
  rule cutCat(_, _, _, _, _, _) => cutR(slBad, 0) [owise]
  rule cutJoin(G:KoreSymbolId, slTerm(P:KorePattern), N1, cutR(slTerm(Q:KorePattern), N2))
    => cutR(slTerm(`kore'App`(G, .KoreSorts, `kore'Patterns`(P, `kore'Patterns`(Q, .KorePatterns)))), N1 +Int N2)
  rule cutJoin(_, slTerm(P:KorePattern), N1, cutR(slNone, N2)) => cutR(slTerm(P), N1 +Int N2)
  rule cutJoin(_, slNone, N1, cutR(slTerm(Q:KorePattern), N2)) => cutR(slTerm(Q), N1 +Int N2)
  rule cutJoin(_, slNone, N1, cutR(slNone, N2)) => cutR(slNone, N1 +Int N2)
  rule cutJoin(_, _, _, _) => cutR(slBad, 0) [owise]

  // push: K's value and L's items, as listAt reads a list's (dec), then the term.
  syntax EvRes ::= pushAt(Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns)              [function, total, symbol(pushAt)]
                 | pushBy(Ctx, Map, List, Map, KoreSymbolId, KorePattern, Dec, EvArgs)       [function, total, symbol(pushBy)]
                 | pushOut(ElemOf, ElemOf, KorePattern, KorePattern)                         [function, total, symbol(pushOut)]
  rule pushAt(false, _, _, _, _, _, _) => evStop(unsupported(eqTicket("LIST.push")))
  rule pushAt(true, Cx, Sg, Stk, Th, F:KoreSymbolId, `kore'Patterns`(V:KorePattern, `kore'Patterns`(L:KorePattern, .KorePatterns)))
    => pushBy(Cx, Sg, Stk, Th, F, L, dec(collList, Cx, Sg, Stk, Th, L), evArgs(Cx, Sg, Stk, Th, `kore'Patterns`(V, .KorePatterns)))
    requires sameSecondAt(cxSy(Cx), F)
  rule pushAt(true, Cx, _, _, _, F:KoreSymbolId, `kore'Patterns`(_:KorePattern, `kore'Patterns`(_:KorePattern, .KorePatterns)))
    => evStop(unsupported(ticketHook()))   // a result sort other than the list's, as at LIST.update
    requires notBool sameSecondAt(cxSy(Cx), F)
  rule pushAt(_, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // two places, by the signature: none reaches it
  rule pushBy(_, _, _, _, _, _, _, argNone) => vals(.List)
  rule pushBy(_, _, _, _, _, _, decNone, A:EvArgs) => vals(.List) requires A =/=K argNone
  rule pushBy(_, _, _, _, _, _, decStop(E), argVals(_)) => E
  rule pushBy(_, _, _, _, _, _, decStop(E1), argStop(E2)) => worseEv(E1, E2)
  rule pushBy(_, _, _, _, _, _, decItems(_), argStop(E)) => E
  rule pushBy(Cx, Sg, Stk, Th, F:KoreSymbolId, L:KorePattern, decItems(_), argVals(`kore'Patterns`(V:KorePattern, .KorePatterns)))
    => pushOut(listSym(Cx, resultAt(cxSy(Cx), F), #token("concat", "KoreId"), roleConcat), listSym(Cx, resultAt(cxSy(Cx), F), #token("element", "KoreId"), roleElem),
               V, standTerm(collList, Cx, Sg, Stk, Th, L))
  rule pushBy(_, _, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]
  rule pushOut(elemIs(C:KoreSymbolId), elemIs(E:KoreSymbolId), V:KorePattern, T:KorePattern)
    => vals(ListItem(`kore'App`(C, .KoreSorts, `kore'Patterns`(`kore'App`(E, .KoreSorts, `kore'Patterns`(V, .KorePatterns)), `kore'Patterns`(T, .KorePatterns)))))
  rule pushOut(_, _, _, _) => evStop(unsupported(ticketListUnwritten())) [owise]

  // LIST's remaining hooks (lane KDLIST): LIST.make, LIST.updateAll, LIST.fill, LIST.getMInt,
  // LIST.updateMInt and LIST.in, at t405 [ruling.kore] (2)'s signature (cSigOf; an MInt place a sort
  // hooked MINT.MInt, collMInt), read as section 12's other LIST hooks are: the list by dec, the
  // other arguments evaluated (listAt, listBy, or makeAt and inAt where no list stands first), each
  // value checked by keptOf, a sentence applying the symbol KK-WAVE0-S2-HOOK-EQ's. An Int index or
  // count is an Int literal (idxOf); an MInt index an MInt literal, read as dvLitMInt(N, U) (MINTSLICE,
  // section 11), U its unsigned reading.
  //   - makeList(N, V) is the list of N items each V (domains.md:984-985), at N >= 0: the host's
  //     makeList over V, written in the result sort's own symbols (collOut at collList). No list has a
  //     negative number of items: kk:t356-list-off-range (1), the registry's decided default no-value
  //     (parameter list-off-range; native/DEFAULTS.toml), rule [t356-list-make-off-range].
  //     from-back-update states nothing of makeList, as rest.
  //   - updateList(D, I, S) is D with the size(S) items from index I replaced by S's (993-995), at
  //     0 <= I and I + size(S) <= size(D): written as D's own term, each element at I + j applied to
  //     S's j-th item (replAll over replAt, as L[I <- V] is written). I + size(S) > size(D) is the
  //     "exception" of t356 (2), and a negative I is t356 (3)'s or (4)'s point: no value under the
  //     default, at (4)'s window (-size(D) <= I, I + size(S) <= 0), where from-back-update counts I
  //     from the end, rule [t356-list-update-all-from-back], elsewhere [t356-list-update-all-off-range].
  //   - fillList(L, I, N, V) is L with the N items from index I replaced by V (1003-1004), at 0 <= I,
  //     0 <= N and I + N <= size(L): the host's makeList(N, V) written over L's term as updateList's
  //     items are. Off the list, t356's points at the same default, (4)'s window apart, rules
  //     [t356-list-fill-from-back] and [t356-list-fill-off-range]. A negative N is no point t356 names
  //     (its subject reads index < 0 or index + length > size): the gate's ticket, KK-WAVE0-S2-HOOK.
  //   - L[M] (getMInt) is the item at offset U, M's unsigned value (kk:t456-list-mint-variants-off-range
  //     (2); 963-965), at U < size(L). L[M <- V] (updateMInt) is L with V at index U where M's top bit is
  //     0 (2U < 2^N, the signed and unsigned readings one integer) and U < size(L) (t456 (3)). The
  //     registry's decided policy unsigned-index-else-none (parameter list-mint-variants-off-range;
  //     native/DEFAULTS.toml) picks unsigned-index at an update whose top bit is 1 and whose U lies in
  //     the list, rule [t456-update-unsigned-index], and no-value at every other point t456 names:
  //     [t456-get-off-range], [t456-update-off-range]. No width is read from the sort (t454); the
  //     literal's suffix gives it.
  //   - E in L (LIST.in, total) is true where E is an item of L and false otherwise, at the empty list
  //     too (kk:t504-list-membership-list2set (2)): the matcher's verdict over L's items (crossOne), one
  //     item one element with E deciding true whatever the others give, every item apart false, else
  //     the undecided pair's answer (inclOut), rule [t504-list-in]. Membership reads no order, so
  //     kk:t451-collection-member-order's point is not met here, nor at the positional hooks above.
  syntax EvRes ::= makeAt(Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns)   [function, total, symbol(makeAt)]
                 | makeBy(Ctx, Map, KoreSymbolId, EvArgs)                          [function, total, symbol(makeBy)]
                 | makeOut(Ctx, KoreSort, IdxOf, KorePattern)                      [function, total, symbol(makeOut)]
  rule makeAt(false, _, _, _, _, _, _) => evStop(unsupported(eqTicket("LIST.make")))
  rule makeAt(true, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => makeBy(Cx, Sg, F, evArgs(Cx, Sg, Stk, Th, Ps))
  rule makeBy(_, _, _, argNone) => vals(.List)
  rule makeBy(_, _, _, argStop(E)) => E
  rule makeBy(Cx, Sg, F:KoreSymbolId, argVals(`kore'Patterns`(N:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns))))
    => keptOf(unknownResidsAll(Sg, `kore'Patterns`(N, `kore'Patterns`(V, .KorePatterns))), makeOut(Cx, resultAt(cxSy(Cx), F), idxOf(cxAt(Cx), "LIST.make", N), V))
  rule makeBy(_, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // two places, by the signature: none reaches it
  rule makeOut(_, _, idxStop(E), _) => E
  rule makeOut(Cx, R:KoreSort, idx(N), V:KorePattern) => collOut(Cx, collList, R, makeList(N, V)) requires 0 <=Int N
  rule [t356-list-make-off-range]: makeOut(_, _, idx(N), _) => vals(.List) requires N <Int 0

  // updateList and fillList: the index's and count's literals, then the point.
  rule listVal("LIST.updateAll", Cx, Sg, Stk, Th, F:KoreSymbolId, L:KorePattern, Es, `kore'Patterns`(I:KorePattern, `kore'Patterns`(S:KorePattern, .KorePatterns)))
    => updAllAt(idxOf(cxAt(Cx), "LIST.updateAll", I), Es, dec(collList, Cx, Sg, Stk, Th, S), cxAt(Cx), standTerm(collList, Cx, Sg, Stk, Th, L))
    requires sameFirstAt(cxSy(Cx), F)
  rule listVal("LIST.fill", Cx, Sg, Stk, Th, F:KoreSymbolId, L:KorePattern, Es, `kore'Patterns`(I:KorePattern, `kore'Patterns`(N:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns))))
    => fillAt(idxOf(cxAt(Cx), "LIST.fill", I), idxOf(cxAt(Cx), "LIST.fill", N), Es, cxAt(Cx), standTerm(collList, Cx, Sg, Stk, Th, L), V)
    requires sameFirstAt(cxSy(Cx), F)
  // A result sort other than the list's, as at LIST.update: the gate's ticket.
  rule listVal("LIST.updateAll", Cx, _, _, _, F:KoreSymbolId, _, _, _) => evStop(unsupported(ticketHook())) requires notBool sameFirstAt(cxSy(Cx), F)
  rule listVal("LIST.fill", Cx, _, _, _, F:KoreSymbolId, _, _, _) => evStop(unsupported(ticketHook())) requires notBool sameFirstAt(cxSy(Cx), F)
  rule listVal("LIST.updateMInt", Cx, _, _, _, F:KoreSymbolId, _, _, _) => evStop(unsupported(ticketHook())) requires notBool sameFirstAt(cxSy(Cx), F)
  syntax EvRes ::= updAllAt(IdxOf, List, Dec, Map, KorePattern)             [function, total, symbol(updAllAt)]
                 | fillAt(IdxOf, IdxOf, List, Map, KorePattern, KorePattern) [function, total, symbol(fillAt)]
  syntax KorePattern ::= replAll(Map, KorePattern, Int, List)              [function, total, symbol(replAll)]
  rule updAllAt(idxStop(E), _, _, _, _) => E
  rule updAllAt(idx(_), _, decNone, _, _) => vals(.List)   // evArgs gave S a value: none reaches it
  rule updAllAt(idx(_), _, decStop(E), _, _) => E
  rule updAllAt(idx(I), Es, decItems(Ss), At, T:KorePattern) => vals(ListItem(replAll(At, T, I, Ss)))
    requires 0 <=Int I andBool I +Int size(Ss) <=Int size(Es)
  rule [t356-list-update-all-from-back]: updAllAt(idx(I), Es, decItems(Ss), _, _) => vals(.List)
    requires I <Int 0 andBool 0 <=Int size(Es) +Int I andBool I +Int size(Ss) <=Int 0
  rule [t356-list-update-all-off-range]: updAllAt(idx(I), Es, decItems(Ss), _, _) => vals(.List)
    requires (0 <=Int I andBool size(Es) <Int I +Int size(Ss)) orBool (I <Int 0 andBool notBool (0 <=Int size(Es) +Int I andBool I +Int size(Ss) <=Int 0))
  rule fillAt(idxStop(E), _, _, _, _, _) => E
  rule fillAt(idx(_), idxStop(E), _, _, _, _) => E
  rule fillAt(idx(I), idx(N), Es, At, T:KorePattern, V:KorePattern) => vals(ListItem(replAll(At, T, I, makeList(N, V))))
    requires 0 <=Int I andBool 0 <=Int N andBool I +Int N <=Int size(Es)
  rule [t356-list-fill-from-back]: fillAt(idx(I), idx(N), Es, _, _, _) => vals(.List)
    requires 0 <=Int N andBool I <Int 0 andBool 0 <=Int size(Es) +Int I andBool I +Int N <=Int 0
  rule [t356-list-fill-off-range]: fillAt(idx(I), idx(N), Es, _, _, _) => vals(.List)
    requires 0 <=Int N andBool ((0 <=Int I andBool size(Es) <Int I +Int N) orBool (I <Int 0 andBool notBool (0 <=Int size(Es) +Int I andBool I +Int N <=Int 0)))
  rule fillAt(idx(_), idx(N), _, _, _, _) => evStop(unsupported(ticketHook())) requires N <Int 0   // a negative count: no point t356 names
  // L's term with the elements at I, I + 1, ... applied to the items of Vs in order.
  rule replAll(_, T:KorePattern, _, .List) => T
  rule replAll(At, T:KorePattern, I, ListItem(V:KorePattern) Vs) => replAll(At, replOut(replAt(At, T, I, V)), I +Int 1, Vs)
  rule replAll(_, T:KorePattern, _, _) => T [owise]   // dec's items are patterns: none reaches it

  // getMInt and updateMInt: the MInt literal's width and unsigned reading, then the point.
  syntax IdxOf ::= midx(Int, Int)                        [symbol(midx)]   // the width N, the unsigned reading U
  syntax IdxOf ::= mIdxOf(Map, String, KorePattern)      [function, total, symbol(mIdxOf)]
                 | mIdxLit(String, DvLit)                [function, total, symbol(mIdxLit)]
  rule mIdxOf(At, H, \dv { S:KoreSort } ( L:KoreString )) => mIdxLit(H, litOf(At, S, L))
  rule mIdxOf(_, H, _) => idxStop(evStop(unsupported(argTicket(H)))) [owise]
  rule mIdxLit(_, dvLitMInt(N, U)) => midx(N, U)
  rule mIdxLit(H, _) => idxStop(evStop(unsupported(litTicket(H)))) [owise]
  rule listVal("LIST.getMInt", Cx, _, _, _, _, _, Es, `kore'Patterns`(M:KorePattern, .KorePatterns)) => mGetAt(mIdxOf(cxAt(Cx), "LIST.getMInt", M), Es)
  rule listVal("LIST.updateMInt", Cx, Sg, Stk, Th, F:KoreSymbolId, L:KorePattern, Es, `kore'Patterns`(M:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns)))
    => mUpdAt(mIdxOf(cxAt(Cx), "LIST.updateMInt", M), Es, cxAt(Cx), standTerm(collList, Cx, Sg, Stk, Th, L), V)
    requires sameFirstAt(cxSy(Cx), F)
  syntax EvRes ::= mGetAt(IdxOf, List)                                [function, total, symbol(mGetAt)]
                 | mUpdAt(IdxOf, List, Map, KorePattern, KorePattern) [function, total, symbol(mUpdAt)]
  rule mGetAt(idxStop(E), _) => E
  rule mGetAt(midx(_, U), Es) => vals(ListItem(Es:List [ U:Int ])) requires U <Int size(Es)
  rule [t456-get-off-range]: mGetAt(midx(_, U), Es) => vals(.List) requires size(Es) <=Int U
  rule mGetAt(_, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // mIdxOf gives midx or a stop: none reaches it
  rule mUpdAt(idxStop(E), _, _, _, _) => E
  rule mUpdAt(midx(N, U), Es, At, T:KorePattern, V:KorePattern) => vals(ListItem(replOut(replAt(At, T, U, V))))
    requires U <Int size(Es) andBool 2 *Int U <Int 2 ^Int N
  rule [t456-update-unsigned-index]: mUpdAt(midx(N, U), Es, At, T:KorePattern, V:KorePattern) => vals(ListItem(replOut(replAt(At, T, U, V))))
    requires U <Int size(Es) andBool 2 ^Int N <=Int 2 *Int U
  rule [t456-update-off-range]: mUpdAt(midx(_, U), Es, _, _, _) => vals(.List) requires size(Es) <=Int U
  rule mUpdAt(_, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // mIdxOf gives midx or a stop: none reaches it

  // in: E's value and L's items, as pushAt reads them.
  syntax EvRes ::= inAt(Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(inAt)]
                 | inBy(Ctx, Map, KoreSymbolId, Dec, EvArgs)                   [function, total, symbol(inBy)]
  rule inAt(false, _, _, _, _, _, _) => evStop(unsupported(eqTicket("LIST.in")))
  rule inAt(true, Cx, Sg, Stk, Th, F:KoreSymbolId, `kore'Patterns`(E:KorePattern, `kore'Patterns`(L:KorePattern, .KorePatterns)))
    => inBy(Cx, Sg, F, dec(collList, Cx, Sg, Stk, Th, L), evArgs(Cx, Sg, Stk, Th, `kore'Patterns`(E, .KorePatterns)))
  rule inAt(_, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // two places, by the signature: none reaches it
  rule inBy(_, _, _, _, argNone) => vals(.List)
  rule inBy(_, _, _, decNone, A:EvArgs) => vals(.List) requires A =/=K argNone
  rule inBy(_, _, _, decStop(E), argVals(_)) => E
  rule inBy(_, _, _, decStop(E1), argStop(E2)) => worseEv(E1, E2)
  rule inBy(_, _, _, decItems(_), argStop(E)) => E
  rule [t504-list-in]: inBy(Cx, Sg, F:KoreSymbolId, decItems(Es), argVals(`kore'Patterns`(E:KorePattern, .KorePatterns)))
    => keptOf(itemResids(Sg, Es) unknownResids(Sg, E), inclOut(resultAt(cxSy(Cx), F), crossOne(cxFa(Cx), E, Es)))
  rule inBy(_, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]

  // ---------------------------------------------------------------- 12 (c). the total MAP and SET operations (lane KKCOLLQ)
  //
  // Nine hooks, each declared function and total in K's text, so each has exactly one value at every
  // argument (user_manual.md:546-551), and each entry states which (kk:t405-hook-attribute (A): the hook
  // gives the production the operation as K's text states it). At t405 [ruling.kore] (2)'s signature
  // (cSigOf), in a right side or the start as section 12's hooks are read (hookAt, collAt):
  //   - keys(M), the set of the keys M binds (kk:t501-map-difference-removeall (2));
  //   - removeAll(M, S), the pairs of M whose key is no member of S: a member M does not bind removes
  //     nothing (t501 (3));
  //   - M1 -Map M2, the pairs of M1 that are not pairs of M2: a key M2 binds to another value keeps its
  //     pair of M1 (t501 (4));
  //   - M1 <=Map M2, true where every pair of M1 is a pair of M2, a key M2 binds to another value counting
  //     as absent, so true at two equal maps (kk:t455-map-inclusion);
  //   - updateMap(M1, M2), every pair of M2 and every pair of M1 whose key M2 does not bind
  //     (kk:t502-map-update-all);
  //   - S1 -Set S2, the items of S1 not in S2, and intersectSet(S1, S2), the items of both
  //     (kk:t503-set-difference-intersection);
  //   - S1 <=Set S2, true where every item of S1 is an item of S2, so true at equal sets
  //     (kk:t205-set-inclusion-equal);
  //   - List2Set(L), the set of L's items, each once (kk:t504-list-membership-list2set (3)).
  // Each collection argument is read from its term (dec, at the place's kind): an argument with no
  // value leaves none (kk:t30-hooks-strict), else one not known its answer (the worse of two), as at
  // MAP.lookup. Every test of membership, of a pair, or of a repeated item is the matcher's verdict on
  // two elements (keyBy, lookIn, crossOne): one element, two, or the undecided pair's answer, which the
  // value then answers; a syntactic difference decides nothing (HOOK-PLAN 5 (a)). Where one item's test
  // already decides an inclusion false, an undecided pair elsewhere changes nothing. A Map or Set value is
  // written in the result sort's own symbols, those its unit{}(), element{}() and concat{}() attributes
  // name (collSym, as listSym reads a List sort's), the items right-nested in the order kept; the end
  // writer orders them (section 13). Where the sort names none, KK-WAVE0-S2-COLL-UNWRITTEN. A Bool value
  // is the literal of the result sort (boolDv). Each value holds every residual of unknown definedness
  // its arguments hold, else silentAnswer (keptOf, section 12). A sentence that applies the symbol is
  // KK-WAVE0-S2-HOOK-EQ's, as at section 12's hooks. Each value is one rule, named by its entry.
  syntax String ::= ticketCollUnwritten() [function, total, symbol(ticketCollUnwritten)]   // a Map or Set value the sort names no unit, element or concatenation to write
  rule ticketCollUnwritten() => "KK-WAVE0-S2-COLL-UNWRITTEN"
  syntax Bool ::= queryOp(String) [function, total, symbol(queryOp)]
  rule queryOp(H) => H ==String "MAP.difference" orBool H ==String "MAP.removeAll" orBool H ==String "MAP.keys"
                     orBool H ==String "MAP.inclusion" orBool H ==String "MAP.updateAll" orBool H ==String "SET.difference"
                     orBool H ==String "SET.intersection" orBool H ==String "SET.inclusion" orBool H ==String "SET.list2set"
                     orBool H ==String "SET.set2list" orBool H ==String "MAP.keys_list" orBool H ==String "MAP.values"   // section 12b, KDCOLLQ2
  syntax List ::= csigArgs(CollSig)                                  [function, total, symbol(csigArgs)]
                | decsOf(List, Ctx, Map, List, Map, KorePatterns)    [function, total, symbol(decsOf)]
                | decsResids(Map, List)                              [function, total, symbol(decsResids)]
  rule csigArgs(csig(Ds, _)) => Ds
  rule csigArgs(noCSig) => .List
  rule decsOf(ListItem(K:CollSort) Ks, Cx, Sg, Stk, Th, `kore'Patterns`(P:KorePattern, Ps:KorePatterns))
    => ListItem(dec(K, Cx, Sg, Stk, Th, P)) decsOf(Ks, Cx, Sg, Stk, Th, Ps)
  rule decsOf(_, _, _, _, _, _) => .List [owise]   // the places and the arguments agree, by the signature
  rule decsResids(_, .List) => .List
  rule decsResids(Sg, ListItem(D:Dec) Ds) => decResids(Sg, D) decsResids(Sg, Ds)
  rule decsResids(Sg, ListItem(_) Ds) => decsResids(Sg, Ds) [owise]
  // The arguments read: dsItems of each one's items, in order; dsNone where one has no value; else
  // dsStop of the worse answer of those not known.
  syntax DecsV ::= dsItems(List)  [symbol(dsItems)]
                 | "dsNone"       [symbol(dsNone)]
                 | dsStop(EvRes)  [symbol(dsStop)]
  syntax DecsV ::= decsJoin(List)        [function, total, symbol(decsJoin)]
                 | decsStep(Dec, DecsV)  [function, total, symbol(decsStep)]
  rule decsJoin(.List) => dsItems(.List)
  rule decsJoin(ListItem(D:Dec) Ds) => decsStep(D, decsJoin(Ds))
  rule decsJoin(ListItem(_) Ds) => decsJoin(Ds) [owise]
  rule decsStep(decNone, _) => dsNone
  rule decsStep(decItems(_), dsNone) => dsNone
  rule decsStep(decStop(_), dsNone) => dsNone
  rule decsStep(decStop(E1), dsStop(E2)) => dsStop(worseEv(E1, E2))
  rule decsStep(decStop(E), dsItems(_)) => dsStop(E)
  rule decsStep(decItems(_), dsStop(E)) => dsStop(E)
  rule decsStep(decItems(L), dsItems(Ls)) => dsItems(ListItem(L) Ls)
  syntax EvRes ::= queryAt(String, Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(queryAt)]
                 | queryDecs(String, Ctx, Map, KoreSymbolId, List)                       [function, total, symbol(queryDecs)]
                 | queryBy(String, Ctx, KoreSymbolId, DecsV)                             [function, total, symbol(queryBy)]
                 | queryVal(String, Ctx, Facts, KoreSort, List)                          [function, total, symbol(queryVal)]
  rule queryAt(H, false, _, _, _, _, _, _) => evStop(unsupported(eqTicket(H)))
  rule queryAt(H, true, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => queryDecs(H, Cx, Sg, F, decsOf(csigArgs(cSigOf(H)), Cx, Sg, Stk, Th, Ps))
  rule queryDecs(H, Cx, Sg, F:KoreSymbolId, Ds) => keptOf(decsResids(Sg, Ds), queryBy(H, Cx, F, decsJoin(Ds)))
  rule queryBy(_, _, _, dsNone) => vals(.List)
  rule queryBy(_, _, _, dsStop(E)) => E
  rule queryBy(H, Cx, F:KoreSymbolId, dsItems(Ls)) => queryVal(H, Cx, cxFa(Cx), resultAt(cxSy(Cx), F), Ls)
  rule [t501-map-keys]: queryVal("MAP.keys", Cx, _, R:KoreSort, ListItem(M:List)) => collOut(Cx, collSet, R, keysOf(collMap, M))
  rule [t501-map-remove-all]: queryVal("MAP.removeAll", Cx, Fa, R:KoreSort, ListItem(M:List) ListItem(S:List))
    => selOut(Cx, collMap, R, qSelect(Fa, qKeyIn, false, M, S), .List)
  rule [t501-map-difference]: queryVal("MAP.difference", Cx, Fa, R:KoreSort, ListItem(M1:List) ListItem(M2:List))
    => selOut(Cx, collMap, R, qSelect(Fa, qPairIn, false, M1, M2), .List)
  rule [t455-map-inclusion]: queryVal("MAP.inclusion", _, Fa, R:KoreSort, ListItem(M1:List) ListItem(M2:List)) => inclOut(R, qAll(Fa, qPairIn, M1, M2))
  rule [t502-map-update-all]: queryVal("MAP.updateAll", Cx, Fa, R:KoreSort, ListItem(M1:List) ListItem(M2:List))
    => selOut(Cx, collMap, R, qSelect(Fa, qKeyIn, false, M1, keysOf(collMap, M2)), M2)
  rule [t503-set-difference]: queryVal("SET.difference", Cx, Fa, R:KoreSort, ListItem(S1:List) ListItem(S2:List))
    => selOut(Cx, collSet, R, qSelect(Fa, qItemIn, false, S1, S2), .List)
  rule [t503-set-intersection]: queryVal("SET.intersection", Cx, Fa, R:KoreSort, ListItem(S1:List) ListItem(S2:List))
    => selOut(Cx, collSet, R, qSelect(Fa, qItemIn, true, S1, S2), .List)
  rule [t205-set-inclusion]: queryVal("SET.inclusion", _, Fa, R:KoreSort, ListItem(S1:List) ListItem(S2:List)) => inclOut(R, qAll(Fa, qItemIn, S1, S2))
  rule [t504-list2set]: queryVal("SET.list2set", Cx, Fa, R:KoreSort, ListItem(L:List)) => selOut(Cx, collSet, R, qDedup(Fa, L, .List), .List)
  rule queryVal(_, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // queryOp's hooks, one list per place: none reaches it

  // One item's test against the other collection's items: qItemIn, the item is one of them (crossOne);
  // qKeyIn, the pair's key is one of them; qPairIn, the other map holds the same pair, its key one of the
  // other's keys (lookIn) and the value there one element with the pair's value (keyBy). kSame, kApart, or
  // kUndec of the undecided pair's answer.
  syntax QTest ::= "qItemIn" [symbol(qItemIn)]
                 | "qKeyIn"  [symbol(qKeyIn)]
                 | "qPairIn" [symbol(qPairIn)]
  syntax KeyV ::= qTest(Facts, QTest, KItem, List)     [function, total, symbol(qTest)]
                | pairBy(Facts, KorePattern, LookV)    [function, total, symbol(pairBy)]
  rule qTest(Fa, qItemIn, P:KorePattern, L) => crossOne(Fa, P, L)
  rule qTest(Fa, qKeyIn, pr(K:KorePattern, _), L) => crossOne(Fa, K, L)
  rule qTest(Fa, qPairIn, pr(K:KorePattern, V:KorePattern), M) => pairBy(Fa, V, lookIn(Fa, M, K))
  rule qTest(_, _, _, _) => kNoItems [owise]   // dec's items are patterns and pairs: none reaches it
  rule pairBy(_, _, lookNone) => kApart
  rule pairBy(Fa, V:KorePattern, lookFound(V2:KorePattern)) => keyBy(Fa, V, V2)
  rule pairBy(_, _, lookUndec(W)) => kUndec(W)
  rule pairBy(_, _, _) => kNoItems [owise]
  // The items whose test answers kSame (B true) or kApart (B false), in order; an undecided test stops
  // (the worse answer over every undecided item).
  syntax Sel ::= selOk(List)   [symbol(selOk)]
               | selStop(Why)  [symbol(selStop)]
  syntax Sel ::= qSelect(Facts, QTest, Bool, List, List)  [function, total, symbol(qSelect)]
               | qSelBy(Bool, KItem, KeyV, Sel)            [function, total, symbol(qSelBy)]
  rule qSelect(_, _, _, .List, _) => selOk(.List)
  rule qSelect(Fa, T, B, ListItem(I) Is, L) => qSelBy(B, I, qTest(Fa, T, I, L), qSelect(Fa, T, B, Is, L))
  rule qSelBy(B, I, kSame, selOk(L)) => #if B #then selOk(ListItem(I) L) #else selOk(L) #fi
  rule qSelBy(B, I, kApart, selOk(L)) => #if B #then selOk(L) #else selOk(ListItem(I) L) #fi
  rule qSelBy(_, _, kUndec(W), selOk(_)) => selStop(W)
  rule qSelBy(_, _, kUndec(W1), selStop(W2)) => selStop(worse(W1, W2))
  rule qSelBy(_, _, kSame, selStop(W)) => selStop(W)
  rule qSelBy(_, _, kApart, selStop(W)) => selStop(W)
  rule qSelBy(_, _, kNoItems, _) => selStop(why(unsupported(ticketUnbuilt())))   // qTest's owise: none reaches it
  // L's items, each once: an item one element with one kept is dropped, one apart from every kept item
  // is kept, an undecided one stops.
  syntax Sel ::= qDedup(Facts, List, List)                      [function, total, symbol(qDedup)]
               | qDedupBy(Facts, KItem, KeyV, List, List)       [function, total, symbol(qDedupBy)]
  rule qDedup(_, .List, Acc) => selOk(Acc)
  rule qDedup(Fa, ListItem(P:KorePattern) Ps, Acc) => qDedupBy(Fa, P, crossOne(Fa, P, Acc), Ps, Acc)
  rule qDedup(_, ListItem(_) _, _) => selStop(why(unsupported(ticketUnbuilt()))) [owise]   // a list's items are patterns: none reaches it
  rule qDedupBy(Fa, _, kSame, Ps, Acc) => qDedup(Fa, Ps, Acc)
  rule qDedupBy(Fa, P, kApart, Ps, Acc) => qDedup(Fa, Ps, Acc ListItem(P))
  rule qDedupBy(_, _, kUndec(W), _, _) => selStop(W)
  rule qDedupBy(_, _, kNoItems, _, _) => selStop(why(unsupported(ticketUnbuilt())))
  // Every item passes (kSame), one fails (kApart, whatever the others give), else the worse undecided answer.
  syntax KeyV ::= qAll(Facts, QTest, List, List) [function, total, symbol(qAll)]
                | allJoin(KeyV, KeyV)            [function, total, symbol(allJoin)]
  rule qAll(_, _, .List, _) => kSame
  rule qAll(Fa, T, ListItem(I) Is, L) => allJoin(qTest(Fa, T, I, L), qAll(Fa, T, Is, L))
  rule allJoin(kApart, _) => kApart
  rule allJoin(kSame, V) => V
  rule allJoin(kUndec(_), kApart) => kApart
  rule allJoin(kUndec(W), kSame) => kUndec(W)
  rule allJoin(kUndec(W1), kUndec(W2)) => kUndec(worse(W1, W2))
  rule allJoin(kUndec(_), kNoItems) => kNoItems
  rule allJoin(kNoItems, _) => kNoItems
  syntax EvRes ::= inclOut(KoreSort, KeyV)                  [function, total, symbol(inclOut)]
                 | selOut(Ctx, CollSort, KoreSort, Sel, List) [function, total, symbol(selOut)]
  rule inclOut(R:KoreSort, kSame) => vals(ListItem(boolDv(R, true)))
  rule inclOut(R:KoreSort, kApart) => vals(ListItem(boolDv(R, false)))
  rule inclOut(_, kUndec(why(A:Answer))) => evStop(A)
  rule inclOut(_, _) => evStop(unsupported(ticketUnbuilt())) [owise]
  rule selOut(Cx, K, R:KoreSort, selOk(L), Tail) => collOut(Cx, K, R, L Tail)
  rule selOut(_, _, _, selStop(why(A:Answer)), _) => evStop(A)
  rule selOut(_, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]

  // A collection value of kind K at sort S written from its items: the unit at none, the element at one,
  // the concatenation of the first item's element and the rest's term at two or more, each symbol the one
  // S's attribute names at c1Sym's signature with its hook's role in K and result S (collSym).
  syntax ElemOf ::= collSym(Ctx, CollSort, KoreSort, KoreId, CollRole)     [function, total, symbol(collSym)]
                  | collSymBy(Ctx, CollSort, KoreSort, CollRole, ElemOf)   [function, total, symbol(collSymBy)]
  rule collSym(Cx, K, `kore'Sort'App`(N:KoreId, .KoreSorts), Nm:KoreId, R)
    => collSymBy(Cx, K, `kore'Sort'App`(N, .KoreSorts), R, attrSymOf({cxAt(Cx)::Map [ N ]}:>List, Nm, noElem))
    requires N in_keys(cxAt(Cx))
  rule collSym(_, _, _, _, _) => noElem [owise]
  rule collSymBy(Cx, K, S:KoreSort, R, elemIs(G:KoreSymbolId)) => elemIs(G)
    requires c1Sym(cxSy(Cx), cxAt(Cx), G) andBool collRole(K, hookOf(cxAt(Cx), G)) ==K R andBool resultAt(cxSy(Cx), G) ==K S
  rule collSymBy(_, _, _, _, _) => noElem [owise]
  syntax EvRes ::= collOut(Ctx, CollSort, KoreSort, List)                [function, total, symbol(collOut)]
                 | collOutBy(ElemOf, ElemOf, ElemOf, CollSort, List)      [function, total, symbol(collOutBy)]
  syntax KorePattern ::= collWrite(KoreSymbolId, KoreSymbolId, CollSort, List) [function, total, symbol(collWrite)]
  syntax KorePatterns ::= elemArgs(CollSort, KItem)                       [function, total, symbol(elemArgs)]
  syntax String ::= unwrittenTicket(CollSort)                             [function, total, symbol(unwrittenTicket)]
  rule collOut(Cx, K, S:KoreSort, Is)
    => collOutBy(collSym(Cx, K, S, #token("unit", "KoreId"), roleUnit), collSym(Cx, K, S, #token("element", "KoreId"), roleElem),
                 collSym(Cx, K, S, #token("concat", "KoreId"), roleConcat), K, Is)
  rule collOutBy(elemIs(U:KoreSymbolId), _, _, _, .List) => vals(ListItem(`kore'App`(U, .KoreSorts, .KorePatterns)))
  rule collOutBy(_, elemIs(E:KoreSymbolId), _, K, ListItem(I)) => vals(ListItem(`kore'App`(E, .KoreSorts, elemArgs(K, I))))
  rule collOutBy(_, elemIs(E:KoreSymbolId), elemIs(C:KoreSymbolId), K, ListItem(I) ListItem(J) Is) => vals(ListItem(collWrite(E, C, K, ListItem(I) ListItem(J) Is)))
  rule collOutBy(_, _, _, K, _) => evStop(unsupported(unwrittenTicket(K))) [owise]
  rule collWrite(E:KoreSymbolId, _, K, ListItem(I)) => `kore'App`(E, .KoreSorts, elemArgs(K, I))
  rule collWrite(E:KoreSymbolId, C:KoreSymbolId, K, ListItem(I) ListItem(J) Is)
    => `kore'App`(C, .KoreSorts, `kore'Patterns`(`kore'App`(E, .KoreSorts, elemArgs(K, I)), `kore'Patterns`(collWrite(E, C, K, ListItem(J) Is), .KorePatterns)))
  rule collWrite(_, C:KoreSymbolId, _, _) => `kore'App`(C, .KoreSorts, .KorePatterns) [owise]   // collOutBy writes one item or more: none reaches it
  rule elemArgs(collMap, pr(K:KorePattern, V:KorePattern)) => `kore'Patterns`(K, `kore'Patterns`(V, .KorePatterns))
  rule elemArgs(collSet, P:KorePattern) => `kore'Patterns`(P, .KorePatterns)
  rule elemArgs(collList, P:KorePattern) => `kore'Patterns`(P, .KorePatterns)
  rule elemArgs(_, _) => .KorePatterns [owise]   // dec's items are of the kind's shape: none reaches it
  rule unwrittenTicket(collList) => ticketListUnwritten()
  rule unwrittenTicket(_) => ticketCollUnwritten() [owise]

  // ================================================================ 12 (e). BUFFER (lane BUFFER)
  //
  // kk:t474-stringbuffer-modules (settled), and k-rust-a8's ruling of 2026-11-29 (DECISIONS, "RANGEMAP
  // and BUFFER values are the text's own terms"): a StringBuffer value is the text's own buffer term.
  // No sentence says which \dv at a StringBuffer sort denotes which buffer, so kore.k writes none (a
  // \dv there stays the gate's), and kore.k never calls krust, the implementation under test.
  //   - Admission. A symbol hooked BUFFER.empty at () : B, BUFFER.concat at (B, S) : B or
  //     BUFFER.toString at (B) : S, B a sort declared with BUFFER.StringBuffer's sort hook and S one
  //     declared with STRING.String's (cSigOf rows, collBuf and collStr, collSortIs: by the hook
  //     attributes, as a collection's sort is told; domains.md:1972-1975). A sentence of the text that
  //     applies the symbol is KK-WAVE0-S2-HOOK-EQ's (plainHook, eqTicket), as at every hook.
  //   - The content. t474 (2) describes the three operations by the buffer's content: .StringBuffer
  //     "creates a new StringBuffer with current content equal to the empty string" (domains.md:1945-1946),
  //     +String "appends the String to the end of the StringBuffer" (1947-1948), and StringBuffer2String
  //     gives that content (1949-1951). So a buffer term's content (bufContent) is read through its own
  //     symbols by their hooks: the unit's is the empty string (rule t474-empty-content), and that of
  //     B +String S is B's content followed by S's text (t474-concat-appends), S a String literal
  //     decoded as every String literal is (litOf). A term no such reading reaches (a constructor at
  //     the buffer sort, kk:t103-ctor-hooked-sort's question; an unnamed value; a String place whose
  //     value is no literal; a left side's buffer pattern holding a variable) has no content read here:
  //     KK-WAVE0-S2-BUFFER-ARG.
  //   - The written form. An application of BUFFER.empty or BUFFER.concat whose content is read is a
  //     value written as itself, its arguments' values in place (bufStand): that term is the buffer
  //     between applications, in a configuration and in an end, and a rule's match binds it as it
  //     stands. StringBuffer2String's value at a buffer of content C is C, written as every String
  //     value is (strDv; rule t474-to-string-content). An argument with no value leaves none
  //     (kk:t30-hooks-strict).
  //   - Equality. Each production is function and total, so each application is one element (t474
  //     (4)); and two buffer terms of one content are one element (t474 (3): the paragraph gives the
  //     sort axiomatically by the module over String, and the hooked operations as an implementation of
  //     its string concatenation). Two of different contents are two elements, since StringBuffer2String,
  //     a function, gives them different values. So where kore.k compares two buffer terms, in the
  //     matcher (match, section 4, and through it keyBy, KEQUAL.eq and a variable met twice), the
  //     verdict is read through their contents (bufSame, rule t474-one-content-one-element), never from
  //     their spelling.
  syntax Bool ::= bufOp(String) [function, total, symbol(bufOp)]
  rule bufOp(H) => H ==String "BUFFER.empty" orBool H ==String "BUFFER.concat" orBool H ==String "BUFFER.toString"
  syntax String ::= ticketBufArg() [function, total, symbol(ticketBufArg)]   // a buffer term whose content is not read
  rule ticketBufArg() => "KK-WAVE0-S2-BUFFER-ARG"
  // A buffer term's content: bufC(C), or bufNo where no reading of its symbols reaches it.
  syntax BufC ::= bufC(String) [symbol(bufC)]
                | "bufNo"      [symbol(bufNo)]
  syntax BufC ::= bufContent(Facts, KorePattern)                         [function, total, symbol(bufContent)]
                | bufContentBy(String, Facts, KorePatterns)              [function, total, symbol(bufContentBy)]
                | bufApp(BufC, DvLit)                                    [function, total, symbol(bufApp)]
  syntax DvLit ::= bufStrLit(Map, KorePattern)                           [function, total, symbol(bufStrLit)]
  rule bufContent(facts(Fu, Di, In, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => bufContentBy(hookOf(At, G), facts(Fu, Di, In, At, Sy), Ps)
    requires c1Sym(Sy, At, G)
  rule bufContent(_, _) => bufNo [owise]
  rule [t474-empty-content]: bufContentBy("BUFFER.empty", _, .KorePatterns) => bufC("")
  rule bufContentBy("BUFFER.concat", facts(Fu, Di, In, At, Sy), `kore'Patterns`(B:KorePattern, `kore'Patterns`(S:KorePattern, .KorePatterns)))
    => bufApp(bufContent(facts(Fu, Di, In, At, Sy), B), bufStrLit(At, S))
  rule bufContentBy(_, _, _) => bufNo [owise]   // toString, or a collection hook: no buffer term
  rule [t474-concat-appends]: bufApp(bufC(C), dvLitStr(T)) => bufC(C +String T)
  rule bufApp(_, _) => bufNo [owise]
  rule bufStrLit(At, \dv { S:KoreSort } ( L:KoreString )) => litOf(At, S, L) requires domainSort(At, S, "STRING.String")
  rule bufStrLit(_, _) => dvLitNone [owise]
  // The hooks: an empty or concat application stands as written, its arguments' values in place; toString
  // gives the content.
  syntax EvRes ::= bufAt(String, Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(bufAt)]
                 | bufBy(String, Ctx, KoreSymbolId, EvArgs)                          [function, total, symbol(bufBy)]
                 | bufStand(BufC, KorePattern)                                       [function, total, symbol(bufStand)]
                 | bufStr(BufC, KoreSort)                                            [function, total, symbol(bufStr)]
  rule bufAt(H, false, _, _, _, _, _, _) => evStop(unsupported(eqTicket(H)))
  rule bufAt(H, true, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => bufBy(H, Cx, F, evArgs(Cx, Sg, Stk, Th, Ps))
  rule bufBy(_, _, _, argNone) => vals(.List)
  rule bufBy(_, _, _, argStop(E)) => E
  rule bufBy("BUFFER.toString", Cx, F:KoreSymbolId, argVals(`kore'Patterns`(B:KorePattern, .KorePatterns)))
    => bufStr(bufContent(cxFa(Cx), B), resultAt(cxSy(Cx), F))
  rule bufBy(H, Cx, F:KoreSymbolId, argVals(Vs:KorePatterns))
    => bufStand(bufContent(cxFa(Cx), `kore'App`(F, .KoreSorts, Vs)), `kore'App`(F, .KoreSorts, Vs))
    requires H =/=String "BUFFER.toString"
  rule bufBy(_, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // one place at toString, by the signature: none reaches it
  rule bufStand(bufC(_), P:KorePattern) => vals(ListItem(P))
  rule bufStand(bufNo, _) => evStop(unsupported(ticketBufArg()))
  rule [t474-to-string-content]: bufStr(bufC(C), R:KoreSort) => vals(ListItem(strDv(R, C)))
  rule bufStr(bufNo, _) => evStop(unsupported(ticketBufArg()))
  // Two buffer terms compared (match, section 4): one element where their contents are one string,
  // two where they differ; a term whose content is not read leaves the verdict to the ticket.
  syntax Bool ::= bufHead(Facts, KorePattern) [function, total, symbol(bufHead)]
  rule bufHead(facts(_, _, _, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, _:KorePatterns))
    => (hookOf(At, G) ==String "BUFFER.empty" orBool hookOf(At, G) ==String "BUFFER.concat") andBool c1Sym(Sy, At, G)
  rule bufHead(_, _) => false [owise]
  syntax Match ::= bufSame(BufC, BufC) [function, total, symbol(bufSame)]
  rule [t474-one-content-one-element]: bufSame(bufC(A), bufC(B)) => #if A ==String B #then matched(.Map) #else apart #fi
  rule bufSame(_, _) => undecided(unsupported(ticketBufArg())) [owise]

  // ================================================================ 12b. the hooks whose value K's text leaves open (NDHOOKS)
  //
  // Node NDHOOKS, increment 1: SET.choice and MAP.choice, by their own hook attribute (hookOf) at
  // t405 [ruling.kore] (2)'s signature, (Set) : KItem and (Map) : KItem (cSigOf, section 12), read in a
  // right side or the start as section 12's hooks are (hookAt, collAt). The collection is read from
  // its term (dec): its items (a Map's keys, keysOf), each pair already decided apart, or no value, or
  // the answer of a pair or an operand dec could not decide. What is computed:
  //   - no value of the collection: none of choice (kk:t10-fn-innermost);
  //   - one member (key): that member. choice of a set (map) is a member (key) of it (domains.md:
  //     388-390, 799-801; kk:t206-collection-order-choice (1), kk:t451-collection-member-order (1)), so
  //     at a collection of one every reading of t206 and t451 gives that one; no choice is made;
  //   - no member: kk:t206-collection-order-choice (4), the registry's decided default empty-no-value
  //     (parameter collection-order-and-choice; native/DEFAULTS.toml): no value, rule
  //     [t206-choice-empty-no-value];
  //   - two or more: kk:t451-collection-member-order (2), the registry's decided default value-order
  //     (parameter collection-member-order; native/DEFAULTS.toml): choice gives the least member (key)
  //     under one total order on KItem, which the reading takes and names none of. Its interpretations
  //     are the total orders, and dec has decided the members pairwise apart, so at two members e and
  //     d one order gives e and another d: no member is the one every interpretation gives. The run
  //     is refused naming the entry, rule [t451-choice-order-refused] (../SCHEMA.md 2.3, the refused
  //     row's last case; k-rust-a8's ruling, 2026-11-29, option (a)), as the listings below are.
  //     Whether a member is a named value plays no part: the refusal orders nothing.
  // Before that ruling (lanes NDHOOKS, KDCOLL4, KDCOLLQ2) kore.k gave the least member under
  // ../SCHEMA.md 2.3's order of patterns on named values (patOrder), an order kore.k named and KCore
  // did not decide, and answered KK-NDHOOKS-CHOICE-UNNAMED at a member that is no named value; both
  // are gone (the ticket retired, native/TICKETS.toml; its function stays, total, for that row), and
  // with them the test of a named value (nvIs, nvInj), which only that order needed.
  // A sentence of the text that applies the symbol is KK-WAVE0-S2-HOOK-EQ's, as at section 12's hooks.
  //
  // Where the readings agree, nothing is chosen: a collection of one, as above. A choice read only for
  // its membership in the collection it was chosen from is a member under every interpretation, but
  // the refusal is made at the choice, whatever reads it next, so such a run is refused too (the known
  // limitation, native/TICKETS.toml KK-NDHOOKS-ORDER-FREE). Set2List, keys_list and values (t451's
  // order and values' multiplicity) are read below since lane KDCOLLQ2.

  syntax String ::= ticketChoiceUnnamed() [function, total, symbol(ticketChoiceUnnamed)]   // choice at two or more members, one no named value
  rule ticketChoiceUnnamed() => "KK-NDHOOKS-CHOICE-UNNAMED"

  syntax Bool ::= choiceOp(String) [function, total, symbol(choiceOp)]
  rule choiceOp(H) => H ==String "SET.choice" orBool H ==String "MAP.choice"
  syntax CollSort ::= choiceKind(String) [function, total, symbol(choiceKind)]
  rule choiceKind("MAP.choice") => collMap
  rule choiceKind(H) => collSet requires H =/=String "MAP.choice"
  // choiceAt carries the symbol F, and choiceDec, choiceBy and choiceIn the application F(C) as written
  // (C the collection's argument pattern, not its value), so that the answer at no member can be the
  // application itself (unnamedValue's shape): kore.k's own answers do not read it; the mutant
  // t206-empty-some-value-taken does (MUTATIONS.toml). choiceIn answers at no member and passes one
  // member or more to choiceOf.
  syntax EvRes ::= choiceAt(String, Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(choiceAt)]
                 | choiceBy(Ctx, KorePattern, CollSort, Dec)                               [function, total, symbol(choiceBy)]
                 | choiceIn(Ctx, KorePattern, List)                                        [function, total, symbol(choiceIn)]
                 | choiceOf(Ctx, List)                                                     [function, total, symbol(choiceOf)]
  rule choiceAt(H, false, _, _, _, _, _, _) => evStop(unsupported(eqTicket(H)))
  rule choiceAt(H, true, Cx, Sg, Stk, Th, F:KoreSymbolId, `kore'Patterns`(C:KorePattern, .KorePatterns))
    => choiceDec(Sg, Cx, `kore'App`(F, .KoreSorts, `kore'Patterns`(C, .KorePatterns)), choiceKind(H), dec(choiceKind(H), Cx, Sg, Stk, Th, C))
  rule choiceAt(_, _, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // one argument, by the signature: none reaches it
  // The chosen member, where it holds each residual of unknown definedness the collection holds
  // (keptOf, section 12): a key the choice drops carries the collection's definedness with it.
  syntax EvRes ::= choiceDec(Map, Ctx, KorePattern, CollSort, Dec) [function, total, symbol(choiceDec)]
  rule choiceDec(Sg, Cx, A, K, D) => keptOf(decResids(Sg, D), choiceBy(Cx, A, K, D))
  rule choiceBy(_, _, _, decNone) => vals(.List)
  rule choiceBy(_, _, _, decStop(E)) => E
  rule choiceBy(Cx, A, K, decItems(L)) => choiceIn(Cx, A, keysOf(K, L))
  rule [t206-choice-empty-no-value]: choiceIn(_, _, .List) => vals(.List)
  rule choiceIn(Cx, _, ListItem(M) Ms) => choiceOf(Cx, ListItem(M) Ms)
  rule choiceOf(_, ListItem(M:KorePattern)) => vals(ListItem(M))
  rule [t451-choice-order-refused]: choiceOf(_, ListItem(_:KorePattern) ListItem(_:KorePattern) _) => evStop(refused(memberOrder()))
  rule choiceOf(_, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // dec's items are patterns, and choiceIn passes one or more: none reaches it

  // Lane KDCOLLQ2: SET.set2list, MAP.keys_list and MAP.values, by their own hook attribute (hookOf) at
  // t405 [ruling.kore] (2)'s signature, (Set) : List and (Map) : List (cSigOf, section 12; domains.md:
  // 349, 365, 1069), read through section 12 (c)'s route (queryAt: each argument read by dec, keptOf,
  // a sentence applying the symbol KK-WAVE0-S2-HOOK-EQ's). The value is a List written in the result
  // sort's own unit, element and concatenation symbols (collOut at collList; KK-WAVE0-S2-LIST-UNWRITTEN
  // where the sort names none). What every reading of kk:t451-collection-member-order states:
  //   - Set2List(S) lists each member of S once, so its set is S, and has a value at every set (t451
  //     (1), domains.md:1051-1053, 1069); keys_list(M) lists each key of M once and values(M) the value
  //     of each binding, once per key, so a value two keys share twice (t451 (3), every reading);
  //   - at none or one member (key) no order is reached: .List, or the one item (t451 (1)); and values
  //     at bindings whose values are pairwise one element is the same list under every order (t451 (3):
  //     values((1 |-> 5) (2 |-> 5)) is ListItem(5) ListItem(5)), so no order is chosen there either.
  // The order, at two or more members (keys), and at values where two bindings' values are apart:
  // kk:t451-collection-member-order (2), the registry's decided default value-order (parameter
  // collection-member-order; native/DEFAULTS.toml) takes one total order on KItem and names none, so its
  // interpretations are the total orders, and each lists by its own. dec has decided the members (keys)
  // pairwise apart, so at two of them, e and d, one order lists e first and another d first: no listing
  // is the same under every interpretation. The request then has no end that is the same in every
  // model of the default, and the run is refused naming the entry, rule [t451-list-order-refused]
  // (../SCHEMA.md 2.3, the refused row's last case; k-rust-a8's ruling, 2026-11-29, option (a), as at
  // kk:t409-priority-not-numeral's classes, section 5's orderEnds). It is answered where the listing is
  // made, evStop(refused(..)) in place of a value, and so reaches the answer cell as refused(Id) (endOfEv,
  // outAnswer). values at keys whose values are pairwise one element is one list under every order and
  // is computed (kSame); where a pair of values is undecided, the facts' own answer (kUndec), as section
  // 12 (c)'s tests answer. Known limitation (native/TICKETS.toml, KK-NDHOOKS-ORDER-FREE): the refusal is
  // made at the listing, whatever the run does with it next, so a run whose end reads only what every
  // order agrees on (the listing's size, its set) is refused too.
  rule [t451-set2list]: queryVal("SET.set2list", Cx, _, R:KoreSort, ListItem(S:List)) => listOut("SET.set2list", Cx, R, S)
  rule [t451-map-keys-list]: queryVal("MAP.keys_list", Cx, _, R:KoreSort, ListItem(M:List)) => listOut("MAP.keys_list", Cx, R, keysOf(collMap, M))
  rule [t451-map-values]: queryVal("MAP.values", Cx, Fa, R:KoreSort, ListItem(M:List)) => valuesOut(Cx, R, sameAll(Fa, valsOf(M)), valsOf(M))
  syntax String ::= memberOrder() [function, total, symbol(memberOrder)]
  rule memberOrder() => "kk:t451-collection-member-order"
  syntax EvRes ::= listOut(String, Ctx, KoreSort, List)   [function, total, symbol(listOut)]
                 | valuesOut(Ctx, KoreSort, KeyV, List)   [function, total, symbol(valuesOut)]
  syntax List ::= valsOf(List)                            [function, total, symbol(valsOf)]   // the values of pairs, in order
  syntax KeyV ::= sameAll(Facts, List)                    [function, total, symbol(sameAll)]
  rule listOut(_, Cx, R:KoreSort, .List) => collOut(Cx, collList, R, .List)
  rule listOut(_, Cx, R:KoreSort, ListItem(I)) => collOut(Cx, collList, R, ListItem(I))
  rule [t451-list-order-refused]: listOut(_, _, _, ListItem(_) ListItem(_) _) => evStop(refused(memberOrder()))
  rule valsOf(.List) => .List
  rule valsOf(ListItem(pr(_, V:KorePattern)) L) => ListItem(V) valsOf(L)
  rule valsOf(ListItem(_) L) => valsOf(L) [owise]
  // values: every value one element with the first (kSame), one list under every order; a value apart
  // from the first, two lists (the keys' two orders); an undecided pair, its answer.
  rule sameAll(_, .List) => kSame
  rule sameAll(Fa, ListItem(V:KorePattern) Vs) => qAll(Fa, qItemIn, Vs, ListItem(V))
  rule sameAll(_, _) => kNoItems [owise]   // valsOf's items are patterns: none reaches it
  rule valuesOut(Cx, R:KoreSort, kSame, Vs) => collOut(Cx, collList, R, Vs)
  rule valuesOut(Cx, R:KoreSort, kApart, Vs) => listOut("MAP.values", Cx, R, Vs)
  rule valuesOut(_, _, kUndec(why(A:Answer)), _) => evStop(A)
  rule valuesOut(_, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // qAll's answers above, kUndec of a why: none reaches it

  // ================================================================ 13. canonical order of comm collections in ends (D1)
  //
  // An end is matched by meaning through the canonical form (../SCHEMA.md 2.3, "The patterns"), and
  // SCHEMA 2.3 states that form for a library collection as a convention, not a ruling ("The normal
  // form of a library collection"). A Set's or a Map's elements have no order of their own: two terms
  // of the same items denote one set or one map, whatever the order (kk:t34-collection-values [ruling]
  // and [ruling.kore] (2)(b)). So the form lists them in one fixed total order, the one SCHEMA 2.3
  // states; any fixed total order is sound, as it changes no end's meaning, only which spelling
  // stands for it. Each final of a finals end is written in that form here, once, where the end is
  // written (ended, section 5: endInOrder). Nothing else reads this section: matching, evaluation and
  // the comparison of two readings' ends (endsOf, section 8) read the finals as the run built them.
  //
  // Which collections, by attribute and never by a name (SCHEMA 2.3; kk:t405-hook-attribute
  // [ruling.kore] (2)): an application of a symbol F with no sort parameter whose hook attribute is
  // SET.concat, MAP.concat or LIST.concat (hookOf, section 11), declared at (S, S) : S, where S is a
  // sort with no parameter declared with the sort hook SET.Set, MAP.Map or LIST.List (domainSort,
  // section 11) whose element{}() attribute names a symbol declared at (SortKItem{}) : S, or
  // (SortKItem{}, SortKItem{}) : S for MAP.Map (t405 [ruling.kore] (2) names SortKItem{} itself; nfKindOf).
  // Or S is a cell collection's sort hooked SET.Set or MAP.Map, by kk:t405-hook-attribute
  // [ruling.kore] (5)'s reader's test, its one statement (SCHEMA 2.3 cites it): the predicate c1Sym
  // reads there (cellSort, section 12), so an end writes a cell collection in the form c1Sym's
  // values have; (5) states the values of S as the finite collections of its instances, a Set's or
  // a Map's (kk:t34-collection-values at S), whose elements have no order of their own either. A
  // List cell collection is kk:t207-hook-result-sort's open point, not (5)'s, and is not read here.
  // A symbol whose K production says assoc or comm is no collection here (kompile writes no
  // comm{}(): SCHEMA 2.3).
  //
  // The normal form, inside out, every child first (canonP):
  //   - at all three, a nest of F is flattened, the operands that are S's unit (an application of a
  //     symbol hooked SET.unit, MAP.unit or LIST.unit declared () : S) are dropped, and the rest is
  //     rebuilt right-nested, F(o1, F(o2, ...)); one operand left is that operand; none left is the
  //     unit, the least of the units dropped under the order below (every unit denotes the empty
  //     collection, so the choice changes no meaning, and the least does not depend on the written
  //     order);
  //   - at Set and Map only, the operands are listed in the order below, by a stable insertion sort
  //     that never merges or drops a repeated element or Map key (kk:t35-set-concat-overlap: whether
  //     a repeat matters is what the end denotes, not its spelling); a rest variable comes after
  //     every element, two in their written order. A List keeps its written order.
  // The order (SCHEMA 2.3): two patterns compare by the first of these that differs: the variant's
  // rank; the variant's own fields; the children, left to right; their number. SCHEMA's ranks are,
  // from the least: string literal, variable, application, \top, \bottom, \and, \or, \not, \next,
  // \implies, \iff, \rewrites, \exists, \forall, \mu, \nu, \ceil, \floor, \equals, \in, \dv, the
  // associative application. A final is a ground tree of applications with no sort parameter whose
  // leaves may be \dv (README.md, "The interface", (c)), so the application (rank 3) and the \dv
  // (rank 21) are the variants ranked here, and a rest variable never meets the order (nfSorted).
  // An application's fields are its symbol's name, byte by byte, then its sort parameters; a \dv's
  // its sort, then its string's code points. Sorts compare one by one, a sort variable before a sort
  // application, then by name, then by the arguments left to right; then by their count. A name is
  // ASCII (kore-syntax.k:33-35), so its bytes are its code points, and <String is the natural
  // lexicographic order of strings (domains.md:1860-1862), a string being its sequence of code
  // points (kk:t405-hook-attribute [ruling] (D)). A pattern of another variant is no final's, and
  // meeting one in the order answers ticketUnbuilt. A \dv whose text holds a backslash holds an
  // escape no decoder here reads, so its code points are not known: where the order reads the
  // strings of two \dv that are not one token and one holds a backslash, the answer is ticketDv.
  // Two stops met as commuting operands give the lesser ticket (lesserTicket), as everywhere.

  // The names of symbols and sorts as Strings: STRING.token2string at any token sort
  // (kk:t405-hook-attribute [ruling] (A); user_manual.md:620-625).
  syntax String ::= idString(KoreId)         [function, total, hook(STRING.token2string), symbol(idString)]
                  | slashString(KoreSlashId) [function, total, hook(STRING.token2string), symbol(slashString)]
                  | symString(KoreSymbolId)  [function, total, symbol(symString)]
  rule symString(F:KoreId) => idString(F)
  rule symString(F:KoreSlashId) => slashString(F)

  syntax String ::= lesserTicket(String, String) [function, total, symbol(lesserTicket)]
  rule lesserTicket(T1, T2) => T1 requires notBool T2 <String T1
  rule lesserTicket(T1, T2) => T2 requires T2 <String T1

  // The collection a symbol concatenates, by its attributes: a Set or a Map (comm), a List (seq), or
  // none; with the hook of its unit and its sort S.
  syntax NfKind ::= nfComm(String, KoreSort) [symbol(nfComm)]
                    | nfSeq(String, KoreSort)  [symbol(nfSeq)]
                    | "nfNone"                   [symbol(nfNone)]
  syntax NfKind ::= nfKindOf(Map, Map, KoreSymbolId)          [function, total, symbol(nfKindOf)]
                    | nfKindBy(Map, Map, String, SymDecl)        [function, total, symbol(nfKindBy)]
                    | nfKindAt(Bool, String, Map, Map, KoreSort) [function, total, symbol(nfKindAt)]
                    | nfKindIf(Bool, NfKind)                   [function, total, symbol(nfKindIf)]
  rule nfKindOf(Sy, At, F:KoreSymbolId) => nfKindBy(Sy, At, hookOf(At, F), {Sy:Map [ F ]}:>SymDecl) requires F in_keys(Sy)
  rule nfKindOf(Sy, _, F:KoreSymbolId) => nfNone requires notBool F in_keys(Sy)
  rule nfKindBy(Sy, At, H, sym(.KoreSortVars, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)), R:KoreSort, _))
    => nfKindAt(A ==K R andBool B ==K R, H, Sy, At, R)
  rule nfKindBy(_, _, _, _) => nfNone [owise]
  rule nfKindAt(true, H, Sy, At, R:KoreSort)
    => nfKindIf(nfSort(Sy, At, R, "SET.Set", 1) orBool cellSort(Sy, At, R, collSet), nfComm("SET.unit", R)) requires H ==String "SET.concat"
  rule nfKindAt(true, H, Sy, At, R:KoreSort)
    => nfKindIf(nfSort(Sy, At, R, "MAP.Map", 2) orBool cellSort(Sy, At, R, collMap), nfComm("MAP.unit", R)) requires H ==String "MAP.concat"
  rule nfKindAt(true, H, Sy, At, R:KoreSort) => nfKindIf(nfSort(Sy, At, R, "LIST.List", 1), nfSeq("LIST.unit", R)) requires H ==String "LIST.concat"
  rule nfKindAt(_, _, _, _, _) => nfNone [owise]
  rule nfKindIf(true, K:NfKind) => K
  rule nfKindIf(false, _) => nfNone

  // S is a collection sort of the library's signature: no parameter, the sort hook D, and its
  // element{}() attribute naming a symbol declared at N arguments of SortKItem{}, of result S. A cell
  // collection's sort fails it and is read by cellSort instead (nfKindAt, above).
  syntax NfElem ::= nfElemSym(KoreSymbolId) [symbol(nfElemSym)]
                    | "nfNoElem"              [symbol(nfNoElem)]
  syntax NfElem ::= nfElemOf(Map, KoreId) [function, total, symbol(nfElemOf)]
                    | nfElemAttr(List)      [function, total, symbol(nfElemAttr)]   // the sort's attributes
  syntax Bool ::= nfSort(Map, Map, KoreSort, String, Int)   [function, total, symbol(nfSort)]
                | nfElem(Map, KoreSort, NfElem, Int)       [function, total, symbol(nfElem)]
                | nfElemDecl(SymDecl, KoreSort, Int)         [function, total, symbol(nfElemDecl)]
  syntax KoreSorts ::= kitemSorts(Int) [function, total, symbol(kitemSorts)]
  rule nfSort(Sy, At, `kore'Sort'App`(N:KoreId, .KoreSorts), D, K)
    => domainSort(At, `kore'Sort'App`(N, .KoreSorts), D) andBool nfElem(Sy, `kore'Sort'App`(N, .KoreSorts), nfElemOf(At, N), K)
  rule nfSort(_, _, _, _, _) => false [owise]
  rule nfElemOf(At, N:KoreId) => nfElemAttr({At:Map [ N ]}:>List) requires N in_keys(At)
  rule nfElemOf(At, N:KoreId) => nfNoElem requires notBool N in_keys(At)
  rule nfElemAttr(.List) => nfNoElem
  rule nfElemAttr(ListItem(`kore'App`(A:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(E:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns))) _)
    => nfElemSym(E)
    requires A ==K #token("element", "KoreId")
  rule nfElemAttr(ListItem(_) L) => nfElemAttr(L) [owise]
  rule nfElem(Sy, S:KoreSort, nfElemSym(E:KoreSymbolId), K) => nfElemDecl({Sy:Map [ E ]}:>SymDecl, S, K) requires E in_keys(Sy)
  rule nfElem(_, _, _, _) => false [owise]
  rule nfElemDecl(sym(.KoreSortVars, As:KoreSorts, R:KoreSort, _), S:KoreSort, K) => R ==K S andBool As ==K kitemSorts(K)
  rule nfElemDecl(_, _, _) => false [owise]
  rule kitemSorts(K) => .KoreSorts requires K <=Int 0
  rule kitemSorts(K) => `kore'Sorts`(`kore'Sort'App`(#token("SortKItem", "KoreId"), .KoreSorts), kitemSorts(K -Int 1)) requires K >Int 0

  // P is S's unit: an application, with no argument, of a symbol hooked UH (SET.unit, MAP.unit or
  // LIST.unit) declared () : S. The declaration is read first, as ctorSym reads its lookup first.
  syntax Bool ::= nfIsUnit(Map, Map, String, KoreSort, KorePattern) [function, total, symbol(nfIsUnit)]
                | nfUnitDecl(SymDecl, KoreSort)                     [function, total, symbol(nfUnitDecl)]
  rule nfIsUnit(Sy, At, UH, S:KoreSort, `kore'App`(U:KoreSymbolId, .KoreSorts, .KorePatterns))
    => nfUnitDecl({Sy:Map [ U ]}:>SymDecl, S) andBool hookOf(At, U) ==String UH
    requires U in_keys(Sy)
  rule nfIsUnit(_, _, _, _, _) => false [owise]
  rule nfUnitDecl(sym(.KoreSortVars, .KoreSorts, R:KoreSort, _), S:KoreSort) => R ==K S
  rule nfUnitDecl(_, _) => false [owise]

  // The canonical form of a pattern, or the ticket that stops it.
  syntax Canon  ::= canonOk(KorePattern)   [symbol(canonOk)]
                  | canonStop(String)      [symbol(canonStop)]
  syntax Canons ::= canonsOk(KorePatterns) [symbol(canonsOk)]
                  | canonsStop(String)     [symbol(canonsStop)]
  syntax Ops    ::= opsOk(List)            [symbol(opsOk)]      // a List of KorePattern
                  | opsStop(String)        [symbol(opsStop)]
  syntax Canon  ::= canonP(Map, Map, KorePattern)                                  [function, total, symbol(canonP)]
                  | canonApp(Map, Map, NfKind, KoreSymbolId, KoreSorts, Canons)  [function, total, symbol(canonApp)]
                  | nfForm(KoreSymbolId, Ops, Ops)                               [function, total, symbol(nfForm)]   // F, the operands kept, the units dropped
  syntax Canons ::= canonPs(Map, Map, KorePatterns) [function, total, symbol(canonPs)]
                  | canonCons(Canon, Canons)        [function, total, symbol(canonCons)]
  syntax KorePattern ::= nfNest(KoreSymbolId, KorePattern, List) [function, total, symbol(nfNest)]
  rule canonP(Sy, At, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => canonApp(Sy, At, nfKindOf(Sy, At, F), F, .KoreSorts, canonPs(Sy, At, Ps))
  rule canonP(Sy, At, `kore'App`(F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts), Ps:KorePatterns))
    => canonApp(Sy, At, nfNone, F, `kore'Sorts`(S, Ss), canonPs(Sy, At, Ps))
  rule canonP(_, _, P:KorePattern) => canonOk(P) [owise]
  rule canonPs(_, _, .KorePatterns) => canonsOk(.KorePatterns)
  rule canonPs(Sy, At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => canonCons(canonP(Sy, At, P), canonPs(Sy, At, Ps))
  rule canonCons(canonOk(P:KorePattern), canonsOk(Ps:KorePatterns)) => canonsOk(`kore'Patterns`(P, Ps))
  rule canonCons(canonStop(T), canonsOk(_)) => canonsStop(T)
  rule canonCons(canonOk(_), canonsStop(T)) => canonsStop(T)
  rule canonCons(canonStop(T1), canonsStop(T2)) => canonsStop(lesserTicket(T1, T2))
  rule canonApp(_, _, _, _, _, canonsStop(T)) => canonStop(T)
  rule canonApp(_, _, nfNone, F:KoreSymbolId, Ss:KoreSorts, canonsOk(Ps:KorePatterns)) => canonOk(`kore'App`(F, Ss, Ps))
  rule canonApp(Sy, At, nfComm(UH, S:KoreSort), F:KoreSymbolId, _, canonsOk(Ps:KorePatterns))
    => nfForm(F, nfSorted(nfKept(Sy, At, UH, S, nfFlat(F, Ps))), nfSorted(nfUnits(Sy, At, UH, S, nfFlat(F, Ps))))
  rule canonApp(Sy, At, nfSeq(UH, S:KoreSort), F:KoreSymbolId, _, canonsOk(Ps:KorePatterns))
    => nfForm(F, opsOk(nfKept(Sy, At, UH, S, nfFlat(F, Ps))), nfSorted(nfUnits(Sy, At, UH, S, nfFlat(F, Ps))))
  rule nfForm(_, opsStop(T), _) => canonStop(T)
  rule nfForm(F:KoreSymbolId, opsOk(ListItem(P:KorePattern) Os), _) => canonOk(nfNest(F, P, Os))
  rule nfForm(_, opsOk(.List), opsOk(ListItem(U:KorePattern) _)) => canonOk(U)
  rule nfForm(_, opsOk(.List), opsStop(T)) => canonStop(T)
  rule nfForm(_, _, _) => canonStop(ticketUnbuilt()) [owise]   // no operand: a concatenation has two
  rule nfNest(_, P:KorePattern, .List) => P
  rule nfNest(F:KoreSymbolId, P:KorePattern, ListItem(Q:KorePattern) Os)
    => `kore'App`(F, .KoreSorts, `kore'Patterns`(P, `kore'Patterns`(nfNest(F, Q, Os), .KorePatterns)))
  rule nfNest(F:KoreSymbolId, P:KorePattern, ListItem(_) Os) => nfNest(F, P, Os) [owise]

  // The operands of a nest of F (its children already canonical), the units among them, the rest.
  syntax List ::= nfFlat(KoreSymbolId, KorePatterns)            [function, total, symbol(nfFlat)]
                | nfKept(Map, Map, String, KoreSort, List)      [function, total, symbol(nfKept)]
                | nfUnits(Map, Map, String, KoreSort, List)     [function, total, symbol(nfUnits)]
                | nfRest(List, Bool)                            [function, total, symbol(nfRest)]   // the rest variables (true) or the others
  rule nfFlat(_, .KorePatterns) => .List
  rule nfFlat(F:KoreSymbolId, `kore'Patterns`(`kore'App`(G:KoreSymbolId, .KoreSorts, Qs:KorePatterns), Ps:KorePatterns))
    => nfFlat(F, Qs) nfFlat(F, Ps)
    requires G ==K F
  rule nfFlat(F:KoreSymbolId, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => ListItem(P) nfFlat(F, Ps) [owise]
  rule nfKept(_, _, _, _, .List) => .List
  rule nfKept(Sy, At, UH, S:KoreSort, ListItem(P:KorePattern) L) => ListItem(P) nfKept(Sy, At, UH, S, L)
    requires notBool nfIsUnit(Sy, At, UH, S, P)
  rule nfKept(Sy, At, UH, S:KoreSort, ListItem(P:KorePattern) L) => nfKept(Sy, At, UH, S, L)
    requires nfIsUnit(Sy, At, UH, S, P)
  rule nfKept(Sy, At, UH, S:KoreSort, ListItem(_) L) => nfKept(Sy, At, UH, S, L) [owise]
  rule nfUnits(_, _, _, _, .List) => .List
  rule nfUnits(Sy, At, UH, S:KoreSort, ListItem(P:KorePattern) L) => ListItem(P) nfUnits(Sy, At, UH, S, L)
    requires nfIsUnit(Sy, At, UH, S, P)
  rule nfUnits(Sy, At, UH, S:KoreSort, ListItem(_) L) => nfUnits(Sy, At, UH, S, L) [owise]
  syntax Bool ::= isRestVar(KorePattern) [function, total, symbol(isRestVar)]
  rule isRestVar(`kore'ElemVar`(_:KoreId, _:KoreSort)) => true
  rule isRestVar(`kore'SetVar`(_:KoreSetVarId, _:KoreSort)) => true
  rule isRestVar(_) => false [owise]
  rule nfRest(.List, _) => .List
  rule nfRest(ListItem(P:KorePattern) L, B) => ListItem(P) nfRest(L, B) requires isRestVar(P) ==Bool B
  rule nfRest(ListItem(_) L, B) => nfRest(L, B) [owise]

  // The operands of a Set or a Map in the order: the elements by a stable insertion sort (an operand
  // goes before the first that is not less than it), then the rest variables as written.
  syntax Ops ::= nfSorted(List)                           [function, total, symbol(nfSorted)]
               | opsAppend(Ops, List)                       [function, total, symbol(opsAppend)]
               | opsSort(List)                              [function, total, symbol(opsSort)]
               | opsInsertInto(KorePattern, Ops)            [function, total, symbol(opsInsertInto)]
               | opsInsert(KorePattern, List)               [function, total, symbol(opsInsert)]
               | opsInsertBy(KorePattern, KorePattern, List, Ord) [function, total, symbol(opsInsertBy)]
               | opsCons(KorePattern, Ops)                  [function, total, symbol(opsCons)]
  rule nfSorted(L) => opsAppend(opsSort(nfRest(L, false)), nfRest(L, true))
  rule opsAppend(opsOk(L1), L2) => opsOk(L1 L2)
  rule opsAppend(opsStop(T), _) => opsStop(T)
  rule opsSort(.List) => opsOk(.List)
  rule opsSort(ListItem(P:KorePattern) L) => opsInsertInto(P, opsSort(L))
  rule opsSort(ListItem(_) L) => opsSort(L) [owise]
  rule opsInsertInto(_, opsStop(T)) => opsStop(T)
  rule opsInsertInto(P:KorePattern, opsOk(L)) => opsInsert(P, L)
  rule opsInsert(P:KorePattern, .List) => opsOk(ListItem(P))
  rule opsInsert(P:KorePattern, ListItem(Q:KorePattern) L) => opsInsertBy(P, Q, L, patOrder(P, Q))
  rule opsInsert(P:KorePattern, ListItem(_) L) => opsInsert(P, L) [owise]
  rule opsInsertBy(P:KorePattern, Q:KorePattern, L, ordGt) => opsCons(Q, opsInsert(P, L))
  rule opsInsertBy(P:KorePattern, Q:KorePattern, L, ordLt) => opsOk(ListItem(P) ListItem(Q) L)
  rule opsInsertBy(P:KorePattern, Q:KorePattern, L, ordEq) => opsOk(ListItem(P) ListItem(Q) L)
  rule opsInsertBy(_, _, _, ordStop(T)) => opsStop(T)
  rule opsCons(Q:KorePattern, opsOk(L)) => opsOk(ListItem(Q) L)
  rule opsCons(_, opsStop(T)) => opsStop(T)

  // SCHEMA 2.3's order of two patterns (above).
  syntax Ord ::= "ordLt"         [symbol(ordLt)]
               | "ordEq"         [symbol(ordEq)]
               | "ordGt"         [symbol(ordGt)]
               | ordStop(String) [symbol(ordStop)]
  syntax Rank ::= ranked(Int) [symbol(ranked)]
                | "unranked"  [symbol(unranked)]
  syntax Rank ::= patRank(KorePattern) [function, total, symbol(patRank)]
  syntax Ord ::= patOrder(KorePattern, KorePattern)       [function, total, symbol(patOrder)]
               | patFields(KorePattern, KorePattern)      [function, total, symbol(patFields)]
               | ordThen(Ord, Ord)                        [function, total, symbol(ordThen)]
               | ordRank(Rank, Rank)                      [function, total, symbol(ordRank)]
               | ordStr(String, String)                   [function, total, symbol(ordStr)]
               | ordStrBy(Bool, Bool)                     [function, total, symbol(ordStrBy)]   // A <String B, B <String A
               | ordInt(Int, Int)                         [function, total, symbol(ordInt)]
               | ordKids(KorePatterns, KorePatterns)      [function, total, symbol(ordKids)]
               | ordSort(KoreSort, KoreSort)              [function, total, symbol(ordSort)]
               | ordSorts(KoreSorts, KoreSorts)           [function, total, symbol(ordSorts)]
               | ordText(KoreString, KoreString)          [function, total, symbol(ordText)]
               | ordTextBy(Bool, DecLit, DecLit)          [function, total, symbol(ordTextBy)]   // one token, the two texts decoded
  rule patRank(`kore'App`(_:KoreSymbolId, _:KoreSorts, _:KorePatterns)) => ranked(3)
  rule patRank(\dv { _:KoreSort } ( _:KoreString )) => ranked(21)
  rule patRank(_) => unranked [owise]
  rule patOrder(P:KorePattern, Q:KorePattern) => ordThen(ordRank(patRank(P), patRank(Q)), patFields(P, Q))
  rule ordRank(ranked(I), ranked(J)) => ordInt(I, J)
  rule ordRank(_, _) => ordStop(ticketUnbuilt()) [owise]
  rule patFields(`kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), `kore'App`(G:KoreSymbolId, Ts:KoreSorts, Qs:KorePatterns))
    => ordThen(ordStr(symString(F), symString(G)), ordThen(ordSorts(Ss, Ts), ordKids(Ps, Qs)))
  rule patFields(\dv { S:KoreSort } ( L:KoreString ), \dv { T:KoreSort } ( M:KoreString ))
    => ordThen(ordSort(S, T), ordText(L, M))
  rule patFields(_, _) => ordStop(ticketUnbuilt()) [owise]
  rule ordThen(ordEq, O:Ord) => O
  rule ordThen(O:Ord, _) => O [owise]
  // Dispatched by rule on the two tests, so that no two rules of ordStr overlap.
  rule ordStr(A, B) => ordStrBy(A <String B, B <String A)
  rule ordStrBy(true, _) => ordLt
  rule ordStrBy(false, true) => ordGt
  rule ordStrBy(false, false) => ordEq
  rule ordInt(I, J) => ordLt requires I <Int J
  rule ordInt(I, J) => ordGt requires J <Int I
  rule ordInt(_, _) => ordEq [owise]
  rule ordKids(.KorePatterns, .KorePatterns) => ordEq
  rule ordKids(.KorePatterns, `kore'Patterns`(_:KorePattern, _:KorePatterns)) => ordLt
  rule ordKids(`kore'Patterns`(_:KorePattern, _:KorePatterns), .KorePatterns) => ordGt
  rule ordKids(`kore'Patterns`(P:KorePattern, Ps:KorePatterns), `kore'Patterns`(Q:KorePattern, Qs:KorePatterns))
    => ordThen(patOrder(P, Q), ordKids(Ps, Qs))
  rule ordSorts(.KoreSorts, .KoreSorts) => ordEq
  rule ordSorts(.KoreSorts, `kore'Sorts`(_:KoreSort, _:KoreSorts)) => ordLt
  rule ordSorts(`kore'Sorts`(_:KoreSort, _:KoreSorts), .KoreSorts) => ordGt
  rule ordSorts(`kore'Sorts`(S:KoreSort, Ss:KoreSorts), `kore'Sorts`(T:KoreSort, Ts:KoreSorts))
    => ordThen(ordSort(S, T), ordSorts(Ss, Ts))
  rule ordSort(`kore'Sort'App`(A:KoreId, As:KoreSorts), `kore'Sort'App`(B:KoreId, Bs:KoreSorts))
    => ordThen(ordStr(idString(A), idString(B)), ordSorts(As, Bs))
  rule ordSort(A:KoreId, B:KoreId) => ordStr(idString(A), idString(B))
  rule ordSort(_:KoreId, `kore'Sort'App`(_:KoreId, _:KoreSorts)) => ordLt
  rule ordSort(`kore'Sort'App`(_:KoreId, _:KoreSorts), _:KoreId) => ordGt
  rule ordText(L:KoreString, M:KoreString)
    => ordTextBy(L ==K M, decodeLit(unquote(kstring(L))), decodeLit(unquote(kstring(M))))
  rule ordTextBy(true, _, _) => ordEq
  rule ordTextBy(false, _, _) => ordStop(ticketDv()) [owise]
  rule ordTextBy(false, decOk(A), decOk(B)) => ordStr(A, B)

  // The end written: each final of a finals end in the canonical form, the Set and the List of the
  // finals rebuilt from the List (no rule matches the Set, section 5); a stop answers its ticket.
  // Every other end is written as it is.
  syntax RunEnd ::= endInOrder(Map, Map, RunEnd) [function, total, symbol(endInOrder)]
                  | orderedFinals(Ops)           [function, total, symbol(orderedFinals)]
  syntax Ops ::= canonFinals(Map, Map, List)     [function, total, symbol(canonFinals)]
               | canonFinalsCons(Canon, Ops)     [function, total, symbol(canonFinalsCons)]
  rule endInOrder(Sy, At, finalsEnd(_, FL)) => orderedFinals(canonFinals(Sy, At, FL))
  rule endInOrder(_, _, E:RunEnd) => E [owise]
  // The end of a fork's one reading, written so before endsOf (section 5, the fork), and again at
  // ended: equal to writing it once where endInOrder is idempotent, an instance of which
  // c69-d1-set-and-map with c183-endinorder-fixed-point checks (KDRESID4).
  syntax List ::= endsInOrder(Map, Map, List) [function, total, symbol(endsInOrder)]
  rule endsInOrder(_, _, .List) => .List
  rule endsInOrder(Sy, At, ListItem(E:RunEnd) L) => ListItem(endInOrder(Sy, At, E)) endsInOrder(Sy, At, L)
  rule endsInOrder(Sy, At, ListItem(X) L) => ListItem(X) endsInOrder(Sy, At, L) [owise]
  rule orderedFinals(opsOk(L)) => finalsEnd(listSet(L), L)
  rule orderedFinals(opsStop(T)) => stopEnd(unsupported(T))
  rule canonFinals(_, _, .List) => opsOk(.List)
  rule canonFinals(Sy, At, ListItem(P:KorePattern) L) => canonFinalsCons(canonP(Sy, At, P), canonFinals(Sy, At, L))
  rule canonFinals(Sy, At, ListItem(_) L) => canonFinals(Sy, At, L) [owise]
  rule canonFinalsCons(canonOk(P:KorePattern), opsOk(L)) => opsOk(ListItem(P) L)
  rule canonFinalsCons(canonStop(T), opsOk(_)) => opsStop(T)
  rule canonFinalsCons(canonOk(_), opsStop(T)) => opsStop(T)
  rule canonFinalsCons(canonStop(T1), opsStop(T2)) => opsStop(lesserTicket(T1, T2))

  // ================================================================ 14. readings: the hypotheses an end is taken under (DD-S1)
  //
  // The fourth input, $READINGS, is a set of named hypotheses, each kk:<entry>#<reading>: the
  // reading named of the entry's open point is assumed. It is written as a KORE pattern,
  // readings{}("kk:..", ..), one string literal per hypothesis, so the KorePattern parser reads it,
  // and it sits in the cell <readings>, which no rule rewrites: the final configuration carries the
  // hypotheses its end was taken under. readings{}() is the empty set, the strict run.
  // A hypothesis fixes its point's parameter (section 8) before the step begins (prepared): the
  // guards that fork where a parameter is not yet fixed take that reading instead, so a fixed
  // parameter never forks, and a parameter no hypothesis fixes forks as before. With no hypothesis
  // the readings start empty, as before $READINGS, and every answer is the one the strict run gives.
  // kore.k never holds which reading is a default (NORTH-STAR): it computes what the written text
  // gives under the readings it is handed. The exception is KDEFAULTS (k-rust-a8's ruling (A),
  // 2026-11-27: a run with no hypotheses is the decision): at the decided points below every run
  // takes the registry's decided default, each choice one rule (labelled where native/DEFAULTS.toml
  // cites it; section 3's t464 and t493 rules are unlabelled):
  //   kk:t202-int-pow-negative and kk:t208-int-powmod-negative (H2, "the decided defaults at
  //   INT.pow and INT.powmod");
  //   kk:t410-two-priority-attributes and kk:t424-rewrite-owise-beside-another-priority
  //   (section 2, ruleNum);
  //   kk:t03-applied-rule-blocks (section 8, blocksDefault) and
  //   kk:t425-eq-owise-beside-another-priority (eqNumber, eqDecidedNum);
  //   kk:t464-total-attribute-alone, kk:t493-injective-attribute-alone and
  //   kk:t396-ctor-attribute-alone (section 3, "the decided defaults", one rule per choice), where
  //   kore.k reads only the default's hypothesis;
  //   kk:t397-functional-attribute-alone (section 3, "the decided defaults": oneValueWhy's rule
  //   t397-functional-attribute-meaning), whose default has no hypothesis kore.k reads;
  //   kk:t481-recursive-alias (section 15, rule t481-undefined: a recursive alias applied is
  //   refused naming the entry).
  // Slice 1 reads kk:t03-applied-rule-blocks's two readings, which fix pBlocks:
  // applied-blocks true, undefined-rhs-does-not-block false (section 8). A hypothesis is compared
  // with these by whole-value String equality; nothing reads inside it. Since KDEFAULTS (k-rust-a8's
  // ruling (A), 2026-11-27) the strict run takes t03's decided default, applied-blocks
  // (blocksDefault), where it forked before; the hypothesis applied-blocks assumes what it already
  // computes, and undefined-rhs-does-not-block still gives that reading's end.
  // An input kore.k does not read is never ignored: before the text is read (start), the run is
  // refused by a ticket, and no step runs.
  //   KK-READINGS-UNREAD: a hypothesis that is not one of the readings read here (another entry, a
  //     reading of no entry, a spelling with an escape), or a $READINGS of another form;
  //   KK-READINGS-INADMISSIBLE: two readings of one open point (at most one per point).
  // native/tools/expect.ts writes $READINGS from native/READINGS.toml and refuses both before any
  // run, so no document of the flow reaches these two tickets (README.md, "The interface", (b)).
  syntax String ::= ticketReadingsUnread()       [function, total, symbol(ticketReadingsUnread)]
                  | ticketReadingsInadmissible() [function, total, symbol(ticketReadingsInadmissible)]
  rule ticketReadingsUnread()       => "KK-READINGS-UNREAD"
  rule ticketReadingsInadmissible() => "KK-READINGS-INADMISSIBLE"

  // The hypotheses read, whole.
  syntax String ::= hypAppliedBlocks() [function, total, symbol(hypAppliedBlocks)]
                  | hypRhsNoBlock()    [function, total, symbol(hypRhsNoBlock)]
  rule hypAppliedBlocks() => "kk:t03-applied-rule-blocks#applied-blocks"
  rule hypRhsNoBlock()    => "kk:t03-applied-rule-blocks#undefined-rhs-does-not-block"
  // KDEFAULTS (k-rust-a8's ruling, 2026-11-27): the decided defaults kore.k computes (section 3),
  // each read as a hypothesis that assumes what the strict run already computes. It fixes its
  // point's parameter (pTotalAttr, pInjectiveAttr, pCtorAttr), which no fork reads. The
  // alternatives (states-nothing; attribute-only, injectivity-axiom; stated-laws-only,
  // no-confusion) are no hypotheses read here.
  syntax String ::= hypTotalAtLeastOne()  [function, total, symbol(hypTotalAtLeastOne)]
                  | hypInjUniqueOutput()  [function, total, symbol(hypInjUniqueOutput)]
                  | hypCtorsForSort()     [function, total, symbol(hypCtorsForSort)]
  rule hypTotalAtLeastOne() => "kk:t464-total-attribute-alone#at-least-one"
  rule hypInjUniqueOutput() => "kk:t493-injective-attribute-alone#unique-output"
  rule hypCtorsForSort()    => "kk:t396-ctor-attribute-alone#constructors-for-sort"
  syntax Bool ::= hypRead(String) [function, total, symbol(hypRead)]
  rule hypRead(T) => T ==String hypAppliedBlocks() orBool T ==String hypRhsNoBlock()
                     orBool T ==String hypTotalAtLeastOne() orBool T ==String hypInjUniqueOutput()
                     orBool T ==String hypCtorsForSort()
  // The parameter a hypothesis read fixes, and its reading.
  syntax Param ::= hypParam(String) [function, symbol(hypParam)]
  syntax KItem ::= hypReading(String) [function, symbol(hypReading)]
  rule hypParam(T) => pBlocks requires T ==String hypAppliedBlocks()
  rule hypParam(T) => pBlocks requires T ==String hypRhsNoBlock()
  rule hypReading(T) => true requires T ==String hypAppliedBlocks()
  rule hypReading(T) => false requires T ==String hypRhsNoBlock()
  rule hypParam(T) => pTotalAttr requires T ==String hypTotalAtLeastOne()
  rule hypParam(T) => pInjectiveAttr requires T ==String hypInjUniqueOutput()
  rule hypReading(T) => T requires T ==String hypTotalAtLeastOne()
  rule hypReading(T) => T requires T ==String hypInjUniqueOutput()
  rule hypParam(T) => pCtorAttr requires T ==String hypCtorsForSort()
  rule hypReading(T) => T requires T ==String hypCtorsForSort()

  // The check, before the text is read: rdPass, or the ticket that refuses the input. An unread
  // hypothesis is told first, so that a clash is only looked for among readings read; either is
  // decided over the whole list, whatever its order.
  syntax RdCheck ::= "rdPass"       [symbol(rdPass)]
                   | rdStop(String) [symbol(rdStop)]
  syntax RdCheck ::= readingsCheck(KorePattern) [function, total, symbol(readingsCheck)]
                   | hypsCheck(Bool, List)      [function, total, symbol(hypsCheck)]
  syntax Bool ::= hypsUnread(List)          [function, total, symbol(hypsUnread)]
                | hypsClash(List, Map)      [function, symbol(hypsClash)]
                | hypClashAt(String, List, Map) [function, symbol(hypClashAt)]
  rule readingsCheck(`kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns)) => hypsCheck(hypsUnread(patList(Ps)), patList(Ps))
    requires F ==K #token("readings", "KoreId")
  rule readingsCheck(_) => rdStop(ticketReadingsUnread()) [owise]
  rule hypsCheck(true, _) => rdStop(ticketReadingsUnread())
  rule hypsCheck(false, L) => #if hypsClash(L, .Map) #then rdStop(ticketReadingsInadmissible()) #else rdPass #fi
  rule hypsUnread(.List) => false
  rule hypsUnread(ListItem(S:KoreString) L) => notBool hypRead(unquote(kstring(S))) orBool hypsUnread(L)
  rule hypsUnread(ListItem(_) _) => true [owise]
  // Over readings read only (hypsCheck): a second reading of a parameter already fixed otherwise.
  rule hypsClash(.List, _) => false
  rule hypsClash(ListItem(S:KoreString) L, Sg) => hypClashAt(unquote(kstring(S)), L, Sg)
  rule hypClashAt(T, _, Sg) => true
    requires hypParam(T) in_keys(Sg) andBool (Sg[hypParam(T)] orDefault 0) =/=K hypReading(T)
  rule hypClashAt(T, L, Sg) => hypsClash(L, Sg:Map [ hypParam(T) <- hypReading(T) ]) [owise]

  rule <k> start(_:KoreDefinition, _:KorePattern, _:KoreId) => rdStopped(readingsCheck(H)) </k>
       <readings> H:KorePattern </readings>
    requires readingsCheck(H) =/=K rdPass
  syntax KItem ::= rdStopped(RdCheck) [symbol(rdStopped)]
  rule <k> rdStopped(rdStop(T)) => .K </k>
       <answer> _ => unsupported(T) </answer>

  // The readings the step begins with (prepared), from hypotheses that passed the check: each
  // fixes its parameter (withParam, section 8).
  syntax Map ::= readingsMap(KorePattern) [function, symbol(readingsMap)]
               | hypsMap(List, Map)       [function, symbol(hypsMap)]
  rule readingsMap(`kore'App`(_:KoreSymbolId, .KoreSorts, Ps:KorePatterns)) => hypsMap(patList(Ps), .Map)
  rule hypsMap(.List, Sg) => Sg
  rule hypsMap(ListItem(S:KoreString) L, Sg) => hypsMap(L, withParam(Sg, hypParam(unquote(kstring(S))), hypReading(unquote(kstring(S)))))

  // ================================================================ 15. aliases, read by their meaning (KK-ALIAS; its section 12 on its own branch)
  //
  // k-rust-a8's ruling (KK-ALIAS): kore.k reads an alias application by its KORE meaning, the
  // alias's right side with the arguments in place of the parameters, and an alias that no run
  // reaches does not bear. The meaning is kk:t224-all-path-alias reason (2): an alias sentence
  // defines the alias's application by := as its pattern, whose only free variables are the
  // declared ones (kore-syntax.md:270-271, 310-314), so an application denotes that pattern with
  // the arguments in place of the left side's variables; and kk:t480-alias-sort-instance: an
  // application g{S1, ..., Sk}(phi1, ..., phin) of g{V1, ..., Vk} denotes the right side at the
  // instance where each Vi is Si (every sort P writes, its variables' and binders' sorts included,
  // replaced at once as in "sort parameters" above), with each free occurrence of each Xi replaced
  // by phii. The arguments are not instantiated: a sort variable of the axiom stays free even
  // where it has a parameter's name (as there).
  //
  // Two kinds of failure (k-rust-a8's ruling, KK-ALIAS-2):
  //   Validity, eager: a fault anywhere refuses the whole text, in validity order, read or not
  //     (checkModules: an alias's right side counts for kk:t417, kk:t412 and kk:t419 whether or not
  //     it is applied). Where a sort in the right side is not read (\mu, \nu, a string, sugar), 4c
  //     (kk:t419) is not decided and the text may be invalid: KK-VALIDITY-UNDECIDED-4C, whether
  //     or not the alias is applied (aliasBodiesCheck). An alias sentence alone adds nothing else
  //     to the verdict (readSentence); an alias applied is checked as a symbol is (declSort).
  //   kore.k's expansion limits, lazy: met only in the axioms a run reads and in the start.
  //     KK-WAVE0-S2-ALIAS-CAPTURE  a binder of the right side binds a name free in an argument, so
  //                                the replacement could capture it; no renaming is done here, and
  //                                the test is conservative (any binder of such a name, in the
  //                                right side being instantiated);
  //     KK-WAVE0-S2-ALIAS          an alias at the head of \left-assoc or \right-assoc, sugar no
  //                                reader here expands (ticketAlias, section 10).
  //     Where. Every axiom of $MODULE's scope is expanded (axiomsRead, before the axioms are
  //     classified, so that an axiom written through an alias is classified by its meaning), and
  //     the start (startExp, before stepFrom reads it). An axiom whose expansion stops has no known
  //     meaning, so it is shown unread only by what it writes: a rewrite axiom written
  //     \rewrites{S'}(..), S' with no sort variable, is a rule at S' (kk:t02-step-successors (2)),
  //     and where S' is not the start's sort it is no rule and no competitor of the run; it is left
  //     out and its ticket does not bear (lazyRead). Any other stopped axiom bears: one whose head
  //     is an alias may be a rule at the start's sort, and a stated axiom may be an equation or a
  //     fact the run reads (an over-approximation: an unsupported answer, never a wrong end). The
  //     start bears always. The lazy class holds only axioms stopped by an expansion ticket
  //     (CAPTURE, the sugar head); an axiom stopped by a validity ticket (4C, decided in
  //     checkModules before any axiom is expanded) or by REC (axiomRead tests recReached before the
  //     lazy case) is never lazy, whatever its sort (k-rust-a8, KK-ALIAS-2).
  //   A recursive alias applied: an alias applied inside its own expansion, directly or through
  //     another alias. The text is valid (kk:t417 (2): the alias is declared in scope where its
  //     right side applies it), and what such an application denotes is kk:t481-recursive-alias's
  //     open point. Under its reading undefined an axiom applying it gives no theory, under
  //     least-fixpoint a theory, so it bears wherever an axiom of $MODULE's scope applies it, read
  //     or not; a recursive alias that no axiom applies changes no axiom under either reading and
  //     does not bear. A stopped axiom's ticket may hide its recursion (a lesser ticket met first),
  //     so recursion is decided from the right sides alone (recReached). KCore's registry decides
  //     the point (parameter recursive-alias-application, default undefined): a pattern applying
  //     a recursive alias, directly or through other aliases' right sides, stands for no pattern,
  //     so an axiom of the scope that applies one leaves $MODULE no theory, and a start that
  //     applies one is no pattern whose end could be asked. Either way the request has no end, and
  //     it is refused naming kk:t481-recursive-alias (../SCHEMA.md 2.3, refused, the default-mode
  //     case), by rule [t481-undefined] (aliasVerdict). Before KDALSET the answer was the ticket
  //     KK-WAVE0-S2-ALIAS-REC. The refusal presupposes a valid text whose constructs are read, so
  //     it is carried as partial(recursiveAlias()), the entry's id, which by String order comes
  //     after every KK- ticket: &&C keeps any construct's ticket (KK-VALIDITY-UNDECIDED-4C among
  //     them) before it, and the refusal is answered only where it alone stands. That is
  //     conservative where a construct ticket bears that hides no invalidity (CAPTURE, a lazy
  //     stop the run reads): under undefined the end is the refusal whatever that construct
  //     means, and kore.k answers the construct's ticket instead, an unsupported answer, never a
  //     wrong end. The alternative, least-fixpoint (the least solution of the defining equation,
  //     loop(X) the empty set), is not computed; its mutant t481-least-fixpoint-taken answers the
  //     old ticket in the refusal's place.
  //   Each ticket that bears is folded into the reader's verdict by &&C (the lesser ticket), so the
  //   answer does not depend on the order of axioms or arguments.
  //   An application with another number of sort parameters or arguments than its declaration is
  //     refused before the theory is read (kk:t412: declSort, instSort, argCount), and at the start
  //     answers KK-WAVE0-L2 as before (startExp leaves a start with a validity fault as written, and
  //     sortChecked answers it). The expansion's own case for it is ticketUnbuilt, which no valid
  //     text reaches.
  syntax String ::= recursiveAlias()     [function, total, symbol(recursiveAlias)]       // a recursive alias applied: kk:t481's id
                  | ticketAliasCapture() [function, total, symbol(ticketAliasCapture)]   // a binder of the right side over an argument's free name
                  | ticketValidity4c()   [function, total, symbol(ticketValidity4c)]     // 4c undecided: a sort of an alias's right side not read
  rule recursiveAlias()     => "kk:t481-recursive-alias"
  rule ticketAliasCapture() => "KK-WAVE0-S2-ALIAS-CAPTURE"
  // Named outside the KK-WAVE0 family, so that by String order (&&C) it comes before every
  // construct ticket: a text whose validity is undecided may have no theory to read constructs of.
  rule ticketValidity4c()   => "KK-VALIDITY-UNDECIDED-4C"

  // The alias definitions in scope, by name: the declared sort parameters, the left side's
  // variables and the right side.
  syntax AliasDef ::= aliasDef(KoreSortVars, KorePatterns, KorePattern) [symbol(aliasDef)]
  syntax Map ::= aliasDefs(List) [function, total, symbol(aliasDefs)]   // a List of KoreSentence
  rule aliasDefs(.List) => .Map
  rule aliasDefs(ListItem(alias `kore'Head`(F:KoreSymbolId, Vs:KoreSortVars) ( _:KoreSorts ) : _:KoreSort where `kore'App`(_:KoreSymbolId, _:KoreSorts, Xs:KorePatterns) := P:KorePattern _:KoreAttrs) L)
    => aliasDefs(L)::Map [ F <- aliasDef(Vs, Xs, P) ]
  rule aliasDefs(ListItem(_) L) => aliasDefs(L) [owise]

  // The validity of a module's patterns (checkModuleSig): every axiom's and claim's as before, and
  // each alias's right side for its validity alone: a fault refuses, and a sort in it not read (a
  // construct's ticket there) leaves 4c undecided, KK-VALIDITY-UNDECIDED-4C, applied or not.
  syntax List ::= axiomPatternsOf(KoreSentences) [function, total, symbol(axiomPatternsOf)]
  rule axiomPatternsOf(.KoreSentences) => .List
  rule axiomPatternsOf(axiom { _:KoreSortVars } P:KorePattern _:KoreAttrs Ss:KoreSentences)
    => ListItem(P) axiomPatternsOf(Ss)
  rule axiomPatternsOf(`kore'Claim`(_:KoreSortVars, P:KorePattern, _:KoreAttrs) Ss:KoreSentences)
    => ListItem(P) axiomPatternsOf(Ss)
  rule axiomPatternsOf(_:KoreSentence Ss:KoreSentences) => axiomPatternsOf(Ss) [owise]

  syntax Check ::= aliasBodiesCheck(Names, KoreSentences) [function, total, symbol(aliasBodiesCheck)]
                 | bodyCheck(SortOf)                      [function, total, symbol(bodyCheck)]
                 | validity4c(Check)                      [function, total, symbol(validity4c)]
                 | constructsOf(Check)                    [function, total, symbol(constructsOf)]
  rule aliasBodiesCheck(_, .KoreSentences) => pass
  rule aliasBodiesCheck(Ns, alias _:KoreHead ( _:KoreSorts ) : _:KoreSort where _:KoreApp := P:KorePattern _:KoreAttrs Ss:KoreSentences)
    => bodyCheck(sortOf(Ns, P)) &&C aliasBodiesCheck(Ns, Ss)
  rule aliasBodiesCheck(Ns, _:KoreSentence Ss:KoreSentences) => aliasBodiesCheck(Ns, Ss) [owise]
  rule bodyCheck(sorted(_, C)) => validity4c(C)
  rule bodyCheck(unsorted(C)) => validity4c(C &&C partial(ticketValidity4c()))   // P's own sort not read
  rule validity4c(partial(_)) => partial(ticketValidity4c())
  rule validity4c(C) => C [owise]
  // An expanded pattern of a valid text is valid (each argument is of its parameter's sort at the
  // instance); a fault there is no case any rule builds.
  rule constructsOf(undeclared) => partial(ticketUnbuilt())
  rule constructsOf(ill) => partial(ticketUnbuilt())
  rule constructsOf(C) => C [owise]

  // The axioms of $MODULE's scope with every alias application read (judge), the verdict on what
  // the expansion met that bears whatever the run reads, and the stopped rewrite axioms whose
  // tickets bear only where the run reads them (lazyStop); a text with no alias in scope is read as
  // before.
  syntax LazyStop ::= lazyStop(KoreSort, String) [symbol(lazyStop)]   // a rule's written sort, its ticket
  syntax AxExp ::= axExp(List, Check, List) [symbol(axExp)]
  syntax AxExp ::= axiomsRead(Names, Map, List)                      [function, total, symbol(axiomsRead)]
                 | expandAxioms(Names, Map, List, List, Check, List) [function, total, symbol(expandAxioms)]   // .., the axioms left, those read, .., the lazy stops
                 | axiomRead(Names, Map, KoreSentence, Exp, List, List, Check, List) [function, total, symbol(axiomRead)]
  rule axiomsRead(_, Ad, Ax) => axExp(Ax, pass, .List) requires Ad ==K .Map
  rule axiomsRead(Ns, Ad, Ax) => expandAxioms(Ns, Ad, Ax, .List, pass, .List) requires Ad =/=K .Map
  rule expandAxioms(_, _, .List, D, C, Z) => axExp(D, C, Z)
  rule expandAxioms(Ns, Ad, ListItem(axiom { Vs:KoreSortVars } P:KorePattern As:KoreAttrs) L, D, C, Z)
    => axiomRead(Ns, Ad, axiom { Vs } P As, expand(Ad, .Set, .Map, .Map, .Set, P), L, D, C, Z)
  rule expandAxioms(Ns, Ad, ListItem(S) L, D, C, Z) => expandAxioms(Ns, Ad, L, D ListItem(S), C, Z) [owise]
  rule axiomRead(Ns, Ad, axiom { Vs:KoreSortVars } P:KorePattern As:KoreAttrs, expd(Q:KorePattern), L, D, C, Z)
    => expandAxioms(Ns, Ad, L, D ListItem(axiom { Vs } Q As), C, Z)
    requires Q ==K P
  rule axiomRead(Ns, Ad, axiom { Vs:KoreSortVars } P:KorePattern As:KoreAttrs, expd(Q:KorePattern), L, D, C, Z)
    => expandAxioms(Ns, Ad, L, D ListItem(axiom { Vs } Q As), C &&C constructsOf(checkAny(Ns, Q)), Z)
    requires Q =/=K P
  // A stopped axiom: a recursive alias reached bears (t481); else a written rewrite axiom at a sort
  // with no sort variable is left out, its ticket lazy; else the ticket bears.
  rule axiomRead(Ns, Ad, axiom { Vs:KoreSortVars } P:KorePattern As:KoreAttrs, expStop(_), L, D, C, Z)
    => expandAxioms(Ns, Ad, L, D ListItem(axiom { Vs } P As), C &&C partial(recursiveAlias()), Z)
    requires recReached(Ad, P)
  rule axiomRead(Ns, Ad, axiom { _:KoreSortVars } \rewrites { S:KoreSort } ( P1:KorePattern , P2:KorePattern ) _:KoreAttrs, expStop(T), L, D, C, Z)
    => expandAxioms(Ns, Ad, L, D, C, Z ListItem(lazyStop(S, T)))
    requires sortVarsOf(S) ==K .Set
     andBool notBool recReached(Ad, \rewrites { S } ( P1 , P2 ))
  rule axiomRead(Ns, Ad, axiom { Vs:KoreSortVars } P:KorePattern As:KoreAttrs, expStop(T), L, D, C, Z)
    => expandAxioms(Ns, Ad, L, D ListItem(axiom { Vs } P As), C &&C partial(T), Z)
    requires notBool recReached(Ad, P) andBool notBool lazyForm(P)
  rule axiomRead(Ns, Ad, S:KoreSentence, _, L, D, C, Z) => expandAxioms(Ns, Ad, L, D ListItem(S), C, Z) [owise]
  syntax Bool ::= lazyForm(KorePattern) [function, total, symbol(lazyForm)]
  rule lazyForm(\rewrites { S:KoreSort } ( _:KorePattern , _:KorePattern )) => sortVarsOf(S) ==K .Set
  rule lazyForm(_) => false [owise]

  // Then the start, where it has no validity fault (one that has is answered by sortChecked, as
  // before); then the verdict, as before KK-ALIAS, with the lazy stops the run reads.
  syntax KItem ::= aliasRead(AxExp, Check, Map)       [symbol(aliasRead)]
                 | startRead(Exp, Check, List, List)  [symbol(startRead)]
                 | aliasVerdict(Check, List)          [symbol(aliasVerdict)]
  rule <k> aliasRead(axExp(Ax, Cx, Z), C, Ad) => startRead(startExp(names(So, Sy), Ad, P), C &&C Cx, Ax, Z) </k>
       <start> P:KorePattern </start>
       <sorts> So </sorts>
       <symbols> Sy </symbols>
  rule <k> startRead(expd(P:KorePattern), C, Ax, Z) => aliasVerdict(C &&C lazyRead(sortOf(names(So, Sy), P), Z), Ax) </k>
       <start> _ => P </start>
       <sorts> So </sorts>
       <symbols> Sy </symbols>
  rule <k> startRead(expStop(T), C, Ax, _) => aliasVerdict(C &&C partial(T), Ax) </k>

  // kk:t481-recursive-alias, parameter recursive-alias-application, default undefined: where a
  // recursive alias applied is all that stands (an axiom of the scope or the start applies one,
  // and no construct's ticket comes before it), the request has no end, refused naming the entry.
  // Every other verdict is the reader's, as before KK-ALIAS.
  syntax Bool ::= recRefused(Check) [function, total, symbol(recRefused)]
  rule recRefused(partial(T)) => T ==String recursiveAlias()
  rule recRefused(_) => false [owise]
  rule [t481-undefined]: <k> aliasVerdict(C, _) => .K </k>
       <answer> _ => refused(recursiveAlias()) </answer>
    requires recRefused(C)
  rule <k> aliasVerdict(C, Ax) => verdict(C, Ax) </k>
    requires notBool recRefused(C)

  // The lazy stops the run reads: those at the start's sort S, the one sort of every term the step
  // reaches, where the rules of S are read (prepare, t02 (2)). A start whose sort is not read, or
  // that has a validity fault, leaves the rules' reading unknown here: every stop bears.
  syntax Check ::= lazyRead(SortOf, List) [function, total, symbol(lazyRead)]
                 | stopsAt(KoreSort, List) [function, total, symbol(stopsAt)]
                 | stopsAll(List)          [function, total, symbol(stopsAll)]
  rule lazyRead(sorted(S:KoreSort, C), Z) => stopsAt(S, Z) requires notBool faulty(C)
  rule lazyRead(_, Z) => stopsAll(Z) [owise]
  rule stopsAt(_, .List) => pass
  rule stopsAt(S:KoreSort, ListItem(lazyStop(S2:KoreSort, T)) Z) => partial(T) &&C stopsAt(S, Z) requires S2 ==K S
  rule stopsAt(S:KoreSort, ListItem(_) Z) => stopsAt(S, Z) [owise]
  rule stopsAll(.List) => pass
  rule stopsAll(ListItem(lazyStop(_, T)) Z) => partial(T) &&C stopsAll(Z)
  rule stopsAll(ListItem(_) Z) => stopsAll(Z) [owise]

  // Recursion from the right sides alone: an alias reached from P (applied in P, or in the right
  // side of one reached; at the head of sugar too) that is reached again from its own right side.
  // The graph is finite, so the walk ends; an expansion of P is endless exactly where this holds.
  syntax List ::= appliedIn(Map, KorePattern)       [function, total, symbol(appliedIn)]   // KoreSymbolId items
                | appliedAll(Map, List)             [function, total, symbol(appliedAll)]
                | aliasHere(Map, KoreSymbolId)      [function, total, symbol(aliasHere)]
                | rightApplied(Map, KoreSymbolId)   [function, total, symbol(rightApplied)]
                | defApplied(Map, AliasDef)         [function, total, symbol(defApplied)]
                | reach(Map, List, Set, List)       [function, total, symbol(reach)]       // .., to visit, seen, reached in order
  syntax Bool ::= recReached(Map, KorePattern)      [function, total, symbol(recReached)]
                | recAmong(Map, List)               [function, total, symbol(recAmong)]
  rule appliedIn(Ad, `kore'App`(F:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => aliasHere(Ad, F) appliedAll(Ad, patList(Ps))
  rule appliedIn(Ad, \left-assoc { } ( `kore'App`(F:KoreSymbolId, _:KoreSorts, Ps:KorePatterns) )) => aliasHere(Ad, F) appliedAll(Ad, patList(Ps))
  rule appliedIn(Ad, \right-assoc { } ( `kore'App`(F:KoreSymbolId, _:KoreSorts, Ps:KorePatterns) )) => aliasHere(Ad, F) appliedAll(Ad, patList(Ps))
  rule appliedIn(Ad, P:KorePattern) => appliedAll(Ad, subPatterns(P)) [owise]
  rule appliedAll(_, .List) => .List
  rule appliedAll(Ad, ListItem(P:KorePattern) L) => appliedIn(Ad, P) appliedAll(Ad, L)
  rule appliedAll(Ad, ListItem(_) L) => appliedAll(Ad, L) [owise]
  rule aliasHere(Ad, F:KoreSymbolId) => ListItem(F) requires F in_keys(Ad)
  rule aliasHere(Ad, F:KoreSymbolId) => .List requires notBool F in_keys(Ad)
  rule rightApplied(Ad, F:KoreSymbolId) => defApplied(Ad, {Ad:Map [ F ]}:>AliasDef) requires F in_keys(Ad)
  rule rightApplied(Ad, F:KoreSymbolId) => .List requires notBool F in_keys(Ad)
  rule defApplied(Ad, aliasDef(_, _, P:KorePattern)) => appliedIn(Ad, P)
  rule reach(_, .List, _, Out) => Out
  rule reach(Ad, ListItem(F) Ws, Sn, Out) => reach(Ad, Ws, Sn, Out) requires F in Sn
  rule reach(Ad, ListItem(F:KoreSymbolId) Ws, Sn, Out) => reach(Ad, Ws rightApplied(Ad, F), Sn SetItem(F), Out ListItem(F))
    requires notBool F in Sn
  rule reach(Ad, ListItem(_) Ws, Sn, Out) => reach(Ad, Ws, Sn, Out) [owise]
  rule recReached(Ad, P:KorePattern) => recAmong(Ad, reach(Ad, appliedIn(Ad, P), .Set, .List))
  rule recAmong(_, .List) => false
  rule recAmong(Ad, ListItem(F:KoreSymbolId) L) => F in listSet(reach(Ad, rightApplied(Ad, F), .Set, .List)) orBool recAmong(Ad, L)
  rule recAmong(Ad, ListItem(_) L) => recAmong(Ad, L) [owise]

  syntax Exp ::= startExp(Names, Map, KorePattern) [function, total, symbol(startExp)]
  syntax Bool ::= faulty(Check) [function, total, symbol(faulty)]
  rule faulty(undeclared) => true
  rule faulty(ill) => true
  rule faulty(_) => false [owise]
  rule startExp(_, Ad, P:KorePattern) => expd(P) requires Ad ==K .Map
  rule startExp(Ns, Ad, P:KorePattern) => expd(P) requires Ad =/=K .Map andBool faulty(checkAny(Ns, P))
  rule startExp(Ns, Ad, P:KorePattern) => expand(Ad, .Set, .Map, .Map, .Set, P)
    requires Ad =/=K .Map andBool notBool faulty(checkAny(Ns, P))

  // The expansion. expand(Ad, Vi, Th, Sb, Fn, P): Ad the alias definitions; Vi the aliases whose
  // right sides P lies in; Th the instance of the sort parameters of the innermost one (.Map
  // outside any); Sb its parameters' names, free here, to their arguments, each already read;
  // Fn the names free in those arguments. A pattern with no alias applied is rebuilt as written.
  syntax Exp  ::= expd(KorePattern) [symbol(expd)]
                | expStop(String)   [symbol(expStop)]
  syntax Exps ::= expl(List)        [symbol(expl)]       // KorePattern items
                | expsStop(String)  [symbol(expsStop)]
  syntax Bind ::= binds(Map, Set)   [symbol(binds)]
                | "bindCount"       [symbol(bindCount)]
  syntax Exp  ::= expand(Map, Set, Map, Map, Set, KorePattern)         [function, total, symbol(expand)]
                | expandAt(Map, Set, Map, Map, Set, VarAt, KorePattern) [function, total, symbol(expandAt)]
                | aliasExp(Map, Set, KoreSymbolId, KoreSorts, Exps)     [function, total, symbol(aliasExp)]
                | bodyOf(Map, Set, AliasDef, KoreSorts, List)           [function, total, symbol(bodyOf)]
                | bodyAt(Map, Set, Inst, Bind, KorePattern)             [function, total, symbol(bodyAt)]
                | rebuild(KorePattern, Map, Exps)                       [function, total, symbol(rebuild)]
  syntax Exps ::= expandAll(Map, Set, Map, Map, Set, List)              [function, total, symbol(expandAll)]
                | expCons(Exp, Exps)                                    [function, total, symbol(expCons)]
  syntax Bind ::= paramsOf(List, List, Map, Set)                        [function, total, symbol(paramsOf)]
                | paramAt(VarAt, KorePattern, List, List, Map, Set)     [function, total, symbol(paramAt)]
  syntax String ::= lesserTicket(String, String)                        [function, total, symbol(lesserTicket)]
  syntax KorePatterns ::= toPats(List)                                  [function, total, symbol(toPats)]

  rule expand(Ad, Vi, Th, Sb, Fn, P:KorePattern) => expandAt(Ad, Vi, Th, Sb, Fn, varAt(P), P)

  // A variable: a parameter's free occurrence is its argument; any other is kept, at its sort's
  // instance.
  rule expandAt(_, _, _, Sb, _, isVar(X:KItem, _), _) => expd({Sb:Map [ X ]}:>KorePattern)
    requires X in_keys(Sb)
  rule expandAt(_, _, Th, Sb, _, isVar(X:KItem, _), `kore'ElemVar`(N:KoreId, S:KoreSort))
    => expd(`kore'ElemVar`(N, substSort(Th, S)))
    requires notBool X in_keys(Sb)
  rule expandAt(_, _, Th, Sb, _, isVar(X:KItem, _), `kore'SetVar`(N:KoreSetVarId, S:KoreSort))
    => expd(`kore'SetVar`(N, substSort(Th, S)))
    requires notBool X in_keys(Sb)
  // A binder: the parameter of its name is bound below it; a name free in an argument is not
  // bound there (no capture).
  rule expandAt(_, _, _, _, Fn, bindsVar(X:KItem, _), _) => expStop(ticketAliasCapture())
    requires X in Fn
  rule expandAt(Ad, Vi, Th, Sb, Fn, bindsVar(X:KItem, _), P:KorePattern)
    => rebuild(P, Th, expandAll(Ad, Vi, Th, Sb[X <- undef], Fn, subPatterns(P)))
    requires notBool X in Fn
  // An alias applied: its arguments first, at the sort parameters' instance here.
  rule expandAt(Ad, Vi, Th, Sb, Fn, notVar, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns))
    => aliasExp(Ad, Vi, F, substSorts(Th, Ss), expandAll(Ad, Vi, Th, Sb, Fn, patList(Ps)))
    requires F in_keys(Ad)
  rule expandAt(Ad, _, _, _, _, notVar, \left-assoc { } ( `kore'App`(F:KoreSymbolId, _:KoreSorts, _:KorePatterns) ))
    => expStop(ticketAlias())
    requires F in_keys(Ad)
  rule expandAt(Ad, _, _, _, _, notVar, \right-assoc { } ( `kore'App`(F:KoreSymbolId, _:KoreSorts, _:KorePatterns) ))
    => expStop(ticketAlias())
    requires F in_keys(Ad)
  rule expandAt(Ad, Vi, Th, Sb, Fn, _, P:KorePattern)
    => rebuild(P, Th, expandAll(Ad, Vi, Th, Sb, Fn, subPatterns(P)))
    [owise]

  // The right side at the instance, its parameters bound to the arguments; inside it the alias
  // itself is being read (Vi), so an application of it there is recursion.
  rule aliasExp(_, _, _, _, expsStop(T)) => expStop(T)
  rule aliasExp(_, Vi, F:KoreSymbolId, _, expl(_)) => expStop(recursiveAlias())
    requires F in Vi
  rule aliasExp(Ad, Vi, F:KoreSymbolId, Ss:KoreSorts, expl(As)) => bodyOf(Ad, Vi SetItem(F), {Ad:Map [ F ]}:>AliasDef, Ss, As)
    requires notBool F in Vi andBool F in_keys(Ad)
  rule aliasExp(_, _, _, _, _) => expStop(ticketUnbuilt()) [owise]
  rule bodyOf(Ad, Vi, aliasDef(Vs:KoreSortVars, Xs:KorePatterns, P:KorePattern), Ss:KoreSorts, As)
    => bodyAt(Ad, Vi, instOf(Vs, Ss, .Map), paramsOf(patList(Xs), As, .Map, .Set), P)
  rule bodyAt(Ad, Vi, theta(Th), binds(Sb, Fn), P:KorePattern) => expand(Ad, Vi, Th, Sb, Fn, P)
  rule bodyAt(_, _, _, _, _) => expStop(ticketUnbuilt()) [owise]   // another number: kk:t412 refuses first
  rule paramsOf(.List, .List, Sb, Fn) => binds(Sb, Fn)
  rule paramsOf(ListItem(X:KorePattern) Xs, ListItem(A:KorePattern) As, Sb, Fn) => paramAt(varAt(X), A, Xs, As, Sb, Fn)
  rule paramsOf(_, _, _, _) => bindCount [owise]
  rule paramAt(isVar(N:KItem, _), A:KorePattern, Xs, As, Sb, Fn) => paramsOf(Xs, As, Sb:Map [ N <- A ], Fn |Set freeNames(A, .Set))
  rule paramAt(_, _, _, _, _, _) => bindCount [owise]   // a left side that is no variable: kk:t419 refuses first

  rule expandAll(_, _, _, _, _, .List) => expl(.List)
  rule expandAll(Ad, Vi, Th, Sb, Fn, ListItem(P:KorePattern) L)
    => expCons(expand(Ad, Vi, Th, Sb, Fn, P), expandAll(Ad, Vi, Th, Sb, Fn, L))
  rule expandAll(_, _, _, _, _, _) => expsStop(ticketUnbuilt()) [owise]
  rule expCons(expd(P:KorePattern), expl(L)) => expl(ListItem(P) L)
  rule expCons(expd(_), expsStop(T)) => expsStop(T)
  rule expCons(expStop(T), expl(_)) => expsStop(T)
  rule expCons(expStop(T1), expsStop(T2)) => expsStop(lesserTicket(T1, T2))
  rule lesserTicket(T1, T2) => T1 requires notBool T2 <String T1
  rule lesserTicket(T1, T2) => T2 requires T2 <String T1
  rule toPats(.List) => .KorePatterns
  rule toPats(ListItem(P:KorePattern) L) => `kore'Patterns`(P, toPats(L))
  rule toPats(ListItem(_) L) => toPats(L) [owise]

  // Each form rebuilt from its operands read, its sorts at the instance Th.
  rule rebuild(_, _, expsStop(T)) => expStop(T)
  rule rebuild(S:KoreString, _, expl(.List)) => expd(S)
  rule rebuild(`kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns), Th, expl(L))
    => expd(`kore'App`(F, substSorts(Th, Ss), toPats(L)))
  rule rebuild(\top { S:KoreSort } ( ), Th, expl(.List)) => expd(\top { substSort(Th, S) } ( ))
  rule rebuild(\bottom { S:KoreSort } ( ), Th, expl(.List)) => expd(\bottom { substSort(Th, S) } ( ))
  rule rebuild(\not { S:KoreSort } ( _:KorePattern ), Th, expl(ListItem(P:KorePattern)))
    => expd(\not { substSort(Th, S) } ( P ))
  rule rebuild(\and { S:KoreSort } ( _:KorePatterns ), Th, expl(L)) => expd(\and { substSort(Th, S) } ( toPats(L) ))
  rule rebuild(\or { S:KoreSort } ( _:KorePatterns ), Th, expl(L)) => expd(\or { substSort(Th, S) } ( toPats(L) ))
  rule rebuild(\implies { S:KoreSort } ( _:KorePattern , _:KorePattern ), Th, expl(ListItem(P:KorePattern) ListItem(Q:KorePattern)))
    => expd(\implies { substSort(Th, S) } ( P , Q ))
  rule rebuild(\iff { S:KoreSort } ( _:KorePattern , _:KorePattern ), Th, expl(ListItem(P:KorePattern) ListItem(Q:KorePattern)))
    => expd(\iff { substSort(Th, S) } ( P , Q ))
  rule rebuild(\exists { S:KoreSort } ( `kore'ElemVar`(X:KoreId, T:KoreSort) , _:KorePattern ), Th, expl(ListItem(P:KorePattern)))
    => expd(\exists { substSort(Th, S) } ( `kore'ElemVar`(X, substSort(Th, T)) , P ))
  rule rebuild(\forall { S:KoreSort } ( `kore'ElemVar`(X:KoreId, T:KoreSort) , _:KorePattern ), Th, expl(ListItem(P:KorePattern)))
    => expd(\forall { substSort(Th, S) } ( `kore'ElemVar`(X, substSort(Th, T)) , P ))
  rule rebuild(\mu { } ( `kore'SetVar`(X:KoreSetVarId, T:KoreSort) , _:KorePattern ), Th, expl(ListItem(P:KorePattern)))
    => expd(\mu { } ( `kore'SetVar`(X, substSort(Th, T)) , P ))
  rule rebuild(\nu { } ( `kore'SetVar`(X:KoreSetVarId, T:KoreSort) , _:KorePattern ), Th, expl(ListItem(P:KorePattern)))
    => expd(\nu { } ( `kore'SetVar`(X, substSort(Th, T)) , P ))
  rule rebuild(\ceil { S1:KoreSort , S2:KoreSort } ( _:KorePattern ), Th, expl(ListItem(P:KorePattern)))
    => expd(\ceil { substSort(Th, S1) , substSort(Th, S2) } ( P ))
  rule rebuild(\floor { S1:KoreSort , S2:KoreSort } ( _:KorePattern ), Th, expl(ListItem(P:KorePattern)))
    => expd(\floor { substSort(Th, S1) , substSort(Th, S2) } ( P ))
  rule rebuild(\equals { S1:KoreSort , S2:KoreSort } ( _:KorePattern , _:KorePattern ), Th, expl(ListItem(P:KorePattern) ListItem(Q:KorePattern)))
    => expd(\equals { substSort(Th, S1) , substSort(Th, S2) } ( P , Q ))
  rule rebuild(\in { S1:KoreSort , S2:KoreSort } ( _:KorePattern , _:KorePattern ), Th, expl(ListItem(P:KorePattern) ListItem(Q:KorePattern)))
    => expd(\in { substSort(Th, S1) , substSort(Th, S2) } ( P , Q ))
  rule rebuild(\next { S:KoreSort } ( _:KorePattern ), Th, expl(ListItem(P:KorePattern)))
    => expd(\next { substSort(Th, S) } ( P ))
  rule rebuild(\rewrites { S:KoreSort } ( _:KorePattern , _:KorePattern ), Th, expl(ListItem(P:KorePattern) ListItem(Q:KorePattern)))
    => expd(\rewrites { substSort(Th, S) } ( P , Q ))
  rule rebuild(\dv { S:KoreSort } ( V:KoreString ), Th, expl(.List)) => expd(\dv { substSort(Th, S) } ( V ))
  rule rebuild(\left-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns) ), Th, expl(L))
    => expd(\left-assoc { } ( `kore'App`(F, substSorts(Th, Ss), toPats(L)) ))
  rule rebuild(\right-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns) ), Th, expl(L))
    => expd(\right-assoc { } ( `kore'App`(F, substSorts(Th, Ss), toPats(L)) ))
  rule rebuild(_, _, _) => expStop(ticketUnbuilt()) [owise]

  // The names free in P (an element variable's KoreId, a set variable's KoreSetVarId); B, the
  // names bound around it (freeVars's walk).
  syntax Set ::= freeNames(KorePattern, Set)          [function, total, symbol(freeNames)]
               | freeNamesAt(VarAt, KorePattern, Set) [function, total, symbol(freeNamesAt)]
               | freeNamesAll(List, Set)              [function, total, symbol(freeNamesAll)]
  rule freeNames(P:KorePattern, B) => freeNamesAt(varAt(P), P, B)
  rule freeNamesAt(isVar(X:KItem, _), _, B) => SetItem(X) requires notBool X in B
  rule freeNamesAt(isVar(X:KItem, _), _, B) => .Set requires X in B
  rule freeNamesAt(bindsVar(X:KItem, _), P:KorePattern, B) => freeNamesAll(subPatterns(P), B |Set SetItem(X))
  rule freeNamesAt(notVar, P:KorePattern, B) => freeNamesAll(subPatterns(P), B)
  rule freeNamesAll(.List, _) => .Set
  rule freeNamesAll(ListItem(P:KorePattern) L, B) => freeNames(P, B) |Set freeNamesAll(L, B)

  // ---------------------------------------------------------------- FLOATSLICE: FLOAT values and hooks
  //
  // Increment 2 (the owner's decision, 2026-11-28): kore.k imports FLOAT and calls its host's hooks
  // for what K's text states, by HOOK-PLAN rule 5: a value stays a \dv; inside one application its
  // literal is decoded to a host Float (kore.k's reader gives the datum, built on the host from
  // integers by Int2Float and exact scaling, fBuild: kink admits no token-creating hook into a hooked
  // sort, so STRING.string2token at Float is not called), the host hook applied, and the result
  // written back (f2s, STRING.token2string). Every catalogue point is kore.k's own rule, guarded before any host call:
  // the literal's form (kk:t90-float-literal-forms (1)), its format (the two the host computes), and
  // its value where t90 (3) leaves it (a tie, a magnitude past the format's range). The host's own
  // value at such a point is never the meaning (HOOK-PLAN rule 2).
  //
  // A Float value is a datum of a format: N bits of precision and M bits of exponent, as the literal
  // `<value>p<N>x<M>` names them (domains.md:1484-1490). The format is part of the datum:
  // precisionFloat and exponentBitsFloat are functions (1511, 1519) with different values at 1.0f
  // and 1.0, so the two are different elements. A literal read (FDat) is fVal(F), a number whose
  // value the text states (nonzero, or the zero of a literal with no sign - written, below), held as
  // the host's Float F; fNaN(N, M) a NaN literal of its suffix's format, held by the format alone
  // (t90 (3) leaves which NaN open; the registry decides one-positive-nan, rules t90-nan-literal-*
  // below); fInf(F) the token Infinity of its suffix's format
  // (which value it names is kk:t144-float-comparisons's point, ends or rest); fSome(T) a literal
  // that has a value of its format which kore.k does not compute (its ticket T); fMaybe(T) a literal
  // of which the readings part on whether it has a value (its ticket T).
  // FLOATREST (2026-11-29) reads exponentFloat, Float2Int at a non-finite operand and floatFormat at
  // "%Rb", after the arithmetic below (HOOK-PLAN 6.2 (a), "FLOATREST").
  syntax FDat ::= fVal(Float)           [symbol(fVal)]
                | fNaN(Int, Int)        [symbol(fNaN)]   // its format, N and M
                | fInf(Bool, Int, Int)  [symbol(fInf)]   // negative, its format
                | fSome(String)  [symbol(fSome)]
                | fMaybe(String) [symbol(fMaybe)]
  syntax HVal ::= hFl(FDat)          [symbol(hFl)]         // an argument, as read
                | hFloat(Float)      [symbol(hFloat)]      // a result, the host's
                | hPosZero(Int, Int) [symbol(hPosZero)]    // the positive zero of a format, written by kore.k
                | "hUnnamed"         [symbol(hUnnamed)]    // one value the text states, of a datum it does not name (hookApp writes the application)
                | hInf(Bool, Int, Int) [symbol(hInf)]      // the token Infinity of a format, negative, written by kore.k (t143's decided neg-infinity, abs-infinity)
  syntax DvLit ::= dvLitFloat(FDat) [symbol(dvLitFloat)]
  rule litArg(dvLitFloat(D), hargs(L)) => hargs(ListItem(hFl(D)) L)
  // A Float literal is one element where its value is stated (fVal); a literal kore.k does not
  // compute has no fact kore.k states: its ticket, never a match. A token and a NaN literal: below.
  rule litWhy(dvLitFloat(fVal(_))) => noWhy
  // A NaN literal (KDNANK): kk:t90-float-literal-forms's point nan-literal-identity, which the
  // registry decides one-positive-nan (parameter float-nan-literal-identity; t90 (3) leaves which NaN
  // a literal names, and whether two NaN literals denote one element, unstated). The reading's
  // statement: every NaN literal of a format, a string of the third production with that format's
  // suffix (domains.md:1497), denotes one element of the format, whatever its spelling, a NaN whose
  // sign is positive, and NaN literals of different formats are different elements. So the \dv is
  // one element (here); two NaN literals of other text are one element where their suffixes name one
  // format (1484-1490: NaN, NaNd, NaND and NaNp53x11 at binary64; NaNf, NaNF and NaNp24x8 at
  // binary32), apart where they name two (t90-nan-literal-spellings-one); and signFloat at one is
  // false (t90-nan-literal-sign-positive, at fSign). The reader holds a NaN literal by its format
  // alone (fNaN(N, M)), so its spelling is never read. A NaN literal against a number literal (fVal)
  // is apart by the generic litMatch: isNaN, a function (1541, 1544), is true at the one and false at
  // the other, so they are no one element. Against a token or a literal kore.k does not compute,
  // that literal's ticket (fInfMatchWhy, litWhy). Alternatives, probes with no reading (t90's
  // kore.k note), mutations t90-nan-literal-identity-occurrence-distinct-taken (no one-value fact),
  // -spelling-distinct-taken and -negative-nan-taken.
  rule [t90-nan-literal-one-element]: litWhy(dvLitFloat(fNaN(_, _))) => noWhy
  rule [t90-nan-literal-spellings-one]: dvMatchBy(false, dvLitFloat(fNaN(N1, M1)), dvLitFloat(fNaN(N2, M2)))
    => #if N1 ==Int N2 andBool M1 ==Int M2 #then matched(.Map) #else apart #fi [priority(40)]
  // A token Infinity is one element (KDFLOAT7): under both of kk:t144-float-comparisons's readings
  // it names one value of its suffix's format in each interpretation (ends: the value above, or
  // below, every other; rest: some value of the format), as t90 (3) reads the token, and the
  // registry decides ends (parameter float-infinity-token-order). A match of a token keeps the
  // ticket it had (fInfMatchWhy, below), and only the one-value fact changes: kore.k does not
  // decide when a token and a literal of other text name one datum (two spellings of one token,
  // Infinity and +Infinity, or Infinityf and Infinityp24x8; a token against a number), which no
  // registry row reads.
  rule [t144-infinity-token-one-value]: litWhy(dvLitFloat(fInf(_, _, _))) => noWhy
  // A literal at or above its format's overflow threshold (fcRange, below; KDFLOAT8):
  // kk:t90-float-literal-forms's point out-of-range-literal, decided rest (registry parameter
  // float-literal-above-range), whose value is some (the reading rest: "in each interpretation the
  // literal names one datum of the format"). So the \dv is one element, as a token is, and stands
  // in a term as written; which datum it names is open, so its match is undecided (below). The
  // literal sentence (1478-1483) rounds it to a value of the format under every sense, so it has a
  // value in each interpretation and no reading gives it none. Alternative: the probe
  // t90-out-of-range-one-value-unread.
  rule [t90-out-of-range-one-value]: litWhy(dvLitFloat(fSome(T))) => noWhy requires T ==String ticketFloatRange()
  rule litWhy(dvLitFloat(D)) => why(unsupported(fTk(D))) [owise]
  // A match with a token Infinity or a past-range literal on either side: undecided, that literal's
  // ticket against the other operand's (as before, when litWhy gave each its ticket). Apart from
  // fVal's match by the pattern (neither is an fVal); a match of one \dv text is matched before
  // (dvMatchBy(true, ..)). A past-range literal names a datum the text leaves open, so it is
  // neither stated one with a number nor apart from it (the reading's consequence: no point that
  // depends on which datum is stated).
  syntax Why ::= fInfMatchWhy(FDat) [function, total, symbol(fInfMatchWhy)]
  rule fInfMatchWhy(fInf(_, _, _)) => why(unsupported(ticketFloatInfinity()))
  rule fInfMatchWhy(fSome(T)) => why(unsupported(T)) requires T ==String ticketFloatRange()
  rule fInfMatchWhy(D) => litWhy(dvLitFloat(D)) [owise]
  rule dvMatchBy(false, dvLitFloat(A), dvLitFloat(B)) => litMatch(worse(fInfMatchWhy(A), fInfMatchWhy(B)), dvLitFloat(A), dvLitFloat(B))
    requires isFInf(A) orBool isFInf(B) orBool isFRange(A) orBool isFRange(B) [priority(40)]
  // Two past-range literals of different texts: which datum each names is open per
  // interpretation, so whether they are one is open too (t90's reading rest). The implementations
  // part here (the registry row's columns): LLVM's finite value outside the format, the literal's
  // rational at the format's precision (measured at 2^128), tells 1.0e39f from 2.0e39f (mutation
  // t90-out-of-range-finite-outside-format-taken: apart), and krust's +Infinity makes them one
  // (mutation t90-out-of-range-overflow-to-infinity-taken: matched). Before the rule above.
  rule [t90-out-of-range-match-open]: dvMatchBy(false, dvLitFloat(fSome(A)), dvLitFloat(fSome(B))) => undecided(unsupported(ticketFloatRange()))
    requires A ==String ticketFloatRange() andBool B ==String ticketFloatRange() [priority(39)]
  syntax Bool ::= isFRange(FDat) [function, total, symbol(isFRange)]
  rule isFRange(fSome(T)) => T ==String ticketFloatRange()
  rule isFRange(_) => false [owise]
  rule encodeH(R:KoreSort, hFloat(F)) => floatDv(R, F)
  rule encodeH(R:KoreSort, hPosZero(N, M)) => vals(ListItem(fZeroDv(R, N, M)))
  rule encodeH(_, hUnnamed) => evHookUnnamed
  rule encodeH(R:KoreSort, hInf(Neg, N, M)) => vals(ListItem(fTextDv(R, #if Neg #then "-Infinity" #else "Infinity" #fi +String fSuf(N, M))))
  // A Float \dv as a value: a number in its one spelling; any other held as written (a token's
  // other spelling would assert an identity the text leaves open; a NaN literal is held as written
  // too, its spellings of one format matched as one element by t90-nan-literal-spellings-one).
  rule dvValue(dvLitFloat(fVal(F)), R:KoreSort, _) => floatDv(R, F)
  // Two Float literals of stated values matched: one element where they are one datum, the same
  // format (precisionFloat, exponentBitsFloat) and the same number (==Float, t144 (1), (2): the
  // numbers' equality, and no NaN reaches fVal) of the same sign (signFloat, 1532-1536: ==Float
  // equates the two zeros, 1638, which are two data, the zero of each written sign by t290's
  // written-sign); else apart, literals of different values being apart (t405 [ruling.kore] (3)).
  // Never by host ==K, which t90 (3) leaves no ground for.
  rule dvMatchBy(false, dvLitFloat(fVal(A)), dvLitFloat(fVal(B))) => #if fSame(A, B) #then matched(.Map) #else apart #fi [priority(40)]
  syntax Bool ::= fSame(Float, Float) [function, total, symbol(fSame)]
  rule fSame(A, B) => precisionFloat(A) ==Int precisionFloat(B) andBool exponentBitsFloat(A) ==Int exponentBitsFloat(B) andBool A ==Float B
                      andBool signFloat(A) ==Bool signFloat(B)

  // The Float case of litOf and dvRead (as STRSLICE's String case, tried first). A sort whose hook
  // is FLOAT.Float carries no other hook (hookIs), so it is neither String's sort, nor Bytes's, nor a
  // token sort with no hook; the three conjuncts state that, making this equation apart from
  // STRSLICE's, BYTESSLICE's and TOKENSLICE's litOf by complementary literals.
  rule litOf(At, S:KoreSort, L:KoreString) => floatLit(decodeLit(unquote(kstring(L))))
    requires domainSort(At, S, "FLOAT.Float") andBool notBool domainSort(At, S, "STRING.String")
             andBool notBool domainSort(At, S, "BYTES.Bytes") andBool notBool tokenSort(At, S) [priority(40)]
  rule dvRead(At, S:KoreSort) => true requires domainSort(At, S, "FLOAT.Float") [priority(40)]

  // The tickets of the Float points (native/TICKETS.toml).
  syntax String ::= ticketFloatForm()     [function, total, symbol(ticketFloatForm)]      // t90's readings part
                  | ticketFloatRound()    [function, total, symbol(ticketFloatRound)]     // t90 (3): a literal midway
                  | ticketFloatRange()    [function, total, symbol(ticketFloatRange)]     // t90 (3): a literal past the format's range
                  | ticketFloatInfinity() [function, total, symbol(ticketFloatInfinity)]  // t144; t143's infinities
                  | ticketFloatNaN()      [function, total, symbol(ticketFloatNaN)]       // t90 (3); t143's NaN points
                  | ticketFloatFormat()   [function, total, symbol(ticketFloatFormat)]    // a format the host does not compute
                  | ticketFloatUnnamed()  [function, total, symbol(ticketFloatUnnamed)]   // a datum no sentence names: Int2Float at 0; t290-rest-taken
  rule ticketFloatUnnamed()  => "KK-WAVE0-S2-FLOAT-UNNAMED"
  rule ticketFloatForm()     => "KK-WAVE0-S2-FLOAT-FORM"
  rule ticketFloatRound()    => "KK-WAVE0-S2-FLOAT-ROUND"
  rule ticketFloatRange()    => "KK-WAVE0-S2-FLOAT-RANGE"
  rule ticketFloatInfinity() => "KK-WAVE0-S2-FLOAT-INFINITY"
  rule ticketFloatNaN()      => "KK-WAVE0-S2-FLOAT-NAN"
  rule ticketFloatFormat()   => "KK-WAVE0-S2-FLOAT-FORMAT"
  syntax String ::= fTk(FDat) [function, total, symbol(fTk)]   // the ticket of a literal kore.k does not fix; "" at one it does
  rule fTk(fVal(_)) => ""
  rule fTk(fNaN(_, _)) => ticketFloatNaN()
  rule fTk(fInf(_, _, _)) => ticketFloatInfinity()
  rule fTk(fSome(T)) => T
  rule fTk(fMaybe(T)) => T
  syntax String ::= tLess(String, String) [function, total, symbol(tLess)]   // the lesser ticket, "" none
  rule tLess(T1, T2) => T2 requires T1 ==String ""
  rule tLess(T1, T2) => T1 requires T1 =/=String "" andBool (T2 ==String "" orBool notBool T2 <String T1)
  rule tLess(T1, T2) => T2 requires T1 =/=String "" andBool T2 =/=String "" andBool T2 <String T1

  // The decoder of a Float literal, from its decoded text (kk:t90-float-literal-forms (1), (2)):
  // FLOAT-SYNTAX's three productions (domains.md:1495-1497) and the prose's form (1469-1476). Where
  // both read the string alike it is read: a mantissa with a decimal point and an integer part, or
  // with no sign and a fractional part; an exponent; a suffix f F d D or pNxM. Where they part
  // (t90's readings productions and prose-form): a mantissa with no point (1e3, digits alone), a
  // sign before a mantissa with no integer part (+.5): read by the reading that gives each a value,
  // t90's decided policy either-form-value (fNoPoint, fPointFrac); a field of 0: ticketFloatForm
  // (fFmtTk). A string of neither (+NaN, 1.0p24) is no literal (t90 (4)): dvLitNone.
  syntax DvLit ::= floatLit(DecLit)                    [function, total, symbol(floatLit)]
                 | fLit(String, Int)                   [function, total, symbol(fLit)]         // the text, the suffix's index
                 | fFmt(String, FmtOf)                 [function, total, symbol(fFmt)]         // the body, the format
                 | fBody(Bool, Bool, String, Int, Int) [function, total, symbol(fBody)]        // a sign written, negative, the rest, N, M
                 | fBodyAt(Bool, Bool, String, Int, Int, Int)       [function, total, symbol(fBodyAt)]   // signed, negative, the rest, the index of its e or E (-1 none), N, M
                 | fMant(Bool, Bool, String, String, Int, Int, Int) [function, total, symbol(fMant)]   // signed, negative, the mantissa, the exponent text, N, M, the point
                 | fPoint(Bool, Bool, String, String, String, Int, Int) [function, total, symbol(fPoint)]   // signed, negative, the integer part, the fractional part, the exponent text, N, M
                 | fNoPoint(Bool, Bool, String, String, Int, Int)   [function, total, symbol(fNoPoint)]   // digits and an exponent read, negative, the digits, the exponent text, N, M
                 | fPointInt(Bool, Bool, String, String, String, Int, Int) [function, total, symbol(fPointInt)]   // the parts read, negative, I, F, the exponent text, N, M
                 | fPointFrac(Bool, Bool, Bool, String, String, Int, Int) [function, total, symbol(fPointFrac)]   // the parts read, signed, negative, F, the exponent text, N, M
                 | fDec(Bool, Int, Int, Int, Int)      [function, total, symbol(fDec)]         // negative, the digits' integer, the exponent of ten, N, M
  syntax FmtOf ::= fmt(Int, Int) [symbol(fmt)]
                 | "noFmt"       [symbol(noFmt)]
  syntax FmtOf ::= fmtOf(String) [function, total, symbol(fmtOf)]
  rule floatLit(decOk(T)) => fLit(T, fSufAt(T))
  rule floatLit(decBad) => dvLitEsc
  syntax Int ::= fSufAt(String)            [function, total, symbol(fSufAt)]   // where the suffix starts
               | fSufBy(String, Int)       [function, total, symbol(fSufBy)]   // the text, the index of its p or P (-1 none)
               | fFirst(Int, Int)          [function, total, symbol(fFirst)]   // the lesser index found, -1 none
               | fFind(String, String)     [function, total, symbol(fFind)]    // the first index of a character in S, -1 none
  // The suffix starts at the first p or P; with none, at the last character where it is f F d or D,
  // read by fLast ("" at the empty text); else at the end. The cases are apart by the index alone,
  // and every operand of their conditions is defined at every T.
  rule fSufAt(T) => fSufBy(T, fFirst(fFind(T, "p"), fFind(T, "P")))
  rule fSufBy(_, I) => I requires I >=Int 0
  rule fSufBy(T, I) => lengthString(T) -Int 1 requires I <Int 0 andBool fSufFD(fLast(T))
  rule fSufBy(T, I) => lengthString(T) requires I <Int 0 andBool notBool fSufFD(fLast(T))
  syntax Bool ::= fSufFD(String) [function, total, symbol(fSufFD)]   // one of the letters f F d D
  rule fSufFD(C) => C ==String "f" orBool C ==String "F" orBool C ==String "d" orBool C ==String "D"
  // findString at index 0, which is off the empty string's domain (H0b, intLit): -1 there, since no
  // character occurs in it, and findString's elsewhere. Its two cases are apart by S's emptiness.
  rule fFind(S, _) => -1 requires S ==String ""
  rule fFind(S, C) => findString(S, C, 0) requires S =/=String ""
  rule fFirst(A, B) => B requires A <Int 0
  rule fFirst(A, B) => A requires A >=Int 0 andBool (B <Int 0 orBool A <=Int B)
  rule fFirst(A, B) => B requires A >=Int 0 andBool B >=Int 0 andBool B <Int A
  rule fLit(T, I) => fFmt(substrString(T, 0, I), fmtOf(substrString(T, I, lengthString(T))))
  // The suffix: none, d or D binary64; f or F binary32; pNxM, either case, N bits of precision and
  // M of exponent (1484-1490).
  // Dispatched by Bool (fmtBy), so that its three cases are apart by their patterns.
  syntax FmtOf ::= fmtBy(Bool, Bool, String) [function, total, symbol(fmtBy)]   // binary64's, binary32's, the suffix
                 | fmtP(String)              [function, total, symbol(fmtP)]
                 | fmtPAt(String, Int)       [function, total, symbol(fmtPAt)]   // the suffix, the index of its x or X (-1 none)
                 | fmtPN(String, String, String) [function, total, symbol(fmtPN)]   // its first character, N's digits, M's digits
  rule fmtOf(X) => fmtBy(X ==String "" orBool X ==String "d" orBool X ==String "D", X ==String "f" orBool X ==String "F", X)
  rule fmtBy(true, _, _) => fmt(53, 11)
  rule fmtBy(false, true, _) => fmt(24, 8)
  rule fmtBy(false, false, X) => fmtP(X)
  // pNxM: the suffix is cut at its x into three strings, each a substring that exists, and only
  // those are tested. The two cases of fmtPAt are apart by the one condition under which the cuts
  // exist (an x after the first character), so no test reads a substring of an index outside X;
  // where there is none, the suffix has no N and M (noFmt).
  rule fmtP(X) => fmtPAt(X, fFirst(fFind(X, "x"), fFind(X, "X")))
  rule fmtPAt(X, I) => fmtPN(substrString(X, 0, 1), substrString(X, 1, I), substrString(X, I +Int 1, lengthString(X)))
    requires I >=Int 1 andBool I <Int lengthString(X)
  rule fmtPAt(X, I) => noFmt requires notBool (I >=Int 1 andBool I <Int lengthString(X))
  rule fmtPN(P, N, M) => fmt(String2Int(N), String2Int(M))
    requires (P ==String "p" orBool P ==String "P") andBool fDigits(N) andBool fDigits(M)
  rule fmtPN(P, N, M) => noFmt
    requires notBool ((P ==String "p" orBool P ==String "P") andBool fDigits(N) andBool fDigits(M))
  syntax Bool ::= fDigits(String)         [function, total, symbol(fDigits)]      // one decimal digit or more
                | fDigitsFrom(String, Int) [function, total, symbol(fDigitsFrom)]
  rule fDigits(S) => S =/=String "" andBool fDigitsFrom(S, 0)
  // A string's first character and the rest after it, each "" at the empty string: total, its two
  // cases apart by S's emptiness, so a test of either is defined wherever it is read.
  syntax String ::= fHead(String) [function, total, symbol(fHead)]
                  | fTail(String) [function, total, symbol(fTail)]
  rule fHead(S) => substrString(S, 0, 1) requires lengthString(S) >Int 0
  rule fHead(S) => "" requires lengthString(S) <=Int 0
  rule fTail(S) => substrString(S, 1, lengthString(S)) requires lengthString(S) >Int 0
  rule fTail(S) => "" requires lengthString(S) <=Int 0
  syntax String ::= fLast(String) [function, total, symbol(fLast)]   // the last character, "" at the empty string
  rule fLast(S) => substrString(S, lengthString(S) -Int 1, lengthString(S)) requires lengthString(S) >Int 0
  rule fLast(S) => "" requires lengthString(S) <=Int 0
  rule fDigitsFrom(S, I) => true requires I >=Int lengthString(S)
  rule fDigitsFrom(S, I) => findString("0123456789", substrString(S, I, I +Int 1), 0) >=Int 0 andBool fDigitsFrom(S, I +Int 1)
    requires I <Int lengthString(S)
  // The format (1484-1490). The host computes two formats, binary32 (p24x8) and binary64 (p53x11),
  // and kore.k calls it at no other: a literal of another format answers ticketFloatFormat, a gap of
  // the host's (krust), not a point of the text (a field of 1 is a format like any other,
  // kk:t141-float-thin-formats). A field of 0 is where t90's readings part (the productions admit
  // p0x0, the prose's N and M are positive): ticketFloatForm. t90's decided policy picks prose-form
  // there, no value; kore.k carries no \dv that denotes nothing (litWhy, dvValue and the match would
  // each need one), so the ticket stands at a field of 0 alone. (kk:t442-float-nonpositive-format-field
  // rules the Int fields of four operations, not a suffix: its "Not ruled here".)
  syntax String ::= fFmtTk(Int, Int) [function, total, symbol(fFmtTk)]   // "" at a format the host computes
                  | fSuf(Int, Int)   [function, total, symbol(fSuf)]     // the suffix kore.k writes
  rule fFmtTk(N, M) => "" requires (N ==Int 24 andBool M ==Int 8) orBool (N ==Int 53 andBool M ==Int 11)
  rule fFmtTk(N, M) => ticketFloatForm() requires N ==Int 0 orBool M ==Int 0
  rule fFmtTk(N, M) => ticketFloatFormat()
    requires N =/=Int 0 andBool M =/=Int 0 andBool notBool ((N ==Int 24 andBool M ==Int 8) orBool (N ==Int 53 andBool M ==Int 11))
  rule fSuf(N, M) => "p" +String Int2String(N) +String "x" +String Int2String(M)
  syntax FDat ::= fTkDat(String)                 [function, total, symbol(fTkDat)]
                | fInfAt(String, Bool, Int, Int) [function, total, symbol(fInfAt)]   // the format's ticket, negative, N, M
                | fNaNAt(String, Int, Int)       [function, total, symbol(fNaNAt)]
  rule fTkDat(T) => fMaybe(T) requires T ==String ticketFloatForm()
  rule fTkDat(T) => fSome(T) requires notBool T ==String ticketFloatForm()
  rule fFmt(_, noFmt) => dvLitNone
  // A sign is the body's first character, read by fHead, which is "" at the empty body: so the two
  // cases are apart by one condition, every operand of which is defined at every B.
  rule fFmt(B, fmt(N, M)) => fBody(true, fHead(B) ==String "-", fTail(B), N, M)
    requires fHead(B) ==String "+" orBool fHead(B) ==String "-"
  rule fFmt(B, fmt(N, M)) => fBody(false, false, B, N, M)
    requires notBool (fHead(B) ==String "+" orBool fHead(B) ==String "-")
  // Infinity, after an optional sign; NaN, with none (1496-1497): the host reads the token kore.k
  // writes, with the suffix pNxM, at a format it computes.
  rule fBody(_, Neg, R, N, M) => dvLitFloat(fInfAt(fFmtTk(N, M), Neg, N, M)) requires R ==String "Infinity"
  rule fBody(false, _, R, N, M) => dvLitFloat(fNaNAt(fFmtTk(N, M), N, M)) requires R ==String "NaN"
  rule fInfAt(T, Neg, N, M) => fInf(Neg, N, M) requires T ==String ""
  rule fInfAt(T, _, _, _) => fTkDat(T) requires notBool T ==String ""
  rule fNaNAt(T, N, M) => fNaN(N, M) requires T ==String ""
  rule fNaNAt(T, _, _) => fTkDat(T) requires notBool T ==String ""
  rule fBody(true, _, R, _, _) => dvLitNone requires R ==String "NaN"
  // Any other rest: cut at its first e or E (fFind, -1 at the empty rest), into the mantissa and
  // the exponent's text. fBodyAt's three cases are apart by the one condition under which the cuts
  // exist (an e after the first character), so no test reads a substring of an index outside R;
  // an e first, or none of R's characters before it, is no literal (dvLitNone).
  rule fBody(Sg, Neg, R, N, M) => fBodyAt(Sg, Neg, R, fFirst(fFind(R, "e"), fFind(R, "E")), N, M)
    requires R =/=String "Infinity" andBool R =/=String "NaN"
  rule fBodyAt(Sg, Neg, R, E, N, M) => fMant(Sg, Neg, substrString(R, 0, E), substrString(R, E +Int 1, lengthString(R)), N, M,
                                             fFind(substrString(R, 0, E), "."))
    requires E >Int 0 andBool E <Int lengthString(R)
  rule fBodyAt(Sg, Neg, R, E, N, M) => fMant(Sg, Neg, R, "0", N, M, fFind(R, ".")) requires E <Int 0
  rule fBodyAt(_, _, R, E, _, _) => dvLitNone requires E >=Int 0 andBool notBool (E >Int 0 andBool E <Int lengthString(R))
  // The mantissa and the exponent (a signed integer of one digit or more).
  syntax Bool ::= fExpOk(String) [function, total, symbol(fExpOk)]
  // Digits, or a sign and then digits: fHead and fTail are defined at every X, "" at the empty one.
  rule fExpOk(X) => fDigits(X) orBool (lengthString(X) >Int 1 andBool (fHead(X) ==String "+" orBool fHead(X) ==String "-") andBool fDigits(fTail(X)))
  // The exponent's integer, dispatched by Bool (fExpBy) on the three forms fExpOk admits, each a
  // test defined at every X, so its cases are apart by their patterns and String2Int is applied
  // only to digits. At a text of none of the three, 0: no caller reads it there (fPoint reads fExp
  // only under fExpOk), and it is no literal's exponent; fExp is total without that precondition.
  syntax Int ::= fExp(String) [function, total, symbol(fExp)]
               | fExpBy(Bool, Bool, Bool, String) [function, total, symbol(fExpBy)]   // digits, + then digits, - then digits, the text
  rule fExp(X) => fExpBy(fDigits(X), fHead(X) ==String "+" andBool fDigits(fTail(X)), fHead(X) ==String "-" andBool fDigits(fTail(X)), X)
  rule fExpBy(true, _, _, X) => String2Int(X)
  rule fExpBy(false, true, _, X) => String2Int(fTail(X))
  rule fExpBy(false, false, true, X) => 0 -Int String2Int(fTail(X))
  rule fExpBy(false, false, false, _) => 0
  // The mantissa, at the index Pt of its point (-1 none). A point inside Mn: Mn is cut there into
  // its integer part and its fractional part, each a substring that exists, and only those are
  // tested (fPoint). The cases are apart by Pt, and each test of the parts is a Bool dispatched on
  // (fNoPoint, fPointInt, fPointFrac), every operand of which is defined at every Mn.
  rule fMant(_, Neg, Mn, X, N, M, Pt) => fNoPoint(fDigits(Mn) andBool fExpOk(X), Neg, Mn, X, N, M) requires Pt <Int 0
  rule fMant(Sg, Neg, Mn, X, N, M, Pt) => fPoint(Sg, Neg, substrString(Mn, 0, Pt), substrString(Mn, Pt +Int 1, lengthString(Mn)), X, N, M)
    requires Pt >=Int 0 andBool Pt <Int lengthString(Mn)
  rule fMant(_, _, Mn, _, _, _, Pt) => dvLitNone requires Pt >=Int 0 andBool notBool Pt <Int lengthString(Mn)
  // No point, digits: the productions' literal, not the prose's form. kk:t90-float-literal-forms's
  // point literal-forms is decided by policy (registry parameter float-literal-forms,
  // either-form-value, picks productions and prose-form): at a string of one form only, the reading
  // under which it has a stated value. Here that is productions: the digits as the mantissa, times
  // 10 to the exponent (domains.md:1478-1483), so 1e3 is 1000 and digits alone their integer.
  rule [t90-literal-forms-productions]: fNoPoint(true, Neg, Mn, X, N, M) => fDec(Neg, String2Int(Mn), fExp(X), N, M)
  rule fNoPoint(false, _, _, _, _, _) => dvLitNone
  rule fPoint(_, Neg, I, F, X, N, M) => fPointInt(fDigits(I) andBool fExpOk(X) andBool (F ==String "" orBool fDigits(F)), Neg, I, F, X, N, M)
    requires I =/=String ""
  rule fPoint(Sg, Neg, I, F, X, N, M) => fPointFrac(fDigits(F) andBool fExpOk(X), Sg, Neg, F, X, N, M) requires I ==String ""
  // A point, an integer part I: both read it, the fractional part F empty or digits.
  rule fPointInt(true, Neg, I, F, X, N, M) => fDec(Neg, String2Int(I +String F), fExp(X) -Int lengthString(F), N, M)
  rule fPointInt(false, _, _, _, _, _, _) => dvLitNone
  // No integer part, a fractional part: unsigned both read it; signed, the prose's form only, which
  // t90's decided policy (either-form-value, above) picks there: +.5 is 1/2 and -.5 is -1/2.
  rule fPointFrac(true, false, Neg, F, X, N, M) => fDec(Neg, String2Int(F), fExp(X) -Int lengthString(F), N, M)
  rule [t90-literal-forms-prose-form]: fPointFrac(true, true, Neg, F, X, N, M) => fDec(Neg, String2Int(F), fExp(X) -Int lengthString(F), N, M)
  rule fPointFrac(false, _, _, _, _, _, _) => dvLitNone
  // Why this part is computed in K (fClass, fClassQ, fBuild here; the writer fDatText below), when
  // HOOK-PLAN 6.2 (a) leaves a function to the host unless its entry shows a dispute inside it.
  // Reading a literal is a catalogue point: which strings are literals is t90's and t290's, and
  // which datum a decimal names is t90 (2) and (3)'s. There the implementations part: KCore's PROBE3
  // measured LLVM admitting an out-of-range literal as a finite value outside its format, krust
  // giving it +-Infinity or +0, and KCore's own reader giving it no value. So kore.k owns the
  // reading in K, and the host is handed only the integers of a datum the text states, with
  // ticketFloatRound (FLOAT-ROUND) and ticketFloatRange (FLOAT-RANGE) at the open points. Writing a
  // value back as its exact decimal (fDatText) is kore.k's own written form of a Float in a term,
  // not arithmetic.
  // The value (1478-1483; t90 (2)): the digits D times 10^X, the rational q, rounded to the nearest
  // value of the suffix's format. kore.k tests q before the host reads the literal (fClass, below):
  // where q is a datum or lies nearer one datum than any other, the text states the value, that
  // datum (fBuild), the largest value too where q lies between it and the rounding threshold T (the
  // largest value plus half its unit in the last place; t90 (3): every sense gives the largest value
  // there); where q is midway between two data, or at or above T, t90 (3) states no value (and the
  // implementations part there) and kore.k answers ticketFloatRound or ticketFloatRange. No rounding rule is kore.k's: kk:t142-float-inexact-rounding's points are of
  // Int2Float and roundFloat. A zero: the zero of its written sign, kk:t290-float-literal-neg-zero's
  // decided written-sign (fZeroLit, below).
  syntax FDat ::= fDecAt(String, Bool, Int, Int, Int, Int) [function, total, symbol(fDecAt)]   // the format's ticket, negative, D, X, N, M
                | fNum(FCls, Bool, Int, Int, Int, Int)     [function, total, symbol(fNum)]
  rule fDec(Neg, D, X, N, M) => dvLitFloat(fDecAt(fFmtTk(N, M), Neg, D, X, N, M))
  rule fDecAt(T, _, _, _, _, _) => fTkDat(T) requires notBool T ==String ""
  rule fDecAt(T, Neg, D, _, N, M) => fZeroLit(Neg, N, M) requires T ==String "" andBool D ==Int 0
  rule fDecAt(T, Neg, D, X, N, M) => fNum(fClass(D, X, N, M), Neg, D, X, N, M) requires T ==String "" andBool D >Int 0
  rule fNum(fcExact, Neg, D, X, N, M) => fVal(fBuild(Neg, D, X, N, M))
  rule fNum(fcInexact, Neg, D, X, N, M) => fVal(fBuild(Neg, D, X, N, M))
  // The datum, built on the host from integers (kink admits no token-creating hook into a hooked
  // sort, so STRING.string2token at Float is not called): q * 2^-U rounded to the nearest integer S
  // (q is no tie here, so the nearest is one integer: floor(q * 2^-U + 1/2)), S * 2^U being the
  // nearest datum (S <= 2^N; at most the largest value, q being in range). Int2Float(S) is exact (S
  // is a datum: at most N bits), and each scaling by a power of two below is exact, every
  // intermediate lying between the datum and S, inside the range.
  syntax Float ::= fBuild(Bool, Int, Int, Int, Int)  [function, total, symbol(fBuild)]   // negative, D, X, N, M
                 | fBuildQ(Bool, Int, Int, Int, Int) [function, total, symbol(fBuildQ)]  // negative, A, B, N, M
                 | fBuildU(Bool, Int, Int, Int, Int, Int) [function, total, symbol(fBuildU)]   // negative, A, B, U, N, M
                 | fScale(Float, Int, Int, Int)      [function, total, symbol(fScale)]   // F * 2^U, N, M
  rule fBuild(Neg, D, X, N, M) => fBuildQ(Neg, D *Int (10 ^Int X), 1, N, M) requires X >=Int 0
  rule fBuild(Neg, D, X, N, M) => fBuildQ(Neg, D, 10 ^Int (0 -Int X), N, M) requires X <Int 0
  rule fBuildQ(Neg, A, B, N, M) => fBuildU(Neg, A, B, maxInt(fLog2Q(A, B) -Int N +Int 1, fMinE(N, M)), N, M)
  rule fBuildU(Neg, A, B, U, N, M) => fScale(Int2Float(#if Neg #then 0 -Int fRound(A, B, U) #else fRound(A, B, U) #fi, N, M), U, N, M)
  syntax Int ::= fRound(Int, Int, Int) [function, total, symbol(fRound)]   // floor(A / B * 2^-U + 1/2)
  rule fRound(A, B, U) => (A *Int (2 ^Int (1 -Int U)) +Int B) /Int (2 *Int B) requires U <=Int 0
  rule fRound(A, B, U) => (2 *Int A +Int B *Int (2 ^Int U)) /Int (B *Int (2 ^Int (U +Int 1))) requires U >Int 0
  rule fScale(F, U, _, _) => F requires U ==Int 0
  rule fScale(F, U, N, M) => fScale(F *Float Int2Float(2 ^Int minInt(U, 64), N, M), U -Int minInt(U, 64), N, M) requires U >Int 0
  rule fScale(F, U, N, M) => fScale(F /Float Int2Float(2 ^Int minInt(0 -Int U, 64), N, M), U +Int minInt(0 -Int U, 64), N, M) requires U <Int 0
  rule fNum(fcTie, _, _, _, _, _) => fSome(ticketFloatRound())
  rule fNum(fcRange, _, _, _, _, _) => fSome(ticketFloatRange())
  // Nearer 0 than any datum (fClass): the value 0, so which zero is t290's point as at a zero
  // literal (fDecAt), read by the same rule.
  rule fNum(fcZero, Neg, _, _, N, M) => fZeroLit(Neg, N, M)
  // A literal of value 0 (a zero literal, or one nearer 0 than any datum): which zero it names is
  // kk:t290-float-literal-neg-zero's point, decided written-sign as a departure (registry parameter
  // float-zero-literal-sign, the evaluating backend's measured sense): the zero of its written sign,
  // -0.0 the negative zero, 0.0 and +0.0 the positive one. The negative zero is built on the host as
  // --Float of the positive one, which 1554 states at binary64 and t143's decided neg-flip-zero at
  // binary32. Alternative: t290's rest, t290-rest-taken.
  syntax FDat ::= fZeroLit(Bool, Int, Int) [function, total, symbol(fZeroLit)]   // negative, N, M
  rule [t290-written-sign]: fZeroLit(Neg, N, M) => fVal(#if Neg #then --Float Int2Float(0, N, M) #else Int2Float(0, N, M) #fi)

  // Where a positive rational A / B lies in a format of N bits of precision and M of exponent (IEEE
  // 754's binary formats, kk:t140-float-ieee-references): emax = 2^(M-1) - 1, the largest value
  // (2^N - 1) * 2^(emax - N + 1), the least bit's exponent minE = 2 - emax - N (the subnormals
  // included). At or above the rounding threshold T, the largest value plus half its unit in the
  // last place, fcRange (t90 (3)'s point out-of-range-literal, T included); between the largest
  // value and T, q is nearer the largest value than any datum, fcInexact (by the test below).
  // Below half the least datum 2^minE, fcZero: q is
  // nearer 0 than any datum, so t90 (2) states 0, the literal's sign choosing the zero (t290's
  // decided written-sign, registry parameter float-zero-literal-sign; t90's row
  // float-literal-above-range: "Below the smallest subnormal the text gives 0"); at half of it q is
  // midway between 0 and 2^minE (fcTie), and above, nearer 2^minE (fcInexact, built as the datum
  // 2^minE). Else, with U the exponent of the least bit of a datum at
  // q's magnitude, max(floor(log2 q) - N + 1, minE), q is a datum (fcExact) where q * 2^-U is an
  // integer, midway between two (fcTie) where q * 2^(1-U) is one and q * 2^-U is not, and else
  // nearer one datum than any other (fcInexact). fClass reads a literal's D * 10^X, first by its
  // digits' count: at 10^400 or more q is above both host formats' ranges, and below 10^-400 below
  // half their least data (fClass is reached at those two alone, fFmtTk), and no larger power is
  // built.
  syntax FCls ::= "fcExact" [symbol(fcExact)] | "fcInexact" [symbol(fcInexact)] | "fcTie" [symbol(fcTie)] | "fcRange" [symbol(fcRange)]
                | "fcZero" [symbol(fcZero)]   // nearer 0 than any other datum
  syntax FCls ::= fClass(Int, Int, Int, Int)     [function, total, symbol(fClass)]    // D > 0, X, N, M
                | fClassQ(Int, Int, Int, Int)    [function, total, symbol(fClassQ)]   // A > 0, B > 0, N, M
                | fUlpBy(Bool, Bool)             [function, total, symbol(fUlpBy)]    // q * 2^-U an integer, q * 2^(1-U) one
                | fClassAbove(Bool, Int, Int, Int, Int) [function, total, symbol(fClassAbove)]   // q above the largest value, A, B, N, M
                | fClassBelow(Bool, Int, Int, Int, Int) [function, total, symbol(fClassBelow)]   // q below 2^(minE-1), A, B, N, M
  syntax Int ::= fMaxV(Int, Int)                 [function, total, symbol(fMaxV)]
               | fUlpMax(Int, Int)               [function, total, symbol(fUlpMax)]   // the unit in the last place of fMaxV
               | fMinE(Int, Int)                 [function, total, symbol(fMinE)]
               | fLog2Q(Int, Int)                [function, total, symbol(fLog2Q)]
               | fLog2By(Int, Int, Int)          [function, total, symbol(fLog2By)]
               | fLog2At(Int, Bool)              [function, total, symbol(fLog2At)]   // E, whether A / B >= 2^E
  syntax Bool ::= fIntQ(Int, Int, Int)           [function, total, symbol(fIntQ)]     // A / B * 2^K an integer
                | fGeQ2(Int, Int, Int)           [function, total, symbol(fGeQ2)]     // A / B >= 2^E, B > 0
  rule fClass(D, X, _, _) => fcRange requires X +Int lengthString(Int2String(D)) >Int 400
  rule fClass(D, X, _, _) => fcZero requires X +Int lengthString(Int2String(D)) <Int 0 -Int 400
  rule fClass(D, X, N, M) => fClassQ(D *Int (10 ^Int X), 1, N, M)
    requires X +Int lengthString(Int2String(D)) <=Int 400 andBool X +Int lengthString(Int2String(D)) >=Int 0 -Int 400 andBool X >=Int 0
  rule fClass(D, X, N, M) => fClassQ(D, 10 ^Int (0 -Int X), N, M)
    requires X +Int lengthString(Int2String(D)) <=Int 400 andBool X +Int lengthString(Int2String(D)) >=Int 0 -Int 400 andBool X <Int 0
  rule fMaxV(N, M) => (2 ^Int N -Int 1) *Int fUlpMax(N, M)
  rule fUlpMax(N, M) => 2 ^Int (2 ^Int (M -Int 1) -Int N)
  rule fMinE(N, M) => 3 -Int (2 ^Int (M -Int 1)) -Int N
  // Dispatched by Bool (fClassAbove, fClassBelow): the test below the least bit, a power 2^-minE
  // which ^Int leaves undefined where minE > 0 (a format the host does not compute, never reached:
  // fClass and fI2fAt read fClassQ at binary32 and binary64 alone), is read only where q is not
  // at or above T, so no andBool holds it after the test that decides.
  // The test (t90 (3)): q >= T, the largest value MAX plus half its unit in the last place, stated in
  // integers as 2A >= (2 MAX + ulp(MAX)) B. q in (MAX, T) is nearer MAX than any other datum (the next
  // multiple of ulp(MAX) above it, 2^(emax+1), is no datum, and an infinity is at no finite distance),
  // so it is fcInexact below and read as MAX, as every sense of t90's value sentence gives it.
  rule fClassQ(A, B, N, M) => fClassAbove(2 *Int A >=Int (2 *Int fMaxV(N, M) +Int fUlpMax(N, M)) *Int B, A, B, N, M)
  rule fClassAbove(true, _, _, _, _) => fcRange
  rule fClassAbove(false, A, B, N, M) => fClassBelow(A *Int (2 ^Int (1 -Int fMinE(N, M))) <Int B, A, B, N, M)
  rule fClassBelow(true, _, _, _, _) => fcZero
  rule fClassBelow(false, A, B, N, M) => fUlpBy(fIntQ(A, B, 0 -Int maxInt(fLog2Q(A, B) -Int N +Int 1, fMinE(N, M))),
                                                fIntQ(A, B, 1 -Int maxInt(fLog2Q(A, B) -Int N +Int 1, fMinE(N, M))))
  rule fUlpBy(true, _) => fcExact
  rule fUlpBy(false, true) => fcTie
  rule fUlpBy(false, false) => fcInexact
  rule fIntQ(A, B, K) => (A *Int (2 ^Int K)) %Int B ==Int 0 requires K >=Int 0
  rule fIntQ(A, B, K) => A %Int (B *Int (2 ^Int (0 -Int K))) ==Int 0 requires K <Int 0
  // floor(log2(A / B)): log2Int(A) - log2Int(B), or one less (A in [2^a, 2^(a+1)), B in [2^b, 2^(b+1))).
  // E itself where A / B >= 2^E, else E - 1. The comparison is of integers on either side of E's
  // sign (fGeQ2), each case stating it by the one condition on E, so no comparison is read with a
  // power 2^E of a negative E, which ^Int leaves undefined.
  rule fLog2Q(A, B) => fLog2By(A, B, log2Int(A) -Int log2Int(B))
  rule fLog2By(A, B, E) => fLog2At(E, fGeQ2(A, B, E))
  rule fLog2At(E, true) => E
  rule fLog2At(E, false) => E -Int 1
  rule fGeQ2(A, B, E) => A >=Int B *Int (2 ^Int E) requires E >=Int 0
  rule fGeQ2(A, B, E) => A *Int (2 ^Int (0 -Int E)) >=Int B requires E <Int 0

  // The writer. A number is written as its datum's exact decimal expansion (a dyadic rational has a
  // finite one): an integer part, a point, a fractional part, then pNxM, which both of t90's readings
  // read, and read as this datum with no rounding. (The host's own spelling, STRING.token2string at
  // Float, is not called: kink admits that hook at a token sort with no sort hook alone.) A zero is
  // written 0.0pNxM and the negative zero -0.0pNxM, which the reader reads back as that zero by
  // t290's decided written-sign (fZeroLit). A NaN and an infinity: their tickets (which NaN, and which value the token
  // names, are open). This spelling is kore.k's own written form, not arithmetic (why it is in K: the
  // note before the literal's value, above).
  syntax EvRes ::= floatDv(KoreSort, Float)                    [function, total, symbol(floatDv)]
                 | floatDvBy(KoreSort, Float, Bool, Bool, Bool) [function, total, symbol(floatDvBy)]   // NaN, beyond the largest, zero
  syntax KorePattern ::= fZeroDv(KoreSort, Int, Int) [function, total, symbol(fZeroDv)]
                       | fTextDv(KoreSort, String)   [function, total, symbol(fTextDv)]
  syntax Bool ::= fBeyond(Float) [function, total, symbol(fBeyond)]
  rule fBeyond(F) => absFloat(F) >Float maxValueFloat(precisionFloat(F), exponentBitsFloat(F))
  rule floatDv(R:KoreSort, F) => floatDvBy(R, F, isNaN(F), fBeyond(F), F ==Float 0.0)
  rule floatDvBy(_, _, true, _, _) => evStop(unsupported(ticketFloatNaN()))
  rule floatDvBy(_, _, false, true, _) => evStop(unsupported(ticketFloatInfinity()))
  rule floatDvBy(R:KoreSort, F, false, false, true) => vals(ListItem(fZeroDv(R, precisionFloat(F), exponentBitsFloat(F)))) requires notBool signFloat(F)
  rule floatDvBy(R:KoreSort, F, false, false, true) => vals(ListItem(fTextDv(R, "-0.0" +String fSuf(precisionFloat(F), exponentBitsFloat(F))))) requires signFloat(F)
  rule floatDvBy(R:KoreSort, F, false, false, false)
    => vals(ListItem(fTextDv(R, #if signFloat(F) #then "-" #else "" #fi
                               +String fDatText(absFloat(F), precisionFloat(F), exponentBitsFloat(F)) +String fSuf(precisionFloat(F), exponentBitsFloat(F)))))
  // The datum of a positive finite F: its least bit's exponent U (from E = floor(log2 F), found by
  // exact comparisons with powers of two, fE2), its significand F * 2^-U, an integer the host's
  // Float2Int gives exactly, then I * 2^J with I odd (fOdd), written by fDecText.
  syntax String ::= fDatText(Float, Int, Int)  [function, total, symbol(fDatText)]
                  | fOdd(Int, Int)             [function, total, symbol(fOdd)]
  syntax Int ::= fE2(Float, Int, Int, Int, Int) [function, total, symbol(fE2)]   // F, Lo, Hi, N, M: the greatest K in Lo..Hi with 2^K <= F
  syntax Float ::= fPow2(Int, Int, Int)         [function, total, symbol(fPow2)]
  rule fPow2(K, N, M) => fScale(Int2Float(1, N, M), K, N, M)
  // Dispatched by Bool (fE2At): the comparison with 2^K, whose Int2Float the host leaves undefined
  // at a format it does not compute, is read only where Lo < Hi, so no andBool holds it after the
  // test that decides.
  syntax Int ::= fE2At(Bool, Float, Int, Int, Int, Int) [function, total, symbol(fE2At)]   // 2^K <= F at K the midpoint, F, Lo, Hi, N, M
  rule fE2(_, Lo, Hi, _, _) => Lo requires Lo >=Int Hi
  rule fE2(F, Lo, Hi, N, M) => fE2At(fPow2((Lo +Int Hi +Int 1) divInt 2, N, M) <=Float F, F, Lo, Hi, N, M) requires Lo <Int Hi
  rule fE2At(true, F, Lo, Hi, N, M) => fE2(F, (Lo +Int Hi +Int 1) divInt 2, Hi, N, M)
  rule fE2At(false, F, Lo, Hi, N, M) => fE2(F, Lo, (Lo +Int Hi +Int 1) divInt 2 -Int 1, N, M)
  rule fDatText(F, N, M) => fOdd(Float2Int(fScale(F, 0 -Int maxInt(fE2(F, fMinE(N, M), 2 ^Int (M -Int 1) -Int 1, N, M) -Int N +Int 1, fMinE(N, M)), N, M)),
                                 maxInt(fE2(F, fMinE(N, M), 2 ^Int (M -Int 1) -Int 1, N, M) -Int N +Int 1, fMinE(N, M)))
  rule fOdd(I, J) => fOdd(I /Int 2, J +Int 1) requires I >Int 0 andBool I %Int 2 ==Int 0
  rule fOdd(I, J) => fDecText(I, J) requires notBool (I >Int 0 andBool I %Int 2 ==Int 0)
  rule fZeroDv(R:KoreSort, N, M) => fTextDv(R, "0.0" +String fSuf(N, M))
  rule fTextDv(R:KoreSort, T) => \dv { R } ( koreString("\"" +String T +String "\"") )
  syntax String ::= fDecText(Int, Int)        [function, total, symbol(fDecText)]
                  | fFrac(Int, Int)           [function, total, symbol(fFrac)]     // N = I * 5^K, K fractional digits
                  | fPad(String, Int)         [function, total, symbol(fPad)]
  rule fDecText(I, J) => Int2String(I *Int (2 ^Int J)) +String ".0" requires J >=Int 0
  rule fDecText(I, J) => fFrac(I *Int (5 ^Int (0 -Int J)), 0 -Int J) requires J <Int 0
  rule fFrac(V, K) => Int2String(V /Int (10 ^Int K)) +String "." +String fPad(Int2String(V %Int (10 ^Int K)), K)
  rule fPad(S, K) => fPad("0" +String S, K) requires lengthString(S) <Int K
  rule fPad(S, K) => S requires lengthString(S) >=Int K

  // FLOATSLICE: the FLOAT rows of the table (domains.md:1511-1648), at the sorts K's text states.
  rule hookSig("FLOAT.precision")    => hsig(ListItem("FLOAT.Float"), "INT.Int")
  rule hookSig("FLOAT.exponentBits") => hsig(ListItem("FLOAT.Float"), "INT.Int")
  rule hookSig("FLOAT.sign")         => hsig(ListItem("FLOAT.Float"), "BOOL.Bool")
  rule hookSig("FLOAT.isNaN")        => hsig(ListItem("FLOAT.Float"), "BOOL.Bool")
  rule hookSig("FLOAT.neg")          => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.abs")          => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.le") => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "BOOL.Bool")
  rule hookSig("FLOAT.lt") => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "BOOL.Bool")
  rule hookSig("FLOAT.ge") => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "BOOL.Bool")
  rule hookSig("FLOAT.gt") => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "BOOL.Bool")
  rule hookSig("FLOAT.eq") => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "BOOL.Bool")
  rule hookSig("FLOAT.add") => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.sub") => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.mul") => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.div") => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.maxValue")  => hsig(ListItem("INT.Int") ListItem("INT.Int"), "FLOAT.Float")
  rule hookSig("FLOAT.int2float") => hsig(ListItem("INT.Int") ListItem("INT.Int") ListItem("INT.Int"), "FLOAT.Float")
  // The host computes each value below where K's text states it, every operand having passed
  // kore.k's literal guards (floatLit); each catalogue point is kore.k's own rule, before the host.
  rule hookValue("FLOAT.precision", ListItem(hFl(D)))    => fPrec(true, D)
  rule hookValue("FLOAT.exponentBits", ListItem(hFl(D))) => fPrec(false, D)
  rule hookValue("FLOAT.sign", ListItem(hFl(D)))         => fSign(D)
  rule hookValue("FLOAT.isNaN", ListItem(hFl(D)))        => fIsNaN(D)
  rule hookValue("FLOAT.neg", ListItem(hFl(D)))          => fNeg(D)
  rule hookValue("FLOAT.abs", ListItem(hFl(D)))          => fAbs(D)
  rule hookValue("FLOAT.le", ListItem(hFl(A)) ListItem(hFl(B))) => fCmp("le", A, B)
  rule hookValue("FLOAT.lt", ListItem(hFl(A)) ListItem(hFl(B))) => fCmp("lt", A, B)
  rule hookValue("FLOAT.ge", ListItem(hFl(A)) ListItem(hFl(B))) => fCmp("ge", A, B)
  rule hookValue("FLOAT.gt", ListItem(hFl(A)) ListItem(hFl(B))) => fCmp("gt", A, B)
  rule hookValue("FLOAT.eq", ListItem(hFl(A)) ListItem(hFl(B))) => fCmp("eq", A, B)
  rule hookValue("FLOAT.add", ListItem(hFl(A)) ListItem(hFl(B))) => fArith(fAdd, A, B)
  rule hookValue("FLOAT.sub", ListItem(hFl(A)) ListItem(hFl(B))) => fArith(fSub, A, B)
  rule hookValue("FLOAT.mul", ListItem(hFl(A)) ListItem(hFl(B))) => fArith(fMul, A, B)
  rule hookValue("FLOAT.div", ListItem(hFl(A)) ListItem(hFl(B))) => fArith(fDiv, A, B)
  rule hookValue("FLOAT.maxValue", ListItem(hInt(P)) ListItem(hInt(E))) => fMaxAt(fField(P, E), P, E)
  rule hookValue("FLOAT.int2float", ListItem(hInt(I)) ListItem(hInt(P)) ListItem(hInt(E))) => fI2fAt(fField(P, E), I, P, E)
  // precisionFloat and exponentBitsFloat (1508-1519): the format, which a token's and a NaN
  // literal's suffix names too (t90 (3), t144 (6)).
  syntax HVal ::= fPrec(Bool, FDat) [function, total, symbol(fPrec)]   // precision, else exponent bits
                | fSign(FDat)       [function, total, symbol(fSign)]
                | fIsNaN(FDat)      [function, total, symbol(fIsNaN)]
  rule fPrec(P, fVal(F)) => #if P #then hInt(precisionFloat(F)) #else hInt(exponentBitsFloat(F)) #fi
  rule fPrec(P, fNaN(N, M)) => #if P #then hInt(N) #else hInt(M) #fi
  rule fPrec(P, fInf(_, N, M)) => #if P #then hInt(N) #else hInt(M) #fi
  rule fPrec(_, fSome(T)) => hTicket(T)
  rule fPrec(_, fMaybe(T)) => hTicket(T)
  // signFloat: the sign bit (1532-1536) of a number. At a zero literal it is which zero the literal
  // names (signFloat(0.0) is in kk:t290-float-literal-neg-zero's list): the slice reads and writes a
  // zero literal by t290's decided written-sign throughout (fZeroLit, the writer), so 0.0pNxM is the
  // positive zero, sign false, and -0.0pNxM the negative one, sign true. At a NaN literal: false,
  // by the registry's decided one-positive-nan (parameter float-nan-literal-identity, t90's point
  // nan-literal-identity): the literal denotes the NaN of its format whose sign is positive, and
  // signFloat retrieves the sign bit, true where it is set (1532-1536). Alternative: the probe
  // t90-nan-literal-identity-negative-nan-taken (the literal the negative NaN).
  // At a token (KDFLOAT8; a8's ruling of 2026-11-28): two grounds together fix the bit.
  // (a) The registry row float-infinity-token-order, t144's decided ends: Infinity and +Infinity
  // name the value above every other Float value and -Infinity the value below every other, each an
  // infinite value of the suffix's format (the reading's statement). (b) The format's representation:
  // a value of the format is represented like an IEEE754 type (1481-1490), a value the
  // representation states (kk:t140-float-ieee-references (1), (7)), and signFloat retrieves its sign
  // bit, true where it is set (1532-1536). In that representation the value above every other is
  // +infinity, whose sign bit is clear, and the value below every other is -infinity, whose sign bit
  // is set. kore.k reads that bit from the token's written sign (fInf's Bool, fBody: "-" alone sets
  // it), computing nothing of IEEE 754. t90 (3) alone does not carry it. A catalogue point, not
  // decided here: t144 (6) finds that no sentence states that the token names an infinite value or
  // that its sign puts -Infinity below and Infinity above, while t90 (3) reads Infinity with its sign
  // as naming that value of the suffix's format; the rule rests on the row, which decides ends, and
  // on the representation. Alternative: t144's rest, under which the token names some value of its
  // format and the bit is stated by no sentence (t144-infinity-sign-rest-taken).
  rule fSign(fVal(F)) => hBool(signFloat(F))
  rule [t90-nan-literal-sign-positive]: fSign(fNaN(_, _)) => hBool(false)
  rule [t144-infinity-sign-ends]: fSign(fInf(Neg, _, _)) => hBool(Neg)
  // At a literal at or above its format's overflow threshold (fSome of ticketFloatRange, KDFLOAT9;
  // a8's ruling of 2026-11-28): kk:t296-total-silent-hook, settled, states that a hooked symbol
  // declared total has exactly one value at every argument of its sorts (its (1): total and
  // function), and signFloat is declared total (domains.md:1536). The literal is one element (rule
  // t90-out-of-range-one-value: t90's rest, value some, one datum of the format per
  // interpretation), and no sentence states which datum, so none states its sign bit (t296 (5):
  // the entry rules where no sentence and no prose states a value). So signFloat there has one
  // value and none is named: the unnamed application (hUnnamed, as at t145-mixed-formats-some-value),
  // which headGuard reads as one element. A tie (fSome of ticketFloatRound) is no such literal:
  // which value it has is open, with no one-value fact, so it keeps its ticket. Alternatives: the
  // probe t296-range-sign-unread (the ticket kept), and t296-range-total-some-unread (the value
  // read as 'some or none', the reading t296 rejects).
  rule [t296-range-sign-unnamed]: fSign(fSome(T)) => hUnnamed requires T ==String ticketFloatRange()
  rule fSign(fSome(T)) => hTicket(T) requires notBool T ==String ticketFloatRange()
  rule fSign(fMaybe(T)) => hTicket(T)
  // isNaN: false at a number, true at a NaN literal, whichever NaN (1541); at a token,
  // kk:t144-float-comparisons's point, decided ends (registry parameter float-infinity-token-order):
  // the token names an infinite value of its format, no NaN, so false (the reading's consequence:
  // "isNaN false"). Alternative: the text's rest, which states nothing there, t144-rest-taken.
  rule fIsNaN(fVal(F)) => hBool(isNaN(F))
  rule fIsNaN(fNaN(_, _)) => hBool(true)
  rule [t144-infinity-isnan-ends]: fIsNaN(fInf(_, _, _)) => hBool(false)
  // At a past-range literal: isNaN is declared total (1544), so by kk:t296-total-silent-hook it has
  // one value there, and no sentence states which datum the literal names (t90's rest): the unnamed
  // application, as fSign's (alternatives t296-range-isnan-unread, t296-range-total-some-unread).
  rule [t296-range-isnan-unnamed]: fIsNaN(fSome(T)) => hUnnamed requires T ==String ticketFloatRange()
  rule fIsNaN(fSome(T)) => hTicket(T) requires notBool T ==String ticketFloatRange()
  rule fIsNaN(fMaybe(T)) => hTicket(T)

  // maxValueFloat (1601-1602, 1625) and Int2Float (1653-1654, 1661) at their Int fields. A field
  // not positive is kk:t442-float-nonpositive-format-field's point, decided no-value (registry
  // parameter float-format-nonpositive-field): the labelled rule below, no value. Its scope is a
  // field of 0 or less: a field of 1 is a format like any other (kk:t141-float-thin-formats), which
  // the host does not compute (ticketFloatFormat), as at any positive format but binary32's and
  // binary64's. minValueFloat and roundFloat, t442's other two sites, are not read yet.
  syntax FField ::= "fldHost" [symbol(fldHost)] | "fldNone" [symbol(fldNone)] | fldTk(String) [symbol(fldTk)]
  syntax FField ::= fField(Int, Int) [function, total, symbol(fField)]
  rule [t442-float-format-nonpositive-field]: fField(P, E) => fldNone requires P <=Int 0 orBool E <=Int 0
  rule fField(P, E) => fldHost requires P >Int 0 andBool E >Int 0 andBool fFmtTk(P, E) ==String ""
  rule fField(P, E) => fldTk(ticketFloatFormat()) requires P >Int 0 andBool E >Int 0 andBool notBool fFmtTk(P, E) ==String ""
  syntax HVal ::= fMaxAt(FField, Int, Int)      [function, total, symbol(fMaxAt)]
                | fI2fAt(FField, Int, Int, Int) [function, total, symbol(fI2fAt)]
                | fI2fBy(FCls, Int, Int, Int)   [function, total, symbol(fI2fBy)]
  rule fMaxAt(fldNone, _, _) => hNoValue
  rule fMaxAt(fldTk(T), _, _) => hTicket(T)
  rule fMaxAt(fldHost, P, E) => fMaxBy(maxValueFloat(P, E) ==Float 0.0, maxValueFloat(P, E))
  // Where the largest finite value is 0 (p1x1, kk:t525-float-bounds-no-positive-datum (5)), the text
  // states the value and names no datum: both zeros meet it, and maxValueFloat, a function, is one of
  // them. That is the unnamed application itself (hUnnamed), never the host's zero, which floatDv
  // would write as a datum the text does not name. Latent while fField answers ticketFloatFormat at
  // p1x1, before the host is asked.
  syntax HVal ::= fMaxBy(Bool, Float) [function, total, symbol(fMaxBy)]   // the value is 0, the value
  rule fMaxBy(false, F) => hFloat(F)
  rule fMaxBy(true, _) => hUnnamed
  // Int2Float at a nonzero integer that is a datum of the format: that datum (t142, "What is
  // stated"); at any other nonzero integer, kk:t142-float-inexact-rounding's point, which the
  // registry decides as a departure (parameter float-inexact-conversion, default nearest-even: round
  // to nearest, ties to even, an overflow the infinity of the integer's sign), which is the host's
  // Int2Float: the labelled rule t142-inexact-conversion-nearest-even. At 0, which zero:
  // kk:t143-float-special-operands's question of a zero result's sign (t142), ticketFloatUnnamed.
  rule fI2fAt(fldNone, _, _, _) => hNoValue
  rule fI2fAt(fldTk(T), _, _, _) => hTicket(T)
  rule fI2fAt(fldHost, I, _, _) => hTicket(ticketFloatUnnamed()) requires I ==Int 0
  rule fI2fAt(fldHost, I, P, E) => fI2fBy(fClassQ(absInt(I), 1, P, E), I, P, E) requires I =/=Int 0
  rule fI2fBy(fcExact, I, P, E) => hFloat(Int2Float(I, P, E))
  rule [t142-inexact-conversion-nearest-even]: fI2fBy(C, I, P, E) => hFloat(Int2Float(I, P, E)) requires C =/=K fcExact

  // --Float (1552-1554): the other sign at a number not zero; --Float 0.0 is negative zero, which
  // the text states at binary64's positive zero. Every other zero (-0.0 at binary64, both zeros at
  // every other format) is kk:t143-float-special-operands's point neg-zero, which the registry
  // decides (parameter float-neg-zero, default neg-flip-zero: the zero of the other sign). Its
  // infinities and NaNs are the points neg-infinity and neg-nan, decided neg-infinity and neg-nan (below).
  // The operand here is a number (fVal), either zero by t290's written-sign (fZeroLit).
  syntax HVal ::= fNeg(FDat)               [function, total, symbol(fNeg)]
                | fNegBy(Bool, Bool, Float) [function, total, symbol(fNegBy)]   // zero, binary64's positive zero
                | fAbs(FDat)               [function, total, symbol(fAbs)]
                | fAbsBy(Bool, Float)      [function, total, symbol(fAbsBy)]    // zero
  rule fNeg(fVal(F)) => fNegBy(F ==Float 0.0, fPosZero64(F), F)
  rule fNegBy(false, _, F) => hFloat(--Float F)
  rule fNegBy(true, true, F) => hFloat(--Float F)
  rule [t143-neg-flip-zero]: fNegBy(true, false, F) => hFloat(--Float F)
  // At a NaN literal: kk:t143's point neg-nan, decided neg-nan (parameter float-neg-nan, measured):
  // a NaN of the operand's format, which NaN datum not said. Which one is the refinement
  // nan-sign-after-negation (t143 (c)): the sign of that NaN, as signFloat observes it, and whether
  // it is the literal's element, as ==K observes it. No sentence states either, and the registry
  // decides rest (parameter float-nan-sign-after-negation, a departure: no measured sense survives),
  // whose value is some: --Float is declared total (domains.md:1562) and the operand is one element
  // (t90-nan-literal-one-element, KDNANK), so the result is one datum, a NaN of the operand's format
  // by neg-nan, which no sentence names. That is the unnamed application (hUnnamed, as at
  // t296-range-neg-unnamed), never the host's --Float, whose sign would be its own choice. The probe
  // alternative sign-kept (the literal's element) is t143-nan-sign-after-negation-sign-kept-taken;
  // sign-flips (a new element with the sign set) has no carrier in kore.k, which holds no negative
  // NaN (a signed NaN is no literal, fBody), so it is built where it shows: signFloat over the
  // unnamed NaN answers true (t143-nan-sign-after-negation-sign-flips-taken, an edit of rule
  // t296-hook-arg-unnamed, section 11, KDUNNAMED; control c950).
  rule [t143-nan-sign-after-negation-rest]: fNeg(fNaN(_, _)) => hUnnamed
  // At a token Infinity: kk:t143-float-special-operands's point neg-infinity, decided neg-infinity
  // (parameter float-neg-infinity, measured): the datum with the other sign, the one the token of
  // the other sign of the operand's format writes (domains.md:1496, whose tokens carry an optional
  // sign). The reading is a statement of the tokens, which holds whichever value t144's readings give
  // them, so kore.k writes that token (hInf) and asks the host nothing: a token is held by its sign
  // and format only (fInf), with no host datum to negate. The written token is one element
  // (t144-infinity-token-one-value). Alternative: the reading rest, one datum no sentence names, the
  // unnamed application (t143-neg-infinity-rest-taken).
  rule [t143-neg-infinity-named]: fNeg(fInf(Neg, N, M)) => hInf(notBool Neg, N, M)
  // At a past-range literal: --Float is declared total (1562), so by kk:t296-total-silent-hook it
  // has one value there; the literal names one datum no sentence names (t90's rest), so neither is
  // the value of its negation named: the unnamed application, as fSign's (alternatives
  // t296-range-neg-unread, t296-range-total-some-unread). absFloat there likewise (fAbs's).
  rule [t296-range-neg-unnamed]: fNeg(fSome(T)) => hUnnamed requires T ==String ticketFloatRange()
  rule fNeg(fSome(T)) => hTicket(T) requires notBool T ==String ticketFloatRange()
  rule fNeg(fMaybe(T)) => hTicket(T)
  // absFloat (1578, 1608): the number without its sign at a number not zero. At both zeros of every
  // format, kk:t143-float-special-operands's point abs-zero, which the registry decides (parameter
  // float-abs-zero, default abs-positive-zero: the positive zero of the operand's format). Its
  // infinities and NaNs, the points abs-infinity and abs-nan, decided abs-infinity and abs-nan (below).
  rule fAbs(fVal(F)) => fAbsBy(F ==Float 0.0, F)
  rule fAbsBy(false, F) => hFloat(absFloat(F))
  rule [t143-abs-positive-zero]: fAbsBy(true, F) => hPosZero(precisionFloat(F), exponentBitsFloat(F))
  rule fAbs(fNaN(_, _)) => hTicket(ticketFloatNaN())   // abs-nan, decided abs-nan: which NaN datum the result is, not read yet (fNeg's note)
  // At a token: the point abs-infinity, decided abs-infinity (parameter float-abs-infinity,
  // measured): the datum without its sign, the one the token Infinity of the operand's format
  // writes, kore.k's own token as at fNeg. Alternative: the reading rest, the unnamed application
  // (t143-abs-infinity-rest-taken).
  rule [t143-abs-infinity-named]: fAbs(fInf(_, N, M)) => hInf(false, N, M)
  // At a past-range literal (KDFLOAT10; a8's ruling of 2026-11-28): absFloat is declared total
  // (1608), so by kk:t296-total-silent-hook it has one value there; the literal names one datum no
  // sentence names (t90's rest), so neither is the value of its magnitude named: the unnamed
  // application, as fSign's, decided with no host read (alternatives t296-range-abs-unread,
  // t296-range-total-some-unread). A tie keeps its ticket, as at fSign.
  rule [t296-range-abs-unnamed]: fAbs(fSome(T)) => hUnnamed requires T ==String ticketFloatRange()
  rule fAbs(fSome(T)) => hTicket(T) requires notBool T ==String ticketFloatRange()
  rule fAbs(fMaybe(T)) => hTicket(T)

  // The comparisons (1631-1648; kk:t144-float-comparisons (1) to (3)): the relation between the two
  // numbers, of any formats, the zeros equal; at a NaN each is false. A literal of which the
  // readings part on whether it has a value gives its ticket before a NaN decides; a token Infinity,
  // against a number or a token and no NaN, the extended order (t144's decided ends, below); a
  // literal kore.k does not compute, against no NaN, its ticket (the lesser of two).
  // The host compares two numbers (fVal, of any formats: t144 (1)), and kore.k answers false at a
  // NaN literal against any operand (t144 (2)), before the host is asked.
  syntax HVal ::= fCmp(String, FDat, FDat)                     [function, total, symbol(fCmp)]
                | fCmpBy(String, FDat, FDat, String, Bool)     [function, total, symbol(fCmpBy)]   // the lesser fMaybe ticket, a NaN operand
  syntax String ::= fMayTk(FDat) [function, total, symbol(fMayTk)]
  rule fMayTk(fMaybe(T)) => T
  rule fMayTk(_) => "" [owise]
  syntax Bool ::= isFNaN(FDat) [function, total, symbol(isFNaN)]
  rule isFNaN(fNaN(_, _)) => true
  rule isFNaN(_) => false [owise]
  rule fCmp(Op, A, B) => fCmpBy(Op, A, B, tLess(fMayTk(A), fMayTk(B)), isFNaN(A) orBool isFNaN(B))
  rule fCmpBy(_, _, _, T, _) => hTicket(T) requires notBool T ==String ""
  rule fCmpBy(_, _, _, T, true) => hBool(false) requires T ==String ""
  rule fCmpBy(Op, fVal(X), fVal(Y), T, false) => hBool(fRel(Op, X, Y)) requires T ==String ""
  // A token Infinity against a number or a token, no NaN: kk:t144-float-comparisons's point, decided
  // ends (registry parameter float-infinity-token-order): Infinity names the value above every other
  // Float value, of every format, and -Infinity the value below every other, so each comparison is
  // the extended order's. Its rank (fRk): -1 at -Infinity, 1 at Infinity, 0 at a number (fVal is a
  // number the text states, finite: an infinity is never a literal's value). Two tokens of one sign
  // are of one rank, of one format or of two: each is above (or below) every other value, so neither
  // is above the other, and the reading's own answer has Infinity ==Float Infinity. Alternative: the
  // text's rest, t144-rest-taken. A token against a literal kore.k does not compute: that literal's
  // ticket (fCmpTk), the token's value being decided.
  rule [t144-infinity-token-order-ends]: fCmpBy(Op, A, B, T, false) => hBool(fRelRk(Op, fRk(A), fRk(B)))
    requires T ==String "" andBool fRankable(A) andBool fRankable(B) andBool (isFInf(A) orBool isFInf(B))
  rule fCmpBy(_, A, B, _, _) => hTicket(tLess(fCmpTk(A), fCmpTk(B))) [owise]
  syntax Bool ::= isFInf(FDat)    [function, total, symbol(isFInf)]
                | fRankable(FDat) [function, total, symbol(fRankable)]   // a number or a token Infinity
                | fRelRk(String, Int, Int) [function, total, symbol(fRelRk)]
  rule isFInf(fInf(_, _, _)) => true
  rule isFInf(_) => false [owise]
  rule fRankable(fVal(_)) => true
  rule fRankable(fInf(_, _, _)) => true
  rule fRankable(_) => false [owise]
  syntax Int ::= fRk(FDat) [function, total, symbol(fRk)]
  rule fRk(fInf(Neg, _, _)) => #if Neg #then -1 #else 1 #fi
  rule fRk(_) => 0 [owise]
  rule fRelRk("le", I, J) => I <=Int J
  rule fRelRk("lt", I, J) => I <Int J
  rule fRelRk("ge", I, J) => I >=Int J
  rule fRelRk("gt", I, J) => I >Int J
  rule fRelRk("eq", I, J) => I ==Int J
  rule fRelRk(_, _, _) => false [owise]
  syntax String ::= fCmpTk(FDat) [function, total, symbol(fCmpTk)]   // fTk, but "" at a token Infinity (t144's decided ends)
  rule fCmpTk(fInf(_, _, _)) => ""
  rule fCmpTk(D) => fTk(D) [owise]
  syntax Bool ::= fRel(String, Float, Float) [function, total, symbol(fRel)]
  rule fRel("le", X, Y) => X <=Float Y
  rule fRel("lt", X, Y) => X <Float Y
  rule fRel("ge", X, Y) => X >=Float Y
  rule fRel("gt", X, Y) => X >Float Y
  rule fRel("eq", X, Y) => X ==Float Y
  rule fRel(_, _, _) => false [owise]

  // +Float, -Float, *Float and /Float (1556-1559, 1565-1570; FLOAT increment 3). The four sentences
  // compute the sum, difference, product and quotient of two floats and name no rounding
  // (kk:t140-float-ieee-references (3)). kore.k decides every point from the operands' exact
  // rationals before the host is asked (fExactOf: each operand's datum I * 2^U, the writer's
  // decomposition), in this order:
  //   - an operand that is no number (fVal): its ticket, the lesser of two (as fCmp's); no decided
  //     row speaks of arithmetic at a NaN or an infinity (kk:t143-float-special-operands);
  //   - two formats: kk:t145-float-arith-two-formats, decided some-value (registry parameter
  //     float-arith-mixed-formats): a value of a format the text does not name, the reading's value
  //     some (one value, none named), so the unnamed application (hUnnamed, KDFLOAT7), its one value
  //     the row's (section 12, "the decided row's one value"; rule t145-mixed-formats-some-value);
  //   - /Float at a zero divisor: kk:t143's point zero-divisor. FLOAT5 took the reading rest, some
  //     value or none per interpretation (/Float is not total): the residual of unknown definedness
  //     (hRest; rule t143-zero-divisor-rest). q-floatm now decides the point per case (parameter
  //     float-zero-divisor, measured: at a nonzero dividend signed-limits, the infinity of the
  //     quotient's sign; at a zero dividend nan-and-negative-zero, a NaN), which this rule does not
  //     take yet: open work (KDFLOATM), the residual kept meanwhile so that the controls built on it
  //     (c507, c741, c742) keep their meaning until they are re-sourced;
  //   - an exact result 0: the sentence states the value 0, which both zeros have (1638). At +Float
  //     and -Float which zero is kk:t143's point zero-result-sign, decided per case (parameter
  //     float-zero-result-sign, measured): the negative zero where both addends are negative zeros
  //     (nan-and-negative-zero), else the positive zero (signed-limits); rules
  //     t143-zero-result-sign-signed-limits and t143-zero-result-sign-nan-and-negative-zero (fSumZero).
  //     The one stated instance, 0.0 -Float 0.0 at binary64's two positive zeros, is positive zero
  //     (1553, an example stating its own instance). At *Float and /Float an exact zero (0.0f *Float
  //     2.0f) is no case of the row, which speaks of +Float and -Float alone, and no other row names
  //     its sign: ticketFloatUnnamed (HOOK-PLAN rule 2), work for KCore's registry;
  //   - an exact result that is a datum of the format (fClassQ, fcExact): that datum, the stated
  //     value, which the host computes exactly;
  //   - any other result (between two data, midway, above the largest value, nearer 0 than the least
  //     datum): kk:t140's point inexact-arithmetic-rounding, decided nearest-even as a departure
  //     (parameter float-inexact-arithmetic-rounding, an implementation's alternative; the entry's
  //     [[note]]), the host's value: rule t140-inexact-arithmetic-rounding. An overflow is the host's
  //     infinity, which the writer answers ticketFloatInfinity; an underflow the host's zero of the
  //     exact result's sign. Those limits are t140's point, not t143's (t140's note).
  syntax FOp ::= "fAdd" [symbol(fAdd)] | "fSub" [symbol(fSub)] | "fMul" [symbol(fMul)] | "fDiv" [symbol(fDiv)]
  syntax FQ ::= fq(Int, Int, Int) [symbol(fq)]   // Z / D * 2^E: a signed numerator, a positive denominator, an exponent of two
  syntax HVal ::= fArith(FOp, FDat, FDat)              [function, total, symbol(fArith)]
                | fArithFmt(Bool, FOp, Float, Float)   [function, total, symbol(fArithFmt)]   // one format
                | fArithBy(Bool, FOp, Float, Float)    [function, total, symbol(fArithBy)]    // a zero divisor
                | fArithQ(FOp, Float, Float, FQ)       [function, total, symbol(fArithQ)]     // the exact result
                | fArithZero(Bool, Int, Int, FOp, Float, Float) [function, total, symbol(fArithZero)]  // 0.0 -Float 0.0 at binary64, the format, the operation
                | fSumZero(Bool, Int, Int, FOp, Float, Float)   [function, total, symbol(fSumZero)]    // both addends negative zeros, the format, the operation
                | fArithCls(FCls, FOp, Float, Float)   [function, total, symbol(fArithCls)]
  rule fArith(Op, fVal(X), fVal(Y))
    => fArithFmt(precisionFloat(X) ==Int precisionFloat(Y) andBool exponentBitsFloat(X) ==Int exponentBitsFloat(Y), Op, X, Y)
  rule fArith(_, A, B) => hTicket(tLess(fTk(A), fTk(B))) [owise]
  rule [t145-mixed-formats-some-value]: fArithFmt(false, _, _, _) => hUnnamed
  rule fArithFmt(true, Op, X, Y) => fArithBy(Op ==K fDiv andBool Y ==Float 0.0, Op, X, Y)
  rule [t143-zero-divisor-rest]: fArithBy(true, _, _, _) => hRest
  rule fArithBy(false, Op, X, Y) => fArithQ(Op, X, Y, fExactOf(Op, X, Y))
  rule fArithQ(Op, X, Y, fq(Z, _, _)) => fArithZero(Op ==K fSub andBool fPosZero64(X) andBool fPosZero64(Y), precisionFloat(X), exponentBitsFloat(X), Op, X, Y)
    requires Z ==Int 0
  rule fArithQ(Op, X, Y, fq(Z, D, E)) => fArithCls(fClassFq(fq(Z, D, E), precisionFloat(X), exponentBitsFloat(X)), Op, X, Y)
    requires Z =/=Int 0
  rule fArithZero(true, N, M, _, _, _) => hPosZero(N, M)
  // One rule per operation, by its constructor (FOp's four), so no two of them overlap.
  rule fArithZero(false, N, M, fAdd, X, Y) => fSumZero(fNegZero(X) andBool fNegZero(Y), N, M, fAdd, X, Y)
  rule fArithZero(false, N, M, fSub, X, Y) => fSumZero(fNegZero(X) andBool fPosZero(Y), N, M, fSub, X, Y)
  rule fArithZero(false, _, _, fMul, _, _) => hTicket(ticketFloatUnnamed())
  rule fArithZero(false, _, _, fDiv, _, _) => hTicket(ticketFloatUnnamed())
  // An exact zero sum or difference: kk:t143-float-special-operands's point zero-result-sign,
  // decided per case (parameter float-zero-result-sign, measured; policy per-case, picks
  // signed-limits and nan-and-negative-zero). Where both addends are negative zeros (X +Float Y at
  // -0.0 and -0.0, X -Float Y at -0.0 and 0.0) the pick is nan-and-negative-zero, the negative zero,
  // which the host's sum is there; at every other exact zero (equal nonzero operands cancelling,
  // zeros of opposite sign, two positive zeros) signed-limits, the positive zero of the format,
  // which kore.k writes. Alternatives: each case taken at the other pick
  // (t143-zero-result-sign-signed-limits-taken, t143-zero-result-sign-nan-and-negative-zero-taken)
  // and the reading rest, one zero none named (t143-zero-result-sign-rest-taken).
  rule [t143-zero-result-sign-signed-limits]: fSumZero(false, N, M, _, _, _) => hPosZero(N, M)
  rule [t143-zero-result-sign-nan-and-negative-zero]: fSumZero(true, _, _, Op, X, Y) => hFloat(fHost(Op, X, Y))
  syntax Bool ::= fNegZero(Float) [function, total, symbol(fNegZero)]
                | fPosZero(Float) [function, total, symbol(fPosZero)]
  rule fNegZero(F) => F ==Float 0.0 andBool signFloat(F)
  rule fPosZero(F) => F ==Float 0.0 andBool notBool signFloat(F)
  rule fArithCls(fcExact, Op, X, Y) => hFloat(fHost(Op, X, Y))
  rule [t140-inexact-arithmetic-rounding]: fArithCls(C, Op, X, Y) => hFloat(fHost(Op, X, Y)) requires C =/=K fcExact
  syntax Bool ::= fPosZero64(Float) [function, total, symbol(fPosZero64)]   // binary64's positive zero
  rule fPosZero64(F) => precisionFloat(F) ==Int 53 andBool exponentBitsFloat(F) ==Int 11 andBool F ==Float 0.0 andBool notBool signFloat(F)
  syntax Float ::= fHost(FOp, Float, Float) [function, total, symbol(fHost)]   // read past fArithBy's zero divisor alone
  rule fHost(fAdd, X, Y) => X +Float Y
  rule fHost(fSub, X, Y) => X -Float Y
  rule fHost(fMul, X, Y) => X *Float Y
  rule fHost(fDiv, X, Y) => X /Float Y
  // The exact result q = Z / D * 2^E, from each operand's signed significand I and exponent U (the
  // datum I * 2^U, as the writer finds it: fE2, then Float2Int of an exact scaling; I is 0 at a
  // zero). A sum or difference is taken at the lesser exponent, so every power is of an exponent not
  // negative; a quotient keeps its denominator positive. fExactBy at a zero divisor is never read
  // (fArithBy answers it first); its rule there states only that fExactBy is total.
  syntax FQ ::= fExactOf(FOp, Float, Float)           [function, total, symbol(fExactOf)]
              | fExactAt(FOp, Float, Int, Float, Int) [function, total, symbol(fExactAt)]   // X, its U, Y, its U
              | fExactBy(FOp, Int, Int, Int, Int)     [function, total, symbol(fExactBy)]   // X's I and U, Y's
  syntax Int ::= fUlpOf(Float)      [function, total, symbol(fUlpOf)]
               | fSigAt(Float, Int) [function, total, symbol(fSigAt)]
  rule fUlpOf(F) => maxInt(fE2(absFloat(F), fMinE(precisionFloat(F), exponentBitsFloat(F)), 2 ^Int (exponentBitsFloat(F) -Int 1) -Int 1,
                               precisionFloat(F), exponentBitsFloat(F)) -Int precisionFloat(F) +Int 1,
                           fMinE(precisionFloat(F), exponentBitsFloat(F)))
  rule fSigAt(F, U) => #if signFloat(F) #then 0 -Int Float2Int(fScale(absFloat(F), 0 -Int U, precisionFloat(F), exponentBitsFloat(F)))
                       #else Float2Int(fScale(absFloat(F), 0 -Int U, precisionFloat(F), exponentBitsFloat(F))) #fi
  rule fExactOf(Op, X, Y) => fExactAt(Op, X, fUlpOf(X), Y, fUlpOf(Y))
  rule fExactAt(Op, X, UX, Y, UY) => fExactBy(Op, fSigAt(X, UX), UX, fSigAt(Y, UY), UY)
  rule fExactBy(fAdd, A, UA, B, UB) => fq(A *Int (2 ^Int (UA -Int minInt(UA, UB))) +Int B *Int (2 ^Int (UB -Int minInt(UA, UB))), 1, minInt(UA, UB))
  rule fExactBy(fSub, A, UA, B, UB) => fq(A *Int (2 ^Int (UA -Int minInt(UA, UB))) -Int B *Int (2 ^Int (UB -Int minInt(UA, UB))), 1, minInt(UA, UB))
  rule fExactBy(fMul, A, UA, B, UB) => fq(A *Int B, 1, UA +Int UB)
  rule fExactBy(fDiv, A, UA, B, UB) => fq(A, B, UA -Int UB) requires B >Int 0
  rule fExactBy(fDiv, A, UA, B, UB) => fq(0 -Int A, 0 -Int B, UA -Int UB) requires B <Int 0
  rule fExactBy(fDiv, _, _, B, _) => fq(0, 1, 0) requires B ==Int 0
  // |q| for fClassQ, two positive integers: at E not negative the numerator carries 2^E, else the
  // denominator 2^-E, so no power of a negative exponent is read.
  syntax FCls ::= fClassFq(FQ, Int, Int) [function, total, symbol(fClassFq)]   // a nonzero q, N, M
  rule fClassFq(fq(Z, D, E), N, M) => fClassQ(absInt(Z) *Int (2 ^Int E), D, N, M) requires E >=Int 0
  rule fClassFq(fq(Z, D, E), N, M) => fClassQ(absInt(Z), D *Int (2 ^Int (0 -Int E)), N, M) requires E <Int 0

  // FLOATREST (2026-11-29): exponentFloat, Float2Int at a non-finite operand, and floatFormat at the
  // conversion b. None is evaluated by krust, kore.k's host, but Float2Int (exponentFloat,
  // floatFormat: e1's E4 inventory), so no host hook is called below but the reader's.
  rule hookSig("FLOAT.exponent")    => hsig(ListItem("FLOAT.Float"), "INT.Int")
  rule hookSig("FLOAT.float2int")   => hsig(ListItem("FLOAT.Float"), "INT.Int")
  rule hookSig("STRING.floatFormat") => hsig(ListItem("FLOAT.Float") ListItem("STRING.String"), "STRING.String")
  rule hookValue("FLOAT.exponent", ListItem(hFl(D)))  => fExpo(D)
  rule hookValue("FLOAT.float2int", ListItem(hFl(D))) => fF2i(D)
  rule hookValue("STRING.floatFormat", ListItem(hFl(D)) ListItem(hStr(S))) => fFmtStr(D, S)
  syntax String ::= ticketFloatPointUnread() [function, total, symbol(ticketFloatPointUnread)]   // a point of a hook read elsewhere
  rule ticketFloatPointUnread() => "KK-WAVE0-S2-FLOAT-POINT-UNREAD"
  // exponentFloat (1524-1527): kk:t728-float-exponent's open point, whether the value is the biased
  // exponent field or the exponent e of the datum's value (+ or -) 1.f x 2^e, which the registry
  // decides exponent (parameter float-exponent-value). The entry's dispute is inside the function, so
  // kore.k computes it in K (HOOK-PLAN 6.2 (a), INT.powmod's pattern), and krust does not evaluate
  // FLOAT.exponent besides. At a normal datum (e >= 2 - 2^(M-1), not below the format's normal range,
  // t728 (2)) e is the greatest K with 2^K <= |F|, which fE2 finds by exact comparisons with powers of
  // two, the writer's own step: rule t728-float-exponent-exponent. At a zero the reading names no e,
  // and exponentFloat is total, so its value is one integer the text does not name (t728 (3), (4)(b);
  // kk:t296-total-silent-hook): the unnamed application, rule t728-exponent-zero-unnamed. Alternative:
  // the reading field, e + 2^(M-1) - 1 at a normal datum and 0 at a zero (t728-field-taken, both
  // rules). A subnormal datum, a NaN and the infinities are not ruled (t728 (6)): a NaN literal and a
  // token keep their own tickets, a subnormal datum ticketFloatPointUnread, a past-range literal its
  // ticket as at every hook but the four t296 rules name.
  syntax HVal ::= fExpo(FDat)              [function, total, symbol(fExpo)]
                | fExpoBy(Bool, Float)     [function, total, symbol(fExpoBy)]    // zero
                | fExpoAt(Bool, Int, Int)  [function, total, symbol(fExpoAt)]    // normal, e, M
  rule fExpo(fVal(F)) => fExpoBy(F ==Float 0.0, F)
  rule fExpo(fNaN(_, _)) => hTicket(ticketFloatNaN())
  rule fExpo(fInf(_, _, _)) => hTicket(ticketFloatInfinity())
  rule fExpo(fSome(T)) => hTicket(T)
  rule fExpo(fMaybe(T)) => hTicket(T)
  rule [t728-exponent-zero-unnamed]: fExpoBy(true, _) => hUnnamed
  rule fExpoBy(false, F)
    => fExpoAt(fE2(absFloat(F), fMinE(precisionFloat(F), exponentBitsFloat(F)), 2 ^Int (exponentBitsFloat(F) -Int 1) -Int 1, precisionFloat(F), exponentBitsFloat(F))
                 >=Int 2 -Int 2 ^Int (exponentBitsFloat(F) -Int 1),
               fE2(absFloat(F), fMinE(precisionFloat(F), exponentBitsFloat(F)), 2 ^Int (exponentBitsFloat(F) -Int 1) -Int 1, precisionFloat(F), exponentBitsFloat(F)),
               exponentBitsFloat(F))
  rule [t728-float-exponent-exponent]: fExpoAt(true, E, _) => hInt(E)
  rule fExpoAt(false, _, _) => hTicket(ticketFloatPointUnread())
  // Float2Int (1653-1655, 1662) at a NaN literal and at a token Infinity:
  // kk:t143-float-special-operands's point float2int-non-finite, whose one reading is rest (registry
  // parameter float-to-int-non-finite): the sentence names the nearest integer, and no integer is
  // nearest a NaN, nor an infinity under t144's ends, while under t144's rest the token's value is
  // the interpretation's; Float2Int is total, so its value is one integer the text does not name
  // (kk:t296-total-silent-hook, whose own instance Float2Int(NaN) is): the unnamed application. A
  // reading with no value there contradicts total (t296 (4)) and is none. At a number, the rounding
  // to the nearest integer and its ties, not read yet (ticketFloatPointUnread).
  syntax HVal ::= fF2i(FDat) [function, total, symbol(fF2i)]
  rule [t143-float2int-non-finite-rest]: fF2i(fNaN(_, _)) => hUnnamed
  rule [t143-float2int-infinity-rest]: fF2i(fInf(_, _, _)) => hUnnamed
  rule fF2i(fVal(_)) => hTicket(ticketFloatPointUnread())
  rule fF2i(fSome(T)) => hTicket(T)
  rule fF2i(fMaybe(T)) => hTicket(T)
  // Float2String(Float, format) (1806-1808, 1814) at a number and the format "%Rb", MPFR's conversion
  // b of type R: kk:t797-floatformat-hex-binary (2) and (7), under every reading of its open point
  // (the leading digit of a and A, which b does not reach): the manual gives each Float a string, so
  // the application has exactly one value, and its layout is MPFR's alone to state, which no sentence
  // names: the unnamed application. Any other format, and a literal that is no number, not read yet.
  syntax HVal ::= fFmtStr(FDat, String) [function, total, symbol(fFmtStr)]
  rule [t797-floatformat-binary-unnamed]: fFmtStr(fVal(_), S) => hUnnamed requires S ==String "%Rb"
  rule fFmtStr(fVal(_), S) => hTicket(ticketFloatPointUnread()) requires S =/=String "%Rb"
  rule fFmtStr(fNaN(_, _), _) => hTicket(ticketFloatNaN())
  // At a token Infinity or -Infinity and a format of one conversion, %R and its letter with no flag,
  // width, precision or rounding letter: kk:t472-floatformat-mpfr-precision (4)(d), settled for the
  // version read, writes a value that is not real as inf at a, b, e, f and g and INF at A, E, F and G,
  // with - before it at a negative value and nothing more with no flag, and (5) adds no padding with
  // no width. Which value the token names is kk:t144-float-comparisons's open point, decided ends
  // (registry float-infinity-token-order): Infinity the infinity above every value, -Infinity the one
  // below, whose sign is negative (as t144-infinity-sign-ends reads it), so the string is the token's
  // sign and inf or INF. Alternative: rest, the token's value open, t144-floatformat-rest-taken.
  syntax Bool ::= fFmtInfLow(String) [function, total, symbol(fFmtInfLow)]
                | fFmtInfUp(String)  [function, total, symbol(fFmtInfUp)]
  rule fFmtInfLow(S) => S ==String "%Ra" orBool S ==String "%Rb" orBool S ==String "%Re" orBool S ==String "%Rf" orBool S ==String "%Rg"
  rule fFmtInfUp(S) => S ==String "%RA" orBool S ==String "%RE" orBool S ==String "%RF" orBool S ==String "%RG"
  rule [t144-floatformat-infinity-ends]: fFmtStr(fInf(Neg, _, _), S)
    => hStr(#if Neg #then "-" #else "" #fi +String #if fFmtInfUp(S) #then "INF" #else "inf" #fi)
    requires fFmtInfLow(S) orBool fFmtInfUp(S)
  rule fFmtStr(fInf(_, _, _), S) => hTicket(ticketFloatInfinity()) requires notBool (fFmtInfLow(S) orBool fFmtInfUp(S))
  rule fFmtStr(fSome(T), _) => hTicket(T)
  rule fFmtStr(fMaybe(T), _) => hTicket(T)

  // FLOATZERO (2026-11-29): the transcendental hooks, atan2, Float2String and String2Float, at the
  // points their entries rule. krust evaluates none of exp, cos, sin, atan, log, tan, asin, acos and
  // atan2 (crates/k-rust-backend/src/builtin/evaluated.rs, NOT_EVALUATED), and at each point read
  // below the text states the value itself (1.0, a zero of the format, an unnamed value, none), so no
  // host hook is called but the reader's and the comparisons'.
  //   A zero of the format whose sign is unnamed (hZeroAny(N, M)): a result the text states to have
  // the value 0, a datum of the operand's format, and names neither zero of (kk:t247-float-round-integral
  // (4)'s form, which kk:t725-float-exp-sin-cos-atan (3), kk:t531-float-log-tan-asin-acos (3) and
  // kk:t532-float-atan2's ordinate-first answer take). The operation is a function and the text
  // states a value, so the application is one element, and which datum is named by no sentence: it
  // is written as the unnamed application (encodeH, evHookUnnamed), as hUnnamed is, and read as one
  // element where hookUnnamedBy (section 12) reads its head's value (isUnnHVal). What the text does
  // state of it, its value 0 and its format, is read back where it suffices (unnReads, section 11):
  // by ==Float, <=Float, <Float, >=Float and >Float, whose value is the comparison of the two values
  // (kk:t144-float-comparisons (1)) and so the same at both zeros (0.0 ==Float -0.0 is true, its
  // (2)), so the argument is read as the zero of its format built by Int2Float, which neither of them
  // tells from the other. Every other hook keeps the unnamed argument as before (signFloat, --Float
  // and /Float at it tell the zeros apart).
  //   Float2String's unnamed string (hF2s(D)): the one string Float2String gives the number D, which
  // the text names none of (kk:t471-float2string-spelling), written as the unnamed application too;
  // what t471 states of it, that String2Float of it is D itself, the same element, its format kept,
  // is read back by STRING.string2float alone.
  syntax HVal ::= hZeroAny(Int, Int) [symbol(hZeroAny)]   // a zero of the format N, M, its sign unnamed
                | hF2s(FDat)         [symbol(hF2s)]       // Float2String's one string at D, unnamed
  rule encodeH(_, hZeroAny(_, _)) => evHookUnnamed
  rule encodeH(_, hF2s(_)) => evHookUnnamed
  rule isUnnHVal(hZeroAny(_, _)) => true
  rule isUnnHVal(hF2s(_)) => true
  rule unnReadAs(H, hZeroAny(N, M)) => hFl(fVal(Int2Float(0, N, M))) requires fCmpHook(H)
  rule unnReadAs(H, hF2s(D)) => hF2s(D) requires H ==String "STRING.string2float"
  rule readsUnn(H) => fCmpHook(H) orBool H ==String "STRING.string2float"
  syntax Bool ::= fCmpHook(String) [function, total, symbol(fCmpHook)]
                | fB64(Float)      [function, total, symbol(fB64)]   // a datum of binary64
  rule fCmpHook(H) => H ==String "FLOAT.eq" orBool H ==String "FLOAT.le" orBool H ==String "FLOAT.lt"
                      orBool H ==String "FLOAT.ge" orBool H ==String "FLOAT.gt"
  rule fB64(F) => precisionFloat(F) ==Int 53 andBool exponentBitsFloat(F) ==Int 11
  rule hookSig("FLOAT.exp")  => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.cos")  => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.sin")  => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.atan") => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.log")  => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.tan")  => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.asin") => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.acos") => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.atan2") => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("STRING.float2string") => hsig(ListItem("FLOAT.Float"), "STRING.String")
  rule hookSig("STRING.string2float") => hsig(ListItem("STRING.String"), "FLOAT.Float")
  rule hookValue("FLOAT.exp", ListItem(hFl(D)))  => fTot(true, D)
  rule hookValue("FLOAT.cos", ListItem(hFl(D)))  => fTot(true, D)
  rule hookValue("FLOAT.sin", ListItem(hFl(D)))  => fTot(false, D)
  rule hookValue("FLOAT.atan", ListItem(hFl(D))) => fTot(false, D)
  rule hookValue("FLOAT.log", ListItem(hFl(D)))  => fPart(1.0, D)
  rule hookValue("FLOAT.acos", ListItem(hFl(D))) => fPart(1.0, D)
  rule hookValue("FLOAT.tan", ListItem(hFl(D)))  => fPart(0.0, D)
  rule hookValue("FLOAT.asin", ListItem(hFl(D))) => fPart(0.0, D)
  rule hookValue("FLOAT.atan2", ListItem(hFl(A)) ListItem(hFl(B))) => fAtan2(A, B)
  rule hookValue("STRING.float2string", ListItem(hFl(D))) => fF2s(D)
  rule hookValue("STRING.string2float", ListItem(hF2s(D))) => fS2fBack(D)
  rule hookValue("STRING.string2float", ListItem(hStr(S))) => fS2fStr(fLit(S, fSufAt(S)) ==K dvLitNone)
  // expFloat, cosFloat, sinFloat and atanFloat, each total (1613, 1615, 1616, 1620), by
  // kk:t725-float-exp-sin-cos-atan (settled), at binary64 alone (its (8)). At either zero exp and cos
  // are 1.0, the one datum of binary64 of value 1 (its (3); rule t725-exp-cos-zero-one), sin and atan
  // a zero of binary64 whose sign no sentence names (t725-sin-atan-zero-sign-unnamed). At a finite
  // nonzero datum (every fVal is finite) and at a NaN the value is no datum and no rounding is named,
  // and the operation, total, has one value the text names none of (its (4), (5);
  // kk:t296-total-silent-hook): the unnamed application (t725-total-unnamed, t725-nan-unnamed). A
  // token is not ruled (which value it names is t144's point): its ticket; another format,
  // ticketFloatPointUnread; a literal kore.k does not compute, its ticket.
  syntax HVal ::= fTot(Bool, FDat)           [function, total, symbol(fTot)]     // exp or cos, the operand
                | fTotAt(Bool, Bool, Bool)   [function, total, symbol(fTotAt)]   // binary64, a zero, exp or cos
  rule fTot(One, fVal(F)) => fTotAt(fB64(F), F ==Float 0.0, One)
  rule [t725-exp-cos-zero-one]: fTotAt(true, true, true) => hFloat(1.0)
  rule [t725-sin-atan-zero-sign-unnamed]: fTotAt(true, true, false) => hZeroAny(53, 11)
  rule [t725-total-unnamed]: fTotAt(true, false, _) => hUnnamed
  rule fTotAt(false, _, _) => hTicket(ticketFloatPointUnread())
  rule [t725-nan-unnamed]: fTot(_, fNaN(N, M)) => hUnnamed requires N ==Int 53 andBool M ==Int 11
  rule fTot(_, fNaN(N, M)) => hTicket(ticketFloatPointUnread()) requires notBool (N ==Int 53 andBool M ==Int 11)
  rule fTot(_, fInf(_, _, _)) => hTicket(ticketFloatInfinity())
  rule fTot(_, fSome(T)) => hTicket(T)
  rule fTot(_, fMaybe(T)) => hTicket(T)
  // logFloat, tanFloat, asinFloat and acosFloat, not total (1614, 1617-1619), by
  // kk:t531-float-log-tan-asin-acos (settled): where the real value is 0, log and acos at 1.0, tan and
  // asin at a zero (the real 0, which both zeros have: the entry's 0.0 names a zero of value 0 under
  // every reading of kk:t290-float-literal-neg-zero), a zero of binary64 whose sign no sentence names
  // (its (3); rule t531-zero-sign-unnamed). Its other points are silences at listed arguments or not
  // ruled (its (4), (6)), not read yet: ticketFloatPointUnread, or the literal's own ticket.
  syntax HVal ::= fPart(Float, FDat) [function, total, symbol(fPart)]   // the operand of value 0's image, the operand
  rule [t531-zero-sign-unnamed]: fPart(A, fVal(F)) => hZeroAny(53, 11) requires fB64(F) andBool F ==Float A
  rule fPart(A, fVal(F)) => hTicket(ticketFloatPointUnread()) requires notBool (fB64(F) andBool F ==Float A)
  rule fPart(_, fNaN(_, _)) => hTicket(ticketFloatNaN())
  rule fPart(_, fInf(_, _, _)) => hTicket(ticketFloatInfinity())
  rule fPart(_, fSome(T)) => hTicket(T)
  rule fPart(_, fMaybe(T)) => hTicket(T)
  // atan2Float, not total (1621): kk:t532-float-atan2's open point, which float is the ordinate,
  // decided ordinate-first (registry parameter atan2-argument-order): atan2Float(Y, X) is the angle of
  // the point (X, Y), at operands not negative (rule t532-ordinate-first; fAtan2Pt takes the ordinate
  // first). At binary64 operands (the reading's consequence): at the positive zero and a positive X the
  // angle is the real 0, a zero of binary64 whose sign no sentence names (t532-angle-zero-sign-unnamed);
  // at a positive ordinate and the positive zero it is pi/2, irrational, no datum, no rounding stated,
  // and the operation is not total, so its value is the reading's some-or-none: the application stays,
  // a residual (t532-quarter-turn-rest). Elsewhere (a negative or a negative zero operand, the origin,
  // (1.0, 1.0)'s irrational angle, other formats, two formats; t532 (3), (6)) not read yet.
  // Alternative: abscissa-first, t532-abscissa-first-taken (the ordinate second).
  syntax HVal ::= fAtan2(FDat, FDat)       [function, total, symbol(fAtan2)]
                | fAtan2Pt(Float, Float)   [function, total, symbol(fAtan2Pt)]   // the ordinate, the abscissa
  rule [t532-ordinate-first]: fAtan2(fVal(Y), fVal(X)) => fAtan2Pt(Y, X)
  rule fAtan2(A, B) => hTicket(tLess(fTk(A), fTk(B))) [owise]
  // Dispatched by Bool (fAtan2By: the angle zero, the angle pi/2), so its cases are apart by their
  // patterns; every operand of the two tests is defined at two fVal data.
  syntax HVal ::= fAtan2By(Bool, Bool) [function, total, symbol(fAtan2By)]
  rule fAtan2Pt(O, A)
    => fAtan2By(fB64(O) andBool fB64(A) andBool O ==Float 0.0 andBool notBool signFloat(O) andBool A >Float 0.0,
                fB64(O) andBool fB64(A) andBool A ==Float 0.0 andBool notBool signFloat(A) andBool O >Float 0.0)
  rule [t532-angle-zero-sign-unnamed]: fAtan2By(true, _) => hZeroAny(53, 11)
  rule [t532-quarter-turn-rest]: fAtan2By(false, true) => hRest
  rule fAtan2By(false, false) => hTicket(ticketFloatPointUnread())
  // Float2String (1806-1808, 1813), total: kk:t471-float2string-spelling (settled), exactly one
  // string at every Float, which the text names none of. At a number the unnamed string hF2s(D), whose
  // String2Float is D (rule t471-float2string-unnamed); at a NaN literal and a token one string too,
  // the unnamed application (t471-float2string-other-unnamed), not read back. A literal kore.k does not
  // compute keeps its ticket.
  syntax HVal ::= fF2s(FDat)        [function, total, symbol(fF2s)]
                | fS2fBack(FDat)    [function, total, symbol(fS2fBack)]
                | fS2fStr(Bool)     [function, total, symbol(fS2fStr)]   // the string no literal under either reading
  rule [t471-float2string-unnamed]: fF2s(fVal(F)) => hF2s(fVal(F))
  rule [t471-float2string-other-unnamed]: fF2s(fNaN(_, _)) => hUnnamed
  rule fF2s(fInf(_, _, _)) => hUnnamed
  rule fF2s(fSome(T)) => hTicket(T)
  rule fF2s(fMaybe(T)) => hTicket(T)
  // String2Float (1806-1808, 1815), not total. At Float2String's string of a number D: D itself, the
  // same element, its format kept (t471's statement; rule t471-string2float-round-trip), written in
  // its one spelling. At a string literal that is a string of Float's syntax under neither reading of
  // kk:t90-float-literal-forms (the decoder's dvLitNone, t90 (4)): no value
  // (kk:t470-string2float-off-syntax, settled; rule t470-string2float-off-syntax-none). At a string of
  // Float's syntax, not read yet (ticketFloatPointUnread).
  rule [t471-string2float-round-trip]: fS2fBack(fVal(F)) => hFloat(F)
  rule fS2fBack(D) => hTicket(fTk(D)) [owise]
  rule [t470-string2float-off-syntax-none]: fS2fStr(true) => hNoValue
  rule fS2fStr(false) => hTicket(ticketFloatPointUnread())

  // ================================================================ 16. injections (PARAM)
  //
  // An injection is a symbol declared with two different sort parameters, one argument of the
  // first and a result of the second, as an ordinary symbol carrying sortInjection{}() (K's prelude
  // writes it symbol inj{From, To}(From) : To [sortInjection{}()], prelude.kore:50). Applied at
  // S1, S2 it is the injection of S1 into S2, an element of S1 seen at S2.
  //   - The relation. A KORE text writes each subsort pair S1 < S2 as the one-value sentence of
  //     that instance, \exists{R}(Val:S2, \equals{S2, R}(Val:S2, inj{S1, S2}(From:S1)))
  //     (kk:t399-inj-coherence-convention [ruling.kore] (2)): an element of S1 is one element of
  //     S2. factInst keeps such a sentence as the one-value fact inst(F, S1 S2). The relation is
  //     the instances so written of an injection, closed under transitivity.
  //   - Along it a text's theory holds two conventions (kk:t399 [ruling] (3) and [ruling.kore] (3);
  //     kk:t298-inj-triangle-chains): each injection is one-to-one, and at every chain
  //     S1 < S2 < S3, inj{S2,S3}(inj{S1,S2}(x)) = inj{S1,S3}(x), one element. The prelude's own
  //     triangle axiom carries simplification{}() and is a claim (kk:t399 [ruling] (2)), so
  //     factsOf reads nothing of it, and no instance off the relation has either fact.
  //   - This section reads an injection's facts at its written instances (injAt) and, since COREB,
  //     along the closed relation, keyed by the subsort{A, B}() attribute as kk:t399 [ruling.kore]
  //     (4) keys it, which section 18 computes (subBelow) and reads for kk:t401-inj-ctor-distinct
  //     (1) too: one way at each pair, the triangle at each chain, one value at the pairs a chain of
  //     written one-value sentences reaches (injRelAt, injValAt, injLink, after injIs below). Off the
  //     relation an injection's unwritten fact is the missing fact's (kk:t413-inj-no-subsort-pair),
  //     and ticketInj stays only where the text declares other than one injection symbol.
  //   - So an injection application is read where its argument is (the gate, ctorOther, fnOther);
  //     its one value and its one way hold at a written pair (oneValueAt, oneWayAt); its value is
  //     the injection of its argument's value, and a value inj{X,A}(W) injected along A < B is the
  //     one element inj{X,B}(W) where X < B is written too (the triangle at X < A < B; evParam,
  //     injOne); and a pattern inj{A,S}(P) against a value inj{D,S}(V) with D < A written is P
  //     against inj{D,A}(V), the same element by the triangle at D < A < S (kk:t16-match-inj's
  //     ruling; matchOther).
  // Any other application with sort parameters keeps ticketParam. Two injections into one sort
  // from different sorts, the first not below the second along the relation: where no sort lies
  // below both they share no element, kk:t401-inj-ctor-distinct's convention (2) (rule
  // t401-inj-inj-apart, since COREB); where one does, coherence relates them through it, which this
  // section does not read, and the match answers ticketInj. An injection against a symbol is t401's
  // convention (1), section 18 (apartAt).
  syntax String ::= ticketInj() [function, total, symbol(ticketInj)]   // an injection at sorts this section does not read
  rule ticketInj() => "KK-WAVE0-S2-INJ"

  syntax Bool ::= injSym(Map, Map, KoreSymbolId)   [function, total, symbol(injSym)]
                | injDecl(SymDecl)                 [function, total, symbol(injDecl)]
                | injApp(Map, Map, KorePattern)    [function, total, symbol(injApp)]
  rule injSym(Sy, At, F:KoreSymbolId) => injDecl({Sy:Map [ F ]}:>SymDecl) andBool symHasNamed(At, F, #token("sortInjection", "KoreId"))
    requires F in_keys(Sy)
  rule injSym(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule injDecl(sym(`kore'SortVars`(A:KoreId, `kore'SortVars`(B:KoreId, .KoreSortVars)), `kore'Sorts`(X:KoreSort, .KoreSorts), Y:KoreSort, false))
    => X ==K A andBool Y ==K B andBool A =/=K B
  rule injDecl(_) => false [owise]
  rule injApp(Sy, At, `kore'App`(F:KoreSymbolId, `kore'Sorts`(_:KoreSort, `kore'Sorts`(_:KoreSort, .KoreSorts)), `kore'Patterns`(_:KorePattern, .KorePatterns)))
    => injSym(Sy, At, F)
  rule injApp(_, _, _) => false [owise]
  syntax KorePattern ::= injArg(KorePattern) [function, total, symbol(injArg)]
  rule injArg(`kore'App`(_:KoreSymbolId, _:KoreSorts, `kore'Patterns`(P:KorePattern, .KorePatterns))) => P
  rule injArg(P:KorePattern) => P [owise]
  syntax KoreSorts ::= sortsOf(KorePattern) [function, total, symbol(sortsOf)]
  rule sortsOf(`kore'App`(_:KoreSymbolId, Ss:KoreSorts, _:KorePatterns)) => Ss
  rule sortsOf(_) => .KoreSorts [owise]

  // The gate and the reading of a term (section 2 and section 6): an injection is read where its
  // argument is; any other pattern as before.
  syntax Bool ::= ctorOther(Map, Map, KorePattern, Bool) [function, total, symbol(ctorOther)]
                | fnOther(Map, Map, KorePattern, Bool)   [function, total, symbol(fnOther)]
  rule ctorOther(Sy, At, P:KorePattern, B) => ctorTerm(Sy, At, injArg(P), B) requires injApp(Sy, At, P)
  rule ctorOther(_, At, P:KorePattern, _) => dvTerm(At, P) [owise]
  rule fnOther(Sy, At, P:KorePattern, B) => fnTerm(Sy, At, injArg(P), B) requires injApp(Sy, At, P)
  rule fnOther(Sy, At, P:KorePattern, B) => fnTerms(Sy, At, iteArgs(P), B)
    requires notBool injApp(Sy, At, P) andBool iteApp(Sy, At, P)   // KEQSLICE: KEQUAL.ite at a passing instance
  rule fnOther(Sy, At, P:KorePattern, B) => fnTerms(Sy, At, iteArgs(P), B)
    requires notBool injApp(Sy, At, P) andBool notBool iteApp(Sy, At, P) andBool silentParamApp(Sy, At, P)   // KDPARAM: a silent hook at an instance
  rule fnOther(_, At, P:KorePattern, _) => dvTerm(At, P) [owise]
  syntax Gate ::= lhsParamGate(Map, Map, KorePattern)       [function, total, symbol(lhsParamGate)]
                | rhsParamGate(Map, Map, KorePattern, Bool) [function, total, symbol(rhsParamGate)]
  rule lhsParamGate(Sy, At, P:KorePattern) => lhsGate(Sy, At, injArg(P)) requires injApp(Sy, At, P)
  rule lhsParamGate(_, _, _) => notRead(ticketParam()) [owise]
  rule rhsParamGate(Sy, At, P:KorePattern, B) => rhsGate(Sy, At, injArg(P), B) requires injApp(Sy, At, P)
  rule rhsParamGate(Sy, At, P:KorePattern, B) => rhsGates(Sy, At, iteArgs(P), B)
    requires notBool injApp(Sy, At, P) andBool iteApp(Sy, At, P)   // KEQSLICE: KEQUAL.ite at a passing instance
  rule rhsParamGate(Sy, At, P:KorePattern, B) => rhsGates(Sy, At, iteArgs(P), B)
    requires notBool injApp(Sy, At, P) andBool notBool iteApp(Sy, At, P) andBool silentParamApp(Sy, At, P)   // KDPARAM: a silent hook at an instance
  rule rhsParamGate(_, _, _, _) => notRead(ticketParam()) [owise]

  // ---------------------------------------------------------------- KEQSLICE: KEQUAL.ite at an instance
  //
  // kk:t32-keq-ite, kk:t454-sort-parametric-hook-signature, kk:t30-hooks-strict; HOOK-PLAN gap G14.
  // A symbol F{V1, ..., Vk}(A1, A2, A3) : R declared with hook{}("KEQUAL.ite"), by its attribute
  // and under any identifier (hookIs; kk:t336-ite-own-hook, kk:t337-ite-pick-hook), applied at sorts
  // S1, ..., Sk, passes t405 [ruling.kore] (2)'s test per instance (t454 [ruling.kore] (2)): the
  // instance's sorts, the Ai and R with each Vj replaced by Sj, are an instance of the library's
  // (Bool, Sort, Sort) : Sort, the first a sort declared with BOOL.Bool's sort hook and the other
  // three one sort (iteApp). There its value is t32's: #if C #then X #else Y #fi is X where C is
  // true and Y where C is false, at every element X and Y (t454, t195). It has no value where any
  // of the three arguments has none, the branch not taken among them (kk:t30-hooks-strict, "each
  // argument of #if"; t32's point at #if true #then 1 #else 1 /Int 0 #fi): so the three are
  // evaluated before a branch is chosen, and an undefined condition gives no value, never the
  // third argument. The branch is chosen by rule at the condition's Bool literal (t405 [ruling.kore]
  // (3), litOf), true or false; a condition that is no \dv answers the hooks' argTicket, a \dv with
  // no Bool literal their litTicket, and a sentence of the text that applies F their eqTicket, as at
  // every hook (plainHook, tested where the three have values, as hookApp does). The value is the
  // branch's value as it is: no domain's write-back. An instance that fails the test keeps
  // ticketParam (its value is kk:t207-hook-result-sort's point); so does F in a left side. In an
  // equation's premise or right side F is applied as at the start, as every hook is since INTB2
  // (t405-hook-anywhere: the hook's operation is a sentence that names no place).
  syntax Bool ::= iteApp(Map, Map, KorePattern)          [function, total, symbol(iteApp)]
                | iteSig(Map, SymDecl, KoreSorts)         [function, total, symbol(iteSig)]
                | iteInst(Map, Inst, KoreSorts, KoreSort) [function, total, symbol(iteInst)]
                | iteSorts(Map, KoreSorts, KoreSort)      [function, total, symbol(iteSorts)]
  rule iteApp(Sy, At, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(_:KorePattern, `kore'Patterns`(_:KorePattern, `kore'Patterns`(_:KorePattern, .KorePatterns)))))
    => hookIs(At, F, "KEQUAL.ite") andBool iteSig(At, {Sy:Map [ F ]}:>SymDecl, Ss)
    requires F in_keys(Sy)
  rule iteApp(_, _, _) => false [owise]
  rule iteSig(At, sym(Vs:KoreSortVars, As:KoreSorts, R:KoreSort, _), Ss:KoreSorts) => iteInst(At, instOf(Vs, Ss, .Map), As, R)
  rule iteSig(_, _, _) => false [owise]   // an alias
  rule iteInst(At, theta(Th), As:KoreSorts, R:KoreSort) => iteSorts(At, substSorts(Th, As), substSort(Th, R))
  rule iteInst(_, _, _, _) => false [owise]   // another number of sort arguments (paramCount)
  rule iteSorts(At, `kore'Sorts`(B:KoreSort, `kore'Sorts`(X:KoreSort, `kore'Sorts`(Y:KoreSort, .KoreSorts))), R:KoreSort)
    => sigSort(At, B, "BOOL.Bool") andBool X ==K R andBool Y ==K R
  rule iteSorts(_, _, _) => false [owise]
  syntax KorePatterns ::= iteArgs(KorePattern) [function, total, symbol(iteArgs)]
  rule iteArgs(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => Ps
  rule iteArgs(_) => .KorePatterns [owise]

  // The value (evParam, below): the three arguments evaluated, combined as an application's are
  // (consArg: no value where one has none), then the branch the condition's literal chooses.
  // The branch's value replaces the application, and the branch not taken is read as a value
  // without being kept: where it is or holds a residual of unknown definedness R, the application
  // denotes nothing where R does (t30, above), and the chosen branch, which does not hold R,
  // denotes its element there too. So the value is checked to hold every such residual the three
  // values hold (iteKept, keptOf, section 12; lane RESID3), as a collection hook's is.
  syntax EvRes ::= iteAt(Ctx, Map, List, Map, KorePattern) [function, total, symbol(iteAt)]
                 | iteKept(Map, Bool, Map, EvRes, EvRes, EvRes) [function, total, symbol(iteKept)]
                 | iteBy(Bool, Map, EvRes, EvRes, EvRes)   [function, total, symbol(iteBy)]     // no sentence applies F, the attributes, C's, X's and Y's values
                 | iteStrict(Bool, Map, EvArgs)            [function, total, symbol(iteStrict)]
                 | iteVal(HArgs, EvRes, EvRes)             [function, total, symbol(iteVal)]    // the condition read, the two branches' values
  rule iteAt(Cx, Sg, Stk, Th, `kore'App`(F:KoreSymbolId, _:KoreSorts, `kore'Patterns`(C:KorePattern, `kore'Patterns`(X:KorePattern, `kore'Patterns`(Y:KorePattern, .KorePatterns)))))
    => iteKept(Sg, plainHook(Cx, F), cxAt(Cx), ev(Cx, Sg, Stk, Th, C), ev(Cx, Sg, Stk, Th, X), ev(Cx, Sg, Stk, Th, Y))
  rule iteKept(Sg, Pl, At, EC, EX, EY) => keptOf(evResids(Sg, EC) evResids(Sg, EX) evResids(Sg, EY), iteBy(Pl, At, EC, EX, EY))
  rule iteAt(_, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // evParam passes three arguments only
  rule [t30-ite-strict]: iteBy(Pl, At, EC, EX, EY) => iteStrict(Pl, At, consArg(EC, consArg(EX, consArg(EY, argVals(.KorePatterns)))))
  rule iteStrict(_, _, argNone) => vals(.List)
  rule iteStrict(_, _, argStop(E)) => E
  rule iteStrict(false, _, argVals(_)) => evStop(unsupported(eqTicket("KEQUAL.ite")))
  rule iteStrict(true, At, argVals(`kore'Patterns`(C:KorePattern, `kore'Patterns`(X:KorePattern, `kore'Patterns`(Y:KorePattern, .KorePatterns)))))
    => iteVal(argOf(At, C, hargs(.List)), vals(ListItem(X)), vals(ListItem(Y)))
  rule iteStrict(_, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // three values, by iteAt
  rule [t32-ite-then]: iteVal(hargs(ListItem(hBool(true))), EX, _) => EX
  rule [t32-ite-else]: iteVal(hargs(ListItem(hBool(false))), _, EY) => EY
  rule iteVal(hargsNoDv, _, _) => evStop(unsupported(argTicket("KEQUAL.ite")))
  rule iteVal(hargsNoLit, _, _) => evStop(unsupported(litTicket("KEQUAL.ite")))
  rule iteVal(_, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // a condition of Bool's sort, by the signature

  // ---------------------------------------------------------------- KDPARAM: a silent hook at an instance
  //
  // kk:t454-sort-parametric-hook-signature (1): a declaration with sort parameters is one symbol per
  // instance, and its hook gives each instance what K's text states of the hook at that instance's
  // sorts. Section 11 reads two classes of hooks at which K's text states no value at any argument and
  // so the symbol convention adds nothing at any sort (kk:t405-hook-attribute [ruling.kore] (2), its
  // last sentence; HOOK-UNDESCRIBED's undClass, t405 reason (14), and KKWORLD's worldClass, FFI.free
  // apart): the answer there is the same at every signature, so it is the same at every instance, and
  // no instance's sorts are tested against the library's. The library declares four such hooks with
  // sort parameters: UNIFICATION.rename and UNIFICATION.freezeVariables at {Sort} (unification.k:14,
  // 16; kk:t789-unification-world-results (2): at each sort their result is of their first argument's
  // sort), MINT.sext at {Width1, Width2} and MINT.bytes2MInt at {Width} (domains.md:3067, 2933;
  // kk:t563-mint-sext (3), kk:t473-mint-bytes-conversion (3)). Such a symbol F{V1, ..., Vk}, carrying
  // function{}(), applied at k sorts S1, ..., Sk in a right side, the start, or an equation's premise
  // or right side, is read as section 11 reads it at a declaration without sort parameters (undSym,
  // worldSym), by the same rules and the same decisions: its arguments each one element (undArgs,
  // worldArgs), then the unnamed application where a one-value fact is written (t296-undescribed-unnamed,
  // t296-world-unnamed), else a residual of unknown definedness (t468-undescribed-rest,
  // t789-unification-rest, t468-world-rest; t468's point, decided rest). The application kore.k writes
  // keeps its sort arguments, F{S1, ..., Sk}(V1, ..., Vn): the instance is the symbol (t454 (1)), and
  // F at other sorts is another symbol. A residual's mark (pResid, section 8) is that term, read back
  // before the hook is asked again (silentAt), as hookAtBy reads it. Not read: FFI.free declared with
  // sort parameters (its value is stated at K's signature only; worldDecl), a declaration without
  // function{}() (t468's point is of a function), a number of sort arguments other than the
  // declaration's (instOf's paramCount), and the symbol in a left side: each keeps the gate's ticket.
  syntax Bool ::= silentParamApp(Map, Map, KorePattern) [function, total, symbol(silentParamApp)]
                | silentParamHook(String)                [function, total, symbol(silentParamHook)]
                | silentParamDecl(SymDecl, KoreSorts)    [function, total, symbol(silentParamDecl)]
                | silentInst(Inst)                       [function, total, symbol(silentInst)]
  rule silentParamApp(Sy, At, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns))
    => silentParamHook(hookOf(At, F)) andBool silentParamDecl({Sy:Map [ F ]}:>SymDecl, Ss) andBool symHas(At, F, #token("function", "KoreId"))
    requires F in_keys(Sy)
  rule silentParamApp(_, _, _) => false [owise]
  rule silentParamHook(H) => undescribedHook(H) orBool (worldHook(H) andBool worldClass(H) =/=K wFree)
  rule silentParamDecl(sym(`kore'SortVars`(V:KoreId, Vs:KoreSortVars), _, _, _), Ss:KoreSorts) => silentInst(instOf(`kore'SortVars`(V, Vs), Ss, .Map))
  rule silentParamDecl(_, _) => false [owise]   // no sort parameters (section 11 reads it), or an alias
  rule silentInst(theta(_)) => true
  rule silentInst(_) => false [owise]
  syntax EvRes ::= silentAt(Ctx, Map, KorePattern, EvArgs) [function, total, symbol(silentAt)]
                 | silentBy(KorePattern, EvRes)           [function, total, symbol(silentBy)]
  rule silentAt(_, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns), argVals(Vs:KorePatterns)) => vals(ListItem(`kore'App`(F, Ss, Vs)))
    requires pResid(`kore'App`(F, Ss, Vs)) in_keys(Sg)
  rule silentAt(Cx, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns), argVals(Vs:KorePatterns))
    => silentBy(`kore'App`(F, Ss, Vs), hookBy(plainHook(Cx, F), hookOf(cxAt(Cx), F), resultOf({cxSy(Cx)::Map [ F ]}:>SymDecl),
              unnTotal(oneValueWhy(cxFa(Cx), F) ==K noWhy, hookArgs(cxFa(Cx), hookOf(cxAt(Cx), F), Vs))))
    requires notBool pResid(`kore'App`(F, Ss, Vs)) in_keys(Sg) andBool F in_keys(cxSy(Cx))
  rule silentAt(_, _, _, argNone) => vals(.List)
  rule silentAt(_, _, _, argStop(E)) => E
  rule silentAt(_, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // a symbol not declared: silentParamApp admits none
  rule silentBy(P:KorePattern, evHookRest) => evNeeds(pResid(P), ListItem(resUnknown))   // as residual (section 7)
  rule silentBy(P:KorePattern, evHookUnnamed) => vals(ListItem(P))                      // as unnamedValue (section 7)
  rule silentBy(_, E) => E [owise]

  // One value at sort arguments: the one-value sentence (section 3) of a symbol applied at sorts,
  // either side of the equality.
  syntax Inst  ::= inst(KoreSymbolId, KoreSorts) [symbol(inst)]
  syntax Facts ::= factInst(Facts, KorePattern) [function, total, symbol(factInst)]
  rule factInst(facts(Fu, Di, In, At, Sy),
              \exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) ,
                \equals { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(V, S) , `kore'App`(F:KoreSymbolId, `kore'Sorts`(S1:KoreSort, Ss:KoreSorts), Xs:KorePatterns) ) ))
    => facts(Fu SetItem(inst(F, `kore'Sorts`(S1, Ss))), Di, In, At, Sy)
    requires distinctVars(Xs, SetItem(V)) andBool notBool inst(F, `kore'Sorts`(S1, Ss)) in Fu
  rule factInst(facts(Fu, Di, In, At, Sy),
              \exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) ,
                \equals { _:KoreSort , _:KoreSort } ( `kore'App`(F:KoreSymbolId, `kore'Sorts`(S1:KoreSort, Ss:KoreSorts), Xs:KorePatterns) , `kore'ElemVar`(V, S) ) ))
    => facts(Fu SetItem(inst(F, `kore'Sorts`(S1, Ss))), Di, In, At, Sy)
    requires distinctVars(Xs, SetItem(V)) andBool notBool inst(F, `kore'Sorts`(S1, Ss)) in Fu
  rule factInst(Fa, _) => Fa [owise]

  // F an injection at a written pair of the relation: its one-value sentence at those sorts.
  syntax Bool ::= injAt(Facts, KoreSymbolId, KoreSorts) [function, total, symbol(injAt)]
                | injIs(Facts, KoreSymbolId)            [function, total, symbol(injIs)]
  rule injAt(facts(Fu, _, _, At, Sy), F:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)))
    => injSym(Sy, At, F) andBool inst(F, `kore'Sorts`(A, `kore'Sorts`(B, .KoreSorts))) in Fu
  rule injAt(_, _, _) => false [owise]
  rule injIs(facts(_, _, _, At, Sy), F:KoreSymbolId) => injSym(Sy, At, F)

  // The conventions along the closed relation (COREB). kk:t399-inj-coherence-convention [ruling.kore]
  // (4) keys the relation by the subsort{A, B}() attribute, closed under transitivity (section 18's
  // subBelow), and the injection by sortInjection{}(), a text declaring one such symbol; one that
  // declares none or several is not ruled there. Where the text declares exactly one, of an
  // injection's shape (injSym), section 18 adds the item oneInj(F) (injItems), and t399 (3) and (5)
  // give, along the relation:
  //   - one way: at every pair A < B, the no-confusion sentence of inj{A, B}, so it is one-to-one
  //     (injRelAt);
  //   - the triangle: at every chain A < B < C, inj{B, C}(inj{A, B}(x)) = inj{A, C}(x);
  //   - one value: inj{A, B}(x) is one element where the written one-value sentence says so, and at
  //     a pair of the closure only by the triangle, at a chain of such pairs (t399 [ruling.kore] (5):
  //     "at a pair of the closure only by the triangle instance"). So the pairs of one value are the
  //     relation's pairs whose one-value sentence is written, closed under transitivity: the items
  //     injValued(A, B) (valuedPairs, injValAt).
  // Off the relation the conventions add nothing (t399 [ruling.kore] (3); kk:t413-inj-no-subsort-pair
  // [ruling] (2), (3)): the injection is a symbol as any other, whose facts are its written
  // sentences, so a fact asked there and not written is the missing fact's answer,
  // KK-WAVE0-L3-UNSTATED (rule t413-off-relation-unstated, injUnread). Where no oneInj item is held
  // (several injection symbols, or facts read before section 18 has added its items) an injection's
  // fact not written keeps ticketInj.
  syntax SubItem ::= oneInj(KoreSymbolId)          [symbol(oneInj)]
                   | injValued(KoreSort, KoreSort) [symbol(injValued)]
  syntax List ::= injSyms(Map, List)                           [function, total, symbol(injSyms)]
                | valuedPairs(KoreSymbolId, List, Set)         [function, total, symbol(valuedPairs)]   // F, the written pairs, facts
  syntax Set  ::= injItems(Map, Map, List, Set, List)          [function, total, symbol(injItems)]   // symbols, attributes, the injection symbols, facts, the written pairs
                | valClosure(Map)                              [function, total, symbol(valClosure)]
                | valCones(Map, List)                          [function, total, symbol(valCones)]
                | valCone(Map, KoreSort, List, Set)            [function, total, symbol(valCone)]
  rule injSyms(_, .List) => .List
  rule injSyms(At, ListItem(F:KoreSymbolId) L) => ListItem(F) injSyms(At, L)
    requires symHasNamed(At, F, #token("sortInjection", "KoreId"))
  rule injSyms(At, ListItem(_) L) => injSyms(At, L) [owise]
  rule [t399-closure-facts]: injItems(Sy, At, ListItem(F:KoreSymbolId), Fu, Ps)
    => SetItem(oneInj(F)) |Set valClosure(supersOf(valuedPairs(F, Ps, Fu), .Map))
    requires injSym(Sy, At, F)
  rule injItems(_, _, _, _, _) => .Set [owise]
  // The written pairs (subPairs) whose one-value sentence of F is written too. A pair of the closure
  // that carries no subsort attribute but whose one-value sentence is written has one value by
  // that sentence (oneValueAt's inst), and is no link the walk below composes: a hand-written
  // text's case, which no kompiled text writes (its subsort axiom is the one-value sentence).
  rule valuedPairs(_, .List, _) => .List
  rule valuedPairs(F:KoreSymbolId, ListItem(subPair(A:KoreSort, B:KoreSort)) L, Fu)
    => ListItem(subPair(A, B)) valuedPairs(F, L, Fu)
    requires inst(F, `kore'Sorts`(A, `kore'Sorts`(B, .KoreSorts))) in Fu
  rule valuedPairs(F:KoreSymbolId, ListItem(_) L, Fu) => valuedPairs(F, L, Fu) [owise]
  // Their closure, walked as section 18's coneFrom walks the relation's.
  rule valClosure(M) => valCones(M, keys_list(M))
  rule valCones(_, .List) => .Set
  rule valCones(M, ListItem(A:KoreSort) L) => valCone(M, A, supersAt(M, A), .Set) |Set valCones(M, L)
  rule valCones(M, ListItem(_) L) => valCones(M, L) [owise]
  rule valCone(_, _, .List, _) => .Set
  rule valCone(M, A:KoreSort, ListItem(B:KoreSort) Ws, Sn) => valCone(M, A, Ws, Sn) requires B in Sn
  rule valCone(M, A:KoreSort, ListItem(B:KoreSort) Ws, Sn)
    => SetItem(injValued(A, B)) |Set valCone(M, A, Ws supersAt(M, B), Sn SetItem(B))
    requires notBool B in Sn
  rule valCone(M, A:KoreSort, ListItem(_) Ws, Sn) => valCone(M, A, Ws, Sn) [owise]
  syntax Bool ::= injRelAt(Facts, KoreSymbolId, KoreSorts)   [function, total, symbol(injRelAt)]    // F the one injection, at a pair of the relation
                | injValAt(Facts, KoreSymbolId, KoreSorts)   [function, total, symbol(injValAt)]    // F the one injection, at a pair of one value
                | injLink(Facts, KoreSymbolId, KoreSorts)    [function, total, symbol(injLink)]     // a link of a chain: written, or of the relation
  rule injRelAt(facts(Fu, _, _, _, _), F:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)))
    => oneInj(F) in Fu andBool subBelow(A, B) in Fu
  rule injRelAt(_, _, _) => false [owise]
  rule injValAt(facts(Fu, _, _, _, _), F:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)))
    => oneInj(F) in Fu andBool injValued(A, B) in Fu
  rule injValAt(_, _, _) => false [owise]
  rule injLink(Fa, F:KoreSymbolId, Ss:KoreSorts) => injAt(Fa, F, Ss) orBool injRelAt(Fa, F, Ss)
  // A fact of F at sort arguments that nothing above gives: ticketInj where F is an injection the
  // conventions are not read for, else the missing fact's.
  syntax Why ::= injUnread(Facts, KoreSymbolId) [function, total, symbol(injUnread)]
  rule [t413-off-relation-unstated]: injUnread(facts(Fu, Di, In, At, Sy), F:KoreSymbolId)
    => unreadAt(injIs(facts(Fu, Di, In, At, Sy), F) andBool notBool oneInj(F) in Fu)

  // The facts at sort arguments. At none, a symbol's own facts (section 3). An injection at a
  // written pair has one value (its written sentence) and is one way (one-to-one, the convention);
  // along the closure it is one way at each pair and of one value at the pairs injValued names; off
  // the relation its facts are its written sentences alone (injUnread). Any other instance has one
  // value where its sentence is written (unstated otherwise), and its one way is unstated.
  syntax Why ::= oneWayAt(Facts, KoreSymbolId, KoreSorts)                   [function, total, symbol(oneWayAt)]
               | oneValueAt(Facts, KoreSymbolId, KoreSorts)                 [function, total, symbol(oneValueAt)]
               | headValueAt(Facts, KoreSymbolId, KoreSorts, KorePatterns)  [function, total, symbol(headValueAt)]
               | someAt(KoreSorts, Bool, Facts, KoreSymbolId, KorePatterns) [function, total, symbol(someAt)]
  rule oneWayAt(Fa, F:KoreSymbolId, .KoreSorts) => oneWayWhy(Fa, F)
  rule oneWayAt(Fa, F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => noWhy
    requires injLink(Fa, F, `kore'Sorts`(S, Ss))
  rule oneWayAt(Fa, F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => injUnread(Fa, F)
    requires notBool injLink(Fa, F, `kore'Sorts`(S, Ss))
  rule oneValueAt(Fa, F:KoreSymbolId, .KoreSorts) => oneValueWhy(Fa, F)
  rule oneValueAt(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => noWhy
    requires inst(F, `kore'Sorts`(S, Ss)) in Fu orBool injValAt(facts(Fu, Di, In, At, Sy), F, `kore'Sorts`(S, Ss))
  rule oneValueAt(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => injUnread(facts(Fu, Di, In, At, Sy), F)
    requires notBool (inst(F, `kore'Sorts`(S, Ss)) in Fu orBool injValAt(facts(Fu, Di, In, At, Sy), F, `kore'Sorts`(S, Ss)))
  syntax Why ::= unreadAt(Bool) [function, total, symbol(unreadAt)]
  rule unreadAt(true) => why(unsupported(ticketInj()))
  rule unreadAt(false) => why(unsupported(ticketUnstated()))
  rule headValueAt(Fa, F:KoreSymbolId, .KoreSorts, Ps:KorePatterns) => headValueWhy(Fa, F, Ps)
  rule headValueAt(Fa, F:KoreSymbolId, Ss:KoreSorts, _) => oneValueAt(Fa, F, Ss) [owise]
  rule someAt(.KoreSorts, T:Bool, Fa, F:KoreSymbolId, Ps:KorePatterns) => someHead(T, Fa, F, Ps)
  rule someAt(Ss:KoreSorts, _, Fa, F:KoreSymbolId, Ps:KorePatterns) => worse(oneValueAt(Fa, F, Ss), someInAll(Fa, Ps)) [owise]

  // The match of two applications of one symbol at different sorts (section 4). inj{A,S}(P)
  // against inj{D,S}(V), D < A and A < S written or of the relation (injLink): the value is the one element
  // inj{A,S}(inj{D,A}(V)) (the triangle at D < A < S), and inj{A,S} is one-to-one, so the
  // verdict is P's against inj{D,A}(V) (kk:t16-match-inj's ruling). Two applications otherwise:
  // ticketInj (the head of this section).
  syntax Match ::= matchOther(Facts, KorePattern, KorePattern) [function, total, symbol(matchOther)]
  rule matchOther(Fa, `kore'App`(F:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(S:KoreSort, .KoreSorts)), `kore'Patterns`(P:KorePattern, .KorePatterns)),
                      `kore'App`(F, `kore'Sorts`(D:KoreSort, `kore'Sorts`(S, .KoreSorts)), `kore'Patterns`(V:KorePattern, .KorePatterns)))
    => match(Fa, P, `kore'App`(F, `kore'Sorts`(D, `kore'Sorts`(A, .KoreSorts)), `kore'Patterns`(V, .KorePatterns)))
    requires A =/=K D andBool injLink(Fa, F, `kore'Sorts`(D, `kore'Sorts`(A, .KoreSorts))) andBool injLink(Fa, F, `kore'Sorts`(A, `kore'Sorts`(S, .KoreSorts)))
  rule matchOther(Fa, `kore'App`(F:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(S:KoreSort, .KoreSorts)), `kore'Patterns`(_:KorePattern, .KorePatterns)),
                      `kore'App`(F, `kore'Sorts`(D:KoreSort, `kore'Sorts`(S, .KoreSorts)), `kore'Patterns`(_:KorePattern, .KorePatterns)))
    => injInjBy(injInjApart(Fa, F, A, D, S))
    requires A =/=K D andBool notBool (injLink(Fa, F, `kore'Sorts`(D, `kore'Sorts`(A, .KoreSorts))) andBool injLink(Fa, F, `kore'Sorts`(A, `kore'Sorts`(S, .KoreSorts))))
  rule matchOther(Fa, P:KorePattern, T:KorePattern) => dvMatch(Fa, P, T) [owise]
  // Two injections into one sort, neither link of a chain above: kk:t401-inj-ctor-distinct (2), read
  // by its [ruling.kore] (6). At S1 < S and S2 < S of the closed written relation, S1 and S2
  // different, and no sort that is S1 or below it and S2 or below it (so neither is below the
  // other), the theory holds axiom{} \not{S}(\and{S}(inj{S1,S}(X0:S1), inj{S2,S}(Y0:S2))): no
  // element is in both, so the pattern inj{A,S}(P) holds no element of inj{D,S}(V), whatever P, V
  // (rule t401-inj-inj-apart). Where a sort lies below both, the injections share elements by
  // coherence (t401 [ruling] (3), which says nothing there), and where a pair is off the relation
  // the convention adds nothing: the match keeps ticketInj, not read here. The items
  // commonBelow(B1, B2) of section 18 (meetItems) name every two sorts with a sort at or below both.
  syntax Match ::= injInjBy(Bool) [function, total, symbol(injInjBy)]
  syntax Bool  ::= injInjApart(Facts, KoreSymbolId, KoreSort, KoreSort, KoreSort) [function, total, symbol(injInjApart)]   // facts, inj, S1, S2, S
  rule [t401-inj-inj-apart]: injInjBy(true) => apart
  rule injInjBy(false) => undecided(unsupported(ticketInj()))
  rule injInjApart(facts(Fu, _, _, At, Sy), F:KoreSymbolId, A:KoreSort, D:KoreSort, S:KoreSort)
    => injSym(Sy, At, F) andBool A =/=K D andBool subBelow(A, S) in Fu andBool subBelow(D, S) in Fu
       andBool notBool commonBelow(A, D) in Fu

  // The value of an injection application (section 7): the injection of each value of its
  // argument. A value inj{X,A}(W) injected along A < B, with X < A and X < B written, is the one
  // element inj{X,B}(W) (the triangle at X < A < B), written so; any other value V is inj{A,B}(V).
  syntax EvRes ::= evParam(Ctx, Map, List, Map, KorePattern) [function, total, symbol(evParam)]
                 | injVals(Facts, KorePattern, EvRes)        [function, total, symbol(injVals)]
  syntax Facts ::= injCxFacts(Ctx) [function, total, symbol(injCxFacts)]
  syntax List ::= injAll(Facts, KorePattern, List) [function, total, symbol(injAll)]
  syntax KorePattern ::= injOne(Facts, KorePattern, KorePattern) [function, total, symbol(injOne)]
  rule injCxFacts(ectx(Fa, _, _, _)) => Fa
  rule evParam(Cx, Sg, Stk, Th, P:KorePattern) => injVals(injCxFacts(Cx), P, ev(Cx, Sg, Stk, Th, injArg(P)))
    requires injApp(cxSy(Cx), cxAt(Cx), P)
  // KEQSLICE: KEQUAL.ite at a passing instance, wherever it stands, as every hook is applied since
  // INTB2 (t405-hook-anywhere).
  rule evParam(Cx, Sg, Stk, Th, P:KorePattern) => iteAt(Cx, Sg, Stk, Th, P)
    requires notBool injApp(cxSy(Cx), cxAt(Cx), P) andBool iteApp(cxSy(Cx), cxAt(Cx), P)
  // KDPARAM: a silent hook at an instance (below), wherever it stands, as section 11 reads it. A
  // SUBSTITUTION hook (SUBSTSLICE, substApp) is one K's text describes, outside undClass and
  // worldClass, so silentParamApp admits none; the guard states that apartness in the rule, so the
  // two rules are disjoint by their conditions (their right sides differ).
  rule evParam(Cx, Sg, Stk, Th, P:KorePattern) => silentAt(Cx, Sg, P, evArgs(Cx, Sg, Stk, Th, iteArgs(P)))
    requires notBool injApp(cxSy(Cx), cxAt(Cx), P) andBool notBool iteApp(cxSy(Cx), cxAt(Cx), P) andBool notBool substApp(cxSy(Cx), cxAt(Cx), P)
             andBool silentParamApp(cxSy(Cx), cxAt(Cx), P)
  // kk:t405-hook-attribute (D), [ruling.kore] (3): a literal of a domain is one element wherever it
  // stands, so a \dv is read in an equation's premise and right side as at the start (INTB2;
  // before, only where Stk was empty, else KK-EQ-S1).
  rule [t405-dv-anywhere]: evParam(Cx, _, _, _, P:KorePattern) => evOther(Cx, true, P) [owise]
  rule injVals(Fa, I:KorePattern, vals(L)) => vals(injAll(Fa, I, L))
  rule injVals(_, _, E) => E [owise]
  rule injAll(_, _, .List) => .List
  rule injAll(Fa, I:KorePattern, ListItem(V:KorePattern) L) => ListItem(injOne(Fa, I, V)) injAll(Fa, I, L)
  rule injAll(Fa, I:KorePattern, ListItem(X) L) => ListItem(X) injAll(Fa, I, L) [owise]
  rule injOne(Fa, `kore'App`(F:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)), _:KorePatterns),
              `kore'App`(F, `kore'Sorts`(X:KoreSort, `kore'Sorts`(A, .KoreSorts)), Ws:KorePatterns))
    => `kore'App`(F, `kore'Sorts`(X, `kore'Sorts`(B, .KoreSorts)), Ws)
    requires injLink(Fa, F, `kore'Sorts`(X, `kore'Sorts`(A, .KoreSorts))) andBool injLink(Fa, F, `kore'Sorts`(A, `kore'Sorts`(B, .KoreSorts)))
     andBool injLink(Fa, F, `kore'Sorts`(X, `kore'Sorts`(B, .KoreSorts)))
  rule injOne(_, I:KorePattern, V:KorePattern) => injWrap(I, V) [owise]
  syntax KorePattern ::= injWrap(KorePattern, KorePattern) [function, total, symbol(injWrap)]
  rule injWrap(`kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns), V:KorePattern) => `kore'App`(F, Ss, `kore'Patterns`(V, .KorePatterns))
  rule injWrap(_, V:KorePattern) => V [owise]   // evParam passes an injection application only

  // ---------------------------------------------------------------- SUBSTSLICE: SUBSTITUTION.substOne and substMany at an instance
  //
  // kk:t742-kvar-sort (settled); kk:t476-substitution-capture-aware (unsettled; registry rows
  // substitution-variable-position, default variable-last, and substitution-uncovered-argument,
  // default uncovered-rest); kk:t454-sort-parametric-hook-signature; HOOK-PLAN gap G13. k-rust-a8's
  // ruling (2026-11-29): the value is computed by kore.k in K over the text's own terms, as RANGEMAP's
  // and BUFFER's are; no host evaluator is called.
  //
  // KVar. A sort declared with hook{}("KVAR.KVar") is KVar's domain (t742, its statement; in a written
  // text the sort hook carries that domain, its (7)): its elements are the texts of the form
  // [A-Za-z_][A-Za-z0-9_]*, each one element given by its text, two texts two elements, and no other
  // element. So a \dv of such a sort whose decoded string is such a text is one KVar, written in its
  // one spelling (strDv), and two of different texts are apart: dvLitTok with both facts (rule
  // t742-kvar-domain), read as TOKENSLICE reads a hookless token. A \dv of another string writes the
  // text of no KVar: a \dv with no literal (dvLitNone, the missing fact's answer, as at Int's).
  //
  // The symbols. F{V}(A1, ..., An) : R declared with hook{}("SUBSTITUTION.substOne") or
  // hook{}("SUBSTITUTION.substMany"), one sort parameter, applied at S, passes t405 [ruling.kore] (2)'s
  // test per instance (t454 (2)) where the instance's sorts are the library's (substitution.md:95-96):
  // (S, KItem, KItem) : S for substOne, (S, M) : S for substMany, M a Map sort as section 12's
  // collSortIs reads one (substApp). There, where no sentence of the text applies F (plainHook; else
  // eqTicket, as at every hook), the arguments are evaluated (one with no value leaves none,
  // kk:t10-fn-innermost) and the value is t476's:
  //   - The KVar of T[A / B] is B, and A the KItem put in its place (t476 (6), registry default
  //     variable-last; rule t476-variable-last). The keys of T[M] are M's keys, each with its value
  //     (mapPairs reads the map value's standing term, its keys pairwise two by the evaluation that
  //     built it, section 12's dec).
  //   - Which argument is a KVar (kvarOf): a KItem value inj{K, KItem}(\dv{K}(L)), K a KVar sort and L
  //     a KVar's text, is that KVar. A value the matcher finds apart from inj{K, KItem}(X:K) at each
  //     KVar sort K of the text (match, section 4: an injection from a sort with no sort below both,
  //     t401 (2); a constructor, t401 (1)) is no KVar, the argument t476 (7) names. Anything else (no
  //     KVar sort declared, not exactly one injection symbol, a match not apart) is not read.
  //   - The walk (sw): T with each free occurrence of a key replaced by its value, all at once
  //     (t476 (2), "atomically": a value put in is not walked again), and nothing else of T changed.
  //     An occurrence of a KVar is a \dv of a KVar sort, at its own sort or injected,
  //     inj{K, S}(\dv{K}(L)) at S. A constructor application (ctorSym) is walked argument by
  //     argument, and an injection of any other value inside. A constructor declared with binder{}()
  //     of two arguments binds the KVar of its first (substitution.md:65-68, as t476 (2) reads binder):
  //     in its second that KVar's occurrences are bound and stay (rule t476-bound-stays), and the
  //     binding occurrence itself is never walked. A \dv of any other sort holds no KVar.
  //   - Placement (place): the value V, a KItem, put at the occurrence's sort S is the element it is
  //     there: V itself at KItem, W where V is inj{S, KItem}(W), inj{Q, S}(W) where V is
  //     inj{Q, KItem}(W) with Q < S in the closed relation (the triangle at Q < S < KItem). Otherwise
  //     the term the description names is no term of T's sort: the ill-sorted replacement t476 (7)
  //     names.
  //   - Capture: where V has a free KVar that a binder the walk crossed to reach the occurrence binds,
  //     the operation prevents the capture and its value is one term no sentence names (t476 (3),
  //     kk:t14-total-no-equation's shape; rule t476-capture-prevented): the unnamed application
  //     F{S}(Vs) itself, one element (rule t476-capture-unnamed), as section 11's unnamed values are.
  //     So no bound variable is renamed, and every value without a capture is the walk's term.
  //   - Uncovered (a KVar place or key holding no KVar, or an ill-sorted replacement at an occurrence):
  //     t476 (7), registry default uncovered-rest: none or one element, as each interpretation gives;
  //     the application stays a residual of unknown definedness (rule t476-uncovered-rest), as
  //     [t13-rest] leaves an uncovered function. An uncovered argument decides before a capture or a
  //     part not read: the description names no term of T's sort there, whatever else the walk meets.
  // Not read (ticketSubstUnread): a value the walk meets that is no constructor application,
  // injection or \dv (an unnamed or residual application, a collection term), a binder of other than
  // two arguments (kk:t796-binder-middle-nonterminals) or whose first argument is no KVar \dv, a KVar
  // \dv with no literal, and a KVar argument the facts do not decide. The symbol in a left side
  // keeps the gate's ticketParam.
  syntax Bool ::= kvarText(String)  [function, total, symbol(kvarText)]
                | kvarChars(String) [function, total, symbol(kvarChars)]
  rule kvarText(T) => false requires T ==String ""
  rule kvarText(T) => findString("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_", substrString(T, 0, 1), 0) >=Int 0
                      andBool kvarChars(substrString(T, 1, lengthString(T)))
    requires T =/=String ""
  rule kvarChars(T) => true requires T ==String ""
  rule kvarChars(T) => findString("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_", substrString(T, 0, 1), 0) >=Int 0
                       andBool kvarChars(substrString(T, 1, lengthString(T)))
    requires T =/=String ""
  rule dvRead(At, S:KoreSort) => true requires domainSort(At, S, "KVAR.KVar") [priority(40)]
  syntax DvLit ::= kvarLit(DecLit) [function, total, symbol(kvarLit)]
  rule [t742-kvar-domain]: litOf(At, S:KoreSort, L:KoreString) => kvarLit(decodeLit(unquote(kstring(L))))
    requires domainSort(At, S, "KVAR.KVar") andBool notBool domainSort(At, S, "STRING.String")
             andBool notBool domainSort(At, S, "BYTES.Bytes") andBool notBool domainSort(At, S, "FLOAT.Float")
             andBool notBool tokenSort(At, S) [priority(40)]
  rule kvarLit(decOk(T)) => dvLitTok(true, true, T) requires kvarText(T)
  rule kvarLit(decOk(T)) => dvLitNone requires notBool kvarText(T)
  rule kvarLit(decBad) => dvLitEsc   // reached by no lexed text, as at strLit

  // The symbols at a passing instance.
  syntax Bool ::= substApp(Map, Map, KorePattern)                         [function, total, symbol(substApp)]
                | substSigOf(Map, Map, String, SymDecl, KoreSorts)        [function, total, symbol(substSigOf)]
                | substInst(Map, Map, String, Inst, KoreSorts, KoreSort)  [function, total, symbol(substInst)]
                | substSortsOk(Map, Map, String, KoreSorts, KoreSort)     [function, total, symbol(substSortsOk)]
  rule substApp(Sy, At, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns)) => substSigOf(Sy, At, hookOf(At, F), {Sy:Map [ F ]}:>SymDecl, Ss)
    requires F in_keys(Sy)
  rule substApp(_, _, _) => false [owise]
  rule substSigOf(Sy, At, H, sym(`kore'SortVars`(V:KoreId, .KoreSortVars), As:KoreSorts, R:KoreSort, _), Ss:KoreSorts)
    => substInst(Sy, At, H, instOf(`kore'SortVars`(V, .KoreSortVars), Ss, .Map), As, R)
  rule substSigOf(_, _, _, _, _) => false [owise]   // another number of sort parameters, or an alias
  rule substInst(Sy, At, H, theta(Th), As:KoreSorts, R:KoreSort) => substSortsOk(Sy, At, H, substSorts(Th, As), substSort(Th, R))
  rule substInst(_, _, _, _, _, _) => false [owise]   // another number of sort arguments (paramCount)
  rule substSortsOk(_, _, H, `kore'Sorts`(T:KoreSort, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts))), R:KoreSort)
    => H ==String "SUBSTITUTION.substOne" andBool T ==K R andBool A ==K kitemSort() andBool B ==K kitemSort()
  rule substSortsOk(Sy, At, H, `kore'Sorts`(T:KoreSort, `kore'Sorts`(M:KoreSort, .KoreSorts)), R:KoreSort)
    => H ==String "SUBSTITUTION.substMany" andBool T ==K R andBool collSortIs(Sy, At, M, collMap)
  rule substSortsOk(_, _, _, _, _) => false [owise]
  // The gate and the value, beside section 16's injections and KEQSLICE's ite.
  rule fnOther(Sy, At, P:KorePattern, B) => fnTerms(Sy, At, iteArgs(P), B)
    requires notBool injApp(Sy, At, P) andBool notBool iteApp(Sy, At, P) andBool substApp(Sy, At, P)
  rule rhsParamGate(Sy, At, P:KorePattern, B) => rhsGates(Sy, At, iteArgs(P), B)
    requires notBool injApp(Sy, At, P) andBool notBool iteApp(Sy, At, P) andBool substApp(Sy, At, P)
  rule evParam(Cx, Sg, Stk, Th, P:KorePattern) => substAt(Cx, Sg, P, evArgs(Cx, Sg, Stk, Th, iteArgs(P)))
    requires notBool injApp(cxSy(Cx), cxAt(Cx), P) andBool notBool iteApp(cxSy(Cx), cxAt(Cx), P) andBool substApp(cxSy(Cx), cxAt(Cx), P)

  // The walk's results, the worse first where two meet (sWorse, as worseEv): an uncovered argument,
  // then a part not read (the lesser ticket), then a capture.
  syntax SRes ::= sOk(KorePattern)   [symbol(sOk)]
                | sOks(KorePatterns) [symbol(sOks)]
                | "sCapture"         [symbol(sCapture)]   // t476 (3): a capture prevented
                | "sUncov"           [symbol(sUncov)]     // t476 (7): an argument the description does not cover
                | sUnread(String)    [symbol(sUnread)]
                | sStop(EvRes)       [symbol(sStop)]      // the map argument's own answer (dec)
  syntax Int ::= sRank(SRes) [function, total, symbol(sRank)]
  rule sRank(sStop(_)) => 4
  rule sRank(sUncov) => 3
  rule sRank(sUnread(_)) => 2
  rule sRank(sCapture) => 1
  rule sRank(_) => 0 [owise]
  syntax SRes ::= sWorse(SRes, SRes) [function, total, symbol(sWorse)]
                | sCons(SRes, SRes)  [function, total, symbol(sCons)]
                | swWrap(KoreSymbolId, KoreSorts, SRes) [function, total, symbol(swWrap)]
  rule sWorse(R1, R2) => R1 requires sRank(R1) >Int sRank(R2)
  rule sWorse(R1, R2) => R2 requires sRank(R1) <Int sRank(R2)
  rule sWorse(sUnread(T1), sUnread(T2)) => sUnread(T1) requires notBool T2 <String T1
  rule sWorse(sUnread(T1), sUnread(T2)) => sUnread(T2) requires T2 <String T1
  rule sWorse(R1, _) => R1 [owise]
  rule sCons(sOk(P:KorePattern), sOks(Ps:KorePatterns)) => sOks(`kore'Patterns`(P, Ps))
  rule sCons(R1, R2) => sWorse(R1, R2) [owise]
  rule swWrap(F:KoreSymbolId, Ss:KoreSorts, sOks(Ps:KorePatterns)) => sOk(`kore'App`(F, Ss, Ps))
  rule swWrap(_, _, R) => R [owise]

  // The application's value, its residual mark read back first (as hookAtBy reads one, section 11).
  syntax EvRes ::= substAt(Ctx, Map, KorePattern, EvArgs)    [function, total, symbol(substAt)]
                 | substBy(KorePattern, Bool, String, SRes) [function, total, symbol(substBy)]
  rule substAt(_, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns), argVals(Vs:KorePatterns)) => vals(ListItem(`kore'App`(F, Ss, Vs)))
    requires pResid(`kore'App`(F, Ss, Vs)) in_keys(Sg)
  rule substAt(Cx, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns), argVals(Vs:KorePatterns))
    => substBy(`kore'App`(F, Ss, Vs), plainHook(Cx, F), hookOf(cxAt(Cx), F), substVal(cxFa(Cx), hookOf(cxAt(Cx), F), Vs))
    requires notBool pResid(`kore'App`(F, Ss, Vs)) in_keys(Sg)
  rule substAt(_, _, _, argNone) => vals(.List)
  rule substAt(_, _, _, argStop(E)) => E
  rule substAt(_, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // substApp admits a declared symbol only
  rule substBy(_, false, H, _) => evStop(unsupported(eqTicket(H)))
  rule substBy(_, true, _, sOk(V:KorePattern)) => vals(ListItem(V))
  rule [t476-capture-unnamed]: substBy(P:KorePattern, true, _, sCapture) => vals(ListItem(P))
  rule [t476-uncovered-rest]: substBy(P:KorePattern, true, _, sUncov) => evNeeds(pResid(P), ListItem(resUnknown))
  rule substBy(_, true, _, sUnread(T)) => evStop(unsupported(T))
  rule substBy(_, true, _, sStop(E)) => E
  rule substBy(_, true, _, sOks(_)) => evStop(unsupported(ticketUnbuilt()))   // the walk of one value gives one

  // The head's one value (section 12's headValueAt, at sort arguments): the application at a prevented
  // capture is one element, read from the same answer the value is (substVal's sCapture), as headGuard
  // reads an H1 hook's unnamed value; elsewhere the written facts' Why stands. Every term the readers
  // meet here is a value the evaluation built, so a symbol a sentence applies (eqTicket) is not met.
  syntax Why ::= substHead(Why, Facts, KoreSymbolId, KorePatterns) [function, total, symbol(substHead)]
  rule headValueAt(Fa, F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts), Ps:KorePatterns) => substHead(oneValueAt(Fa, F, `kore'Sorts`(S, Ss)), Fa, F, Ps)
    requires substApp(cxSyOf(Fa), cxAtOf(Fa), `kore'App`(F, `kore'Sorts`(S, Ss), Ps))
  rule substHead(noWhy, _, _, _) => noWhy
  rule substHead(W, Fa, F:KoreSymbolId, Ps:KorePatterns) => #if substVal(Fa, hookOf(cxAtOf(Fa), F), Ps) ==K sCapture #then noWhy #else W #fi
    requires W =/=K noWhy
  // The pairs of a map value: the standing term of its unit, element and concatenation symbols
  // (section 12), whose keys the evaluation that built it found pairwise two (dec).
  syntax Dec ::= mapPairs(Facts, KorePattern)                [function, total, symbol(mapPairs)]
               | mapPairsBy(Facts, CollRole, KorePatterns)    [function, total, symbol(mapPairsBy)]
               | pairsJoin(Dec, Dec)                          [function, total, symbol(pairsJoin)]
  rule mapPairs(facts(Fu, Di, In, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => mapPairsBy(facts(Fu, Di, In, At, Sy), collRole(collMap, hookOf(At, G)), Ps)
    requires c1Sym(Sy, At, G)
  rule mapPairs(_, _) => decStop(evStop(unsupported(ticketCollArg()))) [owise]
  rule mapPairsBy(_, roleUnit, .KorePatterns) => decItems(.List)
  rule mapPairsBy(_, roleElem, `kore'Patterns`(K:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns))) => decItems(ListItem(pr(K, V)))
  rule mapPairsBy(Fa, roleConcat, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns))) => pairsJoin(mapPairs(Fa, A), mapPairs(Fa, B))
  rule mapPairsBy(_, _, _) => decStop(evStop(unsupported(ticketCollArg()))) [owise]
  rule pairsJoin(decItems(A), decItems(B)) => decItems(A B)
  rule pairsJoin(decStop(E), _) => decStop(E)
  rule pairsJoin(decItems(_), decStop(E)) => decStop(E)
  rule pairsJoin(_, _) => decStop(evStop(unsupported(ticketUnbuilt()))) [owise]   // mapPairs gives no decNone

  syntax SRes ::= substVal(Facts, String, KorePatterns)                    [function, total, symbol(substVal)]
                | substOneBy(Facts, KorePattern, KorePattern, KorePattern) [function, total, symbol(substOneBy)]
                | substKV(Facts, KorePattern, KvOf, KorePattern)          [function, total, symbol(substKV)]
                | substMap(Facts, KorePattern, Dec)                       [function, total, symbol(substMap)]
                | substPairs(Facts, KorePattern, List, Map, SRes)         [function, total, symbol(substPairs)]
                | substPair(Facts, KorePattern, KvOf, KorePattern, List, Map, SRes) [function, total, symbol(substPair)]
  rule substVal(Fa, "SUBSTITUTION.substOne", `kore'Patterns`(T:KorePattern, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns))))
    => substOneBy(Fa, T, A, B)
  rule substVal(Fa, "SUBSTITUTION.substMany", `kore'Patterns`(T:KorePattern, `kore'Patterns`(M:KorePattern, .KorePatterns)))
    => substMap(Fa, T, mapPairs(Fa, M))
  rule substVal(_, _, _) => sUnread(ticketUnbuilt()) [owise]   // substApp admits these two shapes only
  // kk:t476-substitution-capture-aware (6), registry parameter substitution-variable-position, decided
  // default variable-last: B, after the slash, is the KVar replaced, A the KItem put in its place.
  rule [t476-variable-last]: substOneBy(Fa, T, A, B) => substKV(Fa, T, kvarOf(Fa, B), A)
  rule substKV(Fa, T, kvIs(X:KorePattern), V:KorePattern) => sw(Fa, X |-> V, .Set, T)
  rule substKV(_, _, kvNone, _) => sUncov
  rule substKV(_, _, kvBad(Q), _) => sUnread(Q)
  rule substMap(Fa, T, decItems(L)) => substPairs(Fa, T, L, .Map, sOks(.KorePatterns))
  rule substMap(_, _, decStop(E)) => sStop(E)
  rule substMap(_, _, decNone) => sStop(vals(.List))   // the map has no value: evArgs gave it one, so none is reached
  rule substPairs(Fa, T, .List, M, sOks(_)) => sw(Fa, M, .Set, T)
  rule substPairs(_, _, .List, _, R) => R [owise]
  rule substPairs(Fa, T, ListItem(pr(K:KorePattern, V:KorePattern)) L, M, R) => substPair(Fa, T, kvarOf(Fa, K), V, L, M, R)
  rule substPairs(_, _, ListItem(_) _, _, _) => sUnread(ticketUnbuilt()) [owise]   // dec gives a Map's pairs
  rule substPair(Fa, T, kvIs(X:KorePattern), V, L, M, R) => substPairs(Fa, T, L, M [ X <- V ], R)
  rule substPair(Fa, T, kvNone, _, L, M, R) => substPairs(Fa, T, L, M, sWorse(sUncov, R))
  rule substPair(Fa, T, kvBad(Q), _, L, M, R) => substPairs(Fa, T, L, M, sWorse(sUnread(Q), R))

  // Which value is a KVar: kvIs of its \dv in its one spelling, kvNone where apart from every KVar.
  syntax KvOf ::= kvIs(KorePattern) [symbol(kvIs)]
                | "kvNone"          [symbol(kvNone)]
                | kvBad(String)     [symbol(kvBad)]
  syntax Bool ::= kvarSort(Facts, KoreSort)   [function, total, symbol(kvarSort)]
                | kvarInj(Facts, KorePattern) [function, total, symbol(kvarInj)]
  rule kvarSort(Fa, S:KoreSort) => domainSort(cxAtOf(Fa), S, "KVAR.KVar")
  rule kvarInj(Fa, `kore'App`(F:KoreSymbolId, `kore'Sorts`(K:KoreSort, `kore'Sorts`(_:KoreSort, .KoreSorts)), `kore'Patterns`(\dv { K2:KoreSort } ( _:KoreString ), .KorePatterns)))
    => injIs(Fa, F) andBool K ==K K2 andBool kvarSort(Fa, K)
  rule kvarInj(_, _) => false [owise]
  syntax KvOf ::= kvarOf(Facts, KorePattern)                       [function, total, symbol(kvarOf)]
                | kvarOfBy(Facts, Bool, KorePattern)               [function, total, symbol(kvarOfBy)]
                | kvKey(Facts, KoreSort, KoreString)               [function, total, symbol(kvKey)]
                | kvKeyBy(KoreSort, DvLit)                         [function, total, symbol(kvKeyBy)]
                | kvApart(Facts, List, List, KorePattern)          [function, total, symbol(kvApart)]      // the KVar sorts, the injection symbols, the value
                | kvApartAll(Facts, List, KoreSymbolId, KorePattern) [function, total, symbol(kvApartAll)]
                | kvApartBy(Match, Facts, List, KoreSymbolId, KorePattern) [function, total, symbol(kvApartBy)]
  rule kvarOf(Fa, B:KorePattern) => kvarOfBy(Fa, kvarInj(Fa, B), B)
  rule kvarOfBy(Fa, true, `kore'App`(_:KoreSymbolId, `kore'Sorts`(K:KoreSort, _:KoreSorts), `kore'Patterns`(\dv { _:KoreSort } ( L:KoreString ), .KorePatterns))) => kvKey(Fa, K, L)
  rule kvarOfBy(Fa, false, B:KorePattern) => kvApart(Fa, kvarSorts(cxAtOf(Fa), keys_list(cxAtOf(Fa))), injSyms(cxAtOf(Fa), keys_list(cxSyOf(Fa))), B)
  rule kvarOfBy(_, _, _) => kvBad(ticketUnbuilt()) [owise]   // kvarInj gives true at that shape only
  rule kvKey(Fa, K:KoreSort, L:KoreString) => kvKeyBy(K, litOf(cxAtOf(Fa), K, L))
  rule kvKeyBy(K:KoreSort, dvLitTok(true, _, T)) => kvIs(strDv(K, T))
  rule kvKeyBy(_, _) => kvBad(ticketSubstUnread()) [owise]
  rule kvApart(_, .List, _, _) => kvBad(ticketSubstUnread())   // the text declares no KVar sort
  rule kvApart(Fa, ListItem(K:KoreSort) Ks, ListItem(F:KoreSymbolId), B:KorePattern) => kvApartAll(Fa, ListItem(K) Ks, F, B)
  rule kvApart(_, _, _, _) => kvBad(ticketSubstUnread()) [owise]   // not exactly one injection symbol
  rule kvApartAll(_, .List, _, _) => kvNone
  rule kvApartAll(Fa, ListItem(K:KoreSort) Ks, F:KoreSymbolId, B:KorePattern)
    => kvApartBy(match(Fa, `kore'App`(F, `kore'Sorts`(K, `kore'Sorts`(kitemSort(), .KoreSorts)), `kore'Patterns`(`kore'ElemVar`(#token("VarKVar", "KoreId"), K), .KorePatterns)), B), Fa, Ks, F, B)
  rule kvApartAll(_, ListItem(_) _, _, _) => kvBad(ticketUnbuilt()) [owise]   // kvarSorts gives sorts
  rule kvApartBy(apart, Fa, Ks, F:KoreSymbolId, B:KorePattern) => kvApartAll(Fa, Ks, F, B)
  rule kvApartBy(_, _, _, _, _) => kvBad(ticketSubstUnread()) [owise]   // matched (a KVar not written as a token) or undecided
  syntax List ::= kvarSorts(Map, List) [function, total, symbol(kvarSorts)]
  rule kvarSorts(_, .List) => .List
  rule kvarSorts(At, ListItem(N:KoreId) L) => ListItem(`kore'Sort'App`(N, .KoreSorts)) kvarSorts(At, L)
    requires domainSort(At, `kore'Sort'App`(N, .KoreSorts), "KVAR.KVar")
  rule kvarSorts(At, ListItem(_) L) => kvarSorts(At, L) [owise]

  // The walk: facts, each key's value, the KVars bound where the walk stands, a value.
  syntax SKind ::= "skInjVar" [symbol(skInjVar)]   // inj{K, S}(\dv{K}(L)), K a KVar sort
                 | "skInj"    [symbol(skInj)]      // another injection
                 | "skCtor"   [symbol(skCtor)]
                 | "skBinder" [symbol(skBinder)]   // a constructor declared with binder{}()
                 | "skOther"  [symbol(skOther)]
  syntax SKind ::= skindOf(Facts, KorePattern) [function, total, symbol(skindOf)]
  rule skindOf(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns))
    => #if injApp(cxSyOf(Fa), cxAtOf(Fa), `kore'App`(F, Ss, Ps))
       #then #if kvarInj(Fa, `kore'App`(F, Ss, Ps)) #then skInjVar #else skInj #fi
       #else #if Ss ==K .KoreSorts andBool ctorSym(cxSyOf(Fa), cxAtOf(Fa), F)
             #then #if symHasNamed(cxAtOf(Fa), F, #token("binder", "KoreId")) #then skBinder #else skCtor #fi
             #else skOther #fi #fi
  rule skindOf(_, _) => skOther [owise]
  syntax SRes ::= sw(Facts, Map, Set, KorePattern)                          [function, total, symbol(sw)]
                | swAll(Facts, Map, Set, KorePatterns)                      [function, total, symbol(swAll)]
                | swHead(Facts, Map, Set, SKind, KorePattern)               [function, total, symbol(swHead)]
                | swVar(Facts, Map, Set, KoreSort, KvOf, KorePattern)       [function, total, symbol(swVar)]
                | swPut(Facts, Set, KoreSort, KorePattern)                  [function, total, symbol(swPut)]
                | swCap(FvRes, Set, SRes)                                   [function, total, symbol(swCap)]
                | swBind(Facts, Map, Set, KoreSymbolId, KorePattern, KvOf, KorePattern) [function, total, symbol(swBind)]
                | place(Facts, KoreSort, KorePattern)                       [function, total, symbol(place)]
                | placeBy(Facts, KoreSymbolId, KoreSort, KoreSort, KorePattern) [function, total, symbol(placeBy)]
  rule sw(Fa, M, Bd, \dv { S:KoreSort } ( L:KoreString ))
    => #if kvarSort(Fa, S) #then swVar(Fa, M, Bd, S, kvKey(Fa, S, L), \dv { S } ( L )) #else sOk(\dv { S } ( L )) #fi
  rule sw(Fa, M, Bd, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => swHead(Fa, M, Bd, skindOf(Fa, `kore'App`(F, Ss, Ps)), `kore'App`(F, Ss, Ps))
  rule sw(_, _, _, _) => sUnread(ticketSubstUnread()) [owise]
  rule swAll(_, _, _, .KorePatterns) => sOks(.KorePatterns)
  rule swAll(Fa, M, Bd, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => sCons(sw(Fa, M, Bd, P), swAll(Fa, M, Bd, Ps))
  rule swHead(Fa, M, Bd, skInjVar, `kore'App`(F:KoreSymbolId, `kore'Sorts`(K:KoreSort, `kore'Sorts`(S:KoreSort, .KoreSorts)), `kore'Patterns`(\dv { K2:KoreSort } ( L:KoreString ), .KorePatterns)))
    => swVar(Fa, M, Bd, S, kvKey(Fa, K, L), `kore'App`(F, `kore'Sorts`(K, `kore'Sorts`(S, .KoreSorts)), `kore'Patterns`(\dv { K2 } ( L ), .KorePatterns)))
  rule swHead(Fa, M, Bd, skInj, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(P:KorePattern, .KorePatterns)))
    => swWrap(F, Ss, sCons(sw(Fa, M, Bd, P), sOks(.KorePatterns)))
  rule swHead(Fa, M, Bd, skCtor, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => swWrap(F, Ss, swAll(Fa, M, Bd, Ps))
  rule swHead(Fa, M, Bd, skBinder, `kore'App`(F:KoreSymbolId, _:KoreSorts, `kore'Patterns`(\dv { K:KoreSort } ( L:KoreString ), `kore'Patterns`(Bo:KorePattern, .KorePatterns))))
    => swBind(Fa, M, Bd, F, \dv { K } ( L ), #if kvarSort(Fa, K) #then kvKey(Fa, K, L) #else kvBad(ticketSubstUnread()) #fi, Bo)
  rule swHead(_, _, _, _, _) => sUnread(ticketSubstUnread()) [owise]   // skOther; a binder of other than two arguments or with no \dv first
  // An occurrence of the KVar X at the sort S: replaced where X is a key, else kept.
  rule swVar(Fa, M, Bd, S:KoreSort, kvIs(X:KorePattern), _) => swPut(Fa, Bd, S, {M [ X ]}:>KorePattern) requires X in_keys(M)
  rule swVar(_, M, _, _, kvIs(X:KorePattern), O:KorePattern) => sOk(O) requires notBool X in_keys(M)
  rule swVar(_, _, _, _, kvBad(T), _) => sUnread(T)
  rule swVar(_, _, _, _, kvNone, _) => sUnread(ticketUnbuilt())   // kvKey gives no kvNone
  rule swPut(Fa, Bd, S:KoreSort, V:KorePattern) => swCap(fvOf(Fa, V), Bd, place(Fa, S, V))
  rule swCap(fvs(Fs), Bd, R) => R requires intersectSet(Fs, Bd) ==K .Set
  rule [t476-capture-prevented]: swCap(fvs(Fs), Bd, R) => sWorse(sCapture, R) requires intersectSet(Fs, Bd) =/=K .Set
  rule swCap(fvBad(T), _, R) => sWorse(sUnread(T), R)
  rule place(_, S:KoreSort, V:KorePattern) => sOk(V) requires S ==K kitemSort()
  rule place(Fa, S:KoreSort, `kore'App`(F:KoreSymbolId, `kore'Sorts`(Q:KoreSort, `kore'Sorts`(_:KoreSort, .KoreSorts)), `kore'Patterns`(W:KorePattern, .KorePatterns)))
    => placeBy(Fa, F, Q, S, W)
    requires S =/=K kitemSort() andBool injIs(Fa, F)
  rule place(_, _, _) => sUncov [owise]   // a KItem that is no injection, put at a sort below KItem
  rule placeBy(_, _, Q:KoreSort, S:KoreSort, W:KorePattern) => sOk(W) requires Q ==K S
  rule placeBy(facts(Fu, _, _, _, _), F:KoreSymbolId, Q:KoreSort, S:KoreSort, W:KorePattern)
    => sOk(`kore'App`(F, `kore'Sorts`(Q, `kore'Sorts`(S, .KoreSorts)), `kore'Patterns`(W, .KorePatterns)))
    requires Q =/=K S andBool subBelow(Q, S) in Fu
  rule placeBy(_, _, _, _, _) => sUncov [owise]   // Q not below S: the ill-sorted replacement of t476 (7)
  // kk:t476 (2): in a binder's bound term its KVar's occurrences are bound, so that KVar is no key there.
  rule [t476-bound-stays]: swBind(Fa, M, Bd, F:KoreSymbolId, Z:KorePattern, kvIs(X:KorePattern), Bo:KorePattern)
    => swWrap(F, .KoreSorts, sCons(sOk(Z), sCons(sw(Fa, removeAll(M, SetItem(X)), Bd |Set SetItem(X), Bo), sOks(.KorePatterns))))
  rule swBind(_, _, _, _, _, kvBad(T), _) => sUnread(T)
  rule swBind(_, _, _, _, _, kvNone, _) => sUnread(ticketUnbuilt())   // kvKey gives no kvNone

  // The free KVars of a value (fvOf): its occurrences of KVars not bound by a binder above them.
  syntax FvRes ::= fvs(Set)       [symbol(fvs)]
                 | fvBad(String)  [symbol(fvBad)]
  syntax FvRes ::= fvOf(Facts, KorePattern)          [function, total, symbol(fvOf)]
                 | fvHead(Facts, SKind, KorePattern) [function, total, symbol(fvHead)]
                 | fvAll(Facts, KorePatterns)        [function, total, symbol(fvAll)]
                 | fvUnion(FvRes, FvRes)             [function, total, symbol(fvUnion)]
                 | fvKey(KvOf)                       [function, total, symbol(fvKey)]
                 | fvBind(KvOf, FvRes)               [function, total, symbol(fvBind)]
  rule fvOf(Fa, \dv { S:KoreSort } ( L:KoreString )) => #if kvarSort(Fa, S) #then fvKey(kvKey(Fa, S, L)) #else fvs(.Set) #fi
  rule fvOf(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => fvHead(Fa, skindOf(Fa, `kore'App`(F, Ss, Ps)), `kore'App`(F, Ss, Ps))
  rule fvOf(_, _) => fvBad(ticketSubstUnread()) [owise]
  rule fvHead(Fa, skInjVar, `kore'App`(_:KoreSymbolId, `kore'Sorts`(K:KoreSort, _:KoreSorts), `kore'Patterns`(\dv { _:KoreSort } ( L:KoreString ), .KorePatterns))) => fvKey(kvKey(Fa, K, L))
  rule fvHead(Fa, skInj, `kore'App`(_:KoreSymbolId, _:KoreSorts, `kore'Patterns`(P:KorePattern, .KorePatterns))) => fvOf(Fa, P)
  rule fvHead(Fa, skCtor, `kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => fvAll(Fa, Ps)
  rule fvHead(Fa, skBinder, `kore'App`(_:KoreSymbolId, _:KoreSorts, `kore'Patterns`(\dv { K:KoreSort } ( L:KoreString ), `kore'Patterns`(Bo:KorePattern, .KorePatterns))))
    => fvBind(#if kvarSort(Fa, K) #then kvKey(Fa, K, L) #else kvBad(ticketSubstUnread()) #fi, fvOf(Fa, Bo))
  rule fvHead(_, _, _) => fvBad(ticketSubstUnread()) [owise]
  rule fvAll(_, .KorePatterns) => fvs(.Set)
  rule fvAll(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => fvUnion(fvOf(Fa, P), fvAll(Fa, Ps))
  rule fvUnion(fvs(A), fvs(B)) => fvs(A |Set B)
  rule fvUnion(fvBad(T), _) => fvBad(T)
  rule fvUnion(fvs(_), fvBad(T)) => fvBad(T)
  rule fvKey(kvIs(X:KorePattern)) => fvs(SetItem(X))
  rule fvKey(_) => fvBad(ticketSubstUnread()) [owise]
  rule fvBind(kvIs(X:KorePattern), fvs(A)) => fvs(A -Set SetItem(X))
  rule fvBind(_, fvBad(T)) => fvBad(T)
  rule fvBind(_, _) => fvBad(ticketSubstUnread()) [owise]

  // ================================================================ 17. the unit law's symbols
  //
  // Section 3's no model under the unit law (unitClash) asks, at a unit-law symbol c with unit e,
  // apartValued(.., Ds) and twoApartValued(.., Ds, All) over the symbols of the text. Every
  // disjunct of both conjoins sameResult(Sy, D, E) for the symbol D it reads, so a symbol of
  // another result sort than e's adds false to the disjunction, and both functions have the same
  // value on the symbols of e's result sort as on all symbols. unitOfSort(Sy, E, keys_list(Sy)) is
  // that list, in keys_list's order. Over all symbols twoApartValued read apartValued's walk of
  // all symbols at each symbol, every operand of andBool and orBool evaluated, so each symbol's
  // valuedAt and apartWhy were computed once per symbol: a number of applications quadratic in a
  // text's symbols (a kompiled text's prelude, 94 symbols at k-c58-final, three unit-law symbols:
  // about 4.4 million applications of section 3's facts before any step). Over the list the walk
  // is quadratic only in the symbols of e's result sort. The filter is a rule condition, so a
  // symbol of another sort reaches no valuedAt, and the skip rule is [owise], so the condition is
  // decided once per symbol.
  syntax List ::= unitOfSort(Map, KoreSymbolId, List) [function, total, symbol(unitOfSort)]   // symbols, e, keys
  rule unitOfSort(_, _, .List) => .List
  rule unitOfSort(Sy, E:KoreSymbolId, ListItem(D:KoreSymbolId) L) => ListItem(D) unitOfSort(Sy, E, L)
    requires sameResult(Sy, D, E)
  rule unitOfSort(Sy, E:KoreSymbolId, ListItem(_) L) => unitOfSort(Sy, E, L) [owise]

  // ---------------------------------------------------------------- TOKENSLICE: hookless tokens and the token hooks
  //
  // native/HOOK-PLAN.md section 6.1 (b), the rows STRING.token2string and STRING.string2token, and
  // the token sorts with no hook (kk:t19-token-sort-pred, kk:t440-hookless-token-dv). Increment 1.
  //
  // The sort. A sort declared with the attribute hasDomainValues{}() and with no hook{}(), with no
  // sort parameter, whichever keyword declares it (tokenSort), is the written form of a token sort
  // with no hook: the token attribute tells the KORE generator that the sort is inhabited by domain
  // values (user_manual.md:610-611), and every reading of t440 is keyed on that attribute alone, the
  // written text holding no regular expression and no token production (t440 [ruling.kore] (3)). A
  // sort that carries hook{}() is outside it under every reading: its domain values are t405 D's.
  //
  // The value. A token of such a sort is given by its sort and its text (t19 (4)), and it is written
  // as a domain value of its sort whose string literal holds the text (t19 [ruling]; user_manual.md:
  // 2925). KORE decodes the literal's escapes, so every reading speaks of a \dv by its decoded string
  // (t440 (1)): the text is decoded by STRSLICE's decodeLit, and a value is written by strDv in the
  // one spelling the canonical form of a pattern gives, as a String's is (HOOK-PLAN 6.1 (c)). Two \dv
  // of one sort and one decoded string are one pattern under every reading (t440 (1), second bullet).
  //
  // What such a \dv denotes is t440's open point. The registry decides it (kcore/open-points.toml,
  // parameter hookless-token-literal), default distinct-elements: each \dv of the sort is one
  // element, at every string literal (t440 (4) (b)), and two of different decoded strings are
  // different elements ((4) (a)). The choice rule t440-distinct-elements states the two facts as
  // tokLit's two flags, the one-element fact first, the apart fact second. The alternatives, each a
  // -taken mutation of those flags (MUTATIONS.toml): unconstrained (neither fact), distinct-texts
  // (the apart fact alone) and every-string-one-element (the one-element fact alone). A fact a
  // reading does not state is the missing fact's answer, KK-WAVE0-L3-UNSTATED ("The step",
  // Matching): the one-element fact at litWhy, as at any \dv with no literal; the apart fact at
  // tokMatch, as at two constants no sentence sets apart (c85-kplain-apart-unstated). Under a reading
  // with the apart fact, two \dv of different decoded strings share no element, so a match of one
  // against the other fails whether or not either denotes an element (t440 (4): (a) alone states
  // nothing at a \dv that denotes none, and its conjunction is empty there).
  //
  // The token hooks. t405 (A) gives STRING.token2string and STRING.string2token at any token sort,
  // which the manual names (user_manual.md:620-631; t405 reason (1)): token2string converts a token
  // to a String holding its text (Id2String, "a String containing its name", domains.md:2274), and
  // string2token a String to the token of the sort with that text, with no parsing or validation
  // (user_manual.md:634-635; domains.md:2275), so at every string (t443 (3)). Both are total
  // (domains.md:2295-2296). Their signature is read as t405 (2)'s test reads any hook's
  // (sigPasses), each argument and result sort by its domain, the token side being a token sort
  // with no hook (tokenDomain in place of a sort hook, sigSort): at a sort with a hook two texts can
  // write one element (Int's 7 and 07), and a token's text is not a function of its element there
  // (t19 (6), second bullet), so this increment reads the token hooks at hookless sorts alone. The
  // token of a text is written as the \dv of that text, which denotes it where the one-element fact
  // holds; under a reading without that fact a \dv argument has no literal (litArg) and the hook
  // answers its literal ticket. Which texts a K sort has tokens of beyond those its productions parse
  // is t443's point, of K's #token term; it adds no sentence to a written KORE text (t443 (6)).
  syntax Bool ::= tokenSort(Map, KoreSort)          [function, total, symbol(tokenSort)]
                | tokAttrs(List, Bool, Bool)        [function, total, symbol(tokAttrs)]   // the attributes, hasDomainValues seen, a hook seen
                | sigSort(Map, KoreSort, String)    [function, total, symbol(sigSort)]    // a signature's sort at its row's domain
  rule tokenSort(At, `kore'Sort'App`(N:KoreId, .KoreSorts)) => tokAttrs({At:Map [ N ]}:>List, false, false) requires N in_keys(At)
  rule tokenSort(_, _) => false [owise]
  rule tokAttrs(.List, D, H) => D andBool notBool H
  rule tokAttrs(ListItem(A:KoreApp) L, D, H)
    => tokAttrs(L, D orBool attrNamed(A, #token("hasDomainValues", "KoreId")), H orBool attrNamed(A, #token("hook", "KoreId")))
  rule tokAttrs(ListItem(_) L, D, H) => tokAttrs(L, D, H) [owise]
  // The token side of a token hook's row: no sort hook names it, so the row names it by this string,
  // which sigSort alone reads and domainSort never sees.
  syntax String ::= tokenDomain() [function, total, symbol(tokenDomain)]
  rule tokenDomain() => "hasDomainValues"
  rule sigSort(At, S:KoreSort, D) => tokenSort(At, S) requires D ==String tokenDomain()
  rule sigSort(At, S:KoreSort, D) => domainSort(At, S, D) requires D =/=String tokenDomain()

  // The \dv read (dvRead, litOf: these are tried before H1's rules, as STRSLICE's are).
  syntax DvLit ::= dvLitTok(Bool, Bool, String)  [symbol(dvLitTok)]                     // one element stated, apart stated, the decoded text
                 | tokLit(Bool, Bool, DecLit)    [function, total, symbol(tokLit)]
  rule dvRead(At, S:KoreSort) => true requires tokenSort(At, S) [priority(40)]
  // kk:t440-hookless-token-dv, parameter hookless-token-literal, decided default distinct-elements.
  // A token sort carries no hook (tokenSort), so it is never STRING.String's sort; the second
  // conjunct states that, making this equation and STRSLICE's litOf apart by a complementary literal.
  rule [t440-distinct-elements]: litOf(At, S:KoreSort, L:KoreString) => tokLit(true, true, decodeLit(unquote(kstring(L))))
    requires tokenSort(At, S) andBool notBool domainSort(At, S, "STRING.String") [priority(40)]
  rule tokLit(O, A, decOk(T)) => dvLitTok(O, A, T)
  rule tokLit(_, _, decBad) => dvLitEsc   // reached by no lexed text, as at strLit
  rule litWhy(dvLitTok(true, _, _)) => noWhy
  rule litWhy(dvLitTok(false, _, _)) => why(unsupported(ticketUnstated()))
  rule dvValue(dvLitTok(true, _, T), S:KoreSort, _) => vals(ListItem(strDv(S, T)))
  // Two \dv of one token sort matched, of different written texts (dvMatch): one decoded string is
  // one pattern; two are apart where the apart fact is stated, else the fact is missing.
  syntax Match ::= tokMatch(Bool, Bool) [function, total, symbol(tokMatch)]   // one decoded string, apart stated by both
  rule dvMatchBy(false, dvLitTok(_, A1, T1), dvLitTok(_, A2, T2)) => tokMatch(T1 ==String T2, A1 andBool A2) [priority(40)]
  rule tokMatch(true, _) => matched(.Map)
  rule tokMatch(false, true) => apart
  rule tokMatch(false, false) => undecided(unsupported(ticketUnstated()))

  // The token hooks (hookSig, hookValue, encodeH): a token's value is its text (hTok).
  syntax HVal ::= hTok(String) [symbol(hTok)]
  rule litArg(dvLitTok(true, _, T), hargs(L)) => hargs(ListItem(hTok(T)) L)
  rule hookSig("STRING.token2string") => hsig(ListItem(tokenDomain()), "STRING.String")
  rule hookSig("STRING.string2token") => hsig(ListItem("STRING.String"), tokenDomain())
  rule hookValue("STRING.token2string", ListItem(hTok(T))) => hStr(T)
  rule hookValue("STRING.string2token", ListItem(hStr(T))) => hTok(T)
  rule encodeH(R:KoreSort, hTok(T)) => vals(ListItem(strDv(R, T)))

  // ================================================================ 18. the subsort relation closed; an injection apart from a constructor
  //
  // The relation. The subsort relation of a text is the set of pairs (A, B) for which some axiom of
  // the text carries the attribute subsort{A, B}(), closed under transitivity
  // (kk:t399-inj-coherence-convention [ruling] (3) and [ruling.kore] (4); kk:t401-inj-ctor-distinct
  // [ruling.kore] (4): "the written subsort axioms (the sentences with attribute subsort{S', S}()),
  // closed under transitivity"). Its key is the attribute, an attribute of a sentence the written
  // text carries, read here from every axiom of $MODULE's scope, stated or rewrite (subPairs). The
  // closure is computed once, with the context (convCtx, from groundChecked): the written pairs
  // give each sort the List of its written supersorts (supersOf), and each sort's cone above it is
  // walked once with a Set of the sorts seen (coneFrom, as section 15's reach walks aliases), so the
  // cost is the written pairs times the cones, not a fact per pair of pairs. Each pair A < B of the
  // closure is held as the item subBelow(A, B) of the facts' first Set, which rules read by `in`
  // only (no rule matches a Set pattern, FLOW.toml [spec]). A cycle of written pairs puts each of
  // its sorts below itself, which is what transitivity gives.
  //   Section 16's facts at sort arguments (one value, one way, the match and the value of an
  //   injection) read the written one-value sentence of the instance (injAt) and, since COREB, the
  //   conventions along this closure (injRelAt, injValAt; items oneInj and injValued, injItems).
  //
  // kk:t401-inj-ctor-distinct (1), read by the scope test of its [ruling.kore] (4) and stated as
  // the sentence of its (6), axiom{} \not{S}(\and{S}(c(X1, ..., Xn), inj{S',S}(Y0:S'))): at a
  // symbol c and a pair S' < S where
  //   - the closed relation gives S' < S and does not give S below or equal to S' (S' and S
  //     different, and no subBelow(S, S'));
  //   - c is declared by a symbol sentence, not a hooked-symbol sentence, with result sort S, and S
  //     is not SortK{} (t401Decl; c is also read with no sort parameter, its result then a sort
  //     and not a sort variable, so that it is S itself);
  //   - c's attributes hold none of function{}(), sortInjection{}(), anywhere{}(), macro{}(),
  //     macro-rec{}(), alias{}(), alias-rec{}() (ctorExcluded, kk:t400-ctor-functional's list,
  //     section 3), idem{}() and unit{}() (by name: kompile writes unit{}(e{}()), t401
  //     [ruling.kore] (5));
  //   - c is the argument c{}() of no symbol-overload{}() attribute of an axiom of the scope; the
  //     attribute's arguments are read and nothing else of the axiom (t401 [ruling.kore] (4)).
  // There no element is both among c(x) and inj{S',S}(v): the two heads are apart (apartAt, rule
  // t401-inj-ctor-apart), in either order of left side and term. The test reads the absence of
  // function{}() and not the presence of constructor{}(), so a symbol with assoc or comm stays in
  // scope (t401 [ruling.kore] (5)). Every other pair of heads asks apartWhy as before, so outside
  // the scope an injection against a symbol keeps KK-WAVE0-L3-UNSTATED where no sentence states the
  // fact. kk:t401-inj-ctor-distinct (2), two injections into one sort, is read in section 16's
  // match (rule t401-inj-inj-apart, since COREB), by this closure and the commonBelow items below.
  syntax SubPair ::= subPair(KoreSort, KoreSort)   [symbol(subPair)]     // a written pair A < B
  syntax SubItem ::= subBelow(KoreSort, KoreSort)  [symbol(subBelow)]    // A < B in the closed relation
                   | overloadNamed(KoreSymbolId)   [symbol(overloadNamed)]
  syntax Ctx   ::= convCtx(Ctx, List)              [function, total, symbol(convCtx)]     // the axioms of the scope, Held items
  syntax Facts ::= convFacts(Facts, List)          [function, total, symbol(convFacts)]
  rule convCtx(ectx(Fa, E, Q, U), Hs) => ectx(convFacts(Fa, Hs), E, Q, U)
  rule convFacts(facts(Fu, Di, In, At, Sy), Hs)
    => convWith(facts(Fu, Di, In, At, Sy), subPairs(Hs), overloadsOf(Hs))
  // The written pairs Ps, their closure, and section 16's items read along it (injItems): the
  // text's one injection, and the pairs where it gives each element one element.
  syntax Facts ::= convWith(Facts, List, Set) [function, total, symbol(convWith)]
  rule convWith(facts(Fu, Di, In, At, Sy), Ps, Ov)
    => facts(Fu |Set subClosure(supersOf(Ps, .Map)) |Set Ov |Set injItems(Sy, At, injSyms(At, keys_list(Sy)), Fu, Ps)
             |Set meetItems(supersOf(Ps, .Map)) |Set belowItems(Ps), Di, In, At, Sy)

  // The sorts with a sort below them in the closed relation (section 12b's named injections, lane
  // KDCOLL4): each sort B of a written pair (A, B). A chain X < .. < B of the closure ends in a
  // written pair (Y, B), so these are all of them.
  syntax SubItem ::= sortHasBelow(KoreSort) [symbol(sortHasBelow)]
  syntax Set ::= belowItems(List) [function, total, symbol(belowItems)]
  rule belowItems(.List) => .Set
  rule belowItems(ListItem(subPair(_:KoreSort, B:KoreSort)) L) => SetItem(sortHasBelow(B)) |Set belowItems(L)
  rule belowItems(ListItem(_) L) => belowItems(L) [owise]

  // Two sorts with a sort at or below both in the closed relation (kk:t401-inj-ctor-distinct
  // [ruling.kore] (6)'s guard on (2)): for each sort X with a written supersort, every two sorts of X
  // and its cone (coneList, every sort reached from X upward) are commonBelow, X among them. A sort
  // with no written supersort is below no other, so it meets another only as itself.
  syntax SubItem ::= commonBelow(KoreSort, KoreSort) [symbol(commonBelow)]
  syntax Set  ::= meetItems(Map)                  [function, total, symbol(meetItems)]
                | meetsAt(Map, List)              [function, total, symbol(meetsAt)]
                | meetPairs(List, List)           [function, total, symbol(meetPairs)]
                | meetOne(KoreSort, List)         [function, total, symbol(meetOne)]
  syntax List ::= coneList(Map, List, Set)        [function, total, symbol(coneList)]   // .., to visit, seen
  rule meetItems(M) => meetsAt(M, keys_list(M))
  rule meetsAt(_, .List) => .Set
  rule meetsAt(M, ListItem(X:KoreSort) L)
    => meetPairs(ListItem(X) coneList(M, supersAt(M, X), SetItem(X)), ListItem(X) coneList(M, supersAt(M, X), SetItem(X))) |Set meetsAt(M, L)
  rule meetsAt(M, ListItem(_) L) => meetsAt(M, L) [owise]
  rule coneList(_, .List, _) => .List
  rule coneList(M, ListItem(B:KoreSort) Ws, Sn) => coneList(M, Ws, Sn) requires B in Sn
  rule coneList(M, ListItem(B:KoreSort) Ws, Sn) => ListItem(B) coneList(M, Ws supersAt(M, B), Sn SetItem(B))
    requires notBool B in Sn
  rule coneList(M, ListItem(_) Ws, Sn) => coneList(M, Ws, Sn) [owise]
  rule meetPairs(.List, _) => .Set
  rule meetPairs(ListItem(B:KoreSort) L, All) => meetOne(B, All) |Set meetPairs(L, All)
  rule meetPairs(ListItem(_) L, All) => meetPairs(L, All) [owise]
  rule meetOne(_, .List) => .Set
  rule meetOne(B:KoreSort, ListItem(C:KoreSort) L) => SetItem(commonBelow(B, C)) |Set meetOne(B, L)
  rule meetOne(B:KoreSort, ListItem(_) L) => meetOne(B, L) [owise]

  // The written pairs: each attribute subsort{A, B}() of an axiom.
  syntax List ::= subPairs(List)    [function, total, symbol(subPairs)]
                | subPairsIn(List)  [function, total, symbol(subPairsIn)]   // an axiom's attributes
                | heldAttrs(Held)   [function, total, symbol(heldAttrs)]
  rule heldAttrs(stated(_, _, As)) => As
  rule heldAttrs(heldRule(_, _, _, _, As)) => As
  rule subPairs(.List) => .List
  rule subPairs(ListItem(H:Held) L) => subPairsIn(heldAttrs(H)) subPairs(L)
  rule subPairs(ListItem(_) L) => subPairs(L) [owise]
  rule subPairsIn(.List) => .List
  rule subPairsIn(ListItem(`kore'App`(N:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)), .KorePatterns)) L)
    => ListItem(subPair(A, B)) subPairsIn(L)
    requires N ==K #token("subsort", "KoreId")
  rule subPairsIn(ListItem(_) L) => subPairsIn(L) [owise]

  // Each sort's written supersorts; then each sort's cone, every sort reached from it upward.
  syntax Map  ::= supersOf(List, Map)      [function, total, symbol(supersOf)]
  syntax List ::= supersAt(Map, KoreSort)  [function, total, symbol(supersAt)]
  syntax Set  ::= subClosure(Map)                          [function, total, symbol(subClosure)]
                | subCones(Map, List)                      [function, total, symbol(subCones)]   // .., the sorts with a written supersort
                | coneFrom(Map, KoreSort, List, Set)       [function, total, symbol(coneFrom)]   // .., the sort, to visit, seen
  rule supersOf(.List, M) => M
  rule supersOf(ListItem(subPair(A:KoreSort, B:KoreSort)) L, M) => supersOf(L, M:Map [ A <- ListItem(B) supersAt(M, A) ])
  rule supersOf(ListItem(_) L, M) => supersOf(L, M) [owise]
  rule supersAt(M, A:KoreSort) => {M:Map [ A ]}:>List requires A in_keys(M)
  rule supersAt(M, A:KoreSort) => .List requires notBool A in_keys(M)
  rule subClosure(M) => subCones(M, keys_list(M))
  rule subCones(_, .List) => .Set
  rule subCones(M, ListItem(A:KoreSort) L) => coneFrom(M, A, supersAt(M, A), .Set) |Set subCones(M, L)
  rule subCones(M, ListItem(_) L) => subCones(M, L) [owise]
  rule coneFrom(_, _, .List, _) => .Set
  rule coneFrom(M, A:KoreSort, ListItem(B:KoreSort) Ws, Sn) => coneFrom(M, A, Ws, Sn) requires B in Sn
  rule coneFrom(M, A:KoreSort, ListItem(B:KoreSort) Ws, Sn)
    => SetItem(subBelow(A, B)) |Set coneFrom(M, A, Ws supersAt(M, B), Sn SetItem(B))
    requires notBool B in Sn
  rule coneFrom(M, A:KoreSort, ListItem(_) Ws, Sn) => coneFrom(M, A, Ws, Sn) [owise]

  // The symbols an overload attribute names: each argument c{}() of a symbol-overload{}()
  // attribute of an axiom.
  syntax Set ::= overloadsOf(List)            [function, total, symbol(overloadsOf)]
               | overloadsIn(List)            [function, total, symbol(overloadsIn)]
               | overloadArgs(KorePatterns)   [function, total, symbol(overloadArgs)]
  rule overloadsOf(.List) => .Set
  rule overloadsOf(ListItem(H:Held) L) => overloadsIn(heldAttrs(H)) |Set overloadsOf(L)
  rule overloadsOf(ListItem(_) L) => overloadsOf(L) [owise]
  rule overloadsIn(.List) => .Set
  rule overloadsIn(ListItem(`kore'App`(N:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) L) => overloadArgs(Ps) |Set overloadsIn(L)
    requires N ==K #token("symbol-overload", "KoreId")
  rule overloadsIn(ListItem(_) L) => overloadsIn(L) [owise]
  rule overloadArgs(.KorePatterns) => .Set
  rule overloadArgs(`kore'Patterns`(`kore'App`(C:KoreSymbolId, .KoreSorts, .KorePatterns), Ps:KorePatterns)) => SetItem(overloadNamed(C)) |Set overloadArgs(Ps)
  rule overloadArgs(`kore'Patterns`(_:KorePattern, Ps:KorePatterns)) => overloadArgs(Ps) [owise]

  // Two heads at one place of a match, each at its sort arguments: an injection at S', S against a
  // symbol t401's scope test selects at S' < S, either way round, is apart (t401 (1)); any other
  // pair asks apartWhy. Two rules, one the negation of the other's guard.
  syntax Why  ::= apartAt(Facts, KoreSymbolId, KoreSorts, KoreSymbolId, KoreSorts) [function, total, symbol(apartAt)]
  syntax Bool ::= injCtorApart(Facts, KoreSymbolId, KoreSorts, KoreSymbolId, KoreSorts) [function, total, symbol(injCtorApart)]
                | t401Selected(Map, Map, Set, KoreSymbolId, KoreSort) [function, total, symbol(t401Selected)]   // symbols, attributes, facts, c, S
                | t401Decl(SymDecl, KoreSort)                         [function, total, symbol(t401Decl)]
                | t401Excluded(Map, Set, KoreSymbolId)                [function, total, symbol(t401Excluded)]
  rule [t401-inj-ctor-apart]: apartAt(Fa, F:KoreSymbolId, Fs:KoreSorts, G:KoreSymbolId, Gs:KoreSorts) => noWhy
    requires injCtorApart(Fa, F, Fs, G, Gs) orBool injCtorApart(Fa, G, Gs, F, Fs)
  rule apartAt(Fa, F:KoreSymbolId, Fs:KoreSorts, G:KoreSymbolId, Gs:KoreSorts) => apartWhy(Fa, F, G)
    requires notBool (injCtorApart(Fa, F, Fs, G, Gs) orBool injCtorApart(Fa, G, Gs, F, Fs))
  // I an injection at S', S; C at no sort argument.
  rule injCtorApart(facts(Fu, _, _, At, Sy), I:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(S:KoreSort, .KoreSorts)), C:KoreSymbolId, .KoreSorts)
    => injSym(Sy, At, I) andBool subBelow(A, S) in Fu andBool notBool (S ==K A orBool subBelow(S, A) in Fu)
       andBool t401Selected(Sy, At, Fu, C, S)
  rule injCtorApart(_, _, _, _, _) => false [owise]
  rule t401Selected(Sy, At, Fu, C:KoreSymbolId, S:KoreSort) => t401Decl({Sy:Map [ C ]}:>SymDecl, S) andBool notBool t401Excluded(At, Fu, C)
    requires C in_keys(Sy)
  rule t401Selected(Sy, _, _, C:KoreSymbolId, _) => false requires notBool C in_keys(Sy)
  rule t401Decl(sym(.KoreSortVars, _, R:KoreSort, false), S:KoreSort) => R ==K S andBool S =/=K `kore'Sort'App`(#token("SortK", "KoreId"), .KoreSorts)
  rule t401Decl(_, _) => false [owise]   // a hooked-symbol or alias sentence, or a sort parameter
  rule t401Excluded(At, Fu, C:KoreSymbolId)
    => ctorExcluded(At, C)
       orBool symHasNamed(At, C, #token("idem", "KoreId")) orBool symHasNamed(At, C, #token("unit", "KoreId"))
       orBool overloadNamed(C) in Fu

  // ---- the either-or sentence of IOInt and IOString (T770)
  //
  // kk:t770-io-result-error-sorts (1) states under every reading that every Int and every IOError is
  // an IOInt and every String and every IOError an IOString; a text states those inclusions by its
  // subsort axioms, which this section's closure reads. By kk:t798-hookless-library-sort-recognition
  // [ruling.kore] (5) a text's sort whose declared name, whole, is SortIOInt{} or SortIOString{} is
  // K's sort of that name whether or not a hooked symbol takes it, so t770's sentences reach it by
  // that name; one declared with a hook attribute is not ruled there ((4)) and is not read here.
  // Whether the either-or sentence of domains.md:2505-2506 exhausts the two sorts' carriers is
  // t770's open point (4), the registry's parameter io-result-sort-membership, decided by KCore at
  // the default inclusive. The readings part only at a text that gives such a sort S an element
  // other than an injected one (t770 (4)), which t770Point reads: a symbol c that t401's scope test
  // selects at S (t401Selected: by t401 (1), rule t401-inj-ctor-apart, c's terms are apart from
  // every injection into S from a sort strictly below it), S with a sort below it in the closed
  // relation (sortHasBelow), and c's term with a value (valuedAt, section 3, as NOMODEL's case (a)
  // reads it), so that c's element is an element of S beside the injected ones.
  // Under inclusive (rule t770-io-result-inclusive) the sentence names what the sorts contain and
  // says nothing of other elements: c's element is one no sentence excludes, the meeting adds no
  // fact, and the run goes on (ioResultBy, after the unit law's check). Under exhaustive every
  // element of S would be an injected Int, String or IOError, and c's element is apart from every
  // injection: the theory would have no model, ruled by t401 (1)'s apart fact, which the reading
  // meets (t770ClashEntry). That reading is the mutation t770-exhaustive-taken (MUTATIONS.toml),
  // killed by native/controls/c1065-sort-io-result-sorts.
  syntax Bool ::= t770NoModel(Facts)                      [function, total, symbol(t770NoModel)]
                | t770NoModelIn(Facts, List)              [function, total, symbol(t770NoModelIn)]
                | t770Excludes(Bool)                      [function, total, symbol(t770Excludes)]
                | t770Point(Facts, KoreSymbolId)          [function, total, symbol(t770Point)]
                | t770PointAt(Facts, KoreSymbolId, KoreId) [function, total, symbol(t770PointAt)]
  syntax String ::= t770ClashEntry() [function, total, symbol(t770ClashEntry)]
  rule t770ClashEntry() => "kk:t401-inj-ctor-distinct"
  rule t770NoModel(facts(Fu, Di, In, At, Sy)) => t770NoModelIn(facts(Fu, Di, In, At, Sy), keys_list(Sy))
  rule t770NoModelIn(_, .List) => false
  rule t770NoModelIn(Fa, ListItem(C:KoreSymbolId) L) => t770Excludes(t770Point(Fa, C)) orBool t770NoModelIn(Fa, L)
  rule t770NoModelIn(Fa, ListItem(_) L) => t770NoModelIn(Fa, L) [owise]
  rule [t770-io-result-inclusive]: t770Excludes(_:Bool) => false
  rule t770Point(Fa, C:KoreSymbolId)
    => t770PointAt(Fa, C, #token("SortIOInt", "KoreId")) orBool t770PointAt(Fa, C, #token("SortIOString", "KoreId"))
  rule t770PointAt(facts(Fu, Di, In, At, Sy), C:KoreSymbolId, N:KoreId)
    => notBool symHasNamed(At, N, #token("hook", "KoreId"))
       andBool t401Selected(Sy, At, Fu, C, `kore'Sort'App`(N, .KoreSorts))
       andBool sortHasBelow(`kore'Sort'App`(N, .KoreSorts)) in Fu
       andBool valuedAt(facts(Fu, Di, In, At, Sy), C)

endmodule
