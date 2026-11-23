#!/usr/bin/env python3
"""tiegen.py: the tie (C14) of a construct fixture's kompiled text, written as a Lean test.

Usage (from anywhere; the library and `kcore` built first):
  python3 -I test/constructs/tiegen.py FIXTURE [--sig-chunk N] [--decl-chunk N] [--chunk N]
                                               [--hand consistency=FILE] [--hand ovlfn=FILE] [--hand rules=FILE] [--hand runs=FILE]
                                               [--at-values N,...] [--reads-h N,...]
                                               [--cons-head] [--wf-parts]
                                               [--split] [--account-sorted] [--heads-literal] [--heads-codes]
                                               [--attrs-parts] [--attrs-blocks N] [--decl-parts] [--fn-blocks N]
                                               [--absent-file] [--builtin-decls] [--decl-syms-literal] [--nojunk-eq]
                                               [--nojunk-blocks N] [--lists-by-class] [--heads-plain] [--sig-positions]
                                               [--fnfun-chunk N] [--decl-positions] [--fn-readings] [--out DIR] [--print]
  (the probe, a run of the Lean definitions on the text, is stopped after $TIEGEN_PROBE_TIMEOUT seconds, 900 by default)
  python3 -I test/constructs/tiegen.py --self-test   (the law search below, on three fixtures)

For FIXTURE (a directory of test/constructs/fixtures with a kompiled text), it writes
  f2-examples/FIXTURE.kompile.kore   the kompiled text kompile.txt records (from the cache kfix.py
                                     keeps), K's builtin directory restored for BUILTIN/ and the
                                     fixture's directory, relative to kcore-spec's parent, for FIXTURE/;
  test/Tie<Fixture>.lean             the tie on that text, on the literals `kore` and `defn`, for
                                     every interpretation H.
With --out DIR it writes the test into DIR and leaves f2-examples alone. --chunk N cuts the
decisions over the whole user module (`account_absent`) and over the constructor sentences
(`cons_checked`, `cons_trS`) into ranges of N, each its own kernel decision (default: one each).
--cons-head decides the constructor sentences with `tchConsB` (KcoreSpec/TieConsHd.lean), in the
probe and in the test (`cons_checked_hd`, and `cons_checked` from it by `tchConsB_all`), in place of
`tieConsB`, whose search over pairs of generators and scans of `consItemsK` are quadratic in a sort's
generators: for a text with a sort of many generators (KItem over the cell sorts of a deep
configuration). It accepts only what `tieConsB` accepts (`tchConsB_sound`); a sentence `tieConsB`
accepts and it does not is left to the classes the probe gives otherwise.
--wf-parts states `wf_defn` from its conjuncts (`wf_of_parts_all`), each a decision of its own, the
names' distinctness by their codes (`KoreAML.Distinct`): `namesOK`'s `nodup` over the emitted
declarations compares every pair of names, which for a text of many symbols exceeds a 12 GiB scope.
--split writes the tie as test/Tie<Fixture>.lean and one file per heavy section, in the same
namespace: Tie<Fixture>Attrs (`attrs_agree`), Sig (`sig_origin`), Decls (`decl_counts`,
`decls_entailed`), Fns (the function equations), Rules, NoJunk, Cons; the first file keeps the
literals, the names, `wf`, the account, the consistency and the later sections. The declarations
are the ones the single file states, word for word, in its order. A test file imports no test file,
so each file repeats the literals and the definitions and facts it reads (`c`, `cH`, `trS`,
`classes`, `coreOK`, ...); a decision of a section other than the first file's head and consistency
is never repeated: a declaration of the later sections goes to the file of the decisions it reads,
and sections that read each other's decisions share one file (the rules with the functions where
the converse over Γ reads both, `gamma_origin`). `--print` lists the files, the merges and what each
file repeats. Without --split the output is the single file.
--account-sorted proves the account from the class lists sorted (`KoreAML.Distinct.msort`, as
`tacAccount_of_msort` reads it) where the user module's indices, in text order, are a range
a, ..., a+n-1 (`indices_eq`, `classes_sorted`), in place of the decisions of `isPerm` and `Nodup`,
which compare every pair of sentences; a text whose indices are no range is refused.
--heads-literal (with --chunk) writes Γ's heads as a literal (`gHeads`, `gHeads_eq : gammaHeads c =
gHeads`) and decides `account_absent`'s ranges on it (`absentPL`, equal to `absentP` by `gHeads_eq`),
so that no range recomputes Γ's heads.
--heads-codes (with --heads-literal) also writes Γ's heads with each name as its code
(`KoreAML.Distinct.strCode`, `gCodes`, `gCodes_eq : gHeads.map … = gCodes`) and decides the ranges
on a membership that compares a sentence's head name with Γ's by their codes, numbers, and the sort
arguments only where the codes are equal (`absentPC`, equal to `absentPL` by `strCode_inj`): a String
comparison runs over the names' characters, and a sentence of many heads compares each with all of Γ's.
--heads-plain (with --chunk; in place of --heads-literal and --heads-codes) decides `account_absent`'s
ranges on two literals of codes, each with one equation: Γ's symbol names (`gSymCodes`, as
--decl-syms-literal writes it, `symCodesOf c`) and its subsort pairs, each sort as the code of the
identifier `KoreAML.srt` writes (`gInjCodes`, `injCodesOf c`), read by `hasHeadCoded` (`absentPH`,
equal to `absentP` by `gammaHasHead_coded`, KcoreSpec/TieCodes.lean, with `gSymCodes_noInst`: no
code holds the byte of `{`). It builds no list of Γ's heads and decodes no name: a head is compared
with Γ's names (or, for `inj`, its subsort pairs) by numbers. Refused where a name of Γ's symbols
holds `{` (today's --heads-literal path is kept for such a text). It also decides `absent_proj_below`'s
first conjunct (the no-direction sentences that are equations of a projection, mapped, are
`absentProj` mapped) by the same ranges of the user module, `absProjE_a` each its own decision with
the members of `absentProj` in its range, joined by `tieFilterMap_range` (KcoreSpec/TieChunks.lean):
in one decision `(classOf "no direction").contains` scans the class once per sentence of the text,
all in one reduction (rcd's Absent file: 7.5 GiB with the one decision, 2.8 GiB by ranges of 50).
--attrs-parts states `attrs_agree` from its five conjuncts (`attrs_ctors`, `attrs_fns`, `attrs_hooks`,
`attrs_colls`, `attrs_prios`), each a decision of its own.
--attrs-blocks N (implies --attrs-parts) decides `attrs_ctors`, `attrs_fns` and `attrs_hooks` over the
symbol declarations (`AttrsAgree.symDeclsAt`) by blocks of N, and `attrs_prios` conjunct by conjunct
with each list by blocks of N (`decide_cheap N`): each conjunct compares every declaration with the
semantics' symbols, which in one decision exceeds a 12 GiB scope on a text of many symbols.
--decl-parts states `decl_counts` from six theorems, one per component of its tuple, each a decision of
its own; with --split they and `decl_counts` are in a file of their own, Tie<Fixture>DeclCounts.
--absent-file (with --split) puts the absent section (`absentP`, the heads' literals, the ranges,
`account_absent`, `absent_closed`, `absent_proj_below`) in a file of its own, Tie<Fixture>Absent.
--fn-blocks N decides `fn_shape` by `decide_map_blocks N K`, K = (Γ's equations) / N: K blocks of N
equations and the rest, each a decision of its own; refused for a text whose equations are aligned
up to a renaming (`fn_shape_but_owise`) or that states no `fn_shape`.
--decl-syms-literal writes Γ's symbol names as a literal of their codes (`gSymCodes`, `gSymCodes_eq :
(kernelSyms c).map (strCode ∘ c.symName ∘ name) = gSymCodes`) and decides `decl_counts` and the
`declsE` ranges on `hasSymL`, `plainSymsL` and `declItemsL`, which read it and are equal to `hasSym`,
`plainSyms` and `declItems` (`strCode_inj`): `hasSym` otherwise computes Γ's symbols once per symbol
declaration of the text. With --split the literal's decision is repeated in each file that reads it.
--nojunk-eq proves `nojunk_items` from the equation of each sentence's translation to Γ's no-junk
item of its sort over `Semantics.gens` (`njEq`, `njEqB`, `tnjItem_any_of_eq`), so that no decision
scans `consItemsK c`; the probe names each sentence's sort, and a sentence it names none for is
refused. With --chunk N the equations are decided by ranges of N sentences.
--nojunk-blocks N proves `nojunk_kitem_order`, and `nojunk_<sort>_order` of a sort with more than N
generators, from the translations of the sentence's disjuncts and of the item's, compared by ranges
of N (`tieEq_range`, `njTrOr_pat`): the text names the variable of each injection's disjunct `Val`
whatever its sort, where `noJunkDisjuncts` numbers a name it has given at another sort, so the
disjuncts agree only up to their translation. Both flags state the text's alias names once
(`aliasLit`, `aliasLit_eq`).
--lists-by-class proves `lists_in_account` (each sentence of `unmapped` and `uncovered` is in its class)
from `lists_classes` (each listed class is a class of the account) and `lists_sub` (for each class, the
listed sentences of it, in their order, are a sublist of its indices), joined by `tieAll_of_groups`:
deciding the statement directly computes `classOf` and scans it once per listed sentence, which over
some thousand sentences exceeds a 12 GiB scope; `lists_sub` reads each class's list once. A text whose
listed sentences of a class are not in the order of the class's indices is refused.
--sig-positions writes the origin of each item of `sigItems c` as a literal (`sigPos`): its position in
the text's signature, or, for an item the text's signature does not state, the registry sort or the
position in `hookSigs` of the hooked symbol whose surplus item it is, or next's arity; the `sigE` ranges
are decided on `sigFromAt`, which compares each item with the one item its origin names, and
`sig_origin` follows (`sigFromAt_sound`, `tieSigPos_all`), its statement unchanged. Otherwise each item
is searched for in the whole of the text's signature and then in each disjunct of `surplusItem`, each of
which scans the text's declarations.
--decl-positions writes the position in `sigItems c` of each item of `declItems` as a literal
(`declPos`); the `declsE` ranges are decided on `inSigItemsAt`, which compares each item with the one
item of `sigItems c` at its position, and `decls_in_sig` follows (`inSigItemsAt_sound`,
`tieDeclPos_all`, `decl_sizes`), its statement unchanged. Otherwise each item is searched for in
`sigItems c` up to its own position.
--fnfun-chunk N decides `fnFun_checked` and `fnFun_trS` (the function functional sentences as sort
predicates' `functional` sentences) by ranges of N sentences, each its own kernel decision
(`tieAll_range`): `fnFunOK` searches the sort predicates for each sentence's.
--builtin-decls also states, after `decls_entailed`, that Γ entails the G-arity item of each symbol
declaration of the text with a K builtin file's `Source`, without a `hook` attribute and without sort
parameters, of a symbol Γ has (`builtinDeclNames`, a literal list of names; `builtinDeclNames_has`;
`builtin_decls_entailed`, in the form `∀ sd ∈ kore.symbolDecls, sd.params = [] → sd.name ∈
builtinDeclNames → Γ (cH H) ⊧ (arityItem sd).pat` that test/constructs/e6map.py reads as tying those
declarations' rows); refused where the text has no such declaration.
--hand ovlfn=FILE puts FILE in place of the section on what the sentences of a function-overloaded
symbol (`ovlFnApart`, below) say at the arguments an overload covers, required for a text with such a
sentence and refused for another. For each sentence i of `ovlFnApart`, FILE states exactly one of:
`ovlfn_at_values_<i>` (the sentence at values, for every H); `ovlfn_refuted_<i>` with i in
`def ovlFnRefuted : List Nat := [...]` (no model of Γ satisfies it, for every H; the list in text
order, holding only such sentences, and `ovlfn_refuted_sub` states it a sublist of `ovlFnApart`); or
`OvlFnHyp<i>` (a hypothesis on H), `ovlfn_hyp_at_values_<i>` (under it, the sentence at values),
`ovlfn_hyp_holds_<i>` and `ovlfn_hyp_fails_<i>` (an H at which it holds, one at which it fails). tiegen
reads only the names; their statements are the section's.
--hand rules=FILE adds FILE as the last section, for a text whose rule sentences tiegen does not tie
itself (Γ's rule items are not each the translation of one rule sentence with a conjunct more, for
example a rule Γ reads through a cut, or with a priority premise): FILE starts with `/-! ## The rules`
and states, at the top level or in namespaces it opens, `ruleText : List AxiomDecl` (the rule
sentences, as `[U.ax<i>, ...]`, in `ruleItems`' order), `theorem rules_account : (classOf "rewrite
rule").isPerm (ruleText.map (·.index)) = true` and W1 for every H, `theorem rule_from_text (H :
HookParams)` with one of the statements `∀ it ∈ ruleItems (cH H), ∃ ad ∈ ruleText, itemsPremises [trS
ad] ⊧ it.pat` or `∀ (j : Nat) (it : Item), (ruleItems (cH H))[j]? = some it → ∃ ad, ruleText[j]? = some
ad ∧ (TiePair.Texts [(trS ad).pat] ⊧ it.pat)` (each of Γ's rule items is a consequence of its
sentence). In its place FILE may state W1 over a larger premise set, by name, exactly one of:
`rule_from_text_sig`, the sentence and the text's signature, `∀ it ∈ ruleItems (cH H), ∃ ad ∈
ruleText, itemsPremises [trS ad] ∪ ΓSig (cH H) ⊧ it.pat` or the by-position form with `TiePair.Texts
[(trS ad).pat] ∪ ΓSig (cH H)`; `rule_from_text_aux`, these with other sentences of the text and items
of its signature, `∀ it ∈ ruleItems (cH H), ∃ ad ∈ ruleText, TiePair.Texts ((trS ad).pat ::
(ruleAux.map (fun a => (trS a).pat) ++ ruleSigAux.map (·.pat))) ∪ ΓSig (cH H) ⊧ it.pat`, with
`ruleAux : List AxiomDecl` a literal list `[U.ax<k>, ...]` of sentences of the user module (the
header names each with its class), `ruleSigAux : List Item` a literal list, and `theorem
ruleSigAux_text : ∀ it ∈ ruleSigAux, it ∈ (Theory.ofDefinition kore).signature`. Both are refused in
a tie stating `sig_origin_but_next` in place of `sig_origin`, and the header names the premise set
and the two limits of `ΓSig` against the text's signature. Two forms add a premise that no sentence of
the text states, and the sentences are then not `uncovered` but `underPremise` (`def underPremise :
List (Nat × String)`, index and premise, beside `uncovered` in the account): `rule_from_text_closed`,
the premises of `rule_from_text_aux` with `++ [boolClosed (cH H)]` after `ruleSigAux.map (·.pat)`,
only in a tie whose definition reads no confined sort (`readsConfined_c : c.readsConfined = false`)
and with a theorem `(H : HookParams) : ¬ ∀ it ∈ ruleItems (cH H), ∃ ad ∈ ruleText, ...` of the
premises without it (W1 does not hold without the premise); and `rule_from_text_dom`, with `++
ruleDomAux H` there, `def ruleDomAux (H : HookParams) : List P := [...]` a literal list,
`ruleDomAux_mem (H : HookParams) : ∀ φ ∈ ruleDomAux H, ΓDomains (cH H) φ` and `ruleDomAux_values`,
that each is ΓDomains' item of a value or of two values apart (its third and fourth disjuncts as
written there; a hook's graph is refused). Each also needs, for each sentence i of `ruleText`, a
theorem `(H : HookParams) : Γ (cH H) ⊧ (trS U.ax<i>).pat` or `EntailsAtValues (cH H) U.ax<i> (trS
U.ax<i>).pat` (or their `Γc` forms), the other direction. A W1 statement whose premises name
`ΓDomains`, `ΓCons`, `ΓColls`, `ΓFallback`, `Γcl`, `Γ` or `Γc` (Γ's own) is refused with that
reason, and so is a section that declares a name the statements read (`ΓSig`, `trS`, `cH`, `kore`,
`U`, ...), declares one of its own (`ruleText`, `ruleAux`, ...) twice, has an `include` or a
`variable` with an instance binder, or defines notation. The sentences of `ruleText`, which must be the class rewrite rule, are then
not `uncovered`, and the header says where they are tied. The theorems checked at the end are
`rules_account`, the W1 statement, `ruleSigAux_text` where it is read, the theorems a premise form
needs, and FILE's theorems whose comment opens in bold (`/-- **`), its headline statements. Refused
with --split, on a text without rule sentences, and where tiegen ties the rules itself.
--hand consistency=FILE puts FILE in place of the consistency section, for a text that owes an
agreement, a clause's match independence, or a rule's or clause's condition (`owed_rules`,
`owed_clauses`): FILE proves the owed facts and states `consistent` for every H, with `facts` for an
agreement, and `owed_rules`, `owed_clauses` and `openDecidedH` (`OpenDecided` for every H) otherwise.
For a text that owes a clause's match independence (`match_named` not empty), FILE may instead refute it:
it states, for a clause cl, `theorem NAME (H : HookParams) : ¬ MatchIndependent (cH H) cl` (no other
hypothesis; in a namespace of FILE or not), `theorem not_fnHypH (H : HookParams) : ¬ FnHyp (cH H)` and
`theorem consistent (H : HookParams) : Consistent (cH H)`, and not `fnHypH` (refused otherwise, and
where FILE states `not_fnHypH` without a refutation). The header and the summary then say that the
owed fact is false for every H, that `FnHyp` is too, and that the theory has a model for every H
outside the value model (whose construction reads `FnHyp` or the named facts, the refuted one among
them), not that FILE proves what it owes; the summary's `match_refuted` names the theorems
(`owed_refuted`, one per refuted clause, `consistent`, `not_fnhyp`), which rows-header.toml's
`match_refuted` table (one per fixture: one of the `owed_refuted`) records. A statement with
`¬ MatchIndependent` that names neither `cH`, `c` nor `defn` (a lemma over any semantics) is no
refutation of the text's and is not read.
On a text that owes a held-named function's fact (`Held`, below) beside a clause's match
independence, and neither a `[total]` function's totality nor `FnHyp` itself, FILE may refute the
match independence in that form only where it also proves the held fact for every H, `theorem held
(H : HookParams) : ∀ f ∈ c.heldObligations, HeldOwed (cH H) f` (refused otherwise), with
`held_named`, `owed_rules`, `owed_clauses` and `openDecidedH`: the held fact holds (each held
variable's sort has a value the package's search does not exhibit, for example), the match
independence and `FnHyp` are false, and the header says each; the summary's `match_refuted` also
names `held`. A FILE on such a text that refutes no match independence is taken as below.
It also takes a text that owes a held-named function's fact (`Held`, `HeldOwed`) or the totality of a
`[total]` function (`total_named` not empty), beside any of those: FILE then states
`theorem consistent (H : HookParams) : Consistent (cH H)` (refused otherwise), with `held_named` or
`total_named`, and `fnHypH` (`FnHyp` for every H) where its route is `FnHyp`. Where it is not (a
held-named function's fact false, so `FnHyp` fails), the header and the summary say that the
function functional sentences, owed as `FnHyp`, are not shown by the tie, unless FILE states them at
values in every model of `Γc` from the sort predicates' own results (`theorem fnFun_at_values (H :
HookParams) : ∀ ad ∈ fnFunText, EntailsAtValuesΓc (cH H) ad (trS ad).pat`, LibEvSortPred.lean), which
they then say, with `not_fnHypH` where FILE states `FnHyp` false for every H.
A text one of whose clauses has a predicate other than `\\top` (`Semantics.clausesPreTop` false), of which
`kcore gen --core` states no `Obl` and whose package takes `FnHyp` itself as the hypothesis of its
statements (`clausesPreTop_false`), is taken only under --hand consistency, as one that owes `FnHyp`:
FILE states `theorem consistent (H : HookParams) : Consistent (cH H)` and either `fnHypH` or
`not_fnHypH` (refused otherwise), beside the facts it owes (`owed_rules`, `owed_clauses`, `match_named`
and the others above). The function functional sentences are then not stated at values (both routes
read `clausesPreTop`): the header says they are owed as `FnHyp`.
A text with an open generator under --hand consistency (one of whose clauses has a predicate other
than `\\top`, for example): FILE states `theorem consistent (H : HookParams) …` under the hypotheses on H it
names, and `theorem consistent_lawHooks (H : HookParams) : Consistent (c.withHooks (lawHooks c H))`
(refused otherwise), and need state neither `fnHypH` nor `not_fnHypH` (`FnHyp` is then owed): at an H
whose values of the generator identify what the text's sentences keep apart, Γ holds the generator's
graph at H beside them and may have no model, so no statement for every H is asked; at `lawHooks c H` the
generator's values are its free applications. tiegen states `lawHooks_laws`, `libAdmitted_lawHooks`
and `lawHooks_lib` in a section before FILE's. With --fn-readings, such a text takes the readings
path of the function equations.
Where each sentence of the class function functional is, as written, a sort predicate's `functional`
sentence (`LibEv.funPat`), the clauses' predicates are `\\top`, no clause binds a variable by
`\\exists` and no clause's condition reads a variable its patterns leave open, the tie states those
sentences at values in every model of `Γc` for every H from the sort predicates' own results
(`fnFun_at_values`, by `LibEv.sortPredFun_evC_withHooks`), whatever FILE states, unless FILE states
them itself.
Otherwise, where the tie states `FnHyp` for every H (`fnHypH`, without a hypothesis on H), each
sentence of the class is, as written, a sort predicate's `functional` sentence or that of a function
of the text declared total (`LibEv.predFunRegS`: its sorts any sorts of the text), the clauses'
predicates are `\\top` and no clause binds a variable by `\\exists`, the tie states them at values in
every model of `Γc` for every H from `FnHyp`, which gives such a function its values and decides the
clauses' conditions where `needsWitness` holds (`fnFun_at_values`, by `LibEv.fnFun_evC_withHooks`).
--fn-readings ties the function equations where Γ's items are not the text's sentences one for one
and neither the narrowed nor the reordered pairs (`fn_pairs`) cover them: each of Γ's items is its
sentence as written (`shape`), or the narrowed or reordered pair as there, or (`rd<j>_*`) the item
whose right side `\\and{s'}(x, y)` the sentence writes with an alternative beside x that holds nothing,
`\\bottom{S}()` or an application with such an argument (the reading `orBottom`, `Parse.dropEmptyAlts`:
`TieRhs.orEmptyIn`, `TieRhs.orEmptyOK_iff`, the same models of definedness), or (`cut<j>_*`) the item
whose premise Γ writes through a cut of the clause's `requires`, the sentence being the premise as the
text writes it (`andUnderAppCut`, `notAsCondition`: `TieCutEq.textItem`, up to the names of the
variables; each direction over what it reads, definedness, the constructors' facts of a model of the
theory, and for `notAsCondition` the closure of Bool, `boolClosed`, a premise the theorems name and the
summary's `owed` lists), or (`ens<j>_*`) the item whose right side r the sentence writes
`\\and{s}(r, \\top{s}())` (`andAsEnsures`: `TieRhs.rhsMap TieRhs.andTop`, `TieRhs.rhsMap_iff` with
`TieRhs.andTop_agree`, the same models of definedness), or (`sv<j>_*`) test/NoteSetVarIn.lean's item
`nsvAxG` whose sentence is that file's `nsvAxS` (`setVarInDropped`: two memberships in one set variable
against two element variables; its section `Bridge` copied, `nsv_iff`, with the definition of `\\ceil`
and the sort constant `SortExp`, items of Γ: in `fns_entailed`, `sv<j>_w1`, left out of
`fns_from_text`), or (`ex<j>_*`) the item of an equation read as a clause with existential variables
(`existentialClause`: Γ's right side binds the clause's variables under `\\exists` with `\\top` beside
the term) whose right side and the sentence's are, part by part (KcoreSpec/TieExClause.lean's `rhsK`,
`argK`, ...), one of the shapes of EX_SHAPES, the two holding the same elements of the sort by that
shape's lemma of KcoreSpec/TieExClause.lean (`ex<j>_text_shape`, `ex<j>_gamma_shape`, `ex<j>_iff`, over
the signature's facts `TieFRSig.SigFacts`; `ex<j>_from_text`, W1 over the sentence and `ΓSig`, left out
of `fns_from_text`; `ex<j>_entailed`, in `fns_entailed`), or (`un<j>_differs`) an item no reading here
ties, whose sentence is `uncovered` and which `fns_entailed` and `fns_from_text` leave out; on a text
that reads a confined sort too (its statements over Γ, which `Γc` holds, but `sp<j0>_entailed` of
--hand runs, which is over `Γc` there). The probe then also writes,
per item, whether the empty-alternative reading ties it (`WR` lines), the cuts that tie it (`WC` lines),
whether the `andAsEnsures` or the `setVarInDropped` form ties it (`WE` lines) and the first shape of
EX_SHAPES that ties it, with the indices of the variables the clause binds that the sentence does not
name and the sorts' names and numbers (`WX` lines).
Where one equation is read as several clauses (an `\\or` or an `\\exists` over a Bool on its right side,
read case by case: the clauses of a function that hold one equation's id), the section aligns the
sentences with Γ's items many to one (`fnPins`, `TiePair.fnTextMany`, `fnPins_ok`, `fnText_all`): that
equation at each of its clauses' positions, `fns_account` over the distinct indices; each such item is
not its sentence (`sp<j>_differs`), the sentence is `uncovered`, and `fns_entailed` and `fns_from_text`
leave the items out (the sentence gives an item only with the function's functional sentence, and the
items give the sentence only all together); without the flag such a text is refused. --hand runs=FILE
ties such a sentence many to one, from all the items of its run together: FILE starts with
`/-! ## The runs` and states at the top level, for each run (first item j0, items j0 to j0+k-1,
sentence i), `theorem sp<j0>_of_items (H : HookParams) {M : Type} [Inhabited M] {I : Interpretation
KoreAML.Sym M} (N : HoldsShape.NodeFacts (cH H) I) (hTS : Faithful.TermsInSort (cH H) I) (hs : ∀ φ ∈
[spItem<j0>, ..., spItem<j0+k-1>], I ⊧ᴵ φ) : I ⊧ᴵ (trS U.ax<i>).pat`, on a text that reads a confined
sort with or without the premise `(hcl : I ⊧ᴵ Faithful.boolClosed (cH H))` before `hs` (the item of
`Γcl`; refused on a text that reads none, where it is no sentence of the theory): in an interpretation
with the facts of a model of the theory, the run's items give the sentence. Its definitions go in
namespaces it opens; the reading of the sentence and of the items it proves the statement from is the
section's. The tie then states, after it, `sp<j0>_entailed` for every H, `Γ (cH H) ⊧ (trS U.ax<i>).pat`,
or `Γc (cH H) ⊧ ...` on a text that reads a confined sort (the facts are those of a model of `Γc`,
and `boolClosed` is its item), from the items being Γ's (`spItem_sat`, `spItem<j>_at`), and the
sentence is not `uncovered`. The converse is not stated (the sentence gives the
application the union of the alternatives, not each item), `sp<j>_differs` stay, and `fns_entailed` and
`fns_from_text` leave the items out as without it. Refused: a text without such a run, a FILE that does
not state the form for each run, and --split. A clause read from a
`symbol-overload` axiom is pinned to that axiom too (the probe's `ovlPins`). Γ's item binds the argument
by a membership in the argument pattern, an injection `inj{A, N}(v)`, where the axiom applies the
function to that pattern: where the axiom is the item's text form up to the names of the variables
(`TieOvlMem.textItem`, `okB`, `injB`, Cons-Fun of the injection in `consItemsK`, `TieAlpha.acEqB`: the
probe's `WO` lines), layer 1 states that Γ entails it (`prios_out_entailed<j>`, `ovlm<j>_same`), the
section states the item from it with the constructors' facts and that Cons-Fun (`ovlm<j>_from_text`,
left out of `fns_from_text`), and the priorities agree but at those positions (`fn_prios_but`);
otherwise such a text is refused (as is one that reads a confined sort).
Without the flag the output is unchanged.
--at-values N,... names the user lemmas (by `AxiomDecl.index`) that are of the class `user lemma at
values` in place of `user lemma`; an index that is no user lemma of the text is refused.
--reads-h N,... names the user lemmas (by `AxiomDecl.index`) that are of the class `parameter lemma`
in place of `user lemma` though they apply no parameter symbol without `impl`: lemmas whose truth at
values reads a value the interpretation gives, by a function of the semantics at argument lists none
of its clauses decides (Γ states the function's rest from H) or by a hook at a point its text leaves
open. No shape of the sentence decides that (it depends on where the clauses and the hook's text
decide); the author names the index, and the tie decides of it the necessary condition
`appliesHRead` (KcoreSpec/TieParamLemma.lean; `paramlemma_reads_h`): it applies, at a head Γ has, a
symbol through which evaluation may read the interpretation (`Parse.lawReadsFL`). Refused: an index
that is no user lemma of the text (a parameter lemma by its shape among them), one `--at-values`
names as well, and one whose sentence fails `appliesHRead` (it reads nothing H gives).

It refuses, with the reason, a fixture without a kompiled text, a text whose `kcore account` is not
the fixture's account.txt, a text the reader refuses, a text whose obligations `kcore gen --core`
states in a form not in OBL_FORMS, or which owes termination, or, without --hand consistency,
totality, a held-named function's fact, a match independence or a rule's or clause's condition;
a text whose `attrsAgree` fails (by `prios` alone, where the clauses read from a `symbol-overload` axiom
have the priority 0 the reading gives and no attribute states, and `AttrsAgree.priosBut` holds with them
and the overload axioms left out, layer 1 is stated in that form, `attrs_parts`, `attrs_prios_false`,
`attrs_prios_but`, provided each clause left out is Γ's item that is its axiom's translation as written,
or, with --fn-readings, Γ's item whose text form is the axiom pinned to it (`TieOvlMem`, above),
`prios_out_at<j>`, `prios_out_entailed<j>`; otherwise refused with the clause that no theorem ties;
where an equation is read as several clauses, `priosBut` leaves out every clause of the run but its first
and, with --fn-readings, `prios_split_at<j>` states of each that its item is aligned with the run's
sentence at the priority that sentence states); a law of the reader or a law item of Γ that is not one sentence as
written; a text with a law of a function that the probe refutes at values (Function laws, below).

Function laws. A law of a function (`Definition.laws`) is owed as `FnLaws`: `LawAt` for each law,
under every well-sorted substitution its two sides have the same `EvalTerm` results. Where it fails
at every H the tie, which takes it as a hypothesis, states nothing, and the text is not tied: by the
owed-sentence rule (test/constructs/rows-header.toml, items 3 and 4) a fixture of it is a test of
the check (DONE-0 C8). That it fails at every H is not decidable from the text in general: `LawAt`
quantifies over all values of the law's variables (infinitely many of Int), so no finite evaluation
settles that it holds, and where it fails one valuation witnesses it, which a search can find but
whose absence it cannot show. What tiegen decides is such a witness. The probe evaluates both sides
with `Cert.evalTC` (fuel 4000) at the valuations of the law's variables drawn from 0, 1, 2, 3, -1,
-2, true, false and the nullary constructors of their sorts (4096 at most). A valuation at which both
sides have values (`some (some v)`) that differ (`Exec.same`) refutes the law at every H: `evalTC`
has no result where it would consult the interpretation, so with no open generator its result is
the one at every H (`Cert.evalTC_withHooks`) and the executable evaluation's (`Cert.evalTC_sound`),
hence the `EvalTerm` result (`Exec.evalT_sound`, from `ok`, `srReady`, `matchReady`, which no H
changes, and `lawSorted`); and `EvalTerm` is functional where `CoherentAll` holds
(`Det.coherentAll_of_nil`: `clausesFixed`, no agreement owed), so `LawAt` would give the right side
the left side's value. The search runs only where those conditions hold. Only values on both sides
count: where a side has no result `LawAt` can fail while the sentence holds (`Parse.fnLawEntry`), so
that is no witness. tiegen refuses such a text, naming the witness (test/FnLawFixtures.lean's
`Bad.not_lawAt` is the kernel's refutation for e2-fn-assoc-bad). A law the search does not refute
(no witness among those valuations, a side without a value or reading the interpretation there, or
the conditions not met) is not shown to hold: tiegen writes the tie with `FnLaws` owed (the
summary's `law_search`), and before the tie counts as a row's evidence the lane checks the law:
proves `FnLaws` at some H (as `FnLawFixtures.Assoc.fnLaws`), or refutes it at every H, which makes
the fixture a C8 test. `--self-test` runs the search on e2-fn-assoc-bad (refused, at var 2 = 1),
e2-fn-assoc and e2-fn-assoc-rest (both not refuted).

What it states where the text:
- owes an agreement (`agree_named` not empty): `facts` and `consistent` take it as a hypothesis
  (`AgreeOwed`), the proof owed (`owed` in the summary), unless `--hand consistency` gives it; the
  same beside a confined sort, `consistent` then a model of `Γc`;
- has open generators (`raw`, one or several, each with its laws): `params_raw`, `facts` and `consistent` for every H
  satisfying `OpenLaws`, at `lawHooks c H` for every H, for every H where it has no law
  (`openLaws_any`); `libAdmitted_lawHooks` (`lawHooks c H` is admitted by the library's sentences
  wherever H is) and `lawHooks_lib` (`lawHooks c HookParams.lib` satisfies the laws, the generators'
  `functional` sentences and the library's sentences together, CN-4 4.7); each law sentence is Γ's law item (`openlaw_*`, the class `open generator law`; with several,
  each statement over their list), each functional sentence no item of Γ (`open_functional_not_item`, the class `open generator
  functional`); the same beside a confined sort, `consistent` then a model of `Γc`; refused beside an
  owed agreement;
- states a law of a function (`Definition.laws`): `law_text` (the sentence as written is `lawPattern`),
  `law_not_item`, `law_account` (the class `function law`);
- has a lemma applying a parameter symbol no hook implements (`isParamLemma`, or a `simplification`
  sentence of K's builtin library applying one, which the reader reads as the library's text and of
  which Γ holds no item; the class `parameter lemma`, direction hypothesis), or a user lemma
  `--reads-h` names: `paramlemma_account`, and `ParamLemmaWitnessAtValues`, one H at
  which `FnHyp` holds and every parameter lemma holds at values (`EntailsAtValues`), stated
  and owed (`owed` in the summary);
  `paramlemma_heads`: every `simplification` equation of the user module whose left side's head is
  a parameter symbol without `impl` is in that class; and, for the lemmas `--reads-h` names,
  `paramlemma_reads_h`: each applies a symbol through which evaluation may read H (`appliesHRead`);
- has a lemma of a user's file that applies no such parameter symbol (the reader's class inert
  simplification, a `Source` outside K's installation): the class `user lemma` (direction entailed),
  or `user lemma at values` (direction atValues) for the indices `--at-values` names;
  `userlemma_account`, and the Props `UserLemmaEntailed` (Γ entails each for every H) and
  `UserLemmaAtValues` (`EntailsAtValues` of each for every H), stated and owed (`owed` in the
  summary). tiegen cannot decide which of the two holds: the default is the stronger class, whose
  proof fails where the lemma holds at values only, and the author then names the index; it fails
  as well where the lemma's truth at values reads a value H gives (a function's rest, a hook's open
  point), which some H meet and others refute, and the author then names the index by `--reads-h`
  (the class `parameter lemma`). A user's
  equation of a symbol whose value the registry gives (`Parse.regLemmaEqn`, no `simplification`
  needed: the attribute does not change what an equation states) is out of Γ as well and rests on
  that symbol's graph, which Γ states at values: the class `user lemma at values` without
  `--at-values` (a parameter lemma where it applies a parameter symbol without `impl`);
- has a parameter symbol no hook implements (the H form): `total_named` and `obl_nil` at `[]`, which
  holds where no `[total]` function owes a parameter's totality; where one does, at
  `defn.totalParams` (the `[total]` functions are total under every H total on the parameters the
  text declares total), and `fnHypH` and `consistent` take `ParamsTotal c defn.totalParams H`, which
  one H meets (`paramsTotal_witness`, `consistent_witness`: `constH` at a value exhibited of the
  parameters' result sort); refused where that list is not empty, no one exhibited value is of every
  such parameter's result sort, or an open generator, agreement, match independence or condition is
  owed beside it, unless `--hand consistency` gives a section that states `consistent` for every H
  with no hypothesis on H (a `[total]` function owes its totality, `total_named`, as of a function
  without an equation, whose values are the interpretation's): no `ParamsTotal` is then stated, and
  the function functional sentences are owed as `FnHyp` unless the section states `fnHypH`;
- is not plain (`FnFacts`): `owed_rules`, `owed_clauses`, `openDecidedH`;
- reads a confined sort: `readsConfined_c` true, the theory `Γc`, the entailments
  over Γ restated over `Γc` (`entails_c`, the `_c` forms), `gamma_origin_c` (Bool holding only its
  literals, `Γcl` is `boolClosed`; otherwise refused);
- has `[owise]` equations whose items are their sentences up to a renaming of element variables:
  `fn_align` with test/NonExecOwiseTie.lean's `alphaB` section, `fn_shape_but_owise`,
  `owise_not_literal`, the converse up to the renaming;
- has one function equation whose item is not its sentence because Γ holds it with the premise that
  the clauses of a smaller priority that are not `aside` do not apply (`prioEquation`; the text
  neither confined nor with an open generator), every other item its sentence's translation up to a
  renaming of a free variable (`TiePair.sameB`): `fnText` by head symbol and priority
  (`TiePair.fnTextOf`), `fns_account` over the function-equation and priority-equation classes,
  `w_text` (the item without that premise is the sentence, `TiePair.minusNeg`), `w_differs`, `w1`
  (W1: the sentence entails the item), `shape`, `fns_entailed`, `fns_from_text`, `fn_prios`, and
  the converse over Γ's content `gamma_from` (`TiePair.Pre`);
- has several such items, or items that are their sentences up to the order of the operands of
  their sorted disjunctions and the names of their variables (`TieAlpha.acEqB`: an `[owise]`
  equation's exclusion, which the text writes in another order with other bound variables), every
  other item its sentence's translation up to a renaming (`TiePair.sameB`): per narrowed item j
  `prio<j>_narrowed`, `prio<j>_text`, `prio<j>_differs`, `prio<j>_w1` (W1), per such item j
  `ac<j>_same`, `ac<j>_differs`, `ac<j>_iff` (both directions, from `TieAlpha.acEqB_sat`), and
  `fns_account`, `shape`, `fns_entailed` (all but the narrowed ones), `fns_from_text`, `fn_prios`,
  `gamma_from`. The account puts a narrowed sentence without an ens counterpart in the class
  priority equation whatever its priority (one of priority 50, written or not, is narrowed beside a
  clause of a smaller priority).
  An item that is none of these is left `uncovered`;
- has a rule with rules of a smaller priority, whose item Γ holds also with the premise that none of
  them applies (`prioRuleK`: `¬ ⋁ competitors` before `⌈rhs ∧ ens⌉`), a premise its sentence states
  by its priority attribute only: the item without both premises is the sentence (`rule<j>_text`
  on `minusComp`), W1 by `item_of_minusComp`, and `rule_prios` (the priorities the sentences state
  are the rules'), so the competitors are the rules whose sentences state a smaller priority;
- has function items of Γ that no user sentence is and each one sentence of the text's prelude
  modules is, as written (KSEQ's `append`, which Γ holds where a rule or an equation applies it),
  every other item one user sentence's: `fnText` lists those sentences among the user ones (literals
  of the prelude module's axioms, `user_axioms Prelude<Module>`, which `prelude<Module>_eq` states
  are the text's), `fn_shape` as for user sentences only, and `fns_account`: `fnText`'s user-module
  sentences are the function-equation class, and its others those prelude sentences;
- has the no-junk sentence of a sort with generators other than KItem that is not Γ's item as
  written: the item over its generators in the text's order, a permutation of `Semantics.gens`
  (`<sort>TextGens`), `nojunk_<sort>_entailed` (for an open generator's sort also that it is open);
  the probe tries every permutation of a sort of at most 5 generators, and for a larger sort the
  one order the sentence's disjuncts apply the generators in (each disjunct's symbol, or `inj` from
  its sort), taken where the item over that order is the sentence;
- has an overload axiom `f(lift K̄) = lift(g(K̄))` of an overloading symbol f over g (`tieOvlEqB`), or
  a no-confusion sentence of two symbols with values of their argument sorts at which the two have
  one normal form (`tieOvlNcB`; an overloading symbol and a symbol it overloads, the values exhibited
  for g's arguments and lifted to f's): the account's classes in `tieClassesOvl`'s order (`tieClasses`
  with the class overload equation, direction entailed, before no direction); the overload axioms in
  that class with `ovleq_account` and `ovleq_entailed`; the no-confusion sentences in no class,
  listed apart in the account (`ovlRefuted`), with `ovlnc_refuted` (no model of Γ satisfies one, for
  every H). The account of a text with neither lists the classes in `tieClasses`' order;
- has KItem's no-junk sentence over KItem's generators but the injections from sorts the definition
  holds below KItem (`Parse.ReadingNote.tokKItem`; the probe decides it with `kitemOmitB` and the
  item over `kitemOmitGens`, KcoreSpec/TieTokKItem.lean): weaker under tokKItem, in no class, listed
  apart in the account (`tokKItemApart`), with the left-out sorts (`tokKItemSorts`), `tokkitem_text`,
  `tokkitem_entails_item` and `tokkitem_item_in_gamma` (the sentence entails Γ's item, which is Γ's
  for every H), `tokkitem_holds_iff_empty` (in a model of Γ it holds exactly where no left-out sort
  has an element), and, where a left-out sort has a value the reader exhibits (`Parse.exhibit?`),
  `tokkitem_refuted` (Γ with it has no model), else `tokkitem_refuted_with_nonempty` (no model of
  Γ satisfies it with the text's G-nonempty item of a left-out sort). The apartness of the images
  comes from Γ's Cons-Dist items, which Γ holds through the reading's subsort, not from the text;
  no model of the text is claimed or denied. One such sentence per text is stated;
- has the `functional`, same-constructor or different-constructors sentence of a function-overloaded
  generator (an overloading symbol one of whose overloads is a function, `Semantics.fnOvl`; the probe
  decides it with `tieOvlFnFunB`, `tieOvlFnInjB`, `tieOvlFnDistB`, KcoreSpec/TieOvlFn.lean), which Γ
  holds at the arguments no overload covers only (`funUncItem`, `injUncItem`, `distUncItem`): weaker
  under overloadFunction, in no class, listed apart in the account (`ovlFnApart`). Part 1, for every
  H: `ovlfn_text_<i>` (the sentence's kind, sort and generators), `ovlfn_item_in_gamma_<i>` (Γ's item
  at uncovered arguments) and `ovlfn_entails_item_<i>` (in a model of Γ the sentence entails it; a
  no-confusion sentence with the `functional` sentence of its function-overloaded generator, which
  the text states and `ovlFnApart` holds, or the text is refused). Part 2, what it says at covered
  arguments, is the hand section `--hand ovlfn`'s;
- has the `functional` sentence of a parameter symbol no registry hook implements that the text
  declares total (`isParamFunctional`, the class `parameter functional`, direction hypothesis):
  `total_params` (`Definition.totalParams`), `paramfunctional_account`, `paramfunctional_heads`; it is
  owed as `ParamsTotal`, the hypothesis on H the statements take where the tie states `consistent`
  under it, and otherwise a fact of H that no statement takes as a hypothesis. The functional sentence of a
  parameter without `impl` the text does not declare total is refused. A `functional` sentence of a
  sort-parametric symbol over its sort variables, of which such a parameter is an instance (the
  probe's `FQ` lines, `functionalSQ`), is of that class too: it applies the symbol at sort variables,
  a head Γ lacks, and read at the instance's sorts it is the parameter's `functional` sentence;
  `paramfunctional_inst` states each with its instance, `account_absent` and `absent_closed` hold
  it apart (`paramFunctionalSQ`), and where `consistent` is the generated one for every H and one
  value is exhibited of the parameters' result sort, `paramsTotal_witness` and `consistent_witness`
  state an interpretation that meets `ParamsTotal` and a model under it (refused with --chunk, the
  --heads flags, --split, or an overloading symbol).

What the test states (each a kernel decision or a proof from one):
- layer 1: `wf defn = true` (or `coreOK` with the failing conjuncts of `wf` named); the account (the
  class lists, in `tieClasses`' order, partition the user module's sentences); `account_absent` and
  `absent_closed`; where the no-direction class holds equations of projections `project:X`,
  `absent_proj_below` (each X is K, KItem or below KItem in Γ, `GenEqs.projBelowB`, so Γ entails
  what the equation states of its constructor pattern); `attrs_agree`; `sig_origin` and
  `decls_entailed` (by ranges of the lists);
- the acceptance conditions themselves: `noRaw`, `readsConfined_c`, the four obligation lists empty,
  `consistent` for every H;
- by class, the theorems of test/TieEns.lean over the sentences they hold of: the function
  equations (`fn_shape`, `fns_entailed`, `fns_from_text`, `fn_prios`), the constructor sentences
  (`cons_entailed`), the no-junk sentences (`nojunk_trivial_entailed`, `nojunk_items`,
  `nojunk_kitem_entailed`), set idempotence (`idem_refuted`) and the library sample `I -Int 0 = I`
  (`lib166`, `lib166_at_values`) where the text holds that sentence, and `gamma_origin` where
  every premise of Γ has its origin here;
- the idempotence sentence of each other set collection (a definition's own, hooked to SET.concat):
  `own_idem_refuted_<i>` from `Faithful.setColl_idem_refuted_text`, its shape and the collection's
  key value one kernel decision (`own_idem_ok_<i>`).

The classes. A sentence whose text equals one of f2-examples/ens.kompile.kore's user module (up to
`Location`, `Source` and `UNIQUE'Unds'ID` attributes and whitespace) takes that sentence's class in
test/TieEns.lean's account. Any other sentence (`unmapped` in the test) takes its class from what a
probe evaluates of it (a run of the Lean definitions on the text: the heads it applies, each a symbol
with its sort arguments (`appHeadsOf`), against Γ's (`gammaHasHead`),
its place among Γ's function items, `tieConsB`, the constructor items; a symbol the registry interprets
is a registry hook or a parameter symbol a registry hook implements, `MtCellMap:in_keys` with
`MAP.in_keys`; an overloading symbol is a generator, and its functional sentence is of the class
constructor functional where `tieConsB` accepts it, which it does where the symbol overloads no
function) and from its form (kompile's
`// functional`, `// subsort`, `// no confusion` and `// no junk` comments, the `assoc`, `unit`, `idem`,
`priority` and `owise` attributes, set variables, a builtin `Source`); a sentence that neither gives a
class is refused by name. A mapped sentence whose probe class differs from ens's is refused too.
Whether a sentence applies a head Γ lacks is a fact of the text's Γ, not of ens's: a sentence equal
to one of ens's that is in the no-direction class in one of the two texts and not in the other (a
projection that no read sentence of ens applies and a read sentence here does) is not mapped; it
takes its class from the probe and its form.
A sentence of a class with a theorem in test/TieEns.lean that no theorem here holds of is listed in
`uncovered`, with its class, and so is each user lemma: the part of the tie that is left to write by
hand.

What the kernel checks of the classes: that the lists partition the user module (`account`), that
the no-direction class is exactly the sentences applying a head Γ lacks (`account_absent`), and,
by each class theorem, that its list (`fnText`, `ruleText`, `consText`, the no-junk lists) is what
the theorem says. It does not check the other labels: which of the classes without a theorem here
(function functional, hooked functional, collection law, library, set-variable lemma, user lemma,
user lemma at values) a sentence is in, and which of the four constructor classes a sentence of
`consText` is in, rest on ens's account (for a mapped sentence) or on the form read above (for an
unmapped one).
"""
import hashlib, json, os, re, subprocess, sys, tempfile, textwrap, tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
KS = os.path.dirname(os.path.dirname(HERE))          # kcore-spec
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import kfix  # noqa: E402  (the cache of kompiled texts, kompile.txt's hashes)

FX = os.path.join(KS, "test/constructs/fixtures")
KCORE = os.environ.get("KCORE_BIN") or os.path.join(KS, ".lake/build/bin/kcore")
# K 7.1.337's builtin directory, as the f2-examples texts copied from the cache name it
BI = ("/nix/store/18pfm4wc0m4b8phf1x7nwla65iv2s44r-k-7.1.337-4a46d1231473b599c699160132fd6e76a5c46406"
      "/include/kframework/builtin")
ENS_TEXT = os.path.join(KS, "f2-examples/ens.kompile.kore")
ENS_TIE = os.path.join(KS, "test/TieEns.lean")
WRAP = ["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=12G", "-p", "MemorySwapMax=0"]

CLASSES = ["function equation", "rewrite rule", "priority equation", "constructor functional", "subsort",
           "injectivity", "distinctness", "no junk", "function functional", "hooked functional",
           "collection law", "library", "set idempotence", "set-variable lemma", "function law",
           "open generator law", "open generator functional", "parameter functional", "parameter lemma",
           "user lemma", "user lemma at values", "no direction"]
# the classes test/TieEns.lean states a theorem of, sentence by sentence
THEOREM_CLASSES = {"function equation", "rewrite rule", "priority equation", "constructor functional",
                   "subsort", "injectivity", "distinctness", "no junk", "set idempotence"}
CONS_CLASSES = ["constructor functional", "subsort", "injectivity", "distinctness"]
# The classes of the sentences the reader reads as laws or Γ holds for an open generator: a law of
# a function (`Definition.laws`) is no item of Γ and is owed as `FnLaws` (direction hypothesis); an
# open generator's law is Γ's law item (`lawItemsK`, direction equal); an open generator's
# functional sentence is no item of Γ and is owed at values as `OpenTotal` (direction hypothesis).
LAW_FN_CLASS = "function law"
LAW_OPEN_CLASS = "open generator law"
OPEN_FUNCTIONAL_CLASS = "open generator functional"
# The class of the `functional` sentence of a parameter symbol no registry hook interprets that the
# text declares total (`isParamFunctional`, `Definition.totalParams`): the reader reads it as that
# declaration; Γ states the parameter's graph at values from the interpretation, so the sentence holds
# at values where H gives the parameter a value at every argument list of its sorts, which the
# statements take as the hypothesis `ParamsTotal` (direction hypothesis).
PARAM_FUNCTIONAL_CLASS = "parameter functional"
# The class of a lemma the reader leaves out of Γ (or a `simplification` sentence of K's builtin
# library, of which Γ holds no item) whose truth at values reads a value the interpretation gives: by
# its shape where it applies a parameter symbol no registry hook interprets (`isParamLemma`,
# `isLibParamLemma`), or named by `--reads-h` where it applies a function at argument lists none of
# its clauses decides (Γ states the function's rest from H) or a hook at a point its text leaves open,
# the probe deciding `appliesHRead` of it. Its truth depends on the interpretation, so it is owed as a
# hypothesis on H (direction hypothesis), at values: Γ states the parameter's graph, a function's rest
# and a hook's open point at values only (`ΓDomains`, `ΓFallback`), so a model of Γ may hold an element
# of an unconfined sort that is no value's, at which no item of Γ constrains them, and the sentence at
# every valuation can fail there at every H. The tie of
# a text with one owes one H at which `FnHyp` holds and every one of them holds at the
# valuations sending its variables to values (`ParamLemmaWitnessAtValues`, `EntailsAtValues`), since
# a hypothesis no H satisfies would tie a text without a model.
PARAM_LEMMA_CLASS = "parameter lemma"
# The classes of a lemma of a user's file that the reader leaves out of Γ (inert simplification),
# that applies no parameter symbol without `impl` and that `--reads-h` does not name: owed for every
# H. `user lemma` (direction entailed): Γ entails it at every valuation; `user lemma at
# values` (direction atValues): it holds at the valuations sending its variables to values, because
# it rests on an interpreted symbol's graph, which Γ states at values. Neither has a generated
# theorem: the tie states what is owed (`UserLemmaEntailed`, `UserLemmaAtValues`), proved by hand.
USER_LEMMA_CLASS = "user lemma"
USER_LEMMA_VALUES_CLASS = "user lemma at values"
USER_LEMMA_CLASSES = (USER_LEMMA_CLASS, USER_LEMMA_VALUES_CLASS)
# the name of the projection `project:X` of a sort X is this prefix and X
PROJ_PREFIX = "Lblproject'Coln'"
# The sentences of an overloading symbol and a symbol it overloads. The overload axiom
# `f(lift K̄) = lift(g(K̄))` is the class `overload equation` (direction entailed): Γ's overload item
# states it at every element, the sentence within f's result sort, and Γ entails the sentence
# (`tieOvlEq_entailed`, where `tieOvlEqB` holds). That class is not one of `tieClasses`: the account
# of a text with such a sentence lists its classes in `tieClassesOvl`'s order (KcoreSpec/TieOvlEq.lean,
# the class before no direction), every other text's account lists `tieClasses`. The no-confusion sentence of
# two such symbols states them disjoint where the overload axiom equates them: Γ refutes it
# (`tieOvlNc_refuted`, where `tieOvlNcB` holds and `tieConsB` does not). It is in no class (a sentence
# the reader can decide contradicts what the semantics states of its symbols claims none): the account
# lists it apart (`ovlRefuted`), with the theorem that no model of Γ satisfies it.
OVL_EQ_CLASS = "overload equation"
OVL_NC = "refuted, no class"
# KItem's no-junk sentence that leaves out the injections from sorts the definition holds below KItem
# (`Parse.ReadingNote.tokKItem`; the probe's `omit`, where `kitemOmitB` holds): Γ holds the sorts
# below KItem, so its no-junk item of KItem has a generator the sentence lacks. The sentence entails
# that item (`kitemOmit_entails_item`), not conversely: in a model of Γ it holds exactly where none
# of the left-out sorts has an element (`kitemOmit_holds_iff_empty`), the elements' images being
# apart from the listed injections' by Γ's Cons-Dist items, which exist through the reading's
# subsort. It is in no class of `tieClasses`: the account lists it apart (`tokKItemApart`), with
# those theorems and, where a left-out sort has a value the reader exhibits, that Γ with it has no
# model (`kitemOmit_refuted_exhibit`), else that no model of Γ satisfies it with the text's
# G-nonempty item of a left-out sort (`kitemOmit_refuted_nonempty`).
TOK_OMIT = "weaker under tokKItem, listed apart"
# The `functional`, same-constructor and different-constructors sentences of a function-overloaded
# generator (an overloading symbol one of whose overloads is a function, `Semantics.fnOvl`; the
# probe's `ovlFn`, from `tieOvlFnFunB`, `tieOvlFnInjB`, `tieOvlFnDistB`). Γ holds each at the
# arguments no overload covers only (`funUncItem`, `injUncItem`, `distUncItem`); at a covered
# argument the sentence says what the overloaded function's values are, which Γ states only through
# that function's equations. It is in no class of `tieClasses`: the account lists it apart
# (`ovlFnApart`). Part 1, for every H: the sentence, with the `functional` sentence it is joint with,
# entails Γ's item at uncovered arguments (`tieOvlFn*_weaker_Γ`), which is Γ's. Part 2, what it says
# at covered arguments, is written by hand (`--hand ovlfn=FILE`), per sentence one of: the sentence at
# values for every H, its refutation for every H (listed in `ovlFnRefuted`), or a hypothesis on H it
# is owed under, with an H at which the hypothesis holds and one at which it fails.
OVL_FN = "weaker under overloadFunction, listed apart"


class Refused(Exception):
    pass


def nested(s):
    """`[[1], [2, 3]]` as a list of lists of numbers."""
    s = s.strip()
    if s in ("", "[]"):
        return []
    return [[int(x) for x in re.findall(r"\d+", g)] for g in re.findall(r"\[([^\[\]]*)\]", s[1:-1])]


# names a generated file defines or reads, which a name made from the text must not take
RESERVED = {"c", "cH", "kore", "defn", "U", "trS", "fn", "f", "at", "by", "do", "fun", "let", "in", "if", "then",
            "else", "have", "show", "from", "end", "def", "theorem", "match", "with", "open", "namespace", "where",
            "instance", "structure", "class", "import", "names", "classes", "consText", "fnText", "ruleText",
            "ovlEqText", "ovlNcText", "ovlRefuted", "tokKItemApart", "tokKItemSorts", "tokKItemGens",
            "ovlFnApart", "ovlFnText", "ovlFnRefuted",
            "lawText", "lawIdx", "callOrder", "Pre", "Families", "hasSym", "declItems", "plainSorts", "plainSyms",
            "fnFunIdx", "fnFunText", "fnFunOK"}


def short_sym(n):
    """A symbol's name without kompile's `Lbl` prefix, where that is a plain identifier."""
    s = n[3:] if n.startswith("Lbl") else n
    return s[:1].lower() + s[1:] if re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", s) else None


def ident(base, fallback, taken):
    """`base` where it is free, else `fallback` (made free); the name is then taken."""
    n = base if base and base not in taken else fallback
    while n in taken:
        n += "'"
    taken.add(n)
    return n


def law_what(idx, raws, sents):
    """What the law sentences state, by their attributes: `the associativity of `f``, …"""
    seen = {}
    for i in idx:
        f = short_sym(sents[i]["eh"]) or sents[i]["eh"]
        r = raws.get(i, "")
        k = "associativity" if "assoc{}()" in r else "idempotence" if "idem{}()" in r else "unit" if "unit{}()" in r else ""
        seen[(k, f)] = seen.get((k, f), 0) + 1
    out = []
    for (k, f), n in seen.items():
        if k in ("associativity", "idempotence"):
            out.append(f"the {k} of `{f}`")
        else:
            out.append(f"{'a' if n == 1 else numword(n)} {k + ' ' if k else ''}law{'' if n == 1 else 's'} of `{f}`")
    return ", ".join(out)


NUMWORDS = ["no", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine"]


def numword(n):
    return NUMWORDS[n] if n < len(NUMWORDS) else str(n)


# ---------------------------------------------------------------------------------------------
# The sentences of a text, as findings/FIX-core-wave-A-axmap.py reads them

def axioms(text):
    """(index, module, normalised text) of each axiom, index counted from 1 over the whole text,
    the text with whitespace runs made one space and the Location, Source and UNIQUE'Unds'ID
    attributes dropped."""
    out, cur, mod = [], None, None
    for line in text.split("\n"):
        m = re.match(r"\s*module (\S+)", line)
        if m and not line.strip().startswith("//"):
            mod = m.group(1)
        if re.match(r"\s*axiom\s*\{", line):
            if cur:
                out.append(cur)
            cur = [mod, line]
        elif cur is not None:
            if line.strip() == "" or re.match(r"\s*(sort|symbol|hooked-sort|hooked-symbol|alias|endmodule|import|//)", line):
                out.append(cur)
                cur = None
            else:
                cur.append(line)
    if cur:
        out.append(cur)
    res = []
    for i, a in enumerate(out):
        s = re.sub(r"\s+", " ", " ".join(a[1:]))
        raw = s
        s = re.sub(r"org'Stop'kframework'Stop'attributes'Stop'(Location|Source)\{\}\(\"[^\"]*\"\)(, )?", "", s)
        s = re.sub(r"UNIQUE'Unds'ID\{\}\(\"[^\"]*\"\)(, )?", "", s)
        res.append((i + 1, a[0], s, raw))
    return res


def user_axioms(text):
    ax = axioms(text)
    um = ax[-1][1]
    return um, [a for a in ax if a[1] == um]


def ens_classes():
    """test/TieEns.lean's account: index -> class."""
    t = open(ENS_TIE).read()
    body = t[t.index("def classes : List (String × List Nat) :="):]
    body = body[:body.index("/-- The indices of a class. -/")]
    out = {}
    for name, nums in re.findall(r'\("([^"]+)", \[([^\]]*)\]\)', body):
        for n in re.findall(r"\d+", nums):
            out[int(n)] = name
    return out


# ---------------------------------------------------------------------------------------------
# The text, the account and the obligations, natively

def camel(name):
    return "".join(p[:1].upper() + p[1:] for p in re.split(r"[-_]", name))


def restored_text(name):
    h = kfix.recorded_sha(name)
    if not h and kfix.conf(name).get("kore"):
        # a fixture of a KORE text kompile does not write (fixture.toml `kore`): the text itself, which
        # its kompile.txt records by sha256 (`kfix.py run`)
        kp = kfix.conf(name)["kore"]
        kt = os.path.join(FX, name, "kompile.txt")
        m = re.search(r"^definition\.kore sha256: (\w+)$", open(kt).read() if os.path.exists(kt) else "", re.M)
        if not os.path.isfile(os.path.join(KS, kp)):
            raise Refused(f"{name}: fixture.toml names the KORE text {kp}, which does not exist")
        t = open(os.path.join(KS, kp)).read()
        if not m or hashlib.sha256(t.encode()).hexdigest() != m[1]:
            raise Refused(f"{name}: the KORE text {kp} is not the one kompile.txt records (`kfix.py run {name}`)")
        return t
    if not h:
        raise Refused(f"{name}: kompile.txt records no kompiled text (an error fixture, or not run)")
    t = kfix.recorded_text(name)
    if t is None:
        raise Refused(f"{name}: the kompiled text of sha256 {h} is neither in .lake/kfix nor in the cache "
                      f"{kfix.CACHE} (`kfix.py run {name}` or `kfix.py cache-import`)")
    rel = f"kcore-spec/test/constructs/fixtures/{name}"
    out = t.replace("BUILTIN/", BI + "/").replace("FIXTURE/", rel + "/")
    back = out.replace(BI + "/", "BUILTIN/").replace(rel + "/", "FIXTURE/")
    if hashlib.sha256(back.encode()).hexdigest() != h:
        raise Refused(f"{name}: the text with its paths restored does not write back to sha256 {h}")
    return out


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def account_check(name, path):
    a = run([KCORE, "account", path], cwd=KS)
    got = a.stdout + a.stderr
    want = open(os.path.join(FX, name, "account.txt")).read()
    cut = lambda s: [l for l in s[s.find("\nuser module"):].split("\n") if l and l != "(exit 0)"]
    if a.returncode != 0 or "\nuser module" not in "\n" + got:
        raise Refused(f"{name}: `kcore account` fails on the text: {got.strip()[-400:]}")
    if cut("\n" + got) != cut("\n" + want):
        raise Refused(f"{name}: `kcore account` of the text differs from the fixture's account.txt (stale fixture or binary)")
    m = re.search(r"^parse: ok; wf (\w+); failing: \[(.*)\]$", got, re.M)
    if not m:
        raise Refused(f"{name}: the account prints no `parse: ok` line")
    wf = m[1] == "true"
    failing = [x.strip() for x in m[2].split(",") if x.strip()]
    m2 = re.search(r"^coreOK: (\w+); failing: \[(.*)\]$", got, re.M)
    if not m2 or m2[1] != "true":
        raise Refused(f"{name}: coreOK fails ({m2[0] if m2 else 'no coreOK line'})")
    if re.search(r"^refused by the account: (\d+)$", got, re.M)[1] != "0":
        raise Refused(f"{name}: the account refuses sentences")
    return wf, failing


# The forms `kcore gen --core` states the obligations in (KcoreGen.genFnHyp): without a parameter
# symbol no hook implements, `Obl : Prop := K defn.sem callOrder []`; with one, the H form
# `Obl (H : HookParams) : Prop := K (defn.sem.withHooks H) callOrder defn.totalParams`, behind
# `OpenLaws (defn.sem.withHooks H) →` where a parameter is an open generator. K is `FnObligations`
# for a plain definition and `FnFacts` otherwise (`OpenDecided` then proved from `owed_rules` and
# `owed_clauses`).
OBL_FORMS = [
    (r"FnObligations defn\.sem callOrder \[\]", "FnObligations", False),
    (r"FnFacts defn\.sem callOrder \[\]", "FnFacts", False),
    (r"FnObligations \(defn\.sem\.withHooks H\) callOrder defn\.totalParams", "FnObligations", True),
    (r"FnFacts \(defn\.sem\.withHooks H\) callOrder defn\.totalParams", "FnFacts", True),
    (r"OpenLaws \(defn\.sem\.withHooks H\) → FnFacts \(defn\.sem\.withHooks H\) callOrder defn\.totalParams",
     "FnFacts", True),
]


def named_list(src, thm):
    """The numbers of the list a `theorem THM : … =\n    [..] :=` of `kcore gen`'s FnHyp modules
    states (its entries' comments and a type ascription dropped), or None without that theorem."""
    m = re.search(rf"^theorem {thm} : .*?=\s*(\(\[\] : [^)]*\)|\[.*?\])", src, re.M | re.S)
    if not m:
        return None
    return [] if m[1].startswith("(") else [int(x) for x in re.findall(r"\d+", re.sub(r"/-.*?-/", "", m[1]))]


def obligations(name, path, hand=False):
    """What `kcore gen --core` names of the text: the obligation form, the call order, the
    functions its agreement list names, whether it names a clause's match independence (`match`) and
    whether it owes a rule's or clause's condition (`owed`), the held-named functions (`held`,
    `held_names`) and the `[total]` functions whose totality is owed (`total`, `total_names`).
    Refused: a form not in OBL_FORMS, termination named; without `hand` (a consistency section
    written by hand that proves them), totality named, a held-named function (`Held`), a match
    independence named or an owed condition (`Owed`)."""
    with tempfile.TemporaryDirectory(prefix="tiegen-") as d:
        g = run([KCORE, "gen", path, d, "TieGenProbe", "--core"], cwd=KS)
        if g.returncode != 0:
            raise Refused(f"{name}: `kcore gen --core` fails: {(g.stdout + g.stderr).strip()[-400:]}")
        fh = open(os.path.join(d, "TieGenProbe/FnHyp.lean")).read()
        order = open(os.path.join(d, "TieGenProbe/FnHyp/Order.lean")).read()
        mods = {}
        for m in ("Term", "Total", "Agree", "Match", "Owed", "Held"):
            p = os.path.join(d, f"TieGenProbe/FnHyp/{m}.lean")
            mods[m] = open(p).read() if os.path.exists(p) else ""
    form = None
    for rx, kind, hform in OBL_FORMS:
        if re.search(rf"^abbrev Obl(?: \(H : HookParams\))? : Prop := {rx}$", fh, re.M):
            form = dict(kind=kind, hform=hform)
    if form is None and re.search(r"^theorem clausesPreTop_false : defn\.sem\.clausesPreTop = false", fh, re.M):
        if not hand:
            raise Refused(f"{name}: a clause's predicate is not \\top (`clausesPreTop_false`): `kcore gen --core` "
                          f"takes `FnHyp` itself as a hypothesis and states no `Obl`; the consistency section goes in "
                          f"--hand consistency")
        form = dict(kind="FnHyp", hform=False, prehyp=True)
    if form is None:
        m = re.search(r"^abbrev Obl.*$", fh, re.M)
        raise Refused(f"{name}: the obligations are in a form tiegen does not state ({m[0] if m else 'no Obl'})")
    form["held"] = bool(re.search(r"^abbrev Held\b", fh, re.M))
    hm = re.search(r"^theorem held_named : .*?=\s*(\[.*?\])", mods["Held"], re.M | re.S)
    form["held_names"] = re.findall(r"\d+ /- (.*?) -/", hm[1]) if hm else []
    if form["held"] and not hand:
        raise Refused(f"{name}: a held-named function (`kcore gen --core` states `Held`): its proof goes in "
                      f"--hand consistency")
    if re.search(r"^abbrev Owed\b", fh, re.M) and not hand:
        raise Refused(f"{name}: an owed condition (`kcore gen --core` states `Owed`): its proof goes in "
                      f"--hand consistency")
    lists = {k: named_list(mods[m], k) for k, m in (("term_named", "Term"), ("total_named", "Total"),
                                                   ("agree_named", "Agree"), ("match_named", "Match"))}
    if any(v is None for v in lists.values()):
        raise Refused(f"{name}: `kcore gen --core` states no list of {[k for k, v in lists.items() if v is None]}")
    others = [k for k in ("term_named",) + (() if hand else ("total_named", "match_named")) if lists[k]]
    if others:
        raise Refused(f"{name}: an owed fact other than an agreement ({', '.join(others)} not empty)"
                      + ("" if hand or not set(others) <= {"total_named", "match_named"}
                         else ": its proof goes in --hand consistency"))
    form["match"] = bool(lists["match_named"])
    # the clauses it names, each a pair (function, clause position) of `matchObligationsL`
    form["match_n"] = len(lists["match_named"]) // 2
    form["total"] = lists["total_named"]
    tm = re.search(r"^theorem total_named : .*?=\s*(\[.*?\])", mods["Total"], re.M | re.S)
    form["total_names"] = re.findall(r"\d+ /- (.*?) -/", tm[1]) if tm else []
    form["agree"] = lists["agree_named"]
    am = re.search(r"^theorem agree_named : .*?=\s*(\[.*?\])", mods["Agree"], re.M | re.S)
    form["agree_names"] = re.findall(r"\d+ /- (.*?) -/", am[1]) if am else []
    form["owed"] = form["kind"] == "FnFacts" and (named_list(mods["Owed"], "owed_rules") != [] or
                                                  named_list(mods["Owed"], "owed_clauses") != [])
    if form.get("prehyp"):
        # `FnHyp` a hypothesis: the owed conditions are those the package's Owed module lists, if any
        form["owed"] = any(named_list(mods["Owed"], k) not in (None, []) for k in ("owed_rules", "owed_clauses"))
    if form["owed"] and not hand:
        raise Refused(f"{name}: a rule's or clause's condition is owed (owed_rules, owed_clauses): its proof goes "
                      f"in --hand consistency")
    co = re.search(r"def callOrder : List Nat := (\[[^\]]*\])", order)
    form["call_order"] = re.sub(r"/-.*?-/", "", co[1]).replace(" ", "")
    form["order_list"] = "[" + ", ".join(re.findall(r"\d+", form["call_order"])) + "]"
    return form


PROBE = r'''import KcoreSpec
open KCore ML Faithful KoreAML
@READINGS_DEFS@
@SQDEF@
def tgOrTopBot (S : P) : P := conjList [] ⇒ (sOr S (sTop S) (sBot S) ≡ inhOf S)
def tgRuleParts : Kore.Pattern → Option (Kore.KSort × Kore.Pattern × Kore.Pattern × Kore.Pattern × Kore.Pattern)
  | .rewrites C (.and _ [l, t, x]) r => some (C, l, t, x, r)
  | _ => none
def tgDropThird (p : Kore.Pattern) : Kore.Pattern :=
  match tgRuleParts p with
  | some (C, l, t, _, r) => .rewrites C (.and C [l, t]) r
  | none => p
def tgRuleCompParts : Kore.Pattern → Option (Kore.KSort × Kore.Pattern × Kore.Pattern × Kore.Pattern × Kore.Pattern × Kore.Pattern)
  | .rewrites C (.and _ [l, t, .not _ n, x]) r => some (C, l, t, n, x, r)
  | _ => none
def tgMinusComp (p : Kore.Pattern) : P :=
  match tgRuleCompParts p with
  | some (C, l, t, _, _, r) =>
    let tb := tableOf [] p
    conjList (((freeOf [] p).eraseDups).map (guardOf tb)) ⇒
      (tr ⟨tb, []⟩ (.rewrites C (.and C [l, t]) r) ≡ inhOf (trSort tb C))
  | none => (trAxiom [] [] ⟨0, "kernel", ⟨[], p, []⟩⟩).pat
def tgVarRelB : List (EVar × EVar) → EVar → EVar → Bool
  | [], x, y => decide (x = y)
  | (a, b) :: env, x, y => if x = a then decide (y = b) else if y = b then false else tgVarRelB env x y
def tgAlphaB {𝕊 : Type} [DecidableEq 𝕊] : List (EVar × EVar) → Pattern 𝕊 → Pattern 𝕊 → Bool
  | env, .evar x, .evar y => tgVarRelB env x y
  | _, .svar X, .svar Y => decide (X = Y)
  | _, .bottom, .bottom => true
  | _, .symbol s, .symbol t => decide (s = t)
  | env, .application p q, .application p' q' => tgAlphaB env p p' && tgAlphaB env q q'
  | env, .implication p q, .implication p' q' => tgAlphaB env p p' && tgAlphaB env q q'
  | env, .existential x p, .existential y q => tgAlphaB ((x, y) :: env) p q
  | env, .mu X p, .mu Y q => decide (X = Y) && tgAlphaB env p q
  | _, _, _ => false
def tgGenLit : KCore.Gen → String
  | .ctor k => s!".ctor ⟨{k.name}, {k.args}, {k.result}⟩"
  | .inj a => s!".inj {a}"
def tgFreeEV {𝕊 : Type} : List EVar → Pattern 𝕊 → List EVar
  | bound, .evar x => if x ∈ bound then [] else [x]
  | _, .svar _ => []
  | _, .bottom => []
  | _, .symbol _ => []
  | bound, .application p q => tgFreeEV bound p ++ tgFreeEV bound q
  | bound, .implication p q => tgFreeEV bound p ++ tgFreeEV bound q
  | bound, .existential x p => tgFreeEV (x :: bound) p
  | bound, .mu _ p => tgFreeEV bound p
partial def tgPerms : List Nat → List (List Nat)
  | [] => [[]]
  | l => l.flatMap fun x => (tgPerms (l.erase x)).map (x :: ·)
def tgFnAxioms (c : Semantics) : List Kore.Axiom :=
  c.allFns.flatMap fun f => (fnEquationsK c f).filterMap fun
    | .axiom a => some a
    | _ => none
/-- The runs of equal consecutive strings of a list, from position `j`: `(first position, length, string)`. -/
def tgRuns : Nat → List String → List (Nat × Nat × String)
  | _, [] => []
  | j, u :: us =>
    match tgRuns (j + 1) us with
    | (j', n, u') :: rest => if u' == u then (j, n + 1, u) :: rest else (j, 1, u) :: (j', n, u') :: rest
    | [] => [(j, 1, u)]
def tgMinusNeg (a : Kore.Axiom) : P :=
  match TiePair.negParts a.pattern with
  | some (R, _, prem, concl) =>
    let t := tableOf a.sortVars a.pattern
    conjList (((a.sortVars.map sortVarKey ++ freeOf [] a.pattern).eraseDups).map (guardOf t)) ⇒
      (tr ⟨t, []⟩ (.implies R prem concl) ≡ inhOf (trSort t R))
  | none => (trAxiom [] [] ⟨0, "kernel", a⟩).pat
def tgNjBody : Kore.Pattern → Kore.Pattern
  | .exist _ _ b => tgNjBody b
  | p => p
/-- The generator a disjunct of a no-junk sentence applies: its symbol, or `inj` from its sort. -/
def tgNjIsGen (g : KoreAML.Gen) (d : Kore.Pattern) : Bool :=
  match g, tgNjBody d with
  | .ctor k, .app h _ _ => h.ident.name == k.name
  | .inj a, .app h (s0 :: _) _ => h.ident.name == "inj" && s0 == KoreAML.srt a
  | _, _ => false
/-- The positions in `gs` of the generators the disjuncts apply, in the disjuncts' order, the closing
`\bottom` dropped; none where a disjunct applies none of them. -/
def tgNjOrder (gs : List KoreAML.Gen) : List Kore.Pattern → Option (List Nat)
  | [] => some []
  | [.bottom _] => some []
  | d :: ds => do
    let j ← (List.range gs.length).find? fun j => (gs[j]?.map (tgNjIsGen · d)).getD false
    let rest ← tgNjOrder gs ds
    pure (j :: rest)

#eval show IO Unit from do
  let input ← IO.FS.readFile "@PATH@"
  let k ← match Kore.parseDefinition input with
    | .ok k => pure k
    | .error e => throw (IO.userError s!"KORE read error {e}")
  let d ← match Parse.parse k with
    | .ok d => pure d
    | .error r => throw (IO.userError s!"KCore's parse refuses it: {r.toText}")
  let c := d.sem
  let trS := fun (ad : AxiomDecl) => trAxiom k.symbolDecls k.aliasNames ad
  let fis := fnItems c
  let ks := kernelSyms c
  let ci := consItemsK c
  let has := fun (n : String) => ks.any (fun g => c.symName g.name == n)
  let gh := gammaHeads c
  let hasHead := fun (h : String × List Kore.KSort) => gh.any fun g => decide (g = h)
  let afs := c.allFns
  let css := c.ctorSigs
  let isFn := fun (n : String) => afs.any (c.symName ·.label == n)
  let isCtor := fun (n : String) => css.any (c.symName ·.name == n)
  let isHook := fun (n : String) => hookSigs.any (c.symName ·.name == n)
  let isImplParam := fun (n : String) => c.params.any fun k => c.symName k.sig.name == n && k.impl.isSome && !k.raw
  let isOvlN := fun (n : String) => c.ovlSigs.any (c.symName ·.name == n)
  let kind := fun (n : String) => if isFn n then "fn" else if isCtor n then "ctor" else if isHook n || isImplParam n then "hook" else if isOvlN n then "ovl" else if has n then "other" else "absent"
  let kg := (gensInOrder c d.pres Srt.kitem).map (Gen.toK c)
  let kitemPat := (KoreAML.Cons.noJunkItem (c.sortName Srt.kitem) kg).pat
  let tsig := (Theory.ofDefinition k).signature
  let sigFrom0 := fun (it : Item) => tsig.any (·.pat == it.pat) || surplusItem k it
  let sigFrom := fun (it : Item) => sigFrom0 it || KoreAML.instItem k it
  let hasSym := has
  let plainSyms := k.symbolDecls.filter fun sd => sd.params.isEmpty && hasSym sd.name
  let plainSorts := k.sortDecls.filter (·.params.isEmpty)
  let si := sigItems c
  let declItems := plainSorts.map sortConstantItem ++ plainSyms.map arityItem
  IO.println s!"H readsConfined {c.readsConfined}"
  IO.println s!"H plainSymNames {plainSyms.map (·.name)}"
  IO.println s!"H wf {wf d}"
  IO.println s!"H coreOK {c.coreOK}"
  IO.println s!"H attrsAgree {attrsAgree k d}"
  IO.println s!"H shapesOK {c.shapesOK}"
  IO.println s!"H rawParams {(c.params.filter (·.raw)).length}"
  IO.println s!"H nFnItems {fis.length}"
  IO.println s!"H nRuleItems {(ruleItems c).length}"
  IO.println s!"H nSig {si.length}"
  IO.println s!"H sigAll {si.all sigFrom}"
  IO.println s!"H sigBad {(si.zip (List.range si.length)).filter (!sigFrom ·.1) |>.map (·.2)}"
  let nextIt := (KoreAML.nextArityItem [] (srtOf c topCellSort)).pat
  IO.println s!"H sigBadNext {(si.filter (!sigFrom ·)).all (·.pat == nextIt)}"
  IO.println s!"H sigInst {(si.zip (List.range si.length)).filter (fun p => !sigFrom0 p.1 && KoreAML.instItem k p.1) |>.map (·.2)}"
  -- each item's origin (`--sig-positions`): its first position in the text's signature, else the
  -- registry sort or the hooked symbol of `hookSigs` whose surplus item it is (`surplusItem`'s
  -- disjuncts), else next's arity
  if @SIGPOS@ then
    for it in si do
      match tsig.findIdx? (·.pat == it.pat) with
      | some j => IO.println s!"SP t {j}"
      | none =>
        let rs := (List.range nRegSorts).find? fun s =>
          let n := "Sort" ++ regSortNames.getD s ""
          !(k.sortDecls.any fun sd => sd.name == n && sd.params.isEmpty) &&
            it.pat == (KoreAML.sortConstantItem ⟨n, [], false⟩).pat
        let hs := (List.range hookSigs.length).find? fun j => (hookSigs[j]?).any fun h =>
          let n := regSymNames.getD h.name ""
          !(k.symbolDecls.any fun sd => sd.name == n && sd.params.isEmpty) &&
            it.pat == (KoreAML.arityItem ⟨n, [], h.args.map regSrtK, regSrtK h.result, false, []⟩).pat
        match rs, hs with
        | some s, _ => IO.println s!"SP s {s}"
        | none, some j => IO.println s!"SP h {j}"
        | none, none => IO.println s!"SP {if it.pat == nextIt then "n" else "x"}"
  IO.println s!"H textNext {k.axiomDecls.any fun ad => !(nextSortsOf ad.ax.pattern).isEmpty}"
  IO.println s!"H nDecl {declItems.length}"
  IO.println s!"H declAll {declItems.all fun it => si.any (·.pat == it.pat)}"
  -- each declaration item's first position in Γ's signature (`--decl-positions`)
  if @DECLPOS@ then
    for it in declItems do
      IO.println s!"DP {(si.findIdx? (·.pat == it.pat)).map toString |>.getD "x"}"
  IO.println s!"H declCounts {k.sortDecls.length} {plainSorts.length} {k.symbolDecls.length} {plainSyms.length} {(k.symbolDecls.filter fun sd => !sd.params.isEmpty).length} {(k.symbolDecls.filter fun sd => sd.params.isEmpty && !hasSym sd.name).length}"
  IO.println s!"H kitemCons {decide (Srt.kitem ∈ consSorts c)} {(c.gens Srt.kitem).isEmpty}"
  IO.println s!"H kitemPerm {kg.isPerm ((c.gens Srt.kitem).map (Gen.toK c))} {decide ((c.gens Srt.kitem).map (Gen.toK c) ≠ kg)}"
  IO.println s!"H fnPrios {(afs.flatMap (fun f => f.clauses.map (·.prio)))}"
  let us := k.axiomDecls.filter (·.module == "@MOD@")
  let usP := us.map fun ad => let q := (trS ad).pat; (ad, q, (tgFreeEV [] q).eraseDups)
  let nmK := Parse.namesOf k
  let scK := match k.modules.getLast? with
    | some m => Parse.scan m.sentences
    | none => Parse.scan []
  let ixOf := fun (q : P) => (usP.filter fun (_, p, _) => p == q).map (·.1.index)
  -- the text's selector-domain axioms without their places, for `Parse.carriedIn` below
  let tgDoms : List Kore.Sentence := match k.modules.getLast? with
    | some m => (m.sentences.filter fun t => match t with
        | .axiom a => (Parse.projectionDomain? a).isSome
        | _ => false).map Parse.bare
    | none => []
  IO.println s!"H hasParams {c.params.any (·.impl.isNone)}"
  IO.println s!"H totalParams {d.totalParams.map c.symName}"
  IO.println s!"H noImplParams {(c.params.filter fun p => p.impl.isNone && !p.raw).map (c.symName ·.sig.name)}"
  IO.println s!"H totalNil {decide (c.totalObligationsRP @ORDER@ [] = [])}"
  IO.println s!"H totalTp {decide (c.totalObligationsRP @ORDER@ d.totalParams = [])}"
  let tgTotV := ((c.params.find? fun k => d.totalParams.contains k.sig.name).bind fun k =>
    Parse.exhibit? c k.sig.result).getD default
  IO.println s!"H totalWit {ParamSchema.constTotal c d.totalParams tgTotV}"
  for ad in us do
    for p in d.totalParams.map c.symName do
      if tgFunctionalSQ p ad.ax then IO.println s!"FQ {ad.index}\t{p}"
  IO.println s!"H attrsParts {AttrsAgree.ctors k c} {AttrsAgree.fns k c} {AttrsAgree.hooks k c} {AttrsAgree.colls k c} {AttrsAgree.prios k d}"
  -- the clauses read from a `symbol-overload` axiom (priority 0, which the reading gives and no attribute
  -- states), by (function name, position), and the user module's overload axioms that are equations of
  -- those functions: `prios` with both left out (`AttrsAgree.priosBut`)
  let outCl := (c.fns.zip d.pres.fns).flatMap fun (f, fp) =>
    (fp.clauses.zipIdx.filter (·.1.overload.isSome)).map fun (_, i) => (c.symName f.label, i)
  let outAx := (k.axiomDecls.filter fun ad => ad.module == "@MOD@" && AttrsAgree.has ad.ax.attributes "symbol-overload" &&
    outCl.any fun p => AttrsAgree.eqnHeadIs p.1 ad.ax.pattern).map (·.index)
  let offs := (c.allFns.foldl (fun (acc : List (String × Nat) × Nat) f =>
    (acc.1 ++ [(c.symName f.label, acc.2)], acc.2 + f.clauses.length)) ([], 0)).1
  -- the pins of `TiePair.fnTextMany` (position in `clauseKeys c`, sentence index): a run of two or
  -- more consecutive clauses of a function with one equation's id (`ClausePres.info`: the clauses one
  -- equation is read as), each pinned to the user sentence of that id; and each clause read from a
  -- `symbol-overload` axiom (whose clauses hold no id of their own), pinned to that axiom
  let fpOffs := ((c.fns.zip d.pres.fns).foldl (fun (acc : List (Fn × FnPres × Nat) × Nat) (f, fp) =>
    (acc.1 ++ [(f, fp, acc.2)], acc.2 + f.clauses.length)) ([], 0)).1
  let splitGroups : List (String × Nat × Nat × Option Nat × Nat) := fpOffs.flatMap fun (f, fp, o) =>
    ((tgRuns 0 (fp.clauses.map fun cp => if cp.overload.isSome then "" else cp.info.uid)).filter
      fun (_, n, u) => n ≥ 2 && u != "").map fun (p, n, u) =>
      (c.symName f.label, p, n, (us.find? fun (ad : AxiomDecl) => AttrsAgree.uidOf ad.ax.attributes == some u).map (·.index), o + p)
  let ovlPins : List (String × Nat × Option Nat × Nat) := fpOffs.flatMap fun (f, fp, o) =>
    (fp.clauses.zipIdx.filterMap fun ((cp : ClausePres), (i : Nat)) => cp.overload.map fun g => (i, g)).map fun (i, g) =>
      (c.symName f.label, i, (us.find? fun (ad : AxiomDecl) => AttrsAgree.eqnHeadIs (c.symName f.label) ad.ax.pattern &&
        (Parse.overloadSyms? ad.ax.attributes).map (·.2) == some g).map (·.index), o + i)
  let pins : List (Nat × Nat) := (splitGroups.flatMap fun (_, _, n, i, j0) => match i with
      | some i => (List.range n).map fun m => (j0 + m, i)
      | none => []) ++
    ovlPins.filterMap fun (_, _, i, j) => i.map fun i => (j, i)
  IO.println s!"H splitGroups {splitGroups.map fun (n_, p, k, i, j0) => s!"{n_}\t{p}\t{k}\t{i.map toString |>.getD "none"}\t{j0}"}"
  IO.println s!"H ovlPins {ovlPins.map fun (n_, p, i, j) => s!"{n_}\t{p}\t{i.map toString |>.getD "none"}\t{j}"}"
  IO.println s!"H pins {pins}"
  IO.println s!"H pinsMissing {(splitGroups.filter (·.2.2.2.1.isNone)).length + (ovlPins.filter (·.2.2.1.isNone)).length}"
  IO.println s!"H pinsOK {TiePair.pinsOK c us pins}"
  -- `prios` with the overload clauses and axioms left out and, of each run of clauses one equation
  -- is read as, every clause but the first (`priosSplitCl`, Γ's items `priosSplitJ`): the equation
  -- states one priority, which the positional `fn_prios` states of every clause of the run
  let splitCl := splitGroups.flatMap fun (n_, p, k, _, _) => (List.range (k - 1)).map fun m => (n_, p + 1 + m)
  IO.println s!"H priosOutCl {outCl.map fun p => s!"{p.1}\t{p.2}"}"
  IO.println s!"H priosOutAx {outAx}"
  IO.println s!"H priosSplitCl {splitCl.map fun p => s!"{p.1}\t{p.2}"}"
  IO.println s!"H priosSplitJ {splitGroups.flatMap fun (_, _, k, _, j0) => (List.range (k - 1)).map (j0 + 1 + ·)}"
  IO.println s!"H priosBut {AttrsAgree.priosBut outAx (outCl ++ splitCl) k d}"
  IO.println s!"H priosOutJ {outCl.filterMap fun p => (offs.find? (·.1 == p.1)).map (·.2 + p.2)}"
  let lawIx := d.laws.map fun l => ixOf (lawPattern c l)
  IO.println s!"H lawIx {lawIx}"
  IO.println s!"H openLawIx {(lawItemsK c).map fun it => ixOf it.pat}"
  let lawGate := c.params.all (!·.raw) && c.ok && c.srReady && c.matchReady && c.clausesFixed &&
    c.agreeObligations.isEmpty
  let tgShow := fun (v : GroundTerm) => match v with
    | .dv _ (.int i) => toString i
    | .dv _ (.bool b) => toString b
    | .ctor f [] => c.symName f
    | v => reprStr v
  let tgCands := fun (s : Srt) =>
    ((([0, 1, 2, 3, -1, -2] : List Int).map fun i => GroundTerm.dv Srt.int (.int i)) ++
      [GroundTerm.dv Srt.bool (.bool true), GroundTerm.dv Srt.bool (.bool false)] ++
      (c.ctorSigs.filter (·.args.isEmpty)).map (fun g => GroundTerm.ctor g.name [])).filter (c.sortOf · == some s)
  for (l, j) in d.laws.zipIdx do
    let gate := lawGate && lawSorted c l
    let σs : List Subst := (l.vars.zipIdx.foldr (fun (s, i) acc =>
      (tgCands s).flatMap fun v => acc.map ((i, v) :: ·)) [[]]).take 4096
    let wit : Option (Subst × GroundTerm × GroundTerm) := if !gate then none else σs.findSome? fun σ =>
      if !Exec.wellSorted c l.vars σ then none else
      match Cert.evalTC c 4000 σ l.lhs, Cert.evalTC c 4000 σ l.rhs with
      | some (some v), some (some w) => if Exec.same v w then none else some (σ, v, w)
      | _, _ => none
    let ws := match wit with
      | some (σ, v, w) => s!"{", ".intercalate (σ.map fun (p : Nat × GroundTerm) => s!"var {p.1} = {tgShow p.2}")}\t{tgShow v}\t{tgShow w}"
      | none => "none"
    IO.println s!"L {j}\t{gate}\t{σs.length}\t{ws}"
  IO.println s!"H litBool {c.litSort Srt.bool}"
  IO.println s!"H owedNil {c.owedRules.isEmpty && c.owedClauses.isEmpty}"
  -- the conditions `LibEv.sortPredFun_evC` reads of the clauses, and the user sentences that are, as
  -- written, a sort predicate's `functional` sentence (`LibEv.funPat`, over the sort variable `R`)
  IO.println s!"H fnFunGate {c.clausesPreTop && (c.fns.all fun f => f.clauses.all fun cl => cl.exs.isEmpty) && (c.fns.all fun f => f.clauses.all fun cl => !cl.reqOpen)}"
  IO.println s!"H fnFunOK {(us.filter fun ad => decide (ad.ax.sortVars = [Rv]) && c.sortPreds.any fun fn => decide (ad.ax.pattern = LibEv.funPat c fn.sig) && LibEv.predFunReg c fn.sig).map (·.index)}"
  -- the clauses' conditions `LibEv.fnFun_evC` reads but the open-variable one, and the user
  -- sentences that are, as written, the `functional` sentence of a function of the text declared
  -- total (`LibEv.funPat`, over the sort variable `R`, `LibEv.predFunRegS`)
  IO.println s!"H fnFunPre {c.clausesPreTop && (c.fns.all fun f => f.clauses.all fun cl => cl.exs.isEmpty)}"
  IO.println s!"H fnFunU {(us.filter fun ad => decide (ad.ax.sortVars = [Rv]) && c.fns.any fun fn => fn.total && decide (ad.ax.pattern = LibEv.funPat c fn.sig) && LibEv.predFunRegS c fn.sig).map (·.index)}"
  IO.println s!"H fnClauses {afs.map fun f => c.symName f.label ++ "=" ++ toString f.clauses.length}"
  -- Γ's heads in `gammaHeads`' order, each sort argument by its name (`?` for a sort that is no
  -- constructor without arguments), for `--heads-literal`
  for g in gh do
    IO.println s!"G {g.1}\t{"\t".intercalate (g.2.map fun s => match s with | .ctor h [] => h.ident.name | _ => "?")}"
  -- Γ's symbol names in `kernelSyms`' order (`--decl-syms-literal`) and the text's alias names
  -- (`--nojunk-eq`, `--nojunk-blocks`)
  for g in ks do
    IO.println s!"Y {c.symName g.name}"
  for a in k.aliasNames do
    IO.println s!"A {a}"
  -- KItem's name and generators, and the tables of its no-junk item and sentence, written out by
  -- `--nojunk-blocks`
  IO.println s!"H kitemName {c.sortName Srt.kitem}"
  for g in kg do
    match g with
    | .ctor k => IO.println s!"K C\t{k.name}\t{k.result}\t{"\t".intercalate k.args}"
    | .inj a => IO.println s!"K I\t{a}"
  let tgSortName := fun (s : Kore.KSort) => match s with | .ctor h [] => h.ident.name | _ => "?"
  let tgKey := fun (vk : VarKey) => match vk with
    | .sortVar n => s!"S\t{n}\t"
    | .evar n s => s!"E\t{n}\t{tgSortName s}"
    | .svar n s => s!"V\t{n}\t{tgSortName s}"
  for vk in tableOf [] (.or (srtOf c Srt.kitem) (KoreAML.noJunkDisjuncts (c.sortName Srt.kitem) [] kg)) do
    IO.println s!"TI {tgKey vk}"
  for kp in c.params.filter (·.raw) do
    IO.println s!"P {kp.sig.name}\t{c.symName kp.sig.name}\t{kp.sig.args}\t{kp.sig.result}\t{c.sortName kp.sig.result}\t{kp.assoc}\t{kp.idem}\t{c.isOpenGen (.ctor kp.sig)}"
  for (it, j) in fis.zip (List.range fis.length) do
    let fp := (tgFreeEV [] it.pat).eraseDups
    IO.println s!"F {j}\t{(usP.filter fun (_, q, fq) => tgAlphaB (fp.zip fq) it.pat q && tgAlphaB (fq.zip fp) q it.pat).map (·.1.index)}"
  -- the sentences of the text's other modules (the prelude: KSEQ, INJ) that are a function item as written
  for ad in k.axiomDecls.filter (·.module != "@MOD@") do
    let q := (trS ad).pat
    IO.println s!"Q {ad.index}\t{ad.module}\t{((fis.zip (List.range fis.length)).filter (fun (it, _) => it.pat == q)).map (·.2)}"
  -- with pins, the sentences of `TiePair.fnTextMany` (positional where no entry is `none`, `pairNone`)
  let pairTextO := TiePair.fnTextMany c us pins
  let pairText := if pins.isEmpty then TiePair.fnTextOf c us else pairTextO.filterMap id
  IO.println s!"H pairNone {if pins.isEmpty then [] else (pairTextO.zipIdx.filter (·.1.isNone)).map (·.2)}"
  let fax := tgFnAxioms c
  for (it, j) in fis.zip (List.range fis.length) do
    match pairText[j]?, fax[j]? with
    | some ad, some a =>
      let t := (trS ad).pat
      IO.println s!"W {j}\t{ad.index}\t{TiePair.sameB it.pat t}\t{(TiePair.negParts a.pattern).isSome}\t{TiePair.sameB (tgMinusNeg a) t}\t{decide (it.pat ≠ t)}\t{TieAlpha.acEqB it.pat t}"
    | _, _ => IO.println s!"W {j}\tnone\tfalse\tfalse\tfalse\tfalse\tfalse"
@READINGS@
  IO.println s!"H pairTextLen {pairText.length}"
  let njCands := ((consSorts c).filter fun s => s != Srt.kitem && !(c.gens s).isEmpty && (c.gens s).length ≤ 5).map fun s =>
    let gs := (c.gens s).map (Gen.toK c)
    (s, (KoreAML.Cons.noJunkItem (c.sortName s) ((gensInOrder c d.pres s).map (Gen.toK c))).pat,
      (tgPerms (List.range gs.length)).map fun pm => (pm, (KoreAML.Cons.noJunkItem (c.sortName s) (pm.filterMap (gs[·]?))).pat))
  for (r, j) in c.rules.zip (List.range c.rules.length) do
    let p := prioRuleK c r
    let comp := c.rules.any (·.prio < r.prio)
    let ok := if comp then (tgRuleCompParts p).isSome else (tgRuleParts p).isSome &&
      decide (tableOf [] p = tableOf [] (tgDropThird p)) &&
      decide ((freeOf [] p).eraseDups = (freeOf [] (tgDropThird p)).eraseDups)
    let tgt := if comp then tgMinusComp p else (trAxiom [] [] ⟨0, "kernel", ⟨[], tgDropThird p, []⟩⟩).pat
    let is := (usP.filter (fun (_, q, _) => q == tgt)).map (·.1.index)
    IO.println s!"R {j}\t{ok}\t{is}\t{comp}"
  for (ad, p, _) in usP do
    let absent := !(appHeadsOf ad.ax.pattern).all hasHead
    let fnJ := ((fis.zip (List.range fis.length)).filter (fun (it, _) => it.pat == p)).map (·.2)
    let cons := @CONS@ c ad.ax
    let plain := decide (p = (trAxiom [] [] ad).pat)
    let consItem := ci.any (·.pat == p)
    let triv := (k.sortDecls.filter fun sd => p == tgOrTopBot (sym (.sort sd.name))).map (·.name)
    let kitem := p == kitemPat
    let rw := AttrsAgree.isRewrite ad.ax.pattern
    let eh := (AttrsAgree.eqnHead ad.ax.pattern).getD ""
    -- the kind of the symbol at the head of an equation's left side, read by `AttrsAgree.eqnHeadIs`:
    -- a function of the semantics is named by its declared name or, applied at sort arguments, by
    -- its instance's name, which the head's declared name is not
    let ehk := if afs.any (fun f => AttrsAgree.eqnHeadIs (c.symName f.label) ad.ax.pattern) then "fn" else kind eh
    let fh := match ad.ax.pattern with
      | .exist _ _ (.equals _ _ _ (.app h _ _)) => h.ident.name
      | _ => ""
    -- a user's equation of a symbol whose value the registry gives (`Parse.regLemmaEqn`): out of Γ,
    -- a parameter lemma where it applies a parameter symbol without `impl`, else at values
    let rl := (Parse.rawEqn? ad.ax).any (Parse.regLemmaEqn scK ·)
    -- a lemma of K's builtin library applying a parameter symbol without `impl` of the reading: the
    -- reader reads the library's text and Γ holds no item of the lemma (the class `library` is at
    -- values over symbols Γ interprets); the parameter's value is the interpretation's, so it is a
    -- parameter lemma as a user's is
    let lpl := Parse.isLibrarySentence (.axiom ad.ax) && AttrsAgree.has ad.ax.attributes "simplification" &&
      appliesNoImplParam c ad.ax.pattern
    let pl := isParamLemma c (Parse.classify nmK (.axiom ad.ax)) (.axiom ad.ax) || (rl && appliesNoImplParam c ad.ax.pattern) || lpl
    let simp := Parse.classify nmK (.axiom ad.ax) == .inert .simplification
    -- a lemma `emit` does not write from its own data, by its content (`Parse.carriedIn`): no
    -- sentence of the library's or the KERNEL text, no selector-inverse lemma beside its domain axiom
    let usrc := Parse.carriedIn [] d.pres.simpArg tgDoms (.axiom ad.ax)
    -- a lemma `--reads-h` names that applies a symbol through which evaluation may read the
    -- interpretation (`appliesHRead`), the condition on such an index; decided of those only
    let hr := (@READSH@ : List Nat).contains ad.index && appliesHRead c ad.ax.pattern
    -- an overload axiom Γ entails (`tieOvlEqB`), and a no-confusion sentence of two symbols that meet
    -- at values (`tieOvlNcB`), which Γ refutes; neither where the semantics has no overloading symbol
    let ovlEq := !c.ovls.isEmpty && tieOvlEqB c ad.ax
    let ovlNc := !c.ovls.isEmpty && !cons && tieOvlNcB c ad.ax
    -- KItem's no-junk sentence over its generators but the injections from sorts of the definition
    -- below KItem that its disjuncts do not name (`Parse.ReadingNote.tokKItem`), where `kitemOmitB`
    -- holds of those sorts and the generators it lists: the sorts, else none
    let omitX : List Srt := match ad.ax.pattern with
      | .or S ds =>
        let named := ds.filterMap Parse.tokKItemDisjunctSort?
        let xs := (c.gens Srt.kitem).filterMap fun g => match g with
          | .inj b => if named.contains (c.sortName b) then none else some b
          | .ctor _ => none
        let gs := kitemOmitGens c d.pres xs
        if S == srtOf c Srt.kitem && kitemOmitB c xs gs &&
            p == (KoreAML.Cons.noJunkItem (c.sortName Srt.kitem) (gs.map (Gen.toK c))).pat then xs else []
      | _ => []
    -- the `functional`, same-constructor and different-constructors sentences of a function-overloaded
    -- generator (`tieOvlFnFunB`, `tieOvlFnInjB`, `tieOvlFnDistB`); none where no overload is a function
    let ovlFn : String := if c.fnOvlSyms.isEmpty then "" else
      if tieOvlFnFunB c ad.ax then "fun" else if tieOvlFnInjB c ad.ax then "inj"
      else if tieOvlFnDistB c ad.ax then "dist" else ""
    IO.println s!"S {ad.index}\t{absent}\t{fnJ}\t{cons}\t{plain}\t{consItem}\t{triv}\t{kitem}\t{rw}\t{eh}\t{ehk}\t{fh}\t{kind fh}\t{AttrsAgree.prioOf ad.ax.attributes}\t{pl}\t{simp}\t{usrc}\t{rl}\t{ovlEq}\t{ovlNc}\t{Parse.isOwnLibrarySentence (.axiom ad.ax)}\t{omitX}\t{hr}\t{ovlFn}\t{Parse.isLibrarySentence (.axiom ad.ax)}"
    -- for such a sentence, each sort and generator (or pair) its predicate accepts it at, whether N is
    -- one of the semantics' sorts, and per generator: `tieOvlFnArityB`, the user sentences that are its
    -- `functional` sentence in the form `tieOvlFnFunShapeB` decides, and `Semantics.fnOvl`
    if ovlFn != "" then
      let gInfo := fun (N : Srt) (g : KCore.Gen) =>
        s!"{tgGenLit g}\t{tieOvlFnArityB c N g}\t{(us.filter fun af => tieOvlFnFunShapeB c N (Gen.toK c g) af.ax).map (·.index)}\t{c.fnOvl g}\t{match g with | .ctor k => c.symName k.name | .inj _ => "inj"}"
      for N in consSorts c do
        for g in c.gens N do
          if (ovlFn == "fun" && tieOvlFnFunAtB c N g ad.ax) || (ovlFn == "inj" && tieOvlFnInjAtB c N g ad.ax) then
            IO.println s!"OF {ad.index}\t{ovlFn}\t{N}\t{c.sortName N}\t{decide (N < nRegSorts + c.sortNames.length)}\t{gInfo N g}"
          if ovlFn == "dist" then
            for g' in c.gens N do
              if tieOvlFnDistAtB c N g g' ad.ax then
                IO.println s!"OF {ad.index}\t{ovlFn}\t{N}\t{c.sortName N}\t{decide (N < nRegSorts + c.sortNames.length)}\t{gInfo N g}\t{gInfo N g'}"
    for x in omitX do
      IO.println s!"KO {ad.index}\t{x}\t{c.sortName x}\t{(Parse.exhibit? c x).isSome}"
    if kitem then
      for vk in tableOf [] ad.ax.pattern do
        IO.println s!"TT {ad.index}\t{tgKey vk}"
    -- a sentence that is a constructor item and a `\or` at a sort with generators: the sort whose
    -- no-junk item over `Semantics.gens` it is (`--nojunk-eq`)
    if consItem then
      match ad.ax.pattern with
      | .or S _ =>
        for s in (consSorts c).filter fun s => !(c.gens s).isEmpty && srtOf c s == S do
          if (KoreAML.Cons.noJunkItem (c.sortName s) ((c.gens s).map (Gen.toK c))).pat == p then
            IO.println s!"J {ad.index}\t{s}\t{(c.gens s).length}"
      | _ => pure ()
    if !consItem && triv.isEmpty && !kitem then
      match njCands.find? (fun (_, o, _) => o == p) with
      | some (s, _, _) => IO.println s!"N {ad.index}\t{s}\t{c.sortName s}\torder\t[]\t{(c.gens s).length}"
      | none =>
        for (s, _, pms) in njCands do
          match pms.find? (·.2 == p) with
          | some (pm, _) => IO.println s!"N {ad.index}\t{s}\t{c.sortName s}\tperm\t{pm}\t{(c.gens s).length}"
          | none => pure ()
        -- a sort of more than 5 generators: the text's order (`gensInOrder`), or the order its
        -- disjuncts apply the generators in, taken where the item over it is the sentence
        match ad.ax.pattern with
        | .or S ds =>
          for s in (consSorts c).filter fun s => s != Srt.kitem && (c.gens s).length > 5 && srtOf c s == S do
            let gs := (c.gens s).map (Gen.toK c)
            if (KoreAML.Cons.noJunkItem (c.sortName s) ((gensInOrder c d.pres s).map (Gen.toK c))).pat == p then
              IO.println s!"N {ad.index}\t{s}\t{c.sortName s}\torder\t[]\t{gs.length}"
            else match tgNjOrder gs ds with
              | some pm =>
                if pm.length == gs.length && pm.eraseDups.length == pm.length &&
                    (KoreAML.Cons.noJunkItem (c.sortName s) (pm.filterMap (gs[·]?))).pat == p then
                  IO.println s!"N {ad.index}\t{s}\t{c.sortName s}\tperm\t{pm}\t{gs.length}"
              | none => pure ()
        | _ => pure ()
'''


# with --fn-readings: for each of Γ's equations, whether the text's sentence at its position (`TiePair.fnTextOf`) is
# Γ's item with an alternative beside its right side's first conjunct that holds nothing (`TieRhs.emptyAltOf`,
# `TieRhs.orEmptyOK`, the item mapped by `TieRhs.orEmptyIn` and `TiePair.sameB`); and, for each equation whose item
# is not its sentence, the cuts of its premise (`TieCutEq.Cut`: `andApp` at an argument path of at most four steps,
# `notCond`) at a place (`TieCutEq.Place`: `own`, or `under i n` for i < 4, n < 8) where the sentence is the item's
# text form up to the names of its variables (`TieCutEq.textItem`, `shapeOK`, `factsOK`, `TieAlpha.acEqB`: `WC` lines);
# and, per equation (`WE` lines), whether the sentence is Γ's item with its right side r written `\and{s}(r, \top{s}())`
# (`TieRhs.rhsMap TieRhs.andTop`, up to the indices of its variables, with the item's table, free variables and sort,
# and a sort s whose translation leaves the variable of `\top` unbound), and whether Γ's axiom is test/NoteSetVarIn.lean's
# `nsvAxG` and the sentence's translation that of its `nsvAxS` (`setvar_probe_defs`); and, for each clause read from a
# `symbol-overload` axiom and pinned to it (`WO` lines), what `TieOvlMem.okB` decides of Γ's axiom, the sorts N and A
# and the variable v of its argument `inj{A, N}(v)` with `TieOvlMem.injB`, whether Cons-Fun of that injection is in
# `consItemsK`, whether the sentence is the item's text form up to the names of its variables (`TieOvlMem.textItem`,
# `TieAlpha.acEqB`), and whether the item is not the sentence
PROBE_READINGS = r'''  for j in List.range fis.length do
    match pairText[j]?, fax[j]? with
    | some ad, some a =>
      let t := (trS ad).pat
      let oe := match TieRhs.emptyAltOf ad.ax.pattern with
        | some (le, p) => TieRhs.orEmptyOK le p a &&
            TiePair.sameB (trAxiom [] [] ⟨0, "kernel", TieRhs.rhsMap (TieRhs.orEmptyIn le p) a⟩).pat t
        | none => false
      IO.println s!"WR {j}\t{oe}"
    | _, _ => pure ()
''' + r'''  for j in List.range fis.length do
    match pairText[j]?, fax[j]?, fis[j]? with
    | some ad, some a, some it =>
      let t := (trS ad).pat
      if it.pat != t then
        let ix := List.range 4
        let p1 := ix.map fun x => [x]
        let p2 := p1.flatMap fun p => ix.map fun x => p ++ [x]
        let p3 := p2.flatMap fun p => ix.map fun x => p ++ [x]
        let p4 := p3.flatMap fun p => ix.map fun x => p ++ [x]
        let cuts := TieCutEq.Cut.notCond :: (p1 ++ p2 ++ p3 ++ p4).map TieCutEq.Cut.andApp
        let pls := TieCutEq.Place.own :: ix.flatMap fun i => (List.range 8).map fun n => TieCutEq.Place.under i n
        let prem := match a.pattern with
          | .implies _ q _ => some q
          | _ => none
        for pl in pls do
          match prem.bind (TieCutEq.cutBody pl) with
          | some (_, body) =>
            for k in cuts do
              if (TieCutEq.textPrem k body).isSome then
                let ok := match TieCutEq.textItem k pl a with
                  | some g => TieCutEq.shapeOK k pl a && TieCutEq.factsOK c k pl a && TieAlpha.acEqB g t
                  | none => false
                if ok then
                  let ks := match k with
                    | .andApp p => s!"andApp\t{p}"
                    | .notCond => "notCond\t[]"
                  let ps := match pl with
                    | .own => "own"
                    | .under i n => s!"under\t{i}\t{n}"
                  IO.println s!"WC {j}\t{ks}\t{ps}"
          | none => pure ()
    | _, _, _ => pure ()
''' + r'''  for j in List.range fis.length do
    match pairText[j]?, fax[j]? with
    | some ad, some a =>
      let t := (trS ad).pat
      let aT := TieRhs.rhsMap TieRhs.andTop a
      let ae := match TieRhs.eqParts a.pattern with
        | some (_, _, s, _, _, _) =>
          TiePair.sameB (trAxiom [] [] ⟨0, "kernel", aT⟩).pat t &&
            decide (tableOf aT.sortVars aT.pattern = tableOf a.sortVars a.pattern) &&
            decide ((aT.sortVars.map sortVarKey ++ freeOf [] aT.pattern).eraseDups =
              (a.sortVars.map sortVarKey ++ freeOf [] a.pattern).eraseDups) &&
            decide (sortOf [] aT.pattern = sortOf [] a.pattern) &&
            !(trSort (tableOf a.sortVars a.pattern) s).isFreeEvar topVar
        | none => false
      let sv := decide (a = nsvAxG) && decide (t = (trAxiom [] [] ⟨0, "kernel", nsvAxS⟩).pat)
      IO.println s!"WE {j}\t{ae}\t{sv}"
    | _, _ => pure ()
''' + r'''  for (_, _, oi, j) in ovlPins do
    match oi, pairText[j]?, fax[j]? with
    | some _, some ad, some a =>
      let t := (trS ad).pat
      let inj : Option (String × String × Kore.EVar) := match TieOvlMem.parts a.pattern with
        | some (_, _, _, .app f [.ctor sa [], .ctor sn []] [.var (.evar v)], _, _, _, _) =>
          if f.ident.name == "inj" then
            match KoreAML.Parse.dropPrefix? "Sort" sn.ident.name, KoreAML.Parse.dropPrefix? "Sort" sa.ident.name with
            | some n, some an => some (n, an, v)
            | _, _ => none
          else none
        | _ => none
      let tx := match TieOvlMem.textItem a with
        | some g => TieAlpha.acEqB g t
        | none => false
      match inj with
      | some (n, an, v) =>
        let vs := match v.sort with
          | .ctor h [] => h.ident.name
          | _ => "?"
        IO.println s!"WO {j}\t{ad.index}\t{TieOvlMem.okB c a}\t{n}\t{an}\t{v.var.ident.name}\t{vs}\t{TieOvlMem.injB a n an v}\t{ci.any (·.pat == (Cons.funItem n (.inj an)).pat)}\t{tx}\t{decide (fis[j]?.map (·.pat) ≠ some t)}"
      | none => IO.println s!"WO {j}\t{ad.index}\t{TieOvlMem.okB c a}\tnone\tnone\tnone\tnone\tfalse\tfalse\t{tx}\tfalse"
    | _, _, _ => pure ()'''


def sq_def(nm):
    """The Lean predicate of a sort-quantified `functional` sentence at an instance named `p`, under the name `nm`:
    in the probe (`FQ` lines) and in a tie with such a sentence of the class parameter functional."""
    return f"""/-- The axiom is the `functional` sentence `\\exists(V, \\equals(V, f{{S₁,…,Sₙ}}(x₁,…,xₘ)))` of a
sort-parametric symbol `f` at n ≥ 1 distinct sort variables of the axiom, its arguments element
variables, and `p` names an instance `f{{X₁,…,Xₙ}}` of it (`instDecode?`): read at the sorts `Xᵢ` for
the `Sᵢ`, the sentence states that `p` has a value at every argument list of its argument sorts. -/
def {nm} (p : String) (a : Kore.Axiom) : Bool :=
  AttrsAgree.has a.attributes "functional" && match a.pattern with
    | .exist _ _ (.equals _ _ _ (.app h ss xs)) =>
      !ss.isEmpty && ss.all (fun s => match s with
          | .var v => a.sortVars.contains v
          | .ctor _ _ => false) &&
        ss.eraseDups.length == ss.length &&
        xs.all (fun x => match x with
          | .var (.evar _) => true
          | _ => false) &&
        match instDecode? p with
        | some (hd, ys) => hd == h.ident.name && ys.length == ss.length
        | none => false
    | _ => false"""


def probe(name, path, um, order="[]", cons_head=False, sig_pos=False, decl_pos=False, reads_h=(), readings=False):
    with tempfile.TemporaryDirectory(prefix="tiegen-") as d:
        f = os.path.join(d, "Probe.lean")
        open(f, "w").write(PROBE.replace("@PATH@", os.path.abspath(path)).replace("@MOD@", um)
                           .replace("@ORDER@", f"({order} : List Nat)")
                           .replace("@CONS@", "tchConsB" if cons_head else "tieConsB")
                           .replace("@SIGPOS@", "true" if sig_pos else "false")
                           .replace("@DECLPOS@", "true" if decl_pos else "false")
                           .replace("@READSH@", "[" + ", ".join(map(str, reads_h)) + "]")
                           .replace("@READINGS@", PROBE_READINGS + "\n" + PROBE_EX if readings else "")
                           .replace("@READINGS_DEFS@", setvar_probe_defs() + "\n" + PROBE_EX_SORT + ex_probe_defs()
                                    if readings else "")
                           .replace("@SQDEF@", sq_def("tgFunctionalSQ")))
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        r = run(WRAP + ["timeout", os.environ.get("TIEGEN_PROBE_TIMEOUT", "900"), "lake", "env", "lean", "-j1", f], cwd=KS, env=env)
    if r.returncode != 0:
        raise Refused(f"{name}: the probe fails: {(r.stdout + r.stderr).strip()[-600:]}")
    head, sents = {}, {}
    head["rules"], head["raw"], head["fnA"], head["nj"], head["lawRef"], head["fnW"] = [], [], {}, {}, [], {}
    head["fnQ"] = {}
    head["gHeads"] = []
    head["gSyms"], head["aliases"], head["njEq"] = [], [], {}
    head["kGens"], head["tabI"], head["tabT"] = [], [], {}
    nums = lambda s: [int(x) for x in re.findall(r"\d+", s)]
    for l in r.stdout.split("\n"):
        if l.startswith("G "):
            f = l[2:].split("\t")
            head["gHeads"].append((f[0], [x for x in f[1:] if x]))
        elif l.startswith("Y "):
            head["gSyms"].append(l[2:])
        elif l.startswith("DP "):
            f = l[3:].strip()
            head.setdefault("declPos", []).append(int(f) if f.isdigit() else None)
        elif l.startswith("SP "):
            f = l[3:].split()
            head.setdefault("sigPos", []).append((f[0], int(f[1]) if len(f) > 1 else None))
        elif l.startswith("A "):
            head["aliases"].append(l[2:])
        elif l.startswith("K "):
            f = l[2:].split("\t")
            head["kGens"].append(("ctor", f[1], f[2], [x for x in f[3:] if x]) if f[0] == "C" else ("inj", f[1]))
        elif l.startswith("TI "):
            head["tabI"].append(tuple(l[3:].split("\t")))
        elif l.startswith("TT "):
            f = l[3:].split("\t")
            head["tabT"].setdefault(int(f[0]), []).append(tuple(f[1:]))
        elif l.startswith("J "):
            f = l[2:].split("\t")
            head["njEq"].setdefault(int(f[0]), []).append((int(f[1]), int(f[2])))
        elif l.startswith("H "):
            k, _, v = l[2:].partition(" ")
            head[k] = v
        elif l.startswith("FQ "):
            f = l[3:].split("\t")
            head.setdefault("fq", {}).setdefault(int(f[0]), []).append(f[1])
        elif l.startswith("L "):
            f = l[2:].split("\t")
            head["lawRef"].append(dict(j=int(f[0]), searched=f[1] == "true", tried=int(f[2]),
                                       wit=None if f[3] == "none" else dict(sigma=f[3], lhs=f[4], rhs=f[5])))
        elif l.startswith("R "):
            f = l[2:].split("\t")
            head["rules"].append((int(f[0]), f[1] == "true", [int(x) for x in re.findall(r"\d+", f[2])]))
            if f[3:4] == ["true"]:
                head.setdefault("ruleComp", set()).add(int(f[0]))
        elif l.startswith("P "):
            f = l[2:].split("\t")
            head["raw"].append(dict(sym=int(f[0]), name=f[1], args=nums(f[2]), res=int(f[3]), sort=f[4],
                                    assoc=f[5], idem=f[6], openGen=f[7] == "true"))
        elif l.startswith("F "):
            f = l[2:].split("\t")
            head["fnA"][int(f[0])] = nums(f[1])
        elif l.startswith("Q "):
            f = l[2:].split("\t")
            head["fnQ"][int(f[0])] = (f[1], nums(f[2]))
        elif l.startswith("WR "):
            f = l[3:].split("\t")
            head.setdefault("fnRd", {})[int(f[0])] = dict(orEmpty=f[1] == "true")
        elif l.startswith("WX "):
            f = l[3:].split("\t")
            head.setdefault("fnEx", {})[int(f[0])] = dict(i=int(f[1]), kind=f[2], z=int(f[3]), y=int(f[4]), k=int(f[5]),
                                                         S=f[6], SNo=int(f[7]), B=f[8], BNo=int(f[9]),
                                                         Bhooked=f[10].strip() if len(f) > 10 else "false")
        elif l.startswith("WE "):
            f = l[3:].split("\t")
            head.setdefault("fnEns", {})[int(f[0])] = dict(andTop=f[1] == "true", setvar=f[2] == "true")
        elif l.startswith("WC "):
            f = l[3:].split("\t")
            head.setdefault("fnCut", {}).setdefault(int(f[0]), dict(
                kind=f[1], path=[int(x) for x in re.findall(r"\d+", f[2])],
                place=("own",) if f[3] == "own" else ("under", int(f[4]), int(f[5]))))
        elif l.startswith("WO "):
            f = l[3:].split("\t")
            head.setdefault("fnOvl", {})[int(f[0])] = dict(
                idx=int(f[1]), ok=f[2] == "true", sort=f[3], arg=f[4], var=f[5], vsort=f[6], inj=f[7] == "true",
                fun=f[8] == "true", same=f[9] == "true", differs=f[10] == "true")
        elif l.startswith("W "):
            f = l[2:].split("\t")
            head["fnW"][int(f[0])] = dict(idx=None if f[1] == "none" else int(f[1]), same=f[2] == "true",
                                          narrowed=f[3] == "true", wtext=f[4] == "true", differs=f[5] == "true",
                                          ac=f[6:7] == ["true"])
        elif l.startswith("N "):
            f = l[2:].split("\t")
            head["nj"].setdefault(int(f[0]), []).append(dict(srt=int(f[1]), sort=f[2], form=f[3], perm=nums(f[4]),
                                                             ngens=int(f[5])))
        elif l.startswith("S "):
            f = l[2:].split("\t")
            nums = lambda s: [int(x) for x in re.findall(r"\d+", s)]
            sents[int(f[0])] = dict(idx=int(f[0]), absent=f[1] == "true", fnJ=nums(f[2]), cons=f[3] == "true", plain=f[4] == "true",
                                    consItem=f[5] == "true", triv=re.findall(r"Sort[^,\]\s]+", f[6]),
                                    kitem=f[7] == "true", rw=f[8] == "true", eh=f[9], ehk=f[10], fh=f[11],
                                    fhk=f[12], prio=int(f[13]), pl=f[14] == "true",
                                    simp=f[15] == "true", usrc=f[16] == "true", rl=f[17] == "true",
                                    ovlEq=f[18] == "true", ovlNc=f[19] == "true", own=f[20:21] == ["true"],
                                    omit=nums(f[21]) if len(f) > 21 else [],
                                    hr=f[22:23] == ["true"], ovlFn=f[23] if len(f) > 23 else "",
                                    lib=f[24:25] == ["true"])
        elif l.startswith("OF "):
            f = l[3:].split("\t")
            gi = lambda k: dict(lit=f[k], arity=f[k + 1] == "true", fun=nums(f[k + 2]), fnOvl=f[k + 3] == "true",
                                sym=f[k + 4])
            head.setdefault("ovlFn", {}).setdefault(int(f[0]), []).append(
                dict(kind=f[1], srt=int(f[2]), sort=f[3], numbered=f[4] == "true",
                     gens=[gi(5)] + ([gi(10)] if len(f) > 10 else [])))
        elif l.startswith("KO "):
            f = l[3:].split("\t")
            head.setdefault("omit", {}).setdefault(int(f[0]), []).append(
                dict(srt=int(f[1]), sort=f[2], valued=f[3] == "true"))
    return head, sents


# ---------------------------------------------------------------------------------------------
# Classes

def builtin_symbol_decls(text):
    """The names of the text's symbol declarations (`symbol`, not `hooked-symbol`) with a K builtin
    file's `Source`, without a `hook` attribute and without sort parameters, in text order."""
    out, cur = [], None
    for l in text.split("\n") + ["endmodule"]:
        if l.lstrip().startswith("//"):
            continue
        if re.match(r"\s+(sort|hooked-sort|symbol|hooked-symbol|claim|alias|import|axiom)\b", l) or \
                l.startswith("endmodule") or l.startswith("module "):
            if cur:
                out.append(cur)
            cur = l.strip() if re.match(r"\s+symbol ", l) else None
        elif cur:
            cur += "\n" + l
    names = []
    for s in out:
        m = re.match(r"symbol (\S+?)\{([^}]*)\}", s)
        if (m and not m.group(2).strip() and "/include/kframework/builtin/" in s
                and not re.search(r'(?<![-\w])hook\{\}\("', s)):
            names.append(m.group(1))
    return names


def form_class(s, raw, builtin, laws=(), open_laws=(), raw_names=(), at_values=(), total_params=(), reads_h=(), sq=()):
    """The class a sentence's form and its probe give, or None. `laws`: the sentences that are, as
    written, the reader's laws of functions (`lawPattern`); `open_laws`: those that are Γ's law
    items of open generators (`lawItemsK`); `raw_names`: the open generators' symbol names;
    `at_values`: the user lemmas the caller names as holding at values only; `total_params`: the
    names of the parameter symbols without `impl` that the text declares total
    (`Definition.totalParams`); `reads_h`: the user lemmas the caller names as reading a value the
    interpretation gives (the class parameter lemma); `sq`: the sentences that are the `functional`
    sentence of a sort-parametric symbol over its sort variables, of which a parameter the text declares
    total is an instance (the probe's `FQ` lines)."""
    # the `functional` sentence of a sort-parametric symbol quantified over its sort variables applies
    # the symbol at sort variables, a head Γ lacks; read at the sorts of an instance the text declares
    # total, it is that parameter's `functional` sentence, which Γ holds at values exactly where H
    # gives the parameter a value at every argument list of its sorts (`ParamsTotal`): no direction
    # leaves that fact unstated, so it is a parameter functional sentence, owed as `ParamsTotal`
    if s["absent"] and s["idx"] in sq:
        return PARAM_FUNCTIONAL_CLASS
    # a sentence applying a head Γ lacks: no item of Γ states anything of that head and H gives it
    # no value, so no class with a direction holds it. The class is not what the text owes: where
    # eliminating the head fixes a value of a symbol of Γ (findChar's equation, domains.md 1891,
    # applying `ite{SortInt}`: the condition `Semantics.findCharEq` on H), that is owed apart.
    if s["absent"]:
        return "no direction"
    if s["ovlEq"]:
        return OVL_EQ_CLASS
    if s["ovlNc"]:
        return OVL_NC
    if s.get("omit"):
        return TOK_OMIT
    # before the `// functional` and `// no confusion` arms, which would class such a sentence by its
    # comment: Γ holds it at uncovered arguments only
    if s.get("ovlFn"):
        return OVL_FN
    if s["idx"] in laws:
        return LAW_FN_CLASS
    if s["idx"] in open_laws:
        return LAW_OPEN_CLASS
    if "[functional{}()]" in raw and s["fh"] in raw_names and not s["fnJ"] and not s["consItem"]:
        return OPEN_FUNCTIONAL_CLASS
    if "[functional{}()]" in raw and s["fh"] in total_params and not s["fnJ"] and not s["consItem"]:
        return PARAM_FUNCTIONAL_CLASS
    if s["fnJ"]:
        return "function equation"
    if s["rw"]:
        return "rewrite rule"
    if s["pl"]:
        return PARAM_LEMMA_CLASS
    # a lemma of the text's own (the reader's inert simplification that `emit` does not write from
    # its own data, `Parse.carriedIn`, by its content whatever its place), whatever its form: with a
    # set variable it is no library lemma
    if s["simp"] and s["usrc"] and not builtin:
        if s["idx"] in reads_h:
            return PARAM_LEMMA_CLASS
        return USER_LEMMA_VALUES_CLASS if s["idx"] in at_values else USER_LEMMA_CLASS
    # a user's equation of a symbol whose value the registry gives (`Parse.regLemmaEqn`), applying no
    # parameter symbol without `impl`: it rests on an interpreted symbol's graph, at values
    if s["rl"] and not builtin:
        return USER_LEMMA_VALUES_CLASS
    if s["triv"] or s["consItem"] or s["kitem"] or "// no junk" in raw:
        return "no junk"
    if "[subsort{" in raw:
        return "subsort"
    if "// no confusion same constructor" in raw:
        return "injectivity"
    if "// no confusion different constructors" in raw:
        return "distinctness"
    # an overloading symbol is a generator of its result sort (`Semantics.gens`); where it overloads
    # no function, Γ holds its Cons-Fun item at every argument list (`consItemsK`), so its functional
    # sentence is that item where `tieConsB` accepts it. Where it overloads a function (`fnOvl`), Γ
    # holds the item at uncovered arguments only, and the sentence has no class here.
    if "[functional{}()]" in raw and s["fh"] and s["fhk"] == "ovl":
        return "constructor functional" if s["cons"] else None
    if "[functional{}()]" in raw and s["fh"]:
        return {"ctor": "constructor functional", "fn": "function functional", "hook": "hooked functional"}.get(s["fhk"])
    # an equation whose item is the sentence with the premise that the clauses of a smaller priority
    # do not apply (`narrowW`, from the probe) is a priority equation whatever its priority: one of
    # priority 50, written or not, beside a clause of a smaller priority is narrowed as well (a
    # sentence with an ens counterpart takes ens's class, `classify`)
    # an equation of a function of Γ whose sentence the reader reads as the definition's own (a K
    # builtin file's sentence about names no library text declares, `Parse.isOwnLibrarySentence`) is
    # classed as a user's is: the reader reads it as the definition's own clause
    if s["ehk"] == "fn" and (not builtin or s.get("own")):
        return "priority equation" if (s["prio"] != 50 and s["prio"] != 200) or s.get("narrowW") else "function equation"
    if "[idem{}()]" in raw:
        return "set idempotence"
    if "[assoc{}()]" in raw or "[unit{}()]" in raw:
        return "collection law"
    if re.search(r"@Var\w*:", raw) and "simplification{}" in raw:
        return "set-variable lemma"
    if builtin:
        return "library"
    return None


def classify(name, text, sents, laws=(), open_laws=(), raw_names=(), at_values=(), total_params=(), no_impl=(),
             reads_h=(), sq=()):
    um, ua = user_axioms(text)
    both = sorted(set(at_values) & set(reads_h))
    if both:
        raise Refused(f"{name}: --at-values and --reads-h both name {', '.join(map(str, both))}: a lemma is of one class")
    if sorted(sents) != [a[0] for a in ua]:
        raise Refused(f"{name}: the probe's user-module sentences are not the text's (indices differ)")
    _, ea = user_axioms(open(ENS_TEXT).read())
    ecls = ens_classes()
    pool = {}
    for i, _, s, _ in ea:
        pool.setdefault(s, []).append(i)
    cls, mapped, unmapped = {}, {}, []
    for i, _, s, raw in ua:
        # a sentence of the library's by its content (`Parse.isLibrarySentence`), whatever its place
        builtin = sents[i]["lib"]
        fc = form_class(sents[i], raw, builtin, laws, open_laws, raw_names, at_values, total_params, reads_h, sq)
        # the functional sentence of a parameter without `impl` that the text does not declare total
        # has no class: the reader reads such a sentence only as the declaration (`totalParams`)
        if ("[functional{}()]" in raw and sents[i]["fh"] in no_impl and sents[i]["fh"] not in total_params
                and not sents[i]["absent"]):
            raise Refused(f"{name}: sentence {i} is the functional sentence of the parameter {sents[i]['fh']}, "
                          f"which the text does not declare total (`Definition.totalParams`)")
        # whether a sentence applies a head Γ lacks is a fact of this text's Γ: a sentence equal to one
        # of ens's that is in the no-direction class in one text and not in the other takes no class
        # from ens's and is unmapped
        if pool.get(s) and (ecls[pool[s][0]] == "no direction") == sents[i]["absent"]:
            j = pool[s].pop(0)
            mapped[i] = j
            # a lemma over a parameter symbol of this text's reading without `impl` is a parameter
            # lemma whatever ens's class of the same sentence (the parameters are the text's), and a
            # lemma of a user's file is a user lemma (the `Source` is this text's), and the functional
            # sentence of a parameter this text declares total is a parameter functional
            ec = fc if fc in (PARAM_LEMMA_CLASS, PARAM_FUNCTIONAL_CLASS, OVL_EQ_CLASS, OVL_NC, TOK_OMIT, OVL_FN) or fc in USER_LEMMA_CLASSES else ecls[j]
            # where the probe decides the class (a head Γ lacks, an item of Γ), it must agree with ens's
            decided = fc if fc in ("no direction", "function equation", "rewrite rule") or (fc == "no junk" and ec == "no junk") else None
            if decided and decided != ec:
                raise Refused(f"{name}: sentence {i} is ens's {j} (class {ec}), but the probe gives {decided}")
            cls[i] = ec
        else:
            if fc is None:
                raise Refused(f"{name}: sentence {i} has no ens counterpart and neither its form nor the probe gives its class: {raw[:200]}")
            cls[i] = fc
            unmapped.append(i)
    stray = sorted(i for i in at_values if cls.get(i) != USER_LEMMA_VALUES_CLASS)
    if stray:
        raise Refused(f"{name}: --at-values names {', '.join(map(str, stray))}, no user lemma of the text "
                      f"(a sentence of a user's file that the reader classes inert simplification and that "
                      f"applies no parameter symbol without `impl`)")
    builtin_of = {i: sents[i]["lib"] for i, _, _, _ in ua if i in sents}
    no_lemma = sorted(i for i in reads_h if i not in sents or cls.get(i) != PARAM_LEMMA_CLASS or sents[i]["pl"]
                      or not (sents[i]["simp"] and sents[i]["usrc"]) or builtin_of.get(i, True))
    if no_lemma:
        raise Refused(f"{name}: --reads-h names {', '.join(map(str, no_lemma))}, no user lemma of the text "
                      f"(a sentence of a user's file that the reader classes inert simplification and that "
                      f"applies no parameter symbol without `impl`; one that applies one is a parameter lemma by "
                      f"its shape)")
    no_read = sorted(i for i in reads_h if not sents[i]["hr"])
    if no_read:
        raise Refused(f"{name}: --reads-h names {', '.join(map(str, no_read))}, whose sentence applies no symbol "
                      f"through which evaluation may read the interpretation (`appliesHRead` fails): its truth at "
                      f"values reads nothing H gives, so it is no hypothesis on H")
    return um, cls, mapped, unmapped


# ---------------------------------------------------------------------------------------------
# The Lean text

def wrap_nums(nums, indent, width=100):
    lines, cur = [], ""
    for n in nums:
        piece = f"{n}, "
        if len(cur) + len(piece) + indent > width:
            lines.append(cur.rstrip())
            cur = ""
        cur += piece
    lines.append(cur.rstrip().rstrip(","))
    return ("\n" + " " * indent).join(lines)


def lean_str(x):
    """`x` as a Lean string literal."""
    return '"' + x.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n").replace("\t", "\\t") + '"'


def head_lit(h):
    """A head of `gammaHeads` (a name and its sort arguments' names) as a Lean literal."""
    return "(" + lean_str(h[0]) + ", [" + ", ".join(f".ctor ⟨⟨{lean_str(s)}⟩⟩ []" for s in h[1]) + "])"


def str_code(name):
    """The name as `KoreAML.Distinct.strCode` codes it: its UTF-8 bytes in base 256, the first byte
    the lowest digit, behind a leading 1."""
    code = 1
    for b in reversed(name.encode("utf-8")):
        code = code * 256 + b
    return code


def head_code_lit(h):
    """A head of `gammaHeads` with its name as `KoreAML.Distinct.strCode` codes it, as a Lean literal."""
    return f"({str_code(h[0])}, [" + ", ".join(f".ctor ⟨⟨{lean_str(s)}⟩⟩ []" for s in h[1]) + "])"


def ax_list(nums, indent=3, pre=None):
    """The literals of the axioms `nums`: `U.axN`, or `pre[N].axN` for an axiom of a prelude module."""
    pre = pre or {}
    return "[" + wrap_nums([f"{pre.get(n, 'U')}.ax{n}" for n in nums], indent) + "]"


def ranges(n, first, chunk):
    """[(a, len)] covering 0..n: one block of `first`, then blocks of `chunk`, the last open."""
    out, a = [], 0
    if first and first < n:
        out.append((a, first))
        a = first
    while a + chunk < n:
        out.append((a, chunk))
        a += chunk
    out.append((a, None))
    return out


def pos_join(name, pty, at_p, pred, sound):
    """The lemma `name`: `pred` holds of each item of a list where `at_p` holds of each item paired
    with its position (of type `pty`) in a list at least as long, from `sound`, which gives `pred` of
    an item from `at_p` of it with any position (`--sig-positions`, `--decl-positions`)."""
    return "\n".join([
        f"theorem {name} {{l : List Item}} {{ps : List {pty}}} (hl : l.length ≤ ps.length)",
        f"    (h : (l.zip ps).all {at_p} = true) : l.all {pred} = true := by",
        "  induction l generalizing ps with",
        "  | nil => rfl",
        "  | cons it l ih =>",
        "    cases ps with",
        "    | nil => exact absurd hl (by simp)",
        "    | cons p ps =>",
        "      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h ⊢",
        f"      exact ⟨{sound} h.1, ih (by simpa using hl) h.2⟩"])


def by_ranges(prefix, lst, pred, rs, lem="tieAllE", named=False):
    """The range theorems of `{lst}.all {pred} = true` over `rs`, each its own kernel decision, and
    the term that joins them. `named`: the join names the list and the predicate at every step, so
    each step's statement is fixed before its argument is elaborated, and the predicate's binder
    has the list's member type; the join is then instantiation and the `a + n` of `tieAll_range`
    against the next range's literal start, with nothing of the list or the predicate reduced."""
    thms, chain = [], []
    for a, ln in rs:
        if ln is None:
            thms.append(f"theorem {prefix}_{a} : (({lst}).drop {a}).all {pred} = true := by decide +kernel")
        else:
            thms.append(f"theorem {prefix}_{a} : ((({lst}).drop {a}).take {ln}).all {pred} = true := by decide +kernel")
    lp = f"(l := {lst}) (p := {pred}) " if named else ""
    body = f"{lem}_whole {lp or f'(p := {pred}) '}<|\n"
    for a, ln in rs[:-1]:
        body += f"    {lem}_range {lp}(a := {a}) (n := {ln}) {prefix}_{a} <|\n"
    body += f"    {prefix}_{rs[-1][0]}"
    return "\n".join(thms), body


def generate(name, text_rel, um, cls, mapped, unmapped, sents, head, wf_ok, failing, ob, chunks, raws=None,
             hand=None, chunk=0, at_values=(), cons_head=False, wf_parts=None, split=False,
             account_sorted=None, heads_literal=False, heads_codes=False, attrs_parts=False, decl_parts=False,
             fn_blocks=0, attrs_blocks=0, absent_file=False, builtin_decls=(), decl_syms=False, nojunk_eq=False,
             nojunk_blocks=0, lists_by_class=False, heads_plain=False, sig_pos=False, fnfun_chunk=0,
             decl_pos=False, reads_h=(), fn_readings=False):
    """The Lean text of the tie. `ob`: what `obligations` read; `raws`: each sentence's text as
    written; `hand`: hand-written sections by name (`consistency`), each in place of the generated
    one; `chunk`: the length of the ranges the decisions over the whole user module are cut into
    (0: one decision each); `account_sorted`: `(a, n)` where the user module's indices, in text
    order, are `a, ..., a+n-1`, to prove the account from the sorted class lists; `heads_literal`:
    decide `account_absent`'s ranges on Γ's heads as a literal (`gHeads`); `heads_codes`: and on
    their names' codes (`gCodes`); `attrs_parts`, `decl_parts`: `attrs_agree` and `decl_counts` from
    one decision per conjunct or component; `fn_blocks`: decide `fn_shape` by blocks of that many
    equations (0: one decision); `decl_syms`: decide `decl_counts` and the `declsE` ranges on Γ's
    symbol names as a literal (`gSymCodes`); `nojunk_eq`: `nojunk_items` from each sentence's
    equation to its sort's item (`njEq`); `nojunk_blocks`: the no-junk orders of KItem and of a sort
    of more generators than that by blocks of that many disjuncts (0: one decision); `lists_by_class`:
    `lists_in_account` from one check per class (`tieAll_of_groups`); `heads_plain`: decide
    `account_absent`'s ranges on the codes of Γ's symbol names and subsort pairs (`gSymCodes`,
    `gInjCodes`, `hasHeadCoded`, by `gammaHasHead_coded`), in place of `gHeads`/`gCodes`, and
    `absent_proj_below`'s first conjunct by the same ranges (`absProjE_a`, `tieFilterMap_range`); `decl_pos`:
    the `declsE` ranges on each declaration item's position in `sigItems c` (`declPos`, `inSigItemsAt`);
    `reads_h`: the parameter lemmas named by `--reads-h` (`paramlemma_reads_h`); `fn_readings`: tie the
    function equations whose sentence is Γ's item by a reading (`readings_section`), the others one by
    one, where `fn_pairs` does not apply."""
    raws = raws or {}
    hand = hand or {}
    call_order = ob["call_order"]
    ns = "Tie" + camel(name)
    idx = sorted(cls)
    # a sentence of an overloading symbol: the account's classes in `tieClassesOvl`'s order (the class
    # overload equation before no direction), and the refuted no-confusion sentences apart
    ovl_eq = [i for i in idx if cls[i] == OVL_EQ_CLASS]
    ovl_nc = [i for i in idx if cls[i] == OVL_NC]
    ovl_any = bool(ovl_eq or ovl_nc)
    classes_list = CLASSES[:-1] + [OVL_EQ_CLASS, CLASSES[-1]] if ovl_any else CLASSES
    # KItem's no-junk sentence that leaves out sorts below KItem: in no class, listed apart
    tok_omit = [i for i in idx if cls[i] == TOK_OMIT]
    if len(tok_omit) > 1:
        raise Refused(f"{name}: sentences {', '.join(map(str, tok_omit))} are KItem no-junk sentences that leave out "
                      f"sorts below KItem: one is stated (`tokKItemSorts`)")
    tok_sorts = head.get("omit", {}).get(tok_omit[0], []) if tok_omit else []
    if tok_omit and [e["srt"] for e in tok_sorts] != sents[tok_omit[0]]["omit"]:
        raise Refused(f"{name}: the probe's left-out sorts of sentence {tok_omit[0]} are not listed one per line")
    # the sentences of a function-overloaded generator: in no class, listed apart (`ovlFnApart`), part 1
    # generated, part 2 by hand
    ovl_fn = [i for i in idx if cls[i] == OVL_FN]
    if "ovlfn" in hand and not ovl_fn:
        raise Refused(f"{name}: --hand ovlfn: the text states no sentence of a function-overloaded symbol")
    ovl_fn_rows, ovl_fn_gens = ovl_fn_rows_of(name, ovl_fn, head, sents) if ovl_fn else ({}, [])
    ovl_fn_hand = ovl_fn_hand_of(name, ovl_fn, hand.get("ovlfn")) if ovl_fn else {}
    unmapped = [i for i in unmapped if cls[i] not in (OVL_NC, TOK_OMIT, OVL_FN)]
    by_class = {c: [i for i in idx if cls[i] == c] for c in classes_list}
    # the no-direction sentences that are equations of a projection (`AttrsAgree.eqnHead`), each with
    # the projection's sort X
    abs_proj = [(i, sents[i]["eh"][len(PROJ_PREFIX):]) for i in by_class["no direction"]
                if sents[i]["eh"].startswith(PROJ_PREFIX) and len(sents[i]["eh"]) > len(PROJ_PREFIX)]
    nfn = int(head["nFnItems"])
    nrules = int(head["nRuleItems"])
    # function equations, in fnItems' order
    fn_order = {}
    for i in by_class["function equation"]:
        for j in sents[i]["fnJ"]:
            fn_order.setdefault(j, []).append(i)
    fn_full = (sorted(fn_order) == list(range(nfn)) and all(len(v) == 1 for v in fn_order.values())
               and sorted(v[0] for v in fn_order.values()) == by_class["function equation"])
    # otherwise the items no user sentence is may each be, as written, one sentence of the text's
    # prelude modules (KSEQ's `append`, which Γ holds where a rule or an equation applies it): every
    # other item one user sentence's, each function equation of the user module one item's
    fn_pre = {}
    if not fn_full and nfn and all(len(v) == 1 for v in fn_order.values()) and \
            sorted(v[0] for v in fn_order.values()) == by_class["function equation"]:
        rest = [j for j in range(nfn) if j not in fn_order]
        pre = {j: [i for i, (_, js) in head["fnQ"].items() if j in js] for j in rest}
        if all(len(v) == 1 for v in pre.values()) and len({v[0] for v in pre.values()}) == len(rest):
            fn_order.update(pre)
            fn_full = True
            fn_pre = {v[0]: head["fnQ"][v[0]][0] for v in pre.values()}
    fn_text = [fn_order[j][0] for j in range(nfn)] if fn_full else []
    # each prelude module of such a sentence, with the name of its axioms' literals (`user_axioms`)
    pre_mods = {m: "Prelude" + re.sub(r"[^A-Za-z0-9]", "", camel(m.lower())) for m in sorted(set(fn_pre.values()))}
    fn_user = [i for i in fn_text if i not in fn_pre]
    # otherwise each item may be its sentence up to a renaming of element variables (`alphaB`): an
    # `[owise]` equation's exclusion names its own bound variable
    fn_align, fn_nonlit = False, []
    if not fn_full and nfn:
        cand = [head["fnA"].get(j, []) for j in range(nfn)]
        if all(len(v) == 1 for v in cand) and sorted(v[0] for v in cand) == by_class["function equation"]:
            txt = [v[0] for v in cand]
            nonlit = [j for j in range(nfn) if j not in sents[txt[j]]["fnJ"]]
            if nonlit and all("owise{}()" in raws.get(txt[j], "") for j in nonlit):
                fn_align, fn_text, fn_nonlit = True, txt, nonlit
    if fn_blocks and not fn_full:
        raise Refused(f"{name}: --fn-blocks: the tie states no `fn_shape` (Γ's equations are not the text's "
                      f"sentences one for one" + (", but up to a renaming: `fn_shape_but_owise`)" if fn_align else ")"))
    raw = head["raw"]
    law_idx = [l[0] for l in nested(head["lawIx"])]
    open_law = [l[0] for l in nested(head["openLawIx"])]
    confined = head["readsConfined"] == "true"
    # otherwise each item may be its sentence's translation up to a renaming of one free variable
    # (`TiePair.sameB`) but one, a priority equation's: Γ's item is its sentence with the premise
    # that the clauses of a smaller priority that are not `aside` do not apply (`prioEquation`), and
    # without that premise it is the sentence (`TiePair.minusNeg`), which entails it (W1)
    fn_pair, pair_text, pair_w = False, [], None
    fn_pairs, pair_ws, pair_ac = False, [], []
    fn_rds, pair_rd, pair_un, pair_cut, pair_ens, pair_sv, pair_ex = False, [], [], [], [], [], []
    fw = head["fnW"]
    # the pins of a many-to-one alignment (`TiePair.fnTextMany`, `pinsOK`): the clauses one equation is
    # read as (`splitGroups`: function, first clause, count, sentence, Γ's first item), each pinned to
    # that equation, and the clauses read from a `symbol-overload` axiom (`ovlPins`), each pinned to it
    fn_pins = [tuple(map(int, p_)) for p_ in re.findall(r"\((\d+), (\d+)\)", head.get("pins", ""))]
    split_groups = [(n_, int(p_), int(k_), None if i_ == "none" else int(i_), int(j_)) for n_, p_, k_, i_, j_ in
                    re.findall(r"([^\s\[\],]+)\t(\d+)\t(\d+)\t(\w+)\t(\d+)", head.get("splitGroups", ""))]
    ovl_pins = [(n_, int(p_), None if i_ == "none" else int(i_), int(j_)) for n_, p_, i_, j_ in
                re.findall(r"([^\s\[\],]+)\t(\d+)\t(\w+)\t(\d+)", head.get("ovlPins", ""))]
    pair_sp, pair_pn, pin_other = [], [], []
    if split_groups and not fn_full and not fn_align and nfn and not fn_readings:
        raise Refused(f"{name}: an equation is read as several clauses ("
                      + ", ".join(f"{n_} clauses {p_}..{p_ + k_ - 1}: sentence {i_}" for n_, p_, k_, i_, _ in split_groups)
                      + "): the function sentences are aligned with Γ's items many to one (`TiePair.fnTextMany`), "
                      "which only the --fn-readings section states")
    if not fn_full and not fn_align and nfn and (not confined or fn_readings) and (not raw or fn_readings) and \
            (not fn_pins or fn_readings) and \
            sorted(fw) == list(range(nfn)) and int(head.get("pairTextLen", -1)) == nfn and \
            all(fw[j]["idx"] is not None for j in range(nfn)):
        txt = [fw[j]["idx"] for j in range(nfn)]
        pinned = {j for j, _ in fn_pins}
        ws = [j for j in range(nfn) if not fw[j]["same"] and j not in pinned]
        fn_prio_list = [int(x) for x in re.findall(r"\d+", head["fnPrios"])]
        w1_ok = lambda j: fw[j]["narrowed"] and fw[j]["wtext"] and fw[j]["differs"]
        ac_ok = lambda j: fw[j]["ac"] and fw[j]["differs"]
        if not fn_pins:
            common = sorted(txt) == sorted(by_class["function equation"] + by_class["priority equation"]) and \
                len(set(txt)) == nfn and [sents[i]["prio"] for i in txt] == fn_prio_list
        else:
            # pin mode: each sentence of the two classes, and each pinned sentence of another class
            # (`fnPinOther`), at one position, or at the k positions of the k clauses it is read as;
            # the priorities the sentences state are the clauses' but at the overload clauses
            if head.get("pinsOK") != "true" or head.get("pinsMissing") != "0":
                raise Refused(f"{name}: the pins {fn_pins} of the many-to-one alignment are not `TiePair.pinsOK`, "
                              f"or a run of clauses has no sentence of its id (pinsMissing {head.get('pinsMissing')})")
            nones = [int(x) for x in re.findall(r"\d+", head.get("pairNone", ""))]
            if nones:
                raise Refused(f"{name}: Γ's item{'s' if len(nones) > 1 else ''} {', '.join(map(str, nones))} "
                              f"{'have' if len(nones) > 1 else 'has'} no sentence in the many-to-one alignment "
                              f"(`TiePair.fnTextMany` gives none there), which no form here states")
            fe_pe = set(by_class["function equation"] + by_class["priority equation"])
            pin_other = sorted({i for _, i in fn_pins} - fe_pe)
            mult = {i_: k_ for _, _, k_, i_, _ in split_groups}
            ovl_js = {j_ for _, _, _, j_ in ovl_pins}
            missing = sorted(fe_pe - set(txt))
            if missing:
                raise Refused(f"{name}: the function sentence{'s' if len(missing) > 1 else ''} "
                              f"{', '.join(map(str, missing))} {'are' if len(missing) > 1 else 'is'} at no position of "
                              f"the many-to-one alignment: a sentence with no item has nothing to tie")
            common = set(txt) == fe_pe | set(pin_other) and \
                all(txt.count(i) == mult.get(i, 1) for i in set(txt)) and \
                all(sents[txt[j]]["prio"] == fn_prio_list[j] for j in range(nfn) if j not in ovl_js)
            if not common:
                raise Refused(f"{name}: the many-to-one alignment {txt} does not hold each function sentence once, "
                              f"or a split sentence once per clause it is read as, or a sentence's priority is not "
                              f"its clause's")
            pair_sp = [(j_, k_, i_) for _, _, k_, i_, j_ in split_groups]
            pair_pn = [(j_, i_) for _, _, i_, j_ in ovl_pins]
        if len(ws) == 1 and w1_ok(ws[0]) and common and not confined and not fn_pins:
            fn_pair, pair_text, pair_w = True, txt, ws[0]
        # several such items, or an item that is its sentence up to the order of the operands of its
        # sorted disjunctions and the names of its variables (`TieAlpha.acEqB`: an `[owise]`
        # equation's exclusion, which the text writes in another order with other bound variables)
        elif ws and common and all(ac_ok(j) or w1_ok(j) for j in ws) and not confined and not fn_pins:
            fn_pairs, pair_text = True, txt
            pair_ac = [j for j in ws if ac_ok(j)]
            pair_ws = [j for j in ws if not ac_ok(j)]
        # with --fn-readings, also an item whose sentence writes an alternative beside its right side's
        # first conjunct that holds nothing (`TieRhs.orEmptyOK`, `orBottom`'s `dropEmptyAlts`), each item
        # tied by its own theorem, and an item no reading here ties left uncovered with its sentence,
        # the others tied as written (`readings_section`); a text that reads a confined sort too; and,
        # with pins, the clauses one equation is read as (`pair_sp`, each `(first item, count, sentence)`)
        elif fn_readings and (ws or fn_pins) and common:
            rd_ok = lambda j: head.get("fnRd", {}).get(j, {}).get("orEmpty", False) and fw[j]["differs"]
            fn_rds, pair_text = True, txt
            pair_ac = [j for j in ws if ac_ok(j)]
            pair_ws = [j for j in ws if not ac_ok(j) and w1_ok(j)]
            pair_rd = [j for j in ws if not ac_ok(j) and not w1_ok(j) and rd_ok(j)]
            # an item whose premise Γ writes through a cut of the clause's `requires` (`TieCutEq`: the
            # readings `andUnderAppCut` and `notAsCondition`), the sentence being the premise as written
            pair_cut = [j for j in ws if j not in pair_ac + pair_ws + pair_rd and j in head.get("fnCut", {})
                        and fw[j]["differs"]]
            # an item whose sentence writes its right side r as `\and{s}(r, \top{s}())` (`andAsEnsures`:
            # `TieRhs.rhsMap TieRhs.andTop`), and one whose sentence holds two memberships in one set variable
            # where Γ's item has two element variables (`setVarInDropped`: test/NoteSetVarIn.lean's literal
            # axioms `nsvAxS` and `nsvAxG`, `nsv_iff`)
            done = pair_ac + pair_ws + pair_rd + pair_cut
            fe = head.get("fnEns", {})
            pair_ens = [j for j in ws if j not in done and fe.get(j, {}).get("andTop", False) and fw[j]["differs"]]
            pair_sv = [j for j in ws if j not in done + pair_ens and fe.get(j, {}).get("setvar", False)
                       and fw[j]["differs"]]
            # an item an existential clause gives (`existentialClause`), whose right side the probe finds in a
            # shape of EX_SHAPES against the sentence's (`WX` lines)
            fx = head.get("fnEx", {})
            pair_ex = [j for j in ws if j not in done + pair_ens + pair_sv and j in fx and fw[j]["differs"]
                       and fx[j]["i"] == txt[j]]
            pair_un = [j for j in ws if j not in done + pair_ens + pair_sv + pair_ex]
    pair_cut_l = [(j, pair_text[j], head["fnCut"][j]) for j in pair_cut]
    agree = ob["agree"]
    facts_kind = ob["kind"]
    # a held-named function's fact or a `[total]` function's totality owed (`--hand consistency`
    # only): the hand section states `consistent` for every H, by `FnHyp` (`fnHypH`) or otherwise
    held_total = "consistency" in hand and bool(ob.get("held") or ob.get("total") or ob.get("prehyp"))
    hand_c = hand.get("consistency", "")
    # with an open generator, a model for every H is not asked: at an H whose values of the generator
    # identify what the text's sentences keep apart, Γ holds the generator's graph at H beside them.
    # The hand section states `consistent` under the hypotheses on H it names, and a model at
    # `lawHooks c H` for every H (`consistent_lawHooks`), where the generator's values are its free
    # applications
    raw_hand = bool(raw) and "consistency" in hand
    if raw_hand and not (re.search(r"^theorem consistent \(H : HookParams\)", hand_c, re.M) and re.search(
            r"^theorem consistent_lawHooks \(H : HookParams\) : Consistent \(c\.withHooks \(lawHooks c H\)\)", hand_c, re.M)):
        raise Refused(f"{name}: an open generator: the consistency section states `consistent` "
                      f"(`theorem consistent (H : HookParams) …`) and `consistent_lawHooks` "
                      f"(`theorem consistent_lawHooks (H : HookParams) : Consistent (c.withHooks (lawHooks c H))`)")
    if held_total and not raw_hand and not re.search(r"^theorem consistent \(H : HookParams\) : Consistent \(cH H\)", hand_c, re.M):
        raise Refused(f"{name}: the consistency section does not state `consistent` for every H "
                      f"(`theorem consistent (H : HookParams) : Consistent (cH H)`)")
    fnhyp_hand = held_total and bool(re.search(r"^theorem fnHypH \(H : HookParams\) : FnHyp \(cH H\)", hand_c, re.M))
    # without `FnHyp`, the hand section may state the function functional sentences at values in
    # every model of `Γc` (`fnFun_at_values`, the sort predicates' results), and `FnHyp` false
    fnfun_hand = held_total and not fnhyp_hand and bool(re.search(
        r"^theorem fnFun_at_values \(H : HookParams\) : ∀ ad ∈ fnFunText, EntailsAtValuesΓc \(cH H\) ad \(trS ad\)\.pat",
        hand_c, re.M))
    notfnhyp_hand = held_total and not fnhyp_hand and bool(re.search(
        r"^theorem not_fnHypH \(H : HookParams\) : ¬ FnHyp \(cH H\)", hand_c, re.M))
    # a clause's predicate not `\top`: `FnHyp` is no consequence of the named facts, so the section says
    # whether it holds, `fnHypH` or `not_fnHypH`; beside an open generator it may say neither, and
    # `FnHyp` is then owed
    # a clause's match independence owed, the consistency section by hand (and no other fact but a
    # rule's or clause's condition): it proves what it owes, or refutes that match independence for
    # every H beside `FnHyp` false for every H and `consistent` (`match_refuted_of`)
    # The same where the text also owes a held-named function's fact (and no other fact of the
    # held form): a section that refutes the match independence proves the held fact for every H
    # (`held`), and the text is then taken in the match-refuted form, the held fact among what holds
    held_only = bool(ob.get("held")) and not ob.get("total") and not ob.get("prehyp")
    match_ref = (match_refuted_of(name, hand_c, held=held_only)
                 if "consistency" in hand and ob["match"] and (not held_total or held_only)
                 and not raw and not agree else None)
    held_ref = bool(match_ref and match_ref.get("held"))
    held_total = held_total and not held_ref
    if ob.get("prehyp") and not (fnhyp_hand or notfnhyp_hand or raw_hand):
        raise Refused(f"{name}: a clause's predicate is not \\top: the consistency section states `FnHyp` for every H "
                      f"(`theorem fnHypH (H : HookParams) : FnHyp (cH H)`) or that it fails "
                      f"(`theorem not_fnHypH (H : HookParams) : ¬ FnHyp (cH H)`)")
    # otherwise, where each function functional sentence is, as written, a sort predicate's
    # `functional` sentence and the clauses meet what `LibEv.sortPredFun_evC` reads, the tie states
    # them at values in every model of `Γc` (`fnFun_section`)
    fnfun_idx = by_class["function functional"]
    fnfun_ok = {int(x) for x in re.findall(r"\d+", head.get("fnFunOK", ""))}
    fnfun_gen = (not fnfun_hand and "fnFun" not in hand_c and bool(fnfun_idx) and head.get("fnFunGate") == "true"
                 and all(i in fnfun_ok and sents[i]["plain"] for i in fnfun_idx))
    tp_params = ob["hform"] and head["totalNil"] != "true"
    # where a `[total]` function applies a parameter the text declares total, its totality holds
    # under the interpretations total on those parameters (`totalObligationsRP callOrder
    # defn.totalParams`): the statements take `ParamsTotal` as the hypothesis on H, and one H meets
    # it (`constH` at a value the search exhibits of the parameters' one result sort). Where the
    # consistency section is by hand and owes a fact (`held_total`), it states `consistent` for every
    # H with no hypothesis on H, which is what the totality is read for: no `ParamsTotal` is stated,
    # and a function that still lacks its totality leaves its functional sentence owed as `FnHyp`
    tp_held = (tp_params and not held_total and head.get("totalTp") == "true"
               and head.get("totalWit") == "true")
    # otherwise, where the tie states `FnHyp` for every H (`fnHypH`, without a hypothesis on H: the
    # consistency section by hand, or the generated one of a text without an open generator, an owed
    # agreement or a parameter declared total), and each function functional sentence is, as written,
    # a sort predicate's `functional` sentence or that of a function of the text declared total: the
    # tie states them at values in every model of `Γc` from `FnHyp`, which gives a function declared
    # total its values and decides the clauses' conditions where `needsWitness` holds
    # (`fnfun_section_fnhyp`)
    fnhyp_all = (bool(re.search(r"^theorem fnHypH \(H : HookParams\) : FnHyp \(cH H\)", hand_c, re.M))
                 if "consistency" in hand else not raw and not agree and not tp_held)
    fnfun_u = {int(x) for x in re.findall(r"\d+", head.get("fnFunU", ""))}
    fnfun_fh = (not fnfun_gen and not fnfun_hand and "fnFun" not in hand_c and bool(fnfun_idx) and fnhyp_all
                and head.get("fnFunPre") == "true"
                and all((i in fnfun_ok or i in fnfun_u) and sents[i]["plain"] for i in fnfun_idx))
    fnfun_user = [i for i in fnfun_idx if i not in fnfun_ok] if fnfun_fh else []
    fnfun_gen = fnfun_gen or fnfun_fh
    fnfun_any = fnfun_hand or fnfun_gen
    if fnfun_chunk and fnfun_fh:
        raise Refused(f"{name}: --fnfun-chunk cuts the sort-predicate route's `fnFun_checked` and `fnFun_trS`; "
                      f"this text's function functional sentences take the `FnHyp` route (`fnfun_section_fnhyp`), "
                      f"which it does not cut")
    parts = dict(zip(["ctors", "fns", "hooks", "colls", "prios"], head["attrsParts"].split()))
    # `attrsAgree` false by `prios` alone, where a clause's priority is given by the reading of a
    # `symbol-overload` axiom (0) and by no attribute, or where one equation is read as several clauses
    # (the equation states one priority, the clauses are counted each): layer 1 is stated with the four
    # other parts, `AttrsAgree.priosBut` with those clauses (of a run, all but its first) and the
    # overload axioms left out, and for each clause left out the theorem that ties Γ's item to its
    # sentence (`prios_out`: `tie`), or for a clause of a run the theorem that its item is aligned with
    # the run's sentence at the priority that sentence states (`split`)
    prios_out = None
    out_cl = re.findall(r"([^\s\[\],]+)\t(\d+)", head.get("priosOutCl", ""))
    split_cl = re.findall(r"([^\s\[\],]+)\t(\d+)", head.get("priosSplitCl", ""))
    if head["attrsAgree"] != "true" and [k for k, v in parts.items() if v != "true"] == ["prios"] and \
            head.get("priosBut") == "true" and (out_cl or split_cl):
        prios_out = dict(cl=[(n, int(i)) for n, i in out_cl + split_cl],
                         ax=[int(x) for x in re.findall(r"\d+", head.get("priosOutAx", ""))],
                         j=[int(x) for x in re.findall(r"\d+", head.get("priosOutJ", ""))])
        # each overload clause left out is tied to its sentence: Γ's item for it is one overload axiom's
        # translation as written (`fnJ`), so Γ entails that sentence (`prios_out_entailed<j>`)
        if len(prios_out["j"]) != len(out_cl):
            raise Refused(f"{name}: the probe gives no item of Γ for each clause `priosBut` leaves out")
        # each clause of a run left out: Γ's item `j`, aligned with the run's sentence (`prios_split_at<j>`)
        split_j = [int(x) for x in re.findall(r"\d+", head.get("priosSplitJ", ""))]
        if len(split_j) != len(split_cl):
            raise Refused(f"{name}: the probe gives no item of Γ for each clause of a run `priosBut` leaves out")
        prios_out["split"] = []
        for (n_, ci), j in zip(split_cl, split_j):
            gi = [i_ for g_n, p_, k_, i_, j0 in split_groups if g_n == n_ and p_ < int(ci) < p_ + k_ and j0 + int(ci) - p_ == j]
            if len(gi) != 1 or not fn_rds or not any(j0 <= j < j0 + k_ for j0, k_, _ in pair_sp):
                raise Refused(f"{name}: attrsAgree false by prios alone, and `AttrsAgree.priosBut` holds with the clauses "
                              f"of a run one equation is read as left out, but the clause {ci} of {n_} (Γ's item {j}) is in "
                              f"no run the function section aligns with its sentence (--fn-readings, `fnPins`), which "
                              f"the layer-1 form names for each clause left out")
            prios_out["split"].append((n_, int(ci), j, gi[0]))
        prios_out["tie"] = []
        # or, with --fn-readings, Γ's item binds the argument `inj{A, N}(v)` by a membership where the axiom
        # pinned to the clause (`pair_pn`) applies the function to the argument pattern itself: the axiom is
        # the item's text form (`TieOvlMem.textItem`) up to the names of the variables, and Γ entails it
        # through `TieOvlMem.ovlMem_entailed` with Cons-Fun of the injection, an item of Γ (`mem`, the
        # probe's `WO` line)
        prios_out["mem"] = {}
        for (n_, ci), j in zip(prios_out["cl"][:len(out_cl)], prios_out["j"]):
            at_ = [a for a in prios_out["ax"] if j in sents.get(a, {}).get("fnJ", [])]
            om = head.get("fnOvl", {}).get(j)
            pn = [i_ for j_, i_ in pair_pn if j_ == j]
            if len(at_) != 1 and fn_rds and not confined and len(pn) == 1 and pn[0] in prios_out["ax"] and om and \
                    om["idx"] == pn[0] and all(om[k_] for k_ in ("ok", "inj", "fun", "same", "differs")):
                prios_out["mem"][j] = om
                at_ = pn
            if len(at_) != 1:
                raise Refused(f"{name}: attrsAgree false by prios alone, and `AttrsAgree.priosBut` holds with the "
                              f"overload clauses and axioms left out, but the clause {ci} of {n_} (Γ's item {j}) is "
                              f"not the translation of one overload axiom ({', '.join(map(str, prios_out['ax'])) or 'none'}) "
                              f"as written (Γ's item binds the argument by a membership, the axiom applies the "
                              f"function to the argument pattern itself), nor, with --fn-readings on a text that reads "
                              f"no confined sort, the axiom pinned to it that is the item's text form with the "
                              f"argument an injection whose Cons-Fun is Γ's (`TieOvlMem`: "
                              f"{head.get('fnOvl', {}).get(j, 'no `WO` line')}): no theorem here ties it to its "
                              f"sentence, and the layer-1 form names one for each clause left out")
            prios_out["tie"].append((n_, ci, j, at_[0]))
        if law_idx or raw:
            raise Refused(f"{name}: attrsAgree false by the priorities of the clauses left out beside a law or an open "
                          f"generator: tiegen states the priorities left out on neither")
        if attrs_parts:
            raise Refused(f"{name}: --attrs-parts states `attrs_agree` from its five conjuncts; with `prios` false "
                          f"(the clauses left out) the attributes are stated by `attrs_parts` and `attrs_prios_but`")
    elif head["attrsAgree"] != "true":
        bad = [k for k, v in parts.items() if v != "true"]
        if split_cl and "prios" in bad:
            bad = [b_ + (" (an equation read as several clauses: `priosBut` with them left out is "
                         f"{head.get('priosBut')})" if b_ == "prios" else "") for b_ in bad]
        raise Refused(f"{name}: the attributes do not agree with the definition (attrsAgree false; failing "
                      f"{', '.join(bad)})")
    # an overload clause pinned to its axiom: the function section states its item from the sentence
    # where layer 1 ties the two through `TieOvlMem` (`prios_out["mem"]`); otherwise no form here does
    pair_om = [(j_, i_, prios_out["mem"][j_]) for j_, i_ in pair_pn if prios_out and j_ in prios_out["mem"]]
    pn_bad = [(j_, i_) for j_, i_ in pair_pn if not (prios_out and j_ in prios_out["mem"])]
    if fn_rds and pn_bad:
        raise Refused(f"{name}: the clause{'s' if len(pn_bad) > 1 else ''} read from a `symbol-overload` axiom "
                      + ", ".join(f"(Γ's item {j_}, sentence {i_})" for j_, i_ in pn_bad)
                      + " are aligned with their axioms (`fnPins`), but no form of the function section states "
                      "such an item from its sentence")
    taken = set(RESERVED)
    rn = [ident(short_sym(k["name"]), f"openGen{j}", taken) for j, k in enumerate(raw)]
    sn = {}
    for k in raw:
        if k["res"] not in sn:
            sn[k["res"]] = ident(k["sort"].lower() if k["sort"].isalpha() else None,
                                 f"srt{k['res']}", taken)
    cons_text = [i for i in idx if cls[i] in CONS_CLASSES and sents[i]["cons"] and sents[i]["plain"]]
    nj = by_class["no junk"]
    nj_triv = [(i, sents[i]["triv"][0]) for i in nj if sents[i]["triv"]]
    nj_items = [i for i in nj if not sents[i]["triv"] and sents[i]["consItem"]]
    kc = head["kitemCons"].split()
    kp = head["kitemPerm"].split()
    kitem_ok = kc == ["true", "false"] and kp == ["true", "true"]
    nj_kitem = [i for i in nj if not sents[i]["triv"] and not sents[i]["consItem"] and sents[i]["kitem"] and kitem_ok]
    # the no-junk sentence of another sort with generators that is not Γ's item as written: the item
    # over its generators in the text's order (`gensInOrder`) or in a permutation of
    # `Semantics.gens`, whatever the sort (`noJunkItem_of_subset` reads the generators as a set); the
    # sort of an open generator also states that generator open
    nj_sorts = [(i, head["nj"][i][0]) for i in nj
                if not sents[i]["triv"] and not sents[i]["consItem"] and i not in nj_kitem and head["nj"].get(i)]
    nj_sort_new = {}
    for i, e in nj_sorts:
        if e["srt"] not in sn:
            sn[e["srt"]] = ident(e["sort"].lower() if e["sort"].isalpha() else None, f"srt{e['srt']}", taken)
            nj_sort_new[e["srt"]] = e["sort"]
    inv = {j: i for i, j in mapped.items()}
    idem = inv.get(61) if cls.get(inv.get(61)) == "set idempotence" else None
    # the idempotence sentences of the other set collections (the definition's own, hooked to
    # SET.concat), each `(index, concatenation symbol, variable)`; refuted by
    # `setColl_idem_refuted_text`, which decides in the kernel that the collection is a set
    # collection with a value of its key sort and that the sentence is its idempotence sentence
    own_idem = [(i,) + m for i in by_class["set idempotence"] if i != idem
                for m in [own_idem_shape(raws.get(i, ""))] if m]
    lib166 = inv.get(166) if cls.get(inv.get(166)) == "library" else None
    rule_map = [(j, ix[0]) for j, ok, ix in head["rules"] if ok and len(ix) == 1]
    rules_full = (len(rule_map) == nrules and sorted(i for _, i in rule_map) == by_class["rewrite rule"])
    rule_text = [i for _, i in rule_map] if rules_full else []
    comp_map = [(j, i) for j, i in rule_map if j in head.get("ruleComp", ())] if rules_full else []
    covered = set(fn_text) | set(rule_text) | set(cons_text) | {i for i, _ in nj_triv} | set(nj_items) | set(nj_kitem)
    covered |= {i for i, _ in nj_sorts}
    if fn_pair or fn_pairs:
        covered |= set(pair_text)
    if fn_rds:
        covered |= set(pair_text) - {pair_text[j] for j in pair_un} - {i_ for _, _, i_ in pair_sp}
    # the sentences read as several clauses that a hand section ties from the run's items (`--hand runs`)
    runs_hand = runs_hand_of(name, hand["runs"], pair_sp, confined, split) if "runs" in hand else {}
    covered |= {i_ for _, _, i_ in pair_sp if runs_hand}
    covered |= {i for i, _, _ in own_idem}
    if prios_out:
        covered |= {i for _, _, _, i in prios_out["tie"]}
    if idem is not None:
        covered.add(idem)
    # the rule sentences a hand section ties (`--hand rules`), where tiegen does not
    rules_hand = (rules_hand_of(name, hand["rules"], by_class["rewrite rule"], rules_full, split,
                                sig_origin=head["sigAll"] == "true", cls=cls,
                                confined=head["readsConfined"] == "true")
                  if "rules" in hand else None)
    if rules_hand:
        covered |= set(rules_hand["idx"])
    # the rule sentences the hand section ties under a premise no sentence is shown to state, apart from those
    # tied with none and from `uncovered`
    under_premise = [(i, rules_hand["premise"]) for i in rules_hand["idx"]] if rules_hand and rules_hand["premise"] else []
    # a user lemma has no generated theorem: it is the tie's remainder, as an uncovered sentence of a
    # class with a theorem is
    uncovered = [(i, cls[i]) for i in idx
                 if (cls[i] in THEOREM_CLASSES and i not in covered) or cls[i] in USER_LEMMA_CLASSES]
    gamma = (fn_full and rules_full) or (fn_align and nrules == 0)
    fn_any = fn_full or fn_align
    open_fun = [i for i in idx if cls[i] == OPEN_FUNCTIONAL_CLASS and sents[i]["fh"] in {k["name"] for k in raw}]
    param_lem = by_class[PARAM_LEMMA_CLASS]
    param_fun = by_class[PARAM_FUNCTIONAL_CLASS]
    # the sort-quantified parameter functional sentences, each with the parameters declared total that are
    # instances of its head (the probe's `FQ` lines)
    sq_pairs = [(i, q) for i in param_fun for q in head.get("fq", {}).get(i, [])]
    sq_idx = sorted({i for i, _ in sq_pairs})
    sq_wit = bool(sq_pairs) and "consistency" not in hand and not raw and not agree and not tp_held and \
        head.get("totalWit") == "true"
    if sq_pairs and (ovl_fn or tok_omit or ovl_nc or ovl_any):
        raise Refused(f"{name}: the sort-quantified parameter functional sentences ({', '.join(map(str, sq_idx))}) "
                      f"beside an overloading symbol or KItem's no-junk sentence listed apart: tiegen states not both")
    if sq_pairs and (chunk or heads_literal or heads_codes or heads_plain or split):
        raise Refused(f"{name}: the sort-quantified parameter functional sentences ({', '.join(map(str, sq_idx))}) "
                      f"are stated in `account_absent` and `absent_closed` by one decision over the user module: "
                      f"--chunk, --heads-literal, --heads-codes, --heads-plain and --split do not state them")
    total_names = re.findall(r"[^\s\[\],]+", head.get("totalParams", ""))
    user_lem, user_lem_v = by_class[USER_LEMMA_CLASS], by_class[USER_LEMMA_VALUES_CLASS]
    if tp_params and not held_total and (not tp_held or raw or agree or ob["match"] or ob["owed"]):
        raise Refused(f"{name}: a `[total]` function owes the totality of a parameter the text declares total "
                      f"(`totalObligationsRP callOrder []` not empty): tiegen states `ParamsTotal` as the hypothesis "
                      f"only where the totality holds under it (`totalObligationsRP callOrder defn.totalParams` empty), "
                      f"one value exhibited is of every such parameter's result sort (`constTotal`), and no open "
                      f"generator, agreement, match independence or condition is owed")
    if raw and agree:
        raise Refused(f"{name}: an open generator beside an owed agreement: tiegen states not both")
    if raw and facts_kind != "FnFacts" and "consistency" not in hand:
        raise Refused(f"{name}: an open generator and obligations of the form {facts_kind}: tiegen states the "
                      f"open generator's consistency section through `FnFacts` only, otherwise by hand")
    if confined and head["litBool"] != "true":
        raise Refused(f"{name}: the definition reads a confined sort and Bool holds other than its literals (`Γcl` empty)")
    law_fns = sorted({sents[i]["eh"] for i in law_idx})
    rawd = [(k, rn[j], sn[k["res"]]) for j, k in enumerate(raw)]
    ogs = "open generator's" if len(raw) == 1 else "open generators'"
    # the law of each item of `lawItemsK`, in its order: per open generator, its associativity, then
    # its idempotence
    open_law_of = [(r, law) for k, r, _ in rawd for law, a in (("associativity", "assoc"), ("idempotence", "idem"))
                   if k[a] == "true"]
    if len(open_law_of) != len(open_law):
        raise Refused(f"{name}: the probe's law items of the open generators ({len(open_law)}) are not one per "
                      f"`assoc` and `idem` ({len(open_law_of)})")
    sig_rs = ranges(int(head["nSig"]), chunks[0], chunks[1])
    decl_rs = ranges(int(head["nDecl"]), 0, chunks[2])
    dc = head["declCounts"].split()

    L = []
    w = L.append
    marks = []
    mark = lambda m: marks.append((len(L), m))  # the section of the file `--split` puts what follows in

    def gsym_block(beq):
        """The literal `gSymCodes` of Γ's symbol names' codes and its equation (`--decl-syms-literal`,
        `--heads-plain`), with `symCode_beq` where `beq` (`hasSymL_eq` reads it)."""
        w("/-! ## Γ's symbol names, as a literal -/")
        w("")
        w("/-- Γ's symbol names (`c.symName` of each of `kernelSyms c`, in its order), each as its code")
        w("(`KoreAML.Distinct.strCode`), written out. -/")
        w("def gSymCodes : List Nat :=")
        w("  [" + wrap_nums([str(str_code(n)) for n in head["gSyms"]], 3) + "]")
        w("")
        w("theorem gSymCodes_eq :")
        w("    (kernelSyms c).map (fun k => KoreAML.Distinct.strCode (c.symName k.name)) = gSymCodes := by")
        w("  decide +kernel")
        w("")
        if beq:
            w("/-- Two names are equal exactly where their codes are (`strCode_inj`). -/")
            w("theorem symCode_beq (a b : String) :")
            w("    (KoreAML.Distinct.strCode a == KoreAML.Distinct.strCode b) = (a == b) := by")
            w("  apply Bool.eq_iff_iff.mpr")
            w("  simp only [beq_iff_eq]")
            w("  exact ⟨fun h => KoreAML.Distinct.strCode_inj h, fun h => h ▸ rfl⟩")
            w("")
    # ---- header
    w("/-")
    kp = kfix.conf(name).get("kore") if not kfix.recorded_sha(name) else None
    if kp:
        # a fixture of a hand-written KORE text: the text is that file's, copied
        w(f"  The tie (C14) on `{text_rel}`, a copy of the hand-written KORE text `{kp}` of construct fixture {name}")
    else:
        w(f"  The tie (C14) on `{text_rel}`, the kompiled text of construct fixture {name}")
    w(f"  (`test/constructs/fixtures/{name}`), sentence by sentence, against the translation of the text as")
    w("  written (`trS ad := trAxiom k.symbolDecls k.aliasNames ad`), on the literals `kore` and `defn`, for")
    w("  every interpretation H. Nothing here reads `Parse.parse` or `emit`. Written by")
    # the flags that change what is stated or how it is decided, so that the tie is reproduced from its
    # header: the user lemmas' classes, and the forms of the declarations' ranges
    cmd = name + (f" --at-values {','.join(map(str, sorted(at_values)))}" if at_values else "") + \
        (f" --reads-h {','.join(map(str, sorted(reads_h)))}" if reads_h else "") + \
        (" --sig-positions" if sig_pos else "") + (" --decl-positions" if decl_pos else "") + \
        (" --decl-syms-literal" if decl_syms else "")
    if hand:
        w(f"  `test/constructs/tiegen.py {cmd}`, its {', '.join(sorted(hand))} section by hand; run from the package root:")
        w(f"  `lake env lean -j1 test/{ns}.lean`.")
    else:
        w(f"  `test/constructs/tiegen.py {cmd}`; run from the package root: `lake env lean -j1 test/{ns}.lean`.")
    w("")
    if confined:
        w("  The definition reads a confined sort (`readsConfined_c`, `Semantics.readsConfined`), so its")
        w("  theory is `Γc = Γ ∪ Γcl`. Each statement of layers 1 and 2 is over Γ; `Γc` holds every premise")
        w("  of Γ, so each entailment holds over `Γc` too (`entails_c`, the `_c` forms at the end)" +
          (", and every\n  premise of `Γc` is a premise of Γ or `boolClosed`, the one item of `Γcl` here, which no sentence\n"
           "  states (`gamma_origin_c`)." if gamma else "."))
        if runs_hand:
            w(textwrap.fill(
                "But " + ", ".join(f"`sp{j0}_entailed`" for j0, _, _ in pair_sp) + ", of a sentence read as several "
                "clauses: stated over `Γc` and not over Γ, from the facts of a model of `Γc`"
                + (", `boolClosed` among them" if any(runs_hand.values()) else "") + ".",
                width=100, initial_indent="  ", subsequent_indent="  ", break_on_hyphens=False, break_long_words=False))
        w("")
    w("  Layer 1.")
    if wf_ok:
        w("  - `wf_defn`: `wf defn = true`.")
    else:
        w(f"  - `coreOK`: `coreOK`; `wf` fails at the conjuncts {', '.join(failing)} (`wfFailing`).")
    if ovl_fn:
        refl = (f", the {numword(len(ovl_nc))} refuted sentence{'s' if len(ovl_nc) > 1 else ''} in no class (`ovlRefuted`)"
                if ovl_nc else "")
        tokl = f", KItem's no-junk sentence {tok_omit[0]}, listed apart (`tokKItemApart`)," if tok_omit else ""
        w(textwrap.fill(
            f"- The account: the class lists{refl}{tokl} and the {numword(len(ovl_fn))} sentence"
            f"{'s' if len(ovl_fn) > 1 else ''} of a function-overloaded symbol, listed apart (`ovlFnApart`), "
            f"partition the {len(idx)} sentences of the user module {um}, the classes in "
            f"`{'tieClassesOvl' if ovl_any else 'tieClasses'}`' order (`account`, `account_sizes`, `account_classes`); "
            "the no-direction class holds exactly the sentences that apply a symbol Γ lacks (`account_absent`, "
            "`absent_closed`).", width=100, initial_indent="  ", subsequent_indent="    ", break_on_hyphens=False,
            break_long_words=False))
    elif tok_omit:
        refl = (f", the {numword(len(ovl_nc))} refuted sentence{'s' if len(ovl_nc) > 1 else ''} in no class (`ovlRefuted`)"
                if ovl_nc else "")
        w(textwrap.fill(
            f"- The account: the class lists{refl} and KItem's no-junk sentence {tok_omit[0]}, listed apart "
            f"(`tokKItemApart`), partition the {len(idx)} sentences of the user module {um}, the classes in "
            f"`{'tieClassesOvl' if ovl_any else 'tieClasses'}`' order (`account`, `account_sizes`, `account_classes`); "
            "the no-direction class holds exactly the sentences that apply a symbol Γ lacks (`account_absent`, "
            "`absent_closed`).", width=100, initial_indent="  ", subsequent_indent="    ", break_on_hyphens=False,
            break_long_words=False))
    elif ovl_nc:
        w(f"  - The account: the class lists and the {numword(len(ovl_nc))} refuted sentence{'s' if len(ovl_nc) > 1 else ''} in no class (`ovlRefuted`)")
        w(f"    partition the {len(idx)} sentences of the user module {um}, the classes in `tieClassesOvl`'s order")
        w("    (`account`, `account_sizes`, `account_classes`); the no-direction class holds exactly the")
        w("    sentences that apply a symbol Γ lacks (`account_absent`, `absent_closed`).")
    elif ovl_any:
        w(f"  - The account: the class lists partition the {len(idx)} sentences of the user module {um}, in")
        w("    `tieClassesOvl`' order (`account`, `account_sizes`, `account_classes`); the no-direction class holds")
        w("    exactly the sentences that apply a symbol Γ lacks (`account_absent`, `absent_closed`).")
    elif sq_pairs:
        w(textwrap.fill(
            f"- The account: the class lists partition the {len(idx)} sentences of the user module {um}, in "
            "`tieClasses`' order (`account`, `account_sizes`, `account_classes`); the no-direction class holds "
            "exactly the sentences that apply a symbol Γ lacks, but the sort-quantified parameter functional "
            f"sentence{'s' if len(sq_idx) > 1 else ''} ({', '.join(map(str, sq_idx))}, `paramFunctionalSQ`), "
            f"which appl{'y' if len(sq_idx) > 1 else 'ies'} a sort-parametric symbol at sort variables "
            "(`account_absent`, `absent_closed`).",
            width=100, initial_indent="  ", subsequent_indent="    ", break_on_hyphens=False,
            break_long_words=False))
    else:
        w(f"  - The account: the class lists partition the {len(idx)} sentences of the user module {um}, in")
        w("    `tieClasses`' order (`account`, `account_sizes`, `account_classes`); the no-direction class holds")
        w("    exactly the sentences that apply a symbol Γ lacks (`account_absent`, `absent_closed`).")
    if abs_proj:
        w(f"  - `absent_proj_below`: the {len(abs_proj)} no-direction sentences that are equations of a projection")
        w("    `project:X` are of sorts X that are K, KItem or below KItem in Γ (`GenEqs.projBelowB`).")
    il = ", ".join(map(str, law_idx))
    rnames = " and ".join(f"`{r}`" for _, r, _ in rawd)
    if law_idx:
        w("  - `attrs_agree`: the attributes the translation does not read agree with `defn`; the law")
        w(f"    sentences ({il}) are no equations of {', '.join(f'`{x}`' for x in law_fns)} (`AttrsAgree.isLaw`), so the priorities")
        w("    compared are those of its equations.")
    elif raw:
        gens = "generator" if len(raw) == 1 else "generators"
        w(f"  - `attrs_agree`: the attributes the translation does not read agree with `defn`; the open")
        w(f"    {gens} {rnames} {'is a parameter' if len(raw) == 1 else 'are parameters'} declared without `hook` and without `function`, of which the")
        w("    text states no equation.")
    elif prios_out and not prios_out["split"]:
        w(textwrap.fill(
            "- `attrs_parts`, `attrs_prios_false`, `attrs_prios_but`: the attributes the translation does not read "
            "agree with `defn` but for the priorities (`attrsAgree` is false by `prios` alone): the "
            f"clause{'s' if len(prios_out['tie']) > 1 else ''} read from a `symbol-overload` axiom "
            f"{'have' if len(prios_out['tie']) > 1 else 'has'} the priority 0, "
            "which the reading gives and no attribute states; with "
            f"{'them' if len(prios_out['tie']) > 1 else 'it'} and the overload axioms left out "
            "(`AttrsAgree.priosBut`) the priorities agree, and each clause left out is tied to its sentence ("
            + ", ".join(f"{n_} {ci}: sentence {i}, `prios_out_at{j}`, `prios_out_entailed{j}`"
                        for n_, ci, j, i in prios_out["tie"]) + ")."
            + (f" At Γ's item{'s' if len(prios_out['mem']) > 1 else ''} {', '.join(map(str, prios_out['mem']))} the item "
               "binds the argument by a membership where the axiom applies the function to the argument pattern, an "
               "injection: the axiom is the item's text form up to the names of the variables (`ovlm<j>_same`, "
               "`TieOvlMem.textItem`), and Γ entails it, its models having the constructors' facts and Cons-Fun of the "
               "injection (`TieOvlMem.ovlMem_entailed`)." if prios_out["mem"] else ""),
            width=100, initial_indent="  ", subsequent_indent="    ", break_on_hyphens=False, break_long_words=False))
    elif prios_out:
        tie_txt = ", ".join(f"{n_} {ci}: sentence {i}, `prios_out_at{j}`, `prios_out_entailed{j}`"
                            for n_, ci, j, i in prios_out["tie"])
        w(textwrap.fill(
            "- `attrs_parts`, `attrs_prios_false`, `attrs_prios_but`: the attributes the translation does not read "
            "agree with `defn` but for the priorities (`attrsAgree` is false by `prios` alone): an equation read as "
            "several clauses states one priority, which `prios` counts once against the clauses counted each. With "
            "every clause of such a run but its first left out (`AttrsAgree.priosBut`) the priorities agree, and "
            "each clause left out is aligned with the run's sentence at the priority that sentence states ("
            + ", ".join(f"{n_} {ci}: sentence {i}, `prios_split_at{j}`" for n_, ci, j, i in prios_out["split"])
            + "; `fn_prios` states it of every clause). That is a fact of priorities: the clause's item is not "
            + ("its sentence, which the run's items give together (`sp<j0>_entailed`)." if runs_hand else
               "tied to its sentence, which is uncovered.")
            + (f" The overload clauses are left out too, each tied to its sentence ({tie_txt})." if tie_txt else ""),
            width=100, initial_indent="  ", subsequent_indent="    ", break_on_hyphens=False, break_long_words=False))
    else:
        w("  - `attrs_agree`: the attributes the translation does not read agree with `defn`.")
    sig_inst_h = [int(x) for x in re.findall(r"\d+", head.get("sigInst", ""))]
    if sig_inst_h:
        w(textwrap.fill(
            f"`{'sig_origin' if head['sigAll'] == 'true' else 'sig_origin_but_next'}` also takes the arity item of an "
            f"instance of a sort-parametric declaration of the text (`KoreAML.instItem`; item"
            f"{'s' if len(sig_inst_h) > 1 else ''} {', '.join(map(str, sig_inst_h))} of `sigItems c`): the "
            f"declaration's arity item with its sort parameters instantiated at the instance's sorts, each a sort the "
            f"text declares without parameters. It is no item of the text's signature, and a consequence of the "
            f"declaration's arity item and the G-sort items of those sorts (`sig_inst_entailed`, "
            f"`KoreAML.instItem_sound`).", width=100, initial_indent="  - ", subsequent_indent="    ",
            break_on_hyphens=False, break_long_words=False))
    if head["sigAll"] == "true":
        w(f"  - `sig_origin`: each of the {head['nSig']} items of `sigItems c` is a declaration's item of the text or a")
        w("    surplus one; `decls_entailed`: Γ entails the item of each declaration without sort parameters")
        w("    of a symbol Γ has (both by ranges of the lists).")
    else:
        w(f"  - `sig_origin_but_next`: each of the {head['nSig']} items of `sigItems c` but one is a declaration's item")
        w("    of the text or a surplus one; the one is next's arity at the configuration sort, which Γ states")
        w("    and the text, having no `\\rewrites` (`text_nextless`), does not. `decls_entailed`: Γ entails")
        w("    the item of each declaration without sort parameters of a symbol Γ has (by ranges of the lists).")
    no_law = raw and all(k["assoc"] == "false" and k["idem"] == "false" for k in raw)
    if raw:
        srts = sorted({s for _, _, s in rawd})
        w(f"  - The definition reads {'a' if confined else 'no'} confined sort (`readsConfined_c`); its {numword(len(raw))} open generator{'s' if len(raw) > 1 else ''} {'is' if len(raw) == 1 else 'are'} {rnames}")
        if raw_hand:
            w(f"    (`params_raw`), of {', '.join(dict.fromkeys(k['sort'] for k in raw))}.")
            th = "`Γc`" if confined else "Γ"
            para = ("The consistency section, written by hand, states that " + th + " with the step's closure has a "
                    "model at `lawHooks c H` for every H (`consistent_lawHooks`), and states `consistent` under the "
                    "hypotheses on H it names" + (", with `FnHyp`'s status (`fnHypH`, `not_fnHypH`)" if fnhyp_hand or notfnhyp_hand
                                                  else "; `FnHyp` is owed" if ob.get("prehyp") else "") +
                    ". `lawHooks c H` satisfies the laws (`lawHooks_laws`) and is admitted by the library's sentences "
                    "wherever H is (`libAdmitted_lawHooks`), so `lawHooks c HookParams.lib` satisfies the laws, the open "
                    "generators' `functional` sentences and the library's sentences together (`lawHooks_lib`).")
            w(textwrap.fill(para, 104, initial_indent="    ", subsequent_indent="    "))
        else:
            w(f"    (`params_raw`), of {', '.join(dict.fromkeys(k['sort'] for k in raw))}. It owes no fact")
            w(f"    about its functions (`term_named`, `total_named`, `agree_named`, `match_named`), so {'`Γc`' if confined else 'Γ'} with the")
            w(f"    step's closure has a model for every H that satisfies the {ogs} laws (`facts`,")
            if no_law and len(raw) == 1:
                w(f"    `consistent`), at `lawHooks c H` for every H (`lawHooks_laws`, `consistent_lawHooks`); {rnames}")
                w("    has no law, so that is every H (`openLaws_any`, `consistent_any`).")
            else:
                w("    `consistent`), at `lawHooks c H` for every H (`lawHooks_laws`, `consistent_lawHooks`).")
            w("    `lawHooks c H` is admitted by the library's sentences wherever H is (`libAdmitted_lawHooks`), so")
            w("    `lawHooks c HookParams.lib` satisfies the laws, the open generators' `functional` sentences and")
            w("    the library's sentences together (`lawHooks_lib`).")
    elif held_total:
        th = "`Γc`" if confined else "Γ"
        owes = []
        if ob.get("held"):
            hn = " and ".join(f"`{x}`" for x in ob["held_names"])
            owes.append(f"the fact of the held-named function {hn} (`held_named`, `HeldOwed`: the variables of its "
                        f"clauses are held, or it has a result at every argument list of its sorts)")
        if ob.get("total"):
            tn = " and ".join(f"`{x}`" for x in ob["total_names"])
            owes.append(f"the totality of the `[total]` function {tn} (`total_named`)")
        if agree:
            owes.append("the agreement of " + " and ".join(f"`{x}`" for x in ob["agree_names"]) + " (`agree_named`)")
        if ob["match"]:
            owes.append("the match independence of a clause (`match_named`)")
        if ob["owed"]:
            owes.append("the condition of a rule or clause (`owed_rules`, `owed_clauses`)")
        if ob.get("prehyp"):
            owes.append("`FnHyp` itself: a clause's predicate is not `\\top` (`Semantics.clausesPreTop` false), so the "
                        "named facts do not give it and `kcore gen --core` takes it as the hypothesis of its statements")
        w(f"  - The definition reads {'a' if confined else 'no'} confined sort (`readsConfined_c`) and has no open generator (`noRaw`).")
        para = (f"It owes {'; '.join(owes)}, which no decider confirms. The consistency section, written by hand, "
                f"proves that {th} with the step's closure has a model for every H (`consistent`), ")
        para += ("through `FnHyp` for every H (`fnHypH`)." if fnhyp_hand else
                 "without `FnHyp`, " + ("which is false for every H (`not_fnHypH`)" if notfnhyp_hand else
                                        "which it does not state (its comment says why)") +
                 (": the function functional sentences, the sort predicates' `functional` sentences, hold at "
                  "values in every model of `Γc` from the sort predicates' own results (`fnFun_at_values`)."
                  if fnfun_any else
                  ": the function functional sentences, owed as `FnHyp`, are not shown by this tie where `FnHyp` fails."))
        w(textwrap.fill(para, 104, initial_indent="    ", subsequent_indent="    "))
    elif agree:
        th = "`Γc`" if confined else "Γ"
        an = " and ".join(f"`{x}`" for x in ob["agree_names"])
        w(f"  - The definition reads {'a' if confined else 'no'} confined sort (`readsConfined_c`) and has no open generator (`noRaw`).")
        w(f"    It owes {'one fact' if len(agree) == 1 else numword(len(agree)) + ' facts'}, the agreement of {an} (`agree_named`): no decider shows that its")
        w("    competing clauses give one result where more than one applies (`ClausesAgree`).")
        if "consistency" in hand:
            w(f"    The agreement holds for every H (`agree`), so {th} with the step's closure has a model for every")
            w("    H (`facts`, `consistent`).")
        else:
            w(f"    Under every H where it holds (`AgreeOwed`), {th} with the step's closure has a model (`facts`,")
            w("    `consistent`): the proof of `AgreeOwed` is owed.")
    elif ob["match"] or ob["owed"]:
        th = "`Γc`" if confined else "Γ"
        owes = ([f"the fact of the held-named function {' and '.join(f'`{x}`' for x in ob['held_names'])} "
                 f"(`held_named`, `HeldOwed`)"] if held_ref else []) + \
            (["the match independence of a clause (`match_named`)"] if ob["match"] else []) + \
            (["the condition of a rule or clause (`owed_rules`, `owed_clauses`)"] if ob["owed"] else [])
        w(f"  - The definition reads {'a' if confined else 'no'} confined sort (`readsConfined_c`) and has no open generator")
        if held_ref:
            w(textwrap.fill(f"(`noRaw`). It owes {', '.join(owes[:-1])} and {owes[-1]}.", 104,
                            initial_indent="    ", subsequent_indent="    "))
        else:
            w(f"    (`noRaw`). It owes {' and '.join(owes)}.")
        if match_ref:
            w(match_refuted_para(match_ref, th, ob["owed"], ob["match_n"]))
        else:
            w("    The consistency section, written by hand, proves what it owes for every H"
              + (" (`openDecidedH`)" if facts_kind == "FnFacts" else "") + ",")
            w(f"    so {th} with the step's closure has a model for every H (`consistent`).")
    elif tp_held:
        th = "`Γc`" if confined else "Γ"
        w(f"  - The definition reads {'a' if confined else 'no'} confined sort (`readsConfined_c`) and has no open generator (`noRaw`).")
        w("    Its `[total]` functions are total under every H total on the parameters the text declares")
        w("    total (`total_named` at `defn.totalParams`), and it owes no other fact (`term_named`,")
        w(f"    `agree_named`, `match_named`), so {th} with the step's closure has a model for every H with")
        w("    `ParamsTotal c defn.totalParams H` (`consistent`); one H has it (`paramsTotal_witness`,")
        w("    `consistent_witness`).")
    elif facts_kind == "FnFacts":
        th = "`Γc`" if confined else "Γ"
        w(f"  - The definition reads {'a' if confined else 'no'} confined sort (`readsConfined_c`), has no open generator (`noRaw`), owes")
        w("    no fact (`term_named`, `total_named`, `agree_named`, `match_named`) and no rule's or clause's")
        w(f"    condition (`owed_rules`, `owed_clauses`), so {th} with the step's closure has a model for every")
        w("    H (`consistent`).")
    else:
        w("  - The definition reads no confined sort (`readsConfined_c`), has no open generator (`noRaw`) and")
        w("    owes no fact (`term_named`, `total_named`, `agree_named`, `match_named`), so Γ with the step's")
        w("    closure has a model for every H (`consistent`).")
    w("")
    w("  Layer 2, by class (indices are the text's axiom numbers, `AxiomDecl.index`).")
    if fn_align:
        ow = f"the {numword(len(fn_nonlit))} `[owise]` equations" if len(fn_nonlit) > 1 else "the `[owise]` equation"
        w(f"  - Function equations ({len(fn_text)}): each of Γ's items is the translation of one sentence up to a renaming")
        w("    of element variables, free and bound, both ways, in the order `fnText` lists them (`fn_align`;")
        w(f"    `alphaB`, `satisfies_of_alphaB`): pattern for pattern but for {ow}")
        w("    (`fn_shape_but_owise`), whose exclusion the text writes with its own bound variable")
        w("    (`owise_not_literal`). `fns_entailed` (E), `fns_from_text` (the converse), `fn_prios` (the")
        w("    priorities the sentences state are the clauses').")
    if fn_full and fn_pre:
        pl = ", ".join(f"{i} ({fn_pre[i]})" for i in sorted(fn_pre))
        w(textwrap.fill(
            f"Function equations ({len(fn_user)}, and {numword(len(fn_pre))} sentences of the text's prelude modules, "
            f"{pl}, which no user sentence is): each of Γ's items is the translation of one sentence, in the order "
            f"`fnText` lists them (`fn_shape`); its user-module sentences are the class, the others those prelude "
            f"sentences (`fns_account`, and `{'`, `'.join(n[:1].lower() + n[1:] + '_eq' for n in pre_mods.values())}`: "
            f"they are the text's); `fns_entailed` (E), `fns_from_text` (the converse), `fn_prios` (the priorities "
            f"the sentences state are the clauses').",
            width=100, initial_indent="  - ", subsequent_indent="    ", break_on_hyphens=False, break_long_words=False))
    elif fn_full:
        w(f"  - Function equations ({len(fn_text)}): each of Γ's items is the translation of one sentence, in the")
        w("    order `fnText` lists them (`fn_shape`); `fns_entailed` (E), `fns_from_text` (the converse),")
        w("    `fn_prios` (the priorities the sentences state are the clauses').")
    if fn_pair:
        wi, wj = pair_text[pair_w], pair_w
        nfe = len(by_class["function equation"])
        w(textwrap.fill(
            f"Function equations ({nfe}) and the priority equation ({wi}, of priority {sents[wi]['prio']}), in the "
            f"order `fnText` lists them (`fns_account`): each of Γ's items but item {wj} is the translation of "
            f"one sentence (`shape`), so Γ entails it (`fns_entailed`); item {wj} is the clause of {wi} under the "
            f"negation of the clauses of a smaller priority that are not `aside`, which sentence {wi} entails "
            f"(`w1`, W1) and is without that premise (`w_text`); `fns_from_text` (the converse), `fn_prios` "
            f"(the priorities the sentences state are the clauses').",
            width=100, initial_indent="  - ", subsequent_indent="    ", break_on_hyphens=False, break_long_words=False))
    if fn_pairs:
        nfe, npe = len(by_class["function equation"]), len(by_class["priority equation"])
        wtx = ", ".join(f"{j} ({pair_text[j]})" for j in pair_ws)
        atx = ", ".join(f"{j} ({pair_text[j]})" for j in pair_ac)
        txt_ = (f"Function equations ({nfe}) and priority equations ({npe}), in the order `fnText` lists them "
                f"(`fns_account`): each of Γ's items but {', '.join(map(str, sorted(pair_ws + pair_ac)))} is the "
                f"translation of one sentence (`shape`), so Γ entails it (`fns_entailed`).")
        if pair_ws:
            txt_ += (f" Item{'s' if len(pair_ws) > 1 else ''} {wtx} (sentence in parentheses) "
                     f"{'are' if len(pair_ws) > 1 else 'is'} the clause under the negation of the clauses of a "
                     f"smaller priority that are not `aside`, which the sentence entails (`prio<j>_w1`, W1) and is "
                     f"without that premise (`prio<j>_text`).")
        if pair_ac:
            txt_ += (f" Item{'s' if len(pair_ac) > 1 else ''} {atx} and {'their sentences' if len(pair_ac) > 1 else 'its sentence'} "
                     f"agree up to the order of the operands of their sorted disjunctions and the names of their "
                     f"variables (`ac<j>_same`, `TieAlpha.acEqB`), so they are satisfied by the same "
                     f"interpretations (`ac<j>_iff`) and Γ entails the sentence.")
        txt_ += " `fns_from_text` (the converse), `fn_prios` (the priorities the sentences state are the clauses')."
        w(textwrap.fill(txt_, width=100, initial_indent="  - ", subsequent_indent="    ", break_on_hyphens=False,
                        break_long_words=False))
    if fn_rds:
        w(readings_header(by_class, pair_text, pair_ws, pair_ac, pair_rd, pair_un, pair_cut_l, confined,
                          pair_ens, pair_sv, pair_sp, pair_om, pair_ex, runs_hand))
    if rules_full and nrules:
        w(f"  - Rewrite rules ({nrules}): each of Γ's rule items (with the premise `⌈rhs ∧ ens⌉`) is a consequence")
        w("    of its text sentence, `ruleText` in `ruleItems`' order (`rule_from_text`, W1, every H).")
        if comp_map:
            w(textwrap.fill(
                f"Rule{'s' if len(comp_map) > 1 else ''} {', '.join(str(j) for j, _ in comp_map)} "
                f"{'have' if len(comp_map) > 1 else 'has'} rules of a smaller priority: Γ's item has also the "
                f"premise `¬\0⋁\0competitors`, that none of them applies, which the sentence states by its "
                f"priority attribute only (`rule_prios`); the item without both premises is the sentence "
                f"(`rule<j>_text`, `item_of_minusComp`).",
                width=100, initial_indent="    ", subsequent_indent="    ", break_on_hyphens=False,
                break_long_words=False).replace("\0", " "))
    if rules_hand:
        w(rules_hand_bullet(rules_hand))
    w(f"  - Constructor sentences ({len(cons_text)}): entailed by Γ (`cons_entailed`).")
    if ovl_eq:
        w(f"  - Overload axioms ({', '.join(map(str, ovl_eq))}): entailed by Γ, whose overload equation states each at every")
        w("    element (`ovleq_entailed`).")
    if ovl_nc:
        w(f"  - No-confusion sentences of two symbols that meet at values ({', '.join(map(str, ovl_nc))}; an overloading")
        w("    symbol and a symbol it overloads, which the overload axiom equates there): refuted by every model")
        w("    of Γ (`ovlnc_refuted`), in no class.")
    if tok_omit:
        w(tok_omit_doc(tok_omit[0], tok_sorts))
    if ovl_fn:
        w(ovl_fn_doc(ovl_fn, ovl_fn_rows, ovl_fn_hand))
    w(f"  - No junk ({len(nj_triv)} of a sort without generators, `nojunk_trivial_entailed`; {len(nj_items)} equal to")
    w(f"    one of Γ's constructor items, `nojunk_items`; {len(nj_kitem)} KItem's with its disjuncts in the text's")
    w("    order, `nojunk_kitem_entailed`).")
    if idem is not None:
        w(f"  - Set idempotence ({idem}): Γ with it has no model (`idem_refuted`).")
    for i, f, _ in own_idem:
        w(f"  - Set idempotence of the set collection of `{f}` ({i}): Γ with it has no model")
        w(f"    (`own_idem_refuted_{i}`, from `setColl_idem_refuted_text`).")
    if lib166 is not None:
        w(f"  - Library sample, {lib166} (`I -Int 0 = I`): holds at values (`lib166`, `lib166_at_values`).")
    if gamma and fn_align:
        w("  - The converse over Γ's content: each premise is a function sentence's translation up to a")
        w("    renaming, one of the five parts Γ defines by predicates, or definedness (`gamma_origin`,")
        w("    `gamma_from`).")
    elif gamma:
        w("  - The converse over Γ's content: each premise is a function sentence's translation, one of the")
        w("    five parts Γ defines by predicates, or definedness (`gamma_origin`, `gamma_from`).")
    if fn_pair:
        w(textwrap.fill(
            f"The converse over Γ's content: each premise is a consequence of the function sentences "
            f"({pair_text[pair_w]} through W1), Γ's rule items, the five parts Γ defines by predicates, or "
            f"definedness (`gamma_from`).",
            width=100, initial_indent="  - ", subsequent_indent="    ", break_on_hyphens=False, break_long_words=False))
    if fn_pairs:
        w(textwrap.fill(
            f"The converse over Γ's content: each premise is a consequence of the function sentences ("
            + ", ".join(([f"{', '.join(str(pair_text[j]) for j in pair_ws)} through W1"] if pair_ws else [])
                        + [f"{pair_text[j]} through `ac{j}_iff`" for j in pair_ac]) + "), Γ's rule items, the five "
            f"parts Γ defines by predicates, or definedness (`gamma_from`).",
            width=100, initial_indent="  - ", subsequent_indent="    ", break_on_hyphens=False, break_long_words=False))
    if fn_rds:
        w(readings_gamma_header(pair_text, pair_ws, pair_ac, pair_rd, pair_un, pair_cut_l, pair_ens, pair_sv, pair_sp,
                                pair_om, pair_ex, runs_hand))
    owed_more = ""
    if law_idx:
        owed_more += "; function law: owed as `FnLaws` (`law_account`)"
    if open_fun:
        owed_more += "; open generator functional: owed as `OpenTotal`\n    (`open_functional_not_item`)"
    if open_law:
        owed_more += "; open generator law: Γ's law item (`openlaw_item`,\n    `openlaw_account`)"
    if param_fun:
        owed_more += ("; parameter functional: owed as `ParamsTotal`\n    (`total_params`, "
                      + ("`paramfunctional_inst`, " if sq_pairs else "") + "`paramfunctional_account`, "
                      "`paramfunctional_heads`)")
    if param_lem:
        owed_more += ("; parameter lemma: owed as a hypothesis on H, at values\n    (`paramlemma_account`, "
                      "`paramlemma_heads`,\n    " + ("`paramlemma_reads_h`, " if reads_h else "") +
                      "`ParamLemmaWitnessAtValues`)")
    if user_lem or user_lem_v:
        owed_more += ("; user lemma: owed, by hand\n    (`userlemma_account`, `UserLemmaEntailed`, "
                      "`UserLemmaAtValues`)")
    if fnfun_any:
        if fnfun_fh:
            w("  - Function functional: at values in every model of `Γc`, from `FnHyp`, which holds for every H")
            w("    (`fnHypH`), and the sort predicates' results (`fnFun_at_values`, `fnFun_account`).")
        else:
            w("  - Function functional: at values in every model of `Γc`, from the sort predicates' results, not")
            w("    from `FnHyp` (`fnFun_at_values`, `fnFun_account`).")
        if owed_more:
            w(textwrap.fill("Hooked functional, collection law, library: at values (no theorem here)" +
                            owed_more.replace("\n    ", " ") + "; no direction: `absent_closed`.",
                            width=100, initial_indent="  - ", subsequent_indent="    ",
                            break_on_hyphens=False, break_long_words=False))
        else:
            w("  - Hooked functional, collection law, library: at values (no theorem here); no direction:")
            w("    `absent_closed`.")
    elif match_ref:
        w("  - Hooked functional, collection law, library: at values (no theorem here); function functional:")
        w(f"    owed as `FnHyp`, which is false for every H (`not_fnHypH`): not shown by this tie{owed_more}; no")
        w("    direction: `absent_closed`.")
    else:
        w("  - Hooked functional, collection law, library: at values (no theorem here); function functional:")
        w(f"    owed as `FnHyp` ({'not stated here; ' if held_total and not fnhyp_hand else ''}no theorem){owed_more}; no direction: `absent_closed`.")
    w("")
    if law_idx:
        what = law_what(law_idx, raws, sents)
        w(f"  The law sentences ({il}; {what}) are neither a function equation's item nor a constructor item of Γ")
        w("  (`law_not_item`): the reader reads each as a")
        w("  law of the function stated at values (`Definition.laws`, `law_text`: the sentence as written is the")
        w(f"  law's `lawPattern`), owed as `FnLaws`. The account holds them in the class `{LAW_FN_CLASS}`, of the")
        w("  direction `hypothesis` (Γ does not hold the sentence; it is owed).")
        w("")
    if raw or nj_sorts:
        para = []
        for i, e in nj_sorts:
            gr = [r for k, r, s in rawd if k["res"] == e["srt"]]
            para.append(f"{e['sort']}'s no junk ({i}) is entailed (`nojunk_{sn[e['srt']]}_entailed`): its item lists {e['sort']}'s generators"
                        + (f", {' and '.join(f'`{g}`' for g in gr)} among them," if gr else "")
                        + (" in the text's order." if e["form"] == "order" else " in another order than `Semantics.gens`."))
        if len(open_law) == 1 and len(raw) == 1:
            para.append(f"The law sentence of {rnames} ({open_law[0]}) is Γ's law item as written and entailed")
            para.append(f"(`openlaw_item`, `openlaw_entailed`); the account holds it in `{LAW_OPEN_CLASS}`, of the")
            para.append("direction `equal`.")
        elif open_law:
            one_l = len(open_law) == 1
            para.append(f"The law sentence{'' if one_l else 's'} ("
                        + "; ".join(f"{i}: the {law} of `{r}`" for i, (r, law) in zip(open_law, open_law_of))
                        + f") {'is' if one_l else 'are'} Γ's law item{'' if one_l else 's'} as written and entailed")
            para.append(f"(`openlaw_item`, `openlaw_entailed`); the account holds {'it' if one_l else 'them'} in "
                        f"`{LAW_OPEN_CLASS}`, of the direction `equal`.")
        if open_fun and len(open_fun) == 1:
            para.append(f"{rnames}'s functional sentence ({open_fun[0]}) is no item of")
            para.append("Γ and is owed at values as `OpenTotal` (`open_functional_not_item`); the account holds it in")
            para.append(f"`{OPEN_FUNCTIONAL_CLASS}`, of the direction `hypothesis`.")
        elif open_fun:
            whose_f = {sents[i]["fh"]: i for i in open_fun}
            para.append("The functional sentences of the open generators ("
                        + "; ".join(f"{whose_f[k['name']]}: `{r}`" for k, r, _ in rawd if k["name"] in whose_f)
                        + ") are no items of Γ and are owed at values as `OpenTotal` (`open_functional_not_item`); "
                        f"the account holds them in `{OPEN_FUNCTIONAL_CLASS}`, of the direction `hypothesis`.")
        if para:
            w(textwrap.fill(" ".join(para), width=100, initial_indent="  ", subsequent_indent="  ",
                            break_on_hyphens=False, break_long_words=False))
            w("")
    if param_fun:
        para = [f"The parameter functional sentence{'s' if len(param_fun) > 1 else ''} ({', '.join(map(str, param_fun))}) "
                f"{'are' if len(param_fun) > 1 else 'is'} the `functional` sentence of a parameter symbol no registry hook "
                "interprets that the text declares total (`Definition.totalParams`, `total_params`), which the reader "
                "reads as that declaration. Γ states the parameter's graph at values from the interpretation "
                "(`ΓDomains`: its application to values denotes `paramVal`'s value, or nothing), so the sentence "
                "holds at values where H gives the parameter a value of its sort at every argument list of its "
                + ("sorts: the hypothesis on H the statements take (`ParamsTotal`). " if tp_held else
                   "sorts, which is `ParamsTotal`, a fact of H that no statement here takes as a hypothesis. ")
                + "The account holds "
                f"{'them' if len(param_fun) > 1 else 'it'} in the class `{PARAM_FUNCTIONAL_CLASS}`, of the direction "
                "`hypothesis` (`paramfunctional_account`), and every such sentence of the user module is in it "
                "(`paramfunctional_heads`)."]
        if sq_pairs:
            sqn = lambda i: ", ".join(f"`{q}`" for j, q in sq_pairs if j == i)
            para.append(
                " ".join(f"Sentence {i} is the `functional` sentence of a sort-parametric symbol over its sort "
                         f"variables, of which the parameter {sqn(i)} is an instance;" for i in sq_idx)
                + " read at the instance's sorts it is that parameter's `functional` sentence (`paramfunctional_inst`). "
                f"{'They apply' if len(sq_idx) > 1 else 'It applies'} the symbol at sort variables, a head Γ lacks, "
                f"and the account holds {'them' if len(sq_idx) > 1 else 'it'} apart from the no-direction class "
                "(`paramFunctionalSQ`, `account_absent`), whose reason, that a defining equation gives the lacked "
                f"symbol's value, does not hold of {'them' if len(sq_idx) > 1 else 'it'}."
                + (" One interpretation meets `ParamsTotal` (`paramsTotal_witness`) and Γ with the step's closure has "
                   "a model under it (`consistent_witness`); `consistent` holds for every H." if sq_wit else ""))
        w(textwrap.fill(" ".join(para), width=100, initial_indent="  ", subsequent_indent="  ",
                        break_on_hyphens=False, break_long_words=False))
        w("")
    if param_lem and reads_h:
        shape = [i for i in param_lem if i not in reads_h]
        para = [f"The parameter lemmas ({', '.join(map(str, param_lem))}) are lemmas whose truth at values reads a "
                "value the interpretation gives."]
        if shape:
            para.append(f"{', '.join(map(str, shape))} {'apply' if len(shape) > 1 else 'applies'} a parameter symbol "
                        "no registry hook interprets, whose value the interpretation gives.")
        para.append(f"{', '.join(map(str, reads_h))}, named by `--reads-h`, {'apply' if len(reads_h) > 1 else 'applies'} "
                    "no such parameter: each applies, at a head Γ has, a symbol through which evaluation may read the "
                    "interpretation "
                    "(`paramlemma_reads_h`, `appliesHRead`), a function at argument lists none of its clauses "
                    "decides, whose rest Γ states from the interpretation (`ΓFallback`), or a hook at a point its "
                    "text leaves open.")
        para.append("Each is owed as a hypothesis on H, at the valuations sending its variables to values "
                    "(`EntailsAtValues (cH H) ad (trS ad).pat`), since Γ states a parameter's graph, a function's "
                    "rest and a hook's open point at values only. The account holds them in the class "
                    f"`{PARAM_LEMMA_CLASS}`, of the direction `hypothesis`. A hypothesis no H satisfies would tie a "
                    "text without a model, so the tie owes one H at which `FnHyp` holds and every "
                    "parameter lemma holds at values (`ParamLemmaWitnessAtValues`, stated here and proved by hand: "
                    "owed). Every `simplification` equation of the user module whose left side's head is a "
                    "parameter symbol without `impl` is one of them (`paramlemma_heads`).")
        w(textwrap.fill(" ".join(para), width=100, initial_indent="  ", subsequent_indent="  ",
                        break_on_hyphens=False, break_long_words=False))
        w("")
    elif param_lem:
        para = [f"The parameter lemmas ({', '.join(map(str, param_lem))}) apply a parameter symbol no registry hook "
                "interprets, whose value the interpretation gives: each is owed as a hypothesis on H, at the "
                "valuations sending its variables to values (`EntailsAtValues (cH H) ad (trS ad).pat`), since Γ "
                "states the parameter's graph at values only (`ΓDomains`). The account holds them in the class "
                f"`{PARAM_LEMMA_CLASS}`, of the direction `hypothesis`. A hypothesis no H satisfies would tie a text "
                "without a model, so the tie owes one H at which `FnHyp` holds and every "
                "parameter lemma holds at values (`ParamLemmaWitnessAtValues`, stated here and proved by hand: "
                "owed). Every `simplification` equation of the user module whose left side's head is a parameter "
                "symbol without `impl` is one of them (`paramlemma_heads`)."]
        w(textwrap.fill(" ".join(para), width=100, initial_indent="  ", subsequent_indent="  ",
                        break_on_hyphens=False, break_long_words=False))
        w("")
    if user_lem or user_lem_v:
        # the class at values holds the lemmas `--at-values` names and, named by no option, the user's
        # equations of a symbol whose value the registry gives (`Parse.regLemmaEqn`)
        v_named = [i for i in user_lem_v if i in at_values]
        v_reg = [i for i in user_lem_v if i not in at_values]
        if not v_reg:
            para = [f"The user lemmas ({', '.join(map(str, user_lem + user_lem_v))}) are sentences of a user's file "
                    "that the reader leaves out of Γ as lemmas (inert simplification) and that apply no parameter "
                    "symbol without `impl`."]
        else:
            para = [f"The user lemmas ({', '.join(map(str, user_lem + user_lem_v))}) are sentences of a user's file "
                    "that the reader leaves out of Γ and that apply no parameter symbol without `impl`."]
            if user_lem or v_named:
                para.append(f"Lemmas (inert simplification): {', '.join(map(str, user_lem + v_named))}.")
            para.append("Equations whose left side is headed by a symbol whose value the registry gives "
                        f"(`Parse.regLemmaEqn`): {', '.join(map(str, v_reg))}; each rests on that symbol's graph, "
                        "which Γ states at values.")
        if user_lem:
            para.append(f"Of the class `{USER_LEMMA_CLASS}` (direction `entailed`): {', '.join(map(str, user_lem))}, "
                        "each owed as `Γ (cH H) ⊧ (trS ad).pat` for every H (`UserLemmaEntailed`).")
        if user_lem_v:
            para.append(f"Of the class `{USER_LEMMA_VALUES_CLASS}` (direction `atValues`)"
                        + (", named by `--at-values`" if not v_reg else "") + f": {', '.join(map(str, user_lem_v))}, "
                        "each owed at the valuations sending its variables to values, for every H "
                        "(`UserLemmaAtValues`).")
        para.append("Both are stated here and proved by hand: owed. A lemma that no H meets has no proof; one that "
                    "holds under some interpretations only is a parameter lemma (`--reads-h`).")
        w(textwrap.fill(" ".join(para), width=100, initial_indent="  ", subsequent_indent="  ",
                        break_on_hyphens=False, break_long_words=False))
        w("")
    w(f"  The sentences with no counterpart in f2-examples/ens.kompile.kore are `unmapped` ({len(unmapped)});")
    if user_lem or user_lem_v:
        w(f"  the sentences of a class with a theorem that no theorem here holds of, and the user lemmas, are")
        w(f"  `uncovered` ({len(uncovered)}).")
    else:
        w(f"  the sentences of a class with a theorem that no theorem here holds of are `uncovered` ({len(uncovered)}).")
    if under_premise:
        w(f"  The rule sentences tied under a premise that no sentence of the text is shown to state are")
        w(f"  `underPremise` ({len(under_premise)}), with the premise's name.")
    w("-/")
    w("import KcoreSpec")
    w("")
    w("set_option autoImplicit false")
    w("set_option maxRecDepth 1000000")
    w("")
    w(f"namespace KCore.{ns}")
    w("")
    w("open KCore ML Faithful KoreAML")
    w("")
    w(f'kore_term kore from "{text_rel}"')
    w(f'definition_of defn from "{text_rel}"')
    w(f'user_axioms U from "{text_rel}" module "{um}"')
    for m, pn in pre_mods.items():
        w(f'user_axioms {pn} from "{text_rel}" module "{m}"')
    w("")
    w("noncomputable abbrev c : Semantics := defn.sem")
    w("noncomputable abbrev cH (H : HookParams) : Semantics := c.withHooks H")
    w("")
    if raw:
        one = len(raw) == 1
        sorts_of = sorted({k["res"] for k in raw})
        w(f"/-- {rnames}, the text's {numword(len(raw))} open generator{'' if one else 's'} (`raw`), and "
          f"{', '.join(dict.fromkeys(k['sort'] for k in raw))}, {'its sort' if one else 'their sort' if len(sorts_of) == 1 else 'their sorts'}. -/")
        for k, r, _ in rawd:
            w(f"def {r} : Sym := {k['sym']}")
        for s in sorts_of:
            w(f"def {sn[s]} : Srt := {s}")
        w("")
        conj = [f'c.symName {r} = "{k["name"]}"' for k, r, _ in rawd] + \
            [f'c.sortName {sn[s]} = "{next(k["sort"] for k in raw if k["res"] == s)}"' for s in sorts_of]
        w(f"theorem names : {' ∧ '.join(conj)} := by decide +kernel")
        w("")
        srt = lambda s: sn.get(s, str(s))
        tup = [f"({r}, [{', '.join(srt(a) for a in k['args'])}], {s}, {k['assoc']}, {k['idem']})" for k, r, s in rawd]
        if one:
            k, r, s = rawd[0]
            w(f"/-- **The definition's one open generator is `{r}`**, of {k['sort']}, `assoc` {k['assoc']} and `idem` {k['idem']}. -/")
        else:
            w("/-- **The definition's open generators**, each with its sort, `assoc` and `idem`. -/")
        w("theorem params_raw : (c.params.filter (·.raw)).map (fun k => (k.sig.name, k.sig.args, k.sig.result, k.assoc, k.idem)) =")
        w(f"    [{', '.join(tup)}] := by decide +kernel")
    else:
        w("/-- No parameter of the definition is an open generator. -/")
        w("theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel")
    w("")
    if confined:
        w("/-- The definition reads a confined sort: its theory is `Γc`. -/")
        w("theorem readsConfined_c : c.readsConfined = true := by decide +kernel")
    else:
        w("/-- The definition reads no confined sort: its theory is Γ. -/")
        w("theorem readsConfined_c : c.readsConfined = false := by decide +kernel")
    w("")
    w("/-- The axioms of the user module, in text order. -/")
    w(f'noncomputable def userAxioms : List AxiomDecl := kore.axiomDecls.filter (·.module == "{um}")')
    w("")
    w("theorem userAxioms_eq : userAxioms = U.all := by kernel_rfl")
    w(f"theorem userAxioms_length : U.all.length = {len(idx)} := by decide +kernel")
    w("")
    w("/-- `tr s`: the item `Theory.ofDefinition kore` holds for the sentence. -/")
    w("noncomputable def trS (ad : AxiomDecl) : Item := trAxiom kore.symbolDecls kore.aliasNames ad")
    w("")
    w("theorem trS_is_text : (Theory.ofDefinition kore).axioms = kore.axiomDecls.map trS := rfl")
    w("")
    w("/-! ## Layer 1 -/")
    w("")
    w("set_option maxHeartbeats 1000000 in")
    w("theorem coreOK : c.coreOK = true := by decide_cheap")
    w("theorem coreOKH (H : HookParams) : (cH H).coreOK = true := (Semantics.coreOK_withHooks c H).trans coreOK")
    w("")
    if wf_ok and wf_parts:
        w("/-! `wf defn` conjunct by conjunct (`wf_of_parts_all`), each a decision of its own; the names")
        w("declared once by their codes (`KoreAML.Distinct.codesDistinct`), sorted in as many passes as the")
        w("bits of the text's number of declarations. -/")
        w(f"theorem sorts_distinct : KoreAML.Distinct.codesDistinct {wf_parts[0]} (defn.emit.sortDecls.map (·.name)) = true := by")
        w("  decide +kernel")
        w(f"theorem syms_distinct :")
        w(f"    KoreAML.Distinct.codesDistinct {wf_parts[1]} (defn.emit.symbolDecls.map (·.name) ++ defn.emit.aliasNames) = true := by")
        w("  decide +kernel")
        w("theorem names_rest : (c.hooksApart && c.predsApart && c.idsOK) = true := by decide_cheap")
        w("theorem okAll_c : c.okAll = true := by decide_cheap")
        w("theorem cert_ok : defn.cert.ok c = true := by decide +kernel")
        w("theorem pres_ok : defn.pres.ok c = true := by decide +kernel")
        w("theorem params_ok : defn.paramsOK = true := by decide +kernel")
        w("theorem faith_ok : c.faithOK = true := by unfold Semantics.faithOK; decide_cheap")
        w("theorem overloads_ok : c.overloadsOK = true := by decide +kernel")
        w("theorem wf_defn : wf defn = true :=")
        w("  wf_of_parts_all sorts_distinct syms_distinct names_rest okAll_c cert_ok pres_ok params_ok faith_ok overloads_ok")
    elif wf_ok:
        w("set_option maxHeartbeats 1000000 in")
        w("theorem wf_defn : wf defn = true := by decide_cheap")
    else:
        w("/-- The conjuncts of `wf` that fail on this text (`kcore account`); `coreOK` holds. -/")
        w("def wfFailing : List String := [" + ", ".join(f'"{x}"' for x in failing) + "]")
    w("")
    # ---- account
    mark("Account")
    w("/-! ## The account: every sentence of the user module is in exactly one class -/")
    w("")
    if ovl_any:
        w("/-- Per class of the tie (`tieClassesOvl`: `tieClasses` with the class overload equation), the")
        w("indices (`AxiomDecl.index`) of its sentences. -/")
    else:
        w("/-- Per class of the tie (`tieClasses`), the indices (`AxiomDecl.index`) of its sentences. -/")
    w("def classes : List (String × List Nat) :=")
    rows = []
    for c_ in classes_list:
        rows.append(f'("{c_}", [' + wrap_nums(by_class[c_], 6) + "])")
    w("  [" + ",\n   ".join(rows) + "]")
    w("")
    w("/-- The indices of a class. -/")
    w("def classOf (n : String) : List Nat := (classes.filter (·.1 == n)).flatMap (·.2)")
    w("")
    if ovl_nc:
        w("/-- The no-confusion sentences of two symbols that meet at values (an overloading symbol and a")
        w("symbol it overloads), which Γ refutes (`ovlnc_refuted`): in no class. -/")
        w("def ovlRefuted : List Nat := [" + ", ".join(map(str, ovl_nc)) + "]")
        w("")
    if tok_omit:
        w(f"/-- KItem's no-junk sentence that leaves out the injections from sorts the definition holds below")
        w("KItem (`tokKItemSorts`), which Γ's no-junk item of KItem has: weaker under tokKItem, in no class. -/")
        w("def tokKItemApart : List Nat := [" + ", ".join(map(str, tok_omit)) + "]")
        w("")
    if ovl_fn:
        w("/-- The sentences of a function-overloaded symbol (its `functional` sentence and its no-confusion")
        w("sentences), which Γ holds at the arguments no overload covers only: weaker under overloadFunction,")
        w("in no class. -/")
        w("def ovlFnApart : List Nat := [" + ", ".join(map(str, ovl_fn)) + "]")
        w("")
    if account_sorted and (ovl_nc or tok_omit or ovl_fn):
        raise Refused(f"{name}: --account-sorted with sentences in no class (`ovlRefuted`, `tokKItemApart`, "
                      f"`ovlFnApart`): not stated")
    if ovl_nc or tok_omit or ovl_fn:
        apart = (["the refuted sentences"] if ovl_nc else []) + (["the sentence listed apart"] if tok_omit else []) + \
            (["the sentences of a function-overloaded symbol"] if ovl_fn else [])
        among = (["among the refuted ones"] if ovl_nc else []) + (["listed apart"] if tok_omit else []) + \
            (["among those of a function-overloaded symbol"] if ovl_fn else [])
        if ovl_fn:
            w(textwrap.fill(f"/-- **The account**: the class lists and {', '.join(apart[:-1]) + ' and ' if len(apart) > 1 else ''}"
                            f"{apart[-1]} partition the user module's sentences. Their concatenation is a permutation "
                            f"of the sentences' indices, which are distinct, so each sentence is in one class or "
                            f"{' or '.join(among)}, and there once. -/", width=100, break_on_hyphens=False,
                            break_long_words=False))
        else:
            w(f"/-- **The account**: the class lists and {' and '.join(apart)} partition the user module's")
            w("sentences. Their concatenation is a permutation of the sentences' indices, which are distinct, so")
            w(f"each sentence is in one class or {' or '.join(among)}, and there once. -/")
        w("theorem account : (classes.flatMap (·.2)" + (" ++ ovlRefuted" if ovl_nc else "") +
          (" ++ tokKItemApart" if tok_omit else "") + (" ++ ovlFnApart" if ovl_fn else "") +
          ").isPerm (userAxioms.map (·.index)) = true ∧")
        w("    (userAxioms.map (·.index)).Nodup := by")
        w("  rw [userAxioms_eq]; decide +kernel")
    elif account_sorted:
        a0, n0 = account_sorted
        w(f"/-- The indices of the user module's sentences, in text order, are {a0}, …, {a0 + n0 - 1}. -/")
        w(f"theorem indices_eq : U.all.map (·.index) = List.range' {a0} {n0} := by decide +kernel")
        w("")
        w(f"/-- The class lists, sorted ({n0.bit_length() + 1} passes of `KoreAML.Distinct.msort`), are the same range. -/")
        w(f"theorem classes_sorted : KoreAML.Distinct.msort {n0.bit_length() + 1} (classes.flatMap (·.2)) = List.range' {a0} {n0} := by")
        w("  decide +kernel")
        w("")
        w("/-- **The account**: the class lists partition the user module's sentences. Their concatenation is")
        w("a permutation of the sentences' indices, which are distinct, so each sentence is in one class and")
        w("in it once: sorted, the class lists are the range the indices are (`tacAccount_of_msort`). -/")
        w("theorem account : (classes.flatMap (·.2)).isPerm (userAxioms.map (·.index)) = true ∧")
        w("    (userAxioms.map (·.index)).Nodup :=")
        w("  tacAccount_of_msort classes_sorted (by rw [userAxioms_eq]; exact indices_eq)")
    else:
        w("/-- **The account**: the class lists partition the user module's sentences. Their concatenation is")
        w("a permutation of the sentences' indices, which are distinct, so each sentence is in one class and")
        w("in it once. -/")
        w("theorem account : (classes.flatMap (·.2)).isPerm (userAxioms.map (·.index)) = true ∧")
        w("    (userAxioms.map (·.index)).Nodup := by")
        w("  rw [userAxioms_eq]; decide +kernel")
    w("")
    w("/-- The class sizes. -/")
    w("theorem account_sizes : classes.map (fun cl => (cl.1, cl.2.length)) =")
    w("    [" + ", ".join(f'("{c_}", {len(by_class[c_])})' for c_ in classes_list) + "] := by")
    w("  decide +kernel")
    w("")
    if ovl_any:
        w("/-- The classes are the tie's for a text with a sentence of an overloading symbol (`tieClassesOvl`,")
        w("which gives each its direction), in its order. -/")
        w("theorem account_classes : classes.map (·.1) = tieClassesOvl.map (·.1) := by decide +kernel")
    else:
        w("/-- The classes are the tie's (`tieClasses`, which gives each its direction), in its order. -/")
        w("theorem account_classes : classes.map (·.1) = tieClasses.map (·.1) := by decide +kernel")
    w("")
    if heads_plain and decl_syms:
        # the literal is read by the absent section and by `decl_counts`' parts and the `declsE` ranges:
        # written once, before its first reader, and repeated in each file that reads it
        mark("Head")
        gsym_block(True)
        mark("Account")
    if absent_file:
        mark("Absent")
    if sq_pairs:
        sql = ", ".join(map(str, sq_idx))
        w(sq_def("functionalSQ"))
        w("")
        w(f"/-- The sort-quantified parameter functional sentences ({sql}): each the `functional` sentence of a")
        w("sort-parametric symbol over its sort variables, of which a parameter the text declares total is an")
        w("instance (`paramfunctional_inst`). It applies the symbol at sort variables, a head Γ lacks, and is")
        w(f"of the class `{PARAM_FUNCTIONAL_CLASS}`, not of the no-direction class. -/")
        w(f"def paramFunctionalSQ : List Nat := [{sql}]")
        w("")
        w("/-- `tieAbsent_of_account` with the members of `s` held apart: where the members of `l` in `p` are")
        w("exactly those in neither `q` nor `s`, every member in neither `p` nor `s` is in `q`. -/")
        w("theorem absentSQ_of_account {α : Type} (l : List α) (p q s : α → Bool)")
        w("    (h : l.all (fun a => p a != (q a || s a)) = true) : (l.filter (fun a => !p a && !s a)).all q = true := by")
        w("  refine List.all_eq_true.mpr fun a ha => ?_")
        w("  have hf := (List.mem_filter.mp ha).2")
        w("  have hpq := List.all_eq_true.mp h a (List.mem_filter.mp ha).1")
        w("  revert hpq hf")
        w("  cases p a <;> cases q a <;> cases s a <;> decide")
        w("")
    if chunk:
        w("/-- The sentence is in the no-direction class exactly where it applies a head Γ lacks. -/")
        w("noncomputable def absentP (ad : AxiomDecl) : Bool :=")
        w('  (classOf "no direction").contains ad.index != (appHeadsOf ad.ax.pattern).all (gammaHasHead c)')
        w("")
        if heads_plain:
            if not decl_syms:
                gsym_block(False)
            w("/-- Γ's subsort pairs (`c.subsorts`, in its order), each sort as the code of the identifier")
            w("`KoreAML.srt` writes for it (`injCodesOf`), written out. -/")
            w("def gInjCodes : List (Nat × Nat) :=")
            w("  [" + wrap_nums([f"({str_code(a)}, {str_code(b)})" for _, (a, b) in head["gHeads"][len(head["gSyms"]):]], 3) + "]")
            w("")
            w("theorem gInjCodes_eq : injCodesOf c = gInjCodes := by decide +kernel")
            w("")
            w("/-- No code of Γ's symbol names holds the byte of `{`, so the decoder reads none of the names as an")
            w("instance (`noInst_of_codes`). -/")
            w("theorem gSymCodes_noInst : gSymCodes.all (fun x => !Faithful.instCoded x) = true := by decide +kernel")
            w("")
            w("/-- `absentP` with Γ's heads read on the codes of its symbol names and subsort pairs (`hasHeadCoded`). -/")
            w("noncomputable def absentPH (ad : AxiomDecl) : Bool :=")
            w('  (classOf "no direction").contains ad.index !=')
            w("    (appHeadsOf ad.ax.pattern).all (hasHeadCoded gSymCodes gInjCodes)")
            w("")
            w("/-- `absentPH` is `absentP`: `gammaHasHead c` is `hasHeadCoded gSymCodes gInjCodes` (`gammaHasHead_coded`). -/")
            w("theorem absentPH_eq : absentPH = absentP := by")
            w("  funext ad; unfold absentPH absentP")
            w("  rw [gammaHasHead_coded gSymCodes_eq gInjCodes_eq gSymCodes_noInst]")
            w("")
        if heads_literal:
            w("/-- The heads at which Γ applies its symbols (`gammaHeads c`), written out. -/")
            w("def gHeads : List (String × List Kore.KSort) :=")
            w("  [" + wrap_nums([head_lit(h) for h in head["gHeads"]], 3) + "]")
            w("")
            w("/-- The literal is Γ's heads. -/")
            w("theorem gHeads_eq : gammaHeads c = gHeads := by decide +kernel")
            w("")
            w("/-- `absentP` with Γ's heads read from the literal `gHeads`. -/")
            w("noncomputable def absentPL (ad : AxiomDecl) : Bool :=")
            w('  (classOf "no direction").contains ad.index !=')
            w("    (appHeadsOf ad.ax.pattern).all (fun h => gHeads.any fun g => decide (g = h))")
            w("")
            w("/-- `absentPL` is `absentP`: `gammaHasHead c` is membership in `gammaHeads c`, which is `gHeads`. -/")
            w("theorem absentPL_eq : absentPL = absentP := by")
            w("  funext ad; unfold absentPL absentP gammaHasHead; rw [gHeads_eq]")
            w("")
        if heads_codes:
            w("/-- Γ's heads (`gHeads`), each name as its code (`KoreAML.Distinct.strCode`), written out. -/")
            w("def gCodes : List (Nat × List Kore.KSort) :=")
            w("  [" + wrap_nums([head_code_lit(h) for h in head["gHeads"]], 3) + "]")
            w("")
            w("/-- The literal is `gHeads` with each name coded. -/")
            w("theorem gCodes_eq : gHeads.map (fun g => (KoreAML.Distinct.strCode g.1, g.2)) = gCodes := by")
            w("  decide +kernel")
            w("")
            w("/-- `absentPL` with each head compared with Γ's by the code of its name (a number), and by its")
            w("sort arguments only where the codes are equal. -/")
            w("noncomputable def absentPC (ad : AxiomDecl) : Bool :=")
            w('  (classOf "no direction").contains ad.index !=')
            w("    (appHeadsOf ad.ax.pattern).all (fun h =>")
            w("      gCodes.any fun g => g.1 == KoreAML.Distinct.strCode h.1 && decide (g.2 = h.2))")
            w("")
            w("/-- Two heads are equal exactly where their names' codes and their sort arguments are")
            w("(`strCode_inj`). -/")
            w("theorem headCode_eq (g h : String × List Kore.KSort) :")
            w("    (KoreAML.Distinct.strCode g.1 == KoreAML.Distinct.strCode h.1 && decide (g.2 = h.2)) = decide (g = h) := by")
            w("  obtain ⟨g1, g2⟩ := g")
            w("  obtain ⟨h1, h2⟩ := h")
            w("  by_cases e : g1 = h1")
            w("  · subst e; simp")
            w("  · have hc : KoreAML.Distinct.strCode g1 ≠ KoreAML.Distinct.strCode h1 :=")
            w("      fun hc => e (KoreAML.Distinct.strCode_inj hc)")
            w("    simp [hc, e]")
            w("")
            w("/-- `absentPC` is `absentPL`: the membership in `gCodes` is the membership in `gHeads`. -/")
            w("theorem absentPC_eq : absentPC = absentPL := by")
            w("  funext ad; unfold absentPC absentPL; rw [← gCodes_eq]")
            w("  simp only [List.any_map, Function.comp_def, headCode_eq]")
            w("")
        thms, body = by_ranges("absentE", "U.all",
                               "absentPH" if heads_plain else "absentPC" if heads_codes else
                               "absentPL" if heads_literal else "absentP",
                               ranges(len(idx), 0, chunk), "tieAll", True)
        w(thms)
        w("")
    if sq_pairs:
        w("/-- **A sentence outside the no-direction class applies only symbols Γ has**, each a head with its")
        w("sort arguments (`appHeadsOf`) among Γ's (`gammaHeads`), but the sort-quantified parameter functional")
        w("sentences (`paramFunctionalSQ`), and each sentence of that class applies one Γ lacks. -/")
        w("theorem account_absent : userAxioms.all (fun ad =>")
        w('    (classOf "no direction").contains ad.index !=')
        w("      ((appHeadsOf ad.ax.pattern).all (gammaHasHead c) || paramFunctionalSQ.contains ad.index)) = true := by")
        w("  rw [userAxioms_eq]; decide +kernel")
    else:
        w("/-- **A sentence outside the no-direction class applies only symbols Γ has**, each a head with its")
        w("sort arguments (`appHeadsOf`) among Γ's (`gammaHeads`), and each sentence of that class applies one")
        w("Γ lacks. -/")
        w("theorem account_absent : userAxioms.all (fun ad =>")
        w('    (classOf "no direction").contains ad.index != (appHeadsOf ad.ax.pattern).all (gammaHasHead c)) = true := by')
    if sq_pairs:
        pass
    elif chunk and heads_plain:
        w("  rw [userAxioms_eq]")
        w("  have h : (U.all).all absentPH = true :=")
        w("    " + body.replace("\n    ", "\n      "))
        w("  rw [absentPH_eq] at h; exact h")
    elif chunk and heads_codes:
        w("  rw [userAxioms_eq]")
        w("  have h : (U.all).all absentPC = true :=")
        w("    " + body.replace("\n    ", "\n      "))
        w("  rw [absentPC_eq, absentPL_eq] at h; exact h")
    elif chunk and heads_literal:
        w("  rw [userAxioms_eq]")
        w("  have h : (U.all).all absentPL = true :=")
        w("    " + body.replace("\n    ", "\n      "))
        w("  rw [absentPL_eq] at h; exact h")
    elif chunk:
        w("  rw [userAxioms_eq]; exact")
        w("    " + body.replace("\n    ", "\n      "))
    elif head.get("gSyms") and not any("{" in n for n in head["gSyms"]):
        # no name of Γ's symbols holds `{`: Γ's heads on the names' codes (gammaHasHead_regCD), the
        # sentences by blocks of 50, each a decision of its own
        w("  rw [userAxioms_eq, gammaHasHead_regCD (c := c) (by decide +kernel)]; decide_cheap 50")
    else:
        w("  rw [userAxioms_eq]; decide +kernel")
    w("")
    if sq_pairs:
        w("/-- **The no-direction class is closed**: every sentence outside it applies only symbols Γ has, but")
        w("the sort-quantified parameter functional sentences (`paramFunctionalSQ`), so no other sentence with a")
        w("direction applies a symbol Γ lacks. The injection `inj` is no member of `kernelSyms` and is Γ's all")
        w("the same at each subsort pair, where the constructor items state it (`gammaHeads`). -/")
        w("theorem absent_closed :")
        w('    (userAxioms.filter (fun ad => !(classOf "no direction").contains ad.index &&')
        w("      !paramFunctionalSQ.contains ad.index)).all")
        w("      (fun ad => (appHeadsOf ad.ax.pattern).all (gammaHasHead c)) = true :=")
        w('  absentSQ_of_account userAxioms (fun ad => (classOf "no direction").contains ad.index)')
        w("    (fun ad => (appHeadsOf ad.ax.pattern).all (gammaHasHead c)) (fun ad => paramFunctionalSQ.contains ad.index)")
        w("    account_absent")
    else:
        w("/-- **The no-direction class is closed**: every sentence outside it applies only symbols Γ has,")
        w("so no sentence with a direction applies a symbol Γ lacks. The injection `inj` is no member of")
        w("`kernelSyms` and is Γ's all the same at each subsort pair, where the constructor items state it")
        w("(`gammaHeads`). -/")
        w("theorem absent_closed :")
        w('    (userAxioms.filter (fun ad => !(classOf "no direction").contains ad.index)).all')
        w("      (fun ad => (appHeadsOf ad.ax.pattern).all (gammaHasHead c)) = true :=")
        w("  tieAbsent_of_account userAxioms _ _ account_absent")
    w("")
    if abs_proj:
        w("/-- The sentences of the no-direction class that are equations of a projection `project:X` (their")
        w(f"left side applies `{PROJ_PREFIX}X`), each with X. -/")
        w("def absentProj : List (Nat × String) :=")
        w("  [" + wrap_nums([f'({i}, "{x}")' for i, x in abs_proj], 3) + "]")
        w("")
        w("/-- Each sort of `absentProj` is K, KItem or a sort below KItem of Γ, with K and KItem")
        w("constructor sorts. -/")
        w("theorem absent_proj_below_c : absentProj.all (fun p => GenEqs.projBelowB c p.2) = true := by")
        w("  decide +kernel")
        w("")
        if chunk and heads_plain:
            # the first conjunct by the ranges of `account_absent`, each its own decision: one decision
            # over the whole text scans the class once per sentence, all in one reduction
            # `U.all` is the user module's sentences in text order (`userAxioms_eq`), and an `index` is
            # the position in text order (`AxiomDecl.index`), so its j-th member is idx[j]
            pos = {i: j for j, i in enumerate(idx)}
            w("/-- `absent_proj_below`'s filter, named for the ranges below. -/")
            w("noncomputable def absProjP (ad : AxiomDecl) : Bool :=")
            w('  (classOf "no direction").contains ad.index &&')
            w(f'    ((AttrsAgree.eqnHead ad.ax.pattern).getD "").startsWith "{PROJ_PREFIX}"')
            w("")
            w("/-- `absent_proj_below`'s map of the sentences. -/")
            w("noncomputable def absProjF (ad : AxiomDecl) : Nat × Option String :=")
            w("  (ad.index, AttrsAgree.eqnHead ad.ax.pattern)")
            w("")
            w("/-- `absent_proj_below`'s map of `absentProj`. -/")
            w("def absProjG (p : Nat × String) : Nat × Option String :=")
            w(f'  (p.1, some ("{PROJ_PREFIX}" ++ p.2))')
            w("")
            w("/-- `absent_proj_below`'s first conjunct range by range of the user module (the ranges of")
            w("`account_absent`), each with the members of `absentProj` in it, joined by `tieFilterMap_range`. -/")
            rs, steps, b = ranges(len(idx), 0, chunk), [], 0
            lp = "(l := U.all) (p := absProjP) (f := absProjF) (m := absentProj) (g := absProjG)"
            for a, ln in rs:
                if ln is None:
                    w(f"theorem absProjE_{a} : (((U.all).drop {a}).filter absProjP).map absProjF =")
                    w(f"    (absentProj.drop {b}).map absProjG := by decide +kernel")
                else:
                    k = sum(1 for i, _ in abs_proj if a <= pos[i] < a + ln)
                    w(f"theorem absProjE_{a} : ((((U.all).drop {a}).take {ln}).filter absProjP).map absProjF =")
                    w(f"    ((absentProj.drop {b}).take {k}).map absProjG := by decide +kernel")
                    steps.append(f"      tieFilterMap_range {lp}\n        (a := {a}) (n := {ln}) (b := {b}) (k := {k}) absProjE_{a} <|")
                    b += k
            w("")
        w("/-- **The projections the no-direction class defines are of sorts below KItem**: `absentProj` is")
        w(f"the list of the no-direction sentences whose left side applies a symbol `{PROJ_PREFIX}X`, each")
        w("with that X, and each such X is K, KItem or a sort below KItem of Γ, with K and KItem constructor")
        w("sorts (`GenEqs.projBelowB`). So the pattern each of these equations is at is functional and")
        w("injective on X in every model of Γ (`GenEqs.projSel_fun`, `GenEqs.projSel_inj`): what the")
        w("equation states of the pattern's symbols, Γ entails. -/")
        w("theorem absent_proj_below (H : HookParams) :")
        w('    (userAxioms.filter (fun ad => (classOf "no direction").contains ad.index &&')
        w(f'        ((AttrsAgree.eqnHead ad.ax.pattern).getD "").startsWith "{PROJ_PREFIX}")).map')
        w("      (fun ad => (ad.index, AttrsAgree.eqnHead ad.ax.pattern)) =")
        w(f'      absentProj.map (fun p => (p.1, some ("{PROJ_PREFIX}" ++ p.2))) ∧')
        w("    absentProj.all (fun p => GenEqs.projBelowB (cH H) p.2) = true :=")
        if chunk and heads_plain:
            w("  ⟨by")
            w("    rw [userAxioms_eq]")
            w(f"    exact tieFilterMap_whole {lp} <|")
            for st in steps:
                w(st)
            w(f"      absProjE_{rs[-1][0]},")
            w("    absent_proj_below_c⟩")
        else:
            w("  ⟨by rw [userAxioms_eq]; decide +kernel, absent_proj_below_c⟩")
        w("")
    if absent_file:
        mark("Account")
    w("/-- The sentences whose text is none of f2-examples/ens.kompile.kore's user module, with their class. -/")
    w("def unmapped : List (Nat × String) :=")
    w("  [" + wrap_nums([f'({i}, "{cls[i]}")' for i in unmapped], 3) + "]")
    w("")
    if user_lem or user_lem_v:
        w("/-- The sentences of a class with a theorem in the tie that no theorem of this file holds of, and")
        w("the user lemmas, of which the tie has no generated theorem: the tie's remainder on this text. -/")
    else:
        w("/-- The sentences of a class with a theorem in the tie that no theorem of this file holds of: the")
        w("tie's remainder on this text. -/")
    w("def uncovered : List (Nat × String) :=")
    w("  [" + wrap_nums([f'({i}, "{c_}")' for i, c_ in uncovered], 3) + "]")
    w("")
    if under_premise:
        w("/-- The rule sentences tied under a premise that no sentence of the text is shown to state, with the")
        w("premise: Γ's items are a consequence of the sentence with it, and the section on the rules states the")
        w("other direction. -/")
        w("def underPremise : List (Nat × String) :=")
        w("  [" + wrap_nums([f'({i}, "{p_}")' for i, p_ in under_premise], 3) + "]")
        w("")
    if lists_by_class:
        listed = [(i, cls[i]) for i in unmapped] + list(uncovered)
        for c_ in classes_list:
            got, it = [i for i, k in listed if k == c_], iter(by_class[c_])
            if not all(any(i == j for j in it) for i in got):
                raise Refused(f"{name}: --lists-by-class: the listed sentences of class {c_!r}, in the order "
                              f"`unmapped ++ uncovered` lists them, are no sublist of the class's indices")
        if any(k not in classes_list for _, k in listed):
            raise Refused(f"{name}: --lists-by-class: a listed sentence's class is no class of the account")
        w("/-- Each listed sentence's class is a class of the account. -/")
        w("theorem lists_classes : (unmapped ++ uncovered).all (fun ic => (classes.map (·.1)).contains ic.2) = true := by")
        w("  decide +kernel")
        w("")
        w("/-- For each class of the account, the listed sentences of it, in their order, are a sublist of its")
        w("indices: one pass over each class's list. -/")
        w("theorem lists_sub : (classes.map (·.1)).all (fun n =>")
        w("    (((unmapped ++ uncovered).filter (·.2 == n)).map (·.1)).isSublist (classOf n)) = true := by")
        w("  decide +kernel")
        w("")
        w("/-- Each listed sentence is in its class in the account (`tieAll_of_groups`). -/")
        w("theorem lists_in_account : (unmapped ++ uncovered).all (fun ic => (classOf ic.2).contains ic.1) = true :=")
        w("  tieAll_of_groups lists_classes lists_sub")
    else:
        w("/-- Each listed sentence is in its class in the account. -/")
        w("theorem lists_in_account : (unmapped ++ uncovered).all (fun ic => (classOf ic.2).contains ic.1) = true := by")
        w("  decide +kernel")
    w("")
    mark("Attrs")
    w("/-! ## The attributes -/")
    w("")
    if attrs_parts:
        if attrs_blocks:
            w("/-- The conjuncts of `attrsAgree`, each its own decision; `ctors`, `fns` and")
            w(f"`hooks` over the symbol declarations (`symDeclsAt`) by blocks of {attrs_blocks}, `prios` conjunct by")
            w(f"conjunct, each list by blocks of {attrs_blocks} (`decide_cheap`). Each block is a decision with a")
            w("heartbeat budget of its own, and their number is not known here: the theorems set no bound of")
            w("their own (the run's time limit bounds them). -/")
            w("theorem attrs_colls : AttrsAgree.colls kore defn.sem = true := by decide +kernel")
            for cj in ("ctors", "fns", "hooks"):
                w("set_option maxHeartbeats 0 in")
                w(f"theorem attrs_{cj} : AttrsAgree.{cj} kore defn.sem = true := by")
                w(f"  unfold AttrsAgree.{cj}; decide_cheap {attrs_blocks}")
            w("set_option maxHeartbeats 0 in")
            w("theorem attrs_prios : AttrsAgree.prios kore defn = true := by")
            w(f"  unfold AttrsAgree.prios; dsimp only; decide_cheap {attrs_blocks}")
        else:
            w("/-- The conjuncts of `attrsAgree`, each its own decision. -/")
            w("theorem attrs_ctors : AttrsAgree.ctors kore defn.sem = true := by decide +kernel")
            w("theorem attrs_fns : AttrsAgree.fns kore defn.sem = true := by decide +kernel")
            w("theorem attrs_hooks : AttrsAgree.hooks kore defn.sem = true := by decide +kernel")
            w("theorem attrs_colls : AttrsAgree.colls kore defn.sem = true := by decide +kernel")
            w("theorem attrs_prios : AttrsAgree.prios kore defn = true := by decide +kernel")
        w("")
    if law_idx:
        what = law_what(law_idx, raws, sents)
        w(f"/-- The law sentences of the text: {what}. -/")
        w(f"def lawIdx : List Nat := [{il}]")
        w("")
        w("/-- **The attributes of the text agree with `defn`** (`attrsAgree`): constructors, functions,")
        w(f"hooks, collection symbols, priorities. The law sentences (`lawIdx`) are no equations of {', '.join(f'`{x}`' for x in law_fns)}")
        w("(`AttrsAgree.isLaw`, `AttrsAgree.eqnsOf`), so its priorities are those of its equations, which")
        w("`fn_prios` pairs with its clauses. -/")
    elif raw:
        w("/-- **The attributes of the text agree with `defn`** (`attrsAgree`): constructors, functions,")
        if len(raw) == 1:
            w(f"hooks, collection symbols, priorities. The open generator {rnames} is a parameter (`raw`) that no")
        else:
            w(f"hooks, collection symbols, priorities. The open generators {rnames} are parameters (`raw`) that no")
        w("registry hook interprets, declared without `hook` and without `function`, and the text states")
        w("no equation of it (`AttrsAgree.eqnsOf`), which `AttrsAgree.hooks` admits. -/")
    elif not prios_out:
        w("/-- **The attributes of the text agree with `defn`** (`attrsAgree`): constructors, functions,")
        w("hooks, collection symbols, priorities. -/")
    if prios_out and prios_out["split"]:
        tie, spl = prios_out["tie"], prios_out["split"]
        w("/-- **The attributes of the text agree with `defn` but for the priorities**: constructors, functions,")
        w("hooks and collection symbols agree (`attrs_parts`), and `prios` is false (`attrs_prios_false`). -/")
        w("theorem attrs_parts : AttrsAgree.ctors kore defn.sem = true ∧ AttrsAgree.fns kore defn.sem = true ∧")
        w("    AttrsAgree.hooks kore defn.sem = true ∧ AttrsAgree.colls kore defn.sem = true := by decide +kernel")
        w("theorem attrs_prios_false : AttrsAgree.prios kore defn = false ∧ attrsAgree kore defn = false := by")
        w("  decide +kernel")
        w("")
        w(textwrap.fill(
            "/-- The clauses left out, by (function, position): "
            + ("the clauses read from a `symbol-overload` axiom (priority 0, which the reading gives and no "
               "attribute states), and " if tie else "")
            + "of each run of clauses one equation is read as, every clause but the first (the equation states one "
            "priority, the clauses are counted each). "
            + ("The overload axioms of the user module, by index. -/" if tie else "No sentence is left out. -/"),
            width=100, break_on_hyphens=False, break_long_words=False))
        w("def priosOutCl : List (String × Nat) := [" + ", ".join(f'("{n_}", {ci})' for n_, ci in prios_out["cl"]) + "]")
        w("def priosOutAx : List Nat := [" + ", ".join(map(str, prios_out["ax"])) + "]")
        w("")
        w(textwrap.fill(
            "/-- **With those clauses left out of the clause side"
            + (" and the overload axioms left out of the text side" if tie else "")
            + ", the priorities agree** (`AttrsAgree.priosBut`). "
            + ("Each overload clause left out is tied to its sentence: "
               + ", ".join(f"`prios_out_at{j}`, `prios_out_entailed{j}`" for _, _, j, _ in tie) + ". " if tie else "")
            + "Each clause of a run left out is aligned with the run's sentence at the priority it states: "
            + ", ".join(f"`prios_split_at{j}`" for _, _, j, _ in spl) + ". -/",
            width=100, break_on_hyphens=False, break_long_words=False))
        w("theorem attrs_prios_but : AttrsAgree.priosBut priosOutAx priosOutCl kore defn = true := by decide +kernel")
        w("")
        if tie:
            raise Refused(f"{name}: overload clauses and runs of clauses of one equation both left out of `prios`: "
                          f"no form here states the two together")
    elif prios_out:
        tie = prios_out["tie"]
        pl = len(tie) > 1
        w("/-- **The attributes of the text agree with `defn` but for the priorities**: constructors, functions,")
        w("hooks and collection symbols agree (`attrs_parts`), and `prios` is false (`attrs_prios_false`). -/")
        w("theorem attrs_parts : AttrsAgree.ctors kore defn.sem = true ∧ AttrsAgree.fns kore defn.sem = true ∧")
        w("    AttrsAgree.hooks kore defn.sem = true ∧ AttrsAgree.colls kore defn.sem = true := by decide +kernel")
        w("theorem attrs_prios_false : AttrsAgree.prios kore defn = false ∧ attrsAgree kore defn = false := by")
        w("  decide +kernel")
        w("")
        w(textwrap.fill(
            f"/-- The clause{'s' if pl else ''} read from a `symbol-overload` axiom, by (function, position): "
            f"{'their' if pl else 'its'} priority 0 is what the reading gives such a clause, below every other "
            "clause of the function, and no attribute states it; the text's equations of the function count the "
            f"axiom at the default 50. The overload axiom{'s' if len(prios_out['ax']) > 1 else ''} of the user module, "
            "by index. -/", width=100, break_on_hyphens=False, break_long_words=False))
        w("def priosOutCl : List (String × Nat) := [" + ", ".join(f'("{n_}", {ci})' for n_, ci in prios_out["cl"]) + "]")
        w("def priosOutAx : List Nat := [" + ", ".join(map(str, prios_out["ax"])) + "]")
        w("")
        w(textwrap.fill(
            "/-- **With the overload clauses left out of the clause side and the overload axioms left out of the "
            "text side, the priorities agree** (`AttrsAgree.priosBut`). Each clause left out is tied to its "
            "sentence: " + ", ".join(f"`prios_out_at{j}`, `prios_out_entailed{j}`" for _, _, j, _ in tie) + ". -/",
            width=100, break_on_hyphens=False, break_long_words=False))
        w("theorem attrs_prios_but : AttrsAgree.priosBut priosOutAx priosOutCl kore defn = true := by decide +kernel")
        w("")
        if prios_out["mem"]:
            w("kernel_rfl ovlm_consItemsK_withHooks : ∀ (c : Semantics) (H : HookParams), consItemsK (c.withHooks H) = consItemsK c")
            w("")
        for n_, ci, j, i in tie:
            if j in prios_out["mem"]:
                om = prios_out["mem"][j]
                fun_ = f"(Cons.funItem \"{om['sort']}\" (.inj \"{om['arg']}\")).pat"
                w(f"/-- Γ's axiom of item {j}. -/")
                w(f"noncomputable def ovlmAx{j} : Kore.Axiom := ((TiePair.fnAxioms c)[{j}]?).getD ⟨[], .top KoreAML.R, []⟩")
                w(f"/-- **The clause {ci} of `{n_}`, which `attrs_prios_but` leaves out, is Γ's item {j}** (kernel). -/")
                w(f"theorem prios_out_at{j} : ((c.allFns.takeWhile (c.symName ·.label != \"{n_}\")).map (·.clauses.length)).sum + {ci} = {j} ∧")
                w(f"    (TiePair.fnAxioms c)[{j}]? = some ovlmAx{j} := by decide +kernel")
                w(f"noncomputable def ovlmItem{j} : P := (trAxiom [] [] ⟨0, \"kernel\", ovlmAx{j}⟩).pat")
                w(f"theorem ovlmItem{j}_at : (TiePair.gammaPats c)[{j}]? = some ovlmItem{j} := TiePair.gammaPats_at prios_out_at{j}.2")
                w(textwrap.fill(
                    f"/-- The text's form of item {j} (`TieOvlMem.textItem`): Γ's item binds the argument by the "
                    f"membership `x ∈ inj{{Sort{om['arg']}, Sort{om['sort']}}}({om['var']})`, the text's form applies "
                    f"`{n_}` to that pattern. -/", width=100, break_on_hyphens=False, break_long_words=False))
                w(f"noncomputable def ovlmText{j} : P := (TieOvlMem.textItem ovlmAx{j}).getD .bottom")
                w(f"kernel_rfl ovlm{j}_text_eq : TieOvlMem.textItem ovlmAx{j} = some ovlmText{j}")
                w(f"theorem ovlm{j}_ok : TieOvlMem.okB c ovlmAx{j} = true := by decide +kernel")
                w(f"/-- The argument is the injection of `{om['var']}` into Sort{om['sort']}, and Cons-Fun of that injection is")
                w("an item of Γ (kernel). -/")
                w(f"theorem ovlm{j}_inj : TieOvlMem.injB ovlmAx{j} \"{om['sort']}\" \"{om['arg']}\"")
                w(f"    ⟨⟨⟨\"{om['var']}\"⟩⟩, .ctor ⟨⟨\"{om['vsort']}\"⟩⟩ []⟩ = true := by decide +kernel")
                w(f"theorem ovlm{j}_injFun : (consItemsK c).any (·.pat == {fun_}) = true := by")
                w("  decide +kernel")
                w(f"/-- **Sentence {i} is the text's form of item {j}** up to the names of the variables (kernel). -/")
                w(f"theorem ovlm{j}_same : TieAlpha.acEqB ovlmText{j} (trS U.ax{i}).pat = true := by decide +kernel")
                w("")
                w(textwrap.fill(
                    f"/-- **E for sentence {i}**: a model of Γ has the constructors' facts and Cons-Fun of the "
                    f"injection, where the argument is one element of Sort{om['sort']} (`TieOvlMem.argOne_inj`), and "
                    f"there Γ's item {j} gives the item's text form (`TieOvlMem.ovlMem_entailed`), so Γ entails the "
                    "sentence, for every H. -/", width=100, break_on_hyphens=False, break_long_words=False))
                w(f"theorem prios_out_entailed{j} (H : HookParams) : Γ (cH H) ⊧ (trS U.ax{i}).pat := by")
                w("  intro M _ I hI")
                w(f"  have hf : I ⊧ᴵ {fun_} := by")
                w(f"    obtain ⟨it, hit, he⟩ := List.any_eq_true.mp ovlm{j}_injFun")
                w("    rw [← of_decide_eq_true he]")
                w("    exact sat_cons hI (Or.inl ⟨it, by rw [ovlm_consItemsK_withHooks]; exact hit, rfl⟩)")
                w(f"  obtain ⟨it, hit, he⟩ : ∃ it ∈ fnItems c, it.pat = ovlmItem{j} := by")
                w(f"    have hg := ovlmItem{j}_at")
                w("    unfold TiePair.gammaPats at hg")
                w("    rw [List.getElem?_map] at hg")
                w(f"    cases h : (fnItems c)[{j}]? with")
                w("    | none => rw [h] at hg; cases hg")
                w("    | some it => rw [h] at hg; exact ⟨it, List.mem_of_getElem? h, Option.some.inj hg⟩")
                w(f"  have hg : I ⊧ᴵ ovlmItem{j} := by")
                w("    rw [← he]")
                w("    exact hI _ (TiePair.mem_Γ_fns (Or.inl ⟨it, by rw [TiePair.fnItems_withHooks]; exact hit, rfl⟩))")
                w(f"  exact (TieAlpha.acEqB_sat ovlm{j}_same).mp (TieOvlMem.ovlMem_entailed")
                w("    (HoldsShape.nodeFacts_of_core (coreOKH H)")
                w("      (by rw [Γc_plain ((Semantics.readsConfined_withHooks c H).trans readsConfined_c)]; exact hI))")
                w(f"    ovlm{j}_text_eq ((TieOvlMem.okB_withHooks c H _).trans ovlm{j}_ok)")
                w(f"    (TieOvlMem.argOne_inj (defOK hI) hf ovlm{j}_inj) hg)")
                w("")
                continue
            w(f"/-- **The clause {ci} of `{n_}`, which `attrs_prios_but` leaves out, is Γ's item {j}**, and that item is")
            w(f"the translation of the overload axiom {i} as written (kernel). -/")
            w(f"theorem prios_out_at{j} : ((c.allFns.takeWhile (c.symName ·.label != \"{n_}\")).map (·.clauses.length)).sum + {ci} = {j} ∧")
            w(f"    (TiePair.gammaPats c)[{j}]? = some (trS U.ax{i}).pat := by decide +kernel")
            w("")
            w(f"/-- **E for sentence {i}**: it is Γ's item {j}, so Γ entails it, for every H. -/")
            w(f"theorem prios_out_entailed{j} (H : HookParams) : Γ (cH H) ⊧ (trS U.ax{i}).pat := by")
            w("  intro M _ I hI")
            w(f"  obtain ⟨it, hit, he⟩ : ∃ it ∈ fnItems c, it.pat = (trS U.ax{i}).pat := by")
            w(f"    have hg := prios_out_at{j}.2")
            w("    unfold TiePair.gammaPats at hg")
            w("    rw [List.getElem?_map] at hg")
            w(f"    cases h : (fnItems c)[{j}]? with")
            w("    | none => rw [h] at hg; cases hg")
            w("    | some it => rw [h] at hg; exact ⟨it, List.mem_of_getElem? h, Option.some.inj hg⟩")
            w("  rw [← he]")
            w("  exact hI _ (TiePair.mem_Γ_fns (Or.inl ⟨it, by rw [TiePair.fnItems_withHooks]; exact hit, rfl⟩))")
            w("")
    elif attrs_parts:
        w("theorem attrs_agree : attrsAgree kore defn = true := by")
        w("  unfold attrsAgree")
        w("  rw [attrs_ctors, attrs_fns, attrs_hooks, attrs_colls, attrs_prios]")
        w("  rfl")
    else:
        # each conjunct by blocks of 50 declarations (decide_cheap 50), each a decision of its own
        w("theorem attrs_agree : attrsAgree kore defn = true := by")
        w("  unfold attrsAgree AttrsAgree.ctors AttrsAgree.fns AttrsAgree.hooks AttrsAgree.symDeclsAt; decide_cheap 50")
    w("")
    # ---- signature
    mark("Sig")
    w("/-! ## The declarations: `sig_origin` and `decls_entailed`, by ranges -/")
    w("")
    w("/-- `p` holds from `a` on where it holds on the `n` members from `a` and from `a + n` on. -/")
    w("theorem tieAllE_range {α : Type} {l : List α} {p : α → Bool} {a n : Nat}")
    w("    (h : ((l.drop a).take n).all p = true) (ht : (l.drop (a + n)).all p = true) :")
    w("    (l.drop a).all p = true := by")
    w("  rw [← List.take_append_drop n (l.drop a), List.all_append, h, List.drop_drop, ht]; rfl")
    w("")
    w("/-- `p` holds of the whole list where it holds from `0` on. -/")
    w("theorem tieAllE_whole {α : Type} {l : List α} {p : α → Bool} (h : (l.drop 0).all p = true) :")
    w("    l.all p = true := h")
    w("")
    sig_inst = [int(x) for x in re.findall(r"\d+", head.get("sigInst", ""))]
    inst_or = " || KoreAML.instItem kore it" if sig_inst else ""
    if sig_inst:
        w("/-- The item of Γ's signature is a declaration's item of the text, a surplus one, or the arity item")
        w("of an instance of a sort-parametric declaration of the text (`KoreAML.instItem`). -/")
    else:
        w("/-- The item of Γ's signature is a declaration's item of the text, or a surplus one. -/")
    w("noncomputable def sigFrom (it : Item) : Bool :=")
    w("  (Theory.ofDefinition kore).signature.any (·.pat == it.pat) || surplusItem kore it" + inst_or)
    w("")
    if sig_inst:
        w("/-- **The arity item of an instance of a sort-parametric declaration is a consequence of the")
        w("text's signature items**: the declaration's arity item instantiated at the instance's sorts, each")
        w("a sort the text declares (its G-sort item), `KoreAML.instItem_sound`. -/")
        w("theorem sig_inst_entailed (it : Item) (h : KoreAML.instItem kore it = true) :")
        w("    itemsPremises (Theory.ofDefinition kore).signature ⊧ it.pat :=")
        w("  KoreAML.instItem_sound h")
        w("")
    sig_next = head["sigAll"] != "true"
    if sig_next:
        w("/-- Next's arity at the configuration sort, which Γ states whatever the text. -/")
        w("noncomputable def nextItem : Item := KoreAML.nextArityItem [] (srtOf c topCellSort)")
        w("")
        w("/-- No sentence of the text has a `\\rewrites` or a `\\next`, so the text's signature states the")
        w("arity of next at no sort. -/")
        w("theorem text_nextless : kore.axiomDecls.all (fun ad => (nextSortsOf ad.ax.pattern).isEmpty) = true := by")
        w("  decide +kernel")
        w("")
        w("/-- The item has an origin in the text, or is next's arity at the configuration sort. -/")
        w("noncomputable def sigFromN (it : Item) : Bool := sigFrom it || it.pat == nextItem.pat")
        w("")
    pred = "sigFromN" if sig_next else "sigFrom"
    if sig_pos:
        lit = {"t": "text", "s": "regSort", "h": "hook"}
        pos = [f".{lit[k]} {v}" if k in lit else ".next" for k, v in head["sigPos"]]
        sn = "sigFromN, " if sig_next else ""
        w("/-- Where an item of Γ's signature has its origin: the text's signature item at a position, the")
        w("registry sort at a number or the hooked symbol of `hookSigs` at a position whose surplus item it")
        w("is, or next's arity. -/")
        w("inductive TieSigAt")
        w("  | text (j : Nat)")
        w("  | regSort (s : Nat)")
        w("  | hook (j : Nat)")
        w("  | next")
        w("")
        w("/-- The origin of each item of `sigItems c`, in its order. -/")
        w("def sigPos : List TieSigAt :=")
        w("  [" + wrap_nums(pos, 3) + "]")
        w("")
        w(f"theorem sigPos_length : sigPos.length = {len(pos)} := rfl")
        w("")
        w("/-- The item is the one its origin names: one comparison, with the text's item at the position or")
        w("with the surplus item of the registry sort or the hooked symbol (a disjunct of `surplusItem`). -/")
        w("noncomputable def sigFromAt (it : Item) : TieSigAt → Bool")
        w("  | .text j => ((Theory.ofDefinition kore).signature[j]?).any (·.pat == it.pat)")
        w("  | .regSort s => decide (s < nRegSorts) &&")
        w("      (let n := \"Sort\" ++ regSortNames.getD s \"\"")
        w("       !(kore.sortDecls.any fun sd => sd.name == n && sd.params.isEmpty) &&")
        w("         it.pat == (KoreAML.sortConstantItem ⟨n, [], false⟩).pat)")
        w("  | .hook j => (hookSigs[j]?).any fun h =>")
        w("      let n := regSymNames.getD h.name \"\"")
        w("      !(kore.symbolDecls.any fun sd => sd.name == n && sd.params.isEmpty) &&")
        w("        it.pat == (KoreAML.arityItem ⟨n, [], h.args.map regSrtK, regSrtK h.result, false, []⟩).pat")
        w("  | .next => " + ("it.pat == nextItem.pat" if sig_next else "false"))
        w("")
        w("/-- An item with its origin. -/")
        w("noncomputable def sigFromAtP (x : Item × TieSigAt) : Bool := sigFromAt x.1 x.2")
        w("")
        w(f"theorem sigFromAt_sound {{it : Item}} {{p : TieSigAt}} (h : sigFromAt it p = true) : {pred} it = true := by")
        w("  have hs : ∀ {it : Item}, surplusItem kore it = true → " + pred + " it = true := fun h => by")
        w(f"    simp only [{sn}sigFrom, h, Bool.or_true, Bool.true_or]")
        w("  cases p with")
        w("  | text j =>")
        w("    obtain ⟨x, hx, he⟩ := (Option.any_eq_true _ _).mp h")
        w(f"    simp only [{sn}sigFrom, Bool.or_eq_true, List.any_eq_true]")
        w("    exact " + ("Or.inl (Or.inl ⟨x, List.mem_of_getElem? hx, he⟩)" if sig_next else "Or.inl ⟨x, List.mem_of_getElem? hx, he⟩"))
        w("  | regSort s =>")
        w("    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h")
        w("    refine hs ?_")
        w("    unfold surplusItem")
        w("    exact Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨s, List.mem_range.mpr (of_decide_eq_true h1), h2⟩))")
        w("  | hook j =>")
        w("    obtain ⟨x, hx, he⟩ := (Option.any_eq_true _ _).mp h")
        w("    refine hs ?_")
        w("    unfold surplusItem")
        w("    exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨x, List.mem_of_getElem? hx, he⟩))")
        w("  | next =>")
        if sig_next:
            w("    simp only [sigFromN, Bool.or_eq_true]")
            w("    exact Or.inr h")
        else:
            w("    exact absurd h Bool.false_ne_true")
        w("")
        w(f"/-- `{pred}` holds of each item where `sigFromAtP` holds of each item with its origin. -/")
        w(pos_join("tieSigPos_all", "TieSigAt", "sigFromAtP", pred, "sigFromAt_sound"))
        w("")
        thms, body = by_ranges("sigE", "(sigItems c).zip sigPos", "sigFromAtP", sig_rs)
        body = "tieSigPos_all (Nat.le_of_eq (sig_sizes.trans sigPos_length.symm)) <|\n    " + body
    else:
        thms, body = by_ranges("sigE", "sigItems c", pred, sig_rs)
    w(thms)
    w("")
    w(f"theorem sig_sizes : (sigItems c).length = {head['nSig']} := by decide +kernel")
    w("")
    if sig_next:
        w("/-- **Every item of Γ's signature but next's arity has its origin**: the item of a declaration of")
        w("the text, or the sort constant of a registry sort or the arity of an interpreted hooked symbol that")
        w("the text does not declare at that shape. Next's arity at the configuration sort has none: the")
        w("text has no rule (`text_nextless`). -/")
        w("theorem sig_origin_but_next : (sigItems c).all (fun it =>")
        w("    (Theory.ofDefinition kore).signature.any (·.pat == it.pat) || surplusItem kore it" + inst_or + " ||")
        w("      it.pat == nextItem.pat) = true :=")
    else:
        w("/-- **Every item of Γ's signature has its origin**: the item of a declaration of the text, or the")
        w("sort constant of a registry sort or the arity of an interpreted hooked symbol that the text does not")
        w("declare at that shape. -/")
        w("theorem sig_origin : (sigItems c).all (fun it =>")
        w("    (Theory.ofDefinition kore).signature.any (·.pat == it.pat) || surplusItem kore it" + inst_or + ") = true :=")
    w("  " + body)
    w("")
    w("kernel_rfl sigItems_withHooks : ∀ (c : Semantics) (H : HookParams), sigItems (c.withHooks H) = sigItems c")
    w("")
    if decl_syms and not heads_plain:
        # read by `decl_counts`' parts and by the `declsE` ranges, which `--split` may put in two files:
        # repeated in each, as the head's literals are (with --heads-plain written before the absent section)
        mark("Head")
        gsym_block(True)
    mark("Decls")
    w("/-- Γ has a symbol under the name `n`. -/")
    w("noncomputable def hasSym (n : String) : Bool := (kernelSyms c).any fun k => c.symName k.name == n")
    w("")
    w("noncomputable def plainSorts : List SortDecl := kore.sortDecls.filter (·.params.isEmpty)")
    w("noncomputable def plainSyms : List SymbolDecl := kore.symbolDecls.filter fun sd => sd.params.isEmpty && hasSym sd.name")
    w("noncomputable def declItems : List Item := plainSorts.map sortConstantItem ++ plainSyms.map arityItem")
    w("")
    w("/-- The item is one of `sigItems c`, pattern for pattern. -/")
    w("noncomputable def inSigItems (it : Item) : Bool := (sigItems c).any (·.pat == it.pat)")
    w("")
    if decl_syms:
        w("/-- `hasSym` read from the literal: the code of `n` is one of Γ's names' codes. -/")
        w("noncomputable def hasSymL (n : String) : Bool := gSymCodes.any (· == KoreAML.Distinct.strCode n)")
        w("")
        w("theorem hasSymL_eq : hasSymL = hasSym := by")
        w("  funext n")
        w("  unfold hasSymL hasSym")
        w("  rw [← gSymCodes_eq]")
        w("  simp only [List.any_map, Function.comp_def, symCode_beq]")
        w("")
        w("noncomputable def plainSymsL : List SymbolDecl :=")
        w("  kore.symbolDecls.filter fun sd => sd.params.isEmpty && hasSymL sd.name")
        w("noncomputable def declItemsL : List Item := plainSorts.map sortConstantItem ++ plainSymsL.map arityItem")
        w("")
        w("theorem plainSymsL_eq : plainSymsL = plainSyms := by unfold plainSymsL plainSyms; rw [hasSymL_eq]")
        w("theorem declItemsL_eq : declItemsL = declItems := by unfold declItemsL declItems; rw [plainSymsL_eq]")
        w("")
    dparts = [("decl_count_sorts", "kore.sortDecls.length"), ("decl_count_plain_sorts", "plainSorts.length"),
              ("decl_count_syms", "kore.symbolDecls.length"), ("decl_count_plain_syms", "plainSyms.length"),
              ("decl_count_param_syms", "(kore.symbolDecls.filter fun sd => !sd.params.isEmpty).length"),
              ("decl_count_lacked_syms", "(kore.symbolDecls.filter fun sd => sd.params.isEmpty && !hasSym sd.name).length")]
    if decl_parts and split:
        mark("DeclCounts")
    if decl_parts:
        w("/-- The components of `decl_counts`, each its own decision" +
          (" (where they read Γ's symbols, on the literal `gSymCodes`)" if decl_syms else "") + ". -/")
        for (dn, de), dv in zip(dparts, dc):
            rw_ = {"decl_count_plain_syms": "rw [← plainSymsL_eq]; ",
                   "decl_count_lacked_syms": "rw [← hasSymL_eq]; "}.get(dn, "") if decl_syms else ""
            w(f"theorem {dn} : {de} = {dv} := by {rw_}decide +kernel")
        w("")
    w("/-- The declarations of the text: sorts, sorts without parameters, symbols, symbols without")
    w("parameters that Γ has, symbols with parameters, symbols without parameters that Γ lacks. -/")
    w("theorem decl_counts :")
    w("    (kore.sortDecls.length, plainSorts.length, kore.symbolDecls.length, plainSyms.length,")
    w("      (kore.symbolDecls.filter fun sd => !sd.params.isEmpty).length,")
    w(f"      (kore.symbolDecls.filter fun sd => sd.params.isEmpty && !hasSym sd.name).length) = ({', '.join(dc)}) := by")
    if decl_parts:
        w("  rw [" + ", ".join(dn for dn, _ in reversed(dparts)) + "]")
    elif decl_syms:
        w("  rw [← plainSymsL_eq, ← hasSymL_eq]")
        w("  decide +kernel")
    else:
        w("  decide +kernel")
    w("")
    if decl_parts and split:
        mark("Decls")
    dl = "declItemsL" if decl_syms else "declItems"
    if decl_pos:
        n_decl = int(head["nDecl"])
        w("/-- The position in `sigItems c` of each item of `declItems`, in its order. -/")
        w("def declPos : List Nat :=")
        w("  [" + wrap_nums([str(p) for p in head["declPos"]], 3) + "]")
        w("")
        w(f"theorem declPos_length : declPos.length = {n_decl} := rfl")
        w("")
        w(f"theorem decl_sizes : {dl}.length = {n_decl} := by decide +kernel")
        w("")
        w("/-- The item is the one of `sigItems c` at the position: one comparison. -/")
        w("noncomputable def inSigItemsAt (it : Item) (p : Nat) : Bool := ((sigItems c)[p]?).any (·.pat == it.pat)")
        w("")
        w("/-- An item with its position. -/")
        w("noncomputable def inSigItemsAtP (x : Item × Nat) : Bool := inSigItemsAt x.1 x.2")
        w("")
        w("theorem inSigItemsAt_sound {it : Item} {p : Nat} (h : inSigItemsAt it p = true) : inSigItems it = true := by")
        w("  obtain ⟨x, hx, he⟩ := (Option.any_eq_true _ _).mp h")
        w("  unfold inSigItems")
        w("  exact List.any_eq_true.mpr ⟨x, List.mem_of_getElem? hx, he⟩")
        w("")
        w("/-- `inSigItems` holds of each item where `inSigItemsAtP` holds of each item with its position. -/")
        w(pos_join("tieDeclPos_all", "Nat", "inSigItemsAtP", "inSigItems", "inSigItemsAt_sound"))
        w("")
        thms, body = by_ranges("declsE", f"{dl}.zip declPos", "inSigItemsAtP", decl_rs)
        body = "tieDeclPos_all (Nat.le_of_eq (decl_sizes.trans declPos_length.symm)) <|\n    " + body
    else:
        thms, body = by_ranges("declsE", dl, "inSigItems", decl_rs)
    w(thms)
    w("")
    if decl_syms:
        w("theorem decls_in_sig : declItems.all inSigItems = true := by")
        w("  rw [← declItemsL_eq]")
        w("  exact " + body.replace("\n    ", "\n      "))
    else:
        w("theorem decls_in_sig : declItems.all inSigItems = true :=")
        w("  " + body)
    w("")
    w("/-- **E for the declarations**: Γ entails the item of each declaration without sort parameters of")
    w("a symbol Γ has, for every H. -/")
    w("theorem decls_entailed (H : HookParams) : ∀ it ∈ declItems, Γ (cH H) ⊧ it.pat := by")
    w("  intro it hit M _ I hI")
    w("  have h1 : (sigItems c).any (·.pat == it.pat) = true := List.all_eq_true.mp decls_in_sig it hit")
    w("  obtain ⟨it', hit', he⟩ := List.any_eq_true.mp h1")
    w("  rw [← of_decide_eq_true he]")
    w("  exact sat_sigItem hI (by rw [sigItems_withHooks]; exact hit')")
    w("")
    if builtin_decls:
        w("/-- The symbol declarations of the text with a K builtin file's `Source`, without a `hook`")
        w("attribute and without sort parameters, that Γ has, by name. -/")
        w("def builtinDeclNames : List String :=")
        w("  [" + ",\n   ".join('"' + n + '"' for n in builtin_decls) + "]")
        w("")
        w("/-- Each names a symbol of Γ. -/")
        w("theorem builtinDeclNames_has : builtinDeclNames.all hasSym = true := by decide +kernel")
        w("")
        w("/-- **E for the symbol declarations named in `builtinDeclNames`**: Γ entails the G-arity item")
        w("of each such declaration without sort parameters, for every H. -/")
        w("theorem builtin_decls_entailed (H : HookParams) :")
        w("    ∀ sd ∈ kore.symbolDecls, sd.params = [] → sd.name ∈ builtinDeclNames → Γ (cH H) ⊧ (arityItem sd).pat :=")
        w("  fun sd hsd hp hn => decls_entailed H _ (List.mem_append_right _ (List.mem_map_of_mem")
        w("    (List.mem_filter.mpr ⟨hsd, by")
        w("      simp only [hp, List.isEmpty_nil, Bool.true_and]; exact List.all_eq_true.mp builtinDeclNames_has _ hn⟩)))")
        w("")
    # ---- consistency
    mark("Consistency")
    tp = "[]"
    if raw_hand:
        # what holds of `lawHooks c H` whatever the consistency section, which is by hand
        w(f"/-! ## `lawHooks c H`: the {ogs} laws and the library's sentences -/")
        w("")
        w(f"/-- **`lawHooks c H` satisfies the laws and gives each open generator a value at every argument list**, for every H. -/")
        w("theorem lawHooks_laws (H : HookParams) :")
        w("    OpenLaws (c.withHooks (lawHooks c H)) ∧ OpenTotal (c.withHooks (lawHooks c H)) :=")
        w("  ⟨openLaws_lawHooks c coreOK H, openTotal_lawHooks c coreOK H⟩")
        w("")
        w("/-- **`lawHooks c H` is admitted by the library's sentences wherever H is and gives `_RangeMap_`")
        w("no value**, for every H (`KCore.libAdmitted_lawHooks`). -/")
        w("theorem libAdmitted_lawHooks (H : HookParams) (ha : (c.withHooks H).libAdmitted)")
        w("    (hrm : ∀ vs, H.app rmConcat vs = none) : (c.withHooks (lawHooks c H)).libAdmitted :=")
        w("  KCore.libAdmitted_lawHooks c coreOK H ha hrm")
        w("")
        w("/-- **`lawHooks c HookParams.lib` satisfies the laws, the open generators' `functional` sentences")
        w("and the library's sentences together.** -/")
        w("theorem lawHooks_lib :")
        w("    OpenLaws (c.withHooks (lawHooks c HookParams.lib)) ∧ OpenTotal (c.withHooks (lawHooks c HookParams.lib)) ∧")
        w("    (c.withHooks (lawHooks c HookParams.lib)).libAdmitted :=")
        w("  ⟨(lawHooks_laws HookParams.lib).1, (lawHooks_laws HookParams.lib).2,")
        w("    libAdmitted_lawHooks HookParams.lib (libAdmitted_lib_of_coreOK coreOK) lib_app_rmConcat_none⟩")
        w("")
    if raw:
        w(f"/-! ## Consistency for every H satisfying the {ogs} laws -/")
    elif agree:
        w(f"/-! ## Consistency for every H: the agreement of {' and '.join(f'`{x}`' for x in ob['agree_names'])} -/")
    else:
        w("/-! ## Consistency for every H -/")
    w("")
    w(f"def callOrder : List Nat := {call_order}")
    w("")
    w("theorem term_named : c.rankObligations callOrder ++ c.decObligationsL = [] := by decide +kernel")
    tpo = "defn.totalParams" if tp_held else tp
    w(f"theorem total_named : c.totalObligationsRP callOrder {tpo} = [] := by decide +kernel")
    if not agree:
        w("theorem agree_named : c.agreeObligationsI = [] := by decide +kernel")
    w("theorem match_named : c.matchObligationsL = ([] : List (Nat × Nat)) := by decide +kernel")
    w("")
    of_nil = ["    (by rw [Semantics.rankObligations_withHooks, Semantics.decObligationsL_withHooks]; exact term_named)",
              "    ((Semantics.totalObligationsRP_withHooks _ H _ _).trans total_named)",
              "    ((Det.Semantics.agreeObligationsI_withHooks _ H).trans agree_named)",
              "    ((Det.Semantics.matchObligationsL_withHooks _ H).trans match_named)"]
    if raw:
        w(f"/-- No function's fact is named: under every interpretation that satisfies the {ogs}")
        w("laws, `FnFacts` holds. -/")
        w("theorem facts (H : HookParams) (hop : OpenLaws (cH H)) : FnFacts (cH H) callOrder [] :=")
        w("  FnFacts.of_nil_laws")
        w("\n".join(of_nil) + " hop")
        w("")
        w(f"/-- **{'`Γc`' if confined else 'Γ'} with the step's closure has a model, for every H that satisfies the {ogs} laws**")
        w("(`OpenLaws`). -/")
        w("theorem consistent (H : HookParams) (hop : OpenLaws (cH H)) : Consistent (cH H) :=")
        w("  consistent_of_fnFacts (coreOKH H) (Semantics.rightHeld_withHooks_of_valued (by decide +kernel) H) (facts H hop)")
        w("")
        vals = " and ".join(f"`{r}` a value at every {'pair' if len(k['args']) == 2 else 'list'} of "
                            f"{k['sort'] if len(set(k['args'])) == 1 and k['args'][0] == k['res'] else 'argument'} values"
                            for k, r, _ in rawd)
        w(f"/-- **`lawHooks c H` satisfies the laws and gives {vals}**,")
        w(f"for every H; so {'`Γc`' if confined else 'Γ'} with the step's closure has a model there. -/")
        w("theorem lawHooks_laws (H : HookParams) :")
        w("    OpenLaws (c.withHooks (lawHooks c H)) ∧ OpenTotal (c.withHooks (lawHooks c H)) :=")
        w("  ⟨openLaws_lawHooks c coreOK H, openTotal_lawHooks c coreOK H⟩")
        w("")
        w("theorem consistent_lawHooks (H : HookParams) : Consistent (c.withHooks (lawHooks c H)) :=")
        w("  consistent (lawHooks c H) (lawHooks_laws H).1")
        w("")
        w("/-- **`lawHooks c H` is admitted by the library's sentences wherever H is and gives `_RangeMap_`")
        w("no value**, for every H (`KCore.libAdmitted_lawHooks`). -/")
        w("theorem libAdmitted_lawHooks (H : HookParams) (ha : (c.withHooks H).libAdmitted)")
        w("    (hrm : ∀ vs, H.app rmConcat vs = none) : (c.withHooks (lawHooks c H)).libAdmitted :=")
        w("  KCore.libAdmitted_lawHooks c coreOK H ha hrm")
        w("")
        w("/-- **`lawHooks c HookParams.lib` satisfies the laws, the open generators' `functional` sentences")
        w("and the library's sentences together.** -/")
        w("theorem lawHooks_lib :")
        w("    OpenLaws (c.withHooks (lawHooks c HookParams.lib)) ∧ OpenTotal (c.withHooks (lawHooks c HookParams.lib)) ∧")
        w("    (c.withHooks (lawHooks c HookParams.lib)).libAdmitted :=")
        w("  ⟨(lawHooks_laws HookParams.lib).1, (lawHooks_laws HookParams.lib).2,")
        w("    libAdmitted_lawHooks HookParams.lib (libAdmitted_lib_of_coreOK coreOK) lib_app_rmConcat_none⟩")
        w("")
        if no_law and len(raw) == 1:
            w(f"/-- **{rnames} has no law: `OpenLaws` holds under every interpretation.** -/")
            w("theorem openLaws_any (H : HookParams) : OpenLaws (cH H) := fun k hk hr => by")
            w("  have hk' : k ∈ c.params.filter (·.raw) := List.mem_filter.mpr ⟨hk, hr⟩")
            w("  have hm := List.mem_map_of_mem (f := fun k : ParamSig => (k.sig.name, k.sig.args, k.sig.result, k.assoc, k.idem)) hk'")
            w("  rw [params_raw, List.mem_singleton] at hm")
            w("  simp only [Prod.mk.injEq] at hm")
            w("  exact ⟨fun h => (by rw [hm.2.2.2.1] at h; cases h), fun h => (by rw [hm.2.2.2.2] at h; cases h)⟩")
            w("")
            w(f"/-- **{'`Γc`' if confined else 'Γ'} with the step's closure has a model, for every H.** -/")
            w("theorem consistent_any (H : HookParams) : Consistent (cH H) := consistent H (openLaws_any H)")
            w("")
    elif agree:
        al = "[" + ", ".join(map(str, agree)) + "]"
        w("/-- The functions whose agreement no decider confirms, the same under every H. -/")
        w(f"theorem agree_named : c.agreeObligationsI = {al} := by decide +kernel")
        w(f"theorem agree_namedH (H : HookParams) : (cH H).agreeObligationsI = {al} :=")
        w("  (Det.Semantics.agreeObligationsI_withHooks _ H).trans agree_named")
        w("")
        w("/-- **The owed fact**: under H, the clauses of each function `agree_named` names agree")
        w("(`ClausesAgree`). -/")
        w("def AgreeOwed (H : HookParams) : Prop :=")
        w("  ∀ g ∈ (cH H).agreeObligationsI, ∀ fn, (cH H).lookupFn g = some fn → ClausesAgree (cH H) fn")
        w("")
        w("/-- **The facts the package names hold under every H where the agreement holds** (`FnFacts` at")
        w("the package's `callOrder`). -/")
        w("theorem facts (H : HookParams) (hag : AgreeOwed H) : FnFacts (cH H) callOrder [] :=")
        w("  ⟨fun g hg => by")
        w("    rw [Semantics.rankObligations_withHooks, Semantics.decObligationsL_withHooks, term_named] at hg")
        w("    exact absurd hg List.not_mem_nil,")
        w("   fun g hg => by")
        w("    rw [Semantics.totalObligationsRP_withHooks _ H _ _, total_named] at hg")
        w("    exact absurd hg List.not_mem_nil,")
        w("   hag,")
        w("   fun p hp => by")
        w("    rw [Det.Semantics.matchObligationsL_withHooks _ H, match_named] at hp")
        w("    exact absurd hp List.not_mem_nil,")
        w("   openLaws_of_plain fun k hk => by")
        w("    simpa using List.all_eq_true.mp (by decide +kernel : c.params.all (fun k => !k.raw) = true) k hk⟩")
        w("")
        w(f"/-- **{'`Γc`' if confined else 'Γ'} with the step's closure has a model, for every H where the agreement holds.** -/")
        w("theorem consistent (H : HookParams) (hag : AgreeOwed H) : Consistent (cH H) :=")
        w("  consistent_of_fnFacts (coreOKH H) (Semantics.rightHeld_withHooks_of_valued (by decide +kernel) H) (facts H hag)")
        w("")
    else:
        if facts_kind == "FnFacts":
            w("theorem owed_rules : c.owedRules = ([] : List Nat) := by decide +kernel")
            w("theorem owed_clauses : c.owedClauses = [] := by decide +kernel")
            w("")
            w("/-- No rule's or clause's condition is owed, under every H: `OpenDecided`. -/")
            w("theorem openDecidedH (H : HookParams) : OpenDecided (cH H) :=")
            w("  ⟨openRules_of_owed (by rw [Semantics.owedRules_withHooks, owed_rules]; intro i hi; cases hi),")
            w("   openClauses_of_owed (by rw [Semantics.owedClauses_withHooks, owed_clauses]; intro p hp; cases hp)⟩")
            w("")
            w(f"theorem obl_nil (H : HookParams) : FnObligations (cH H) callOrder {tpo} :=")
            w("  (FnFacts.of_nil")
            w("\n".join(of_nil))
            w("    (show c.params.all (fun k => !k.raw) = true by decide +kernel)).obligations (openDecidedH H)")
        else:
            w(f"theorem obl_nil (H : HookParams) : FnObligations (cH H) callOrder {tpo} :=")
            w("  FnObligations.of_nil")
            w("\n".join(of_nil))
        w("")
        if tp_held:
            w("theorem fnHypH (H : HookParams) (hH : ParamsTotal c defn.totalParams H) : FnHyp (cH H) :=")
            w("  fnHyp_withHooks coreOK (Semantics.rightHeld_of_valued (by decide +kernel)) H hH (obl_nil H)")
            w("")
            w(f"/-- **{'`Γc`' if confined else 'Γ'} with the step's closure has a model, for every H total on the parameters the")
            w("text declares total** (`ParamsTotal`). -/")
            w("theorem consistent (H : HookParams) (hH : ParamsTotal c defn.totalParams H) : Consistent (cH H) :=")
            w("  consistent_of_fnHyp _ (coreOKH H) (fnHypH H hH)")
            w("")
            w("/-- A value of the result sort of the parameters the text declares total, exhibited by the")
            w("search over the definition's data (`Parse.exhibit?`). -/")
            w("noncomputable def totalWitnessV : GroundTerm :=")
            w("  ((c.params.find? fun k => defn.totalParams.contains k.sig.name).bind fun k =>")
            w("    Parse.exhibit? c k.sig.result).getD default")
            w("")
            w("/-- **The hypothesis is met**: the interpretation answering `totalWitnessV` everywhere is total on")
            w("the parameters the text declares total. -/")
            w("theorem paramsTotal_witness : ParamsTotal c defn.totalParams (ParamSchema.constH totalWitnessV) :=")
            w("  ParamSchema.paramsTotal_constH (by decide +kernel)")
            w("")
            w("theorem consistent_witness : Consistent (cH (ParamSchema.constH totalWitnessV)) :=")
            w("  consistent _ paramsTotal_witness")
            w("")
        else:
            w("theorem fnHypH (H : HookParams) : FnHyp (cH H) := fnHyp_withHooks coreOK (Semantics.rightHeld_of_valued (by decide +kernel)) H")
            w("  ParamsTotal.nil (obl_nil H)")
            w("")
            w(f"/-- **{'`Γc`' if confined else 'Γ'} with the step's closure has a model, for every H.** -/")
            w("theorem consistent (H : HookParams) : Consistent (cH H) := consistent_of_fnHyp _ (coreOKH H) (fnHypH H)")
            w("")
    if fnfun_gen:
        w(fnfun_section_fnhyp(fnfun_idx, fnfun_user) if fnfun_fh else fnfun_section(fnfun_idx, fnfun_chunk))
    mark("Fns")
    if fn_align:
        w(alpha_block())
    w("/-! ## Γ under every interpretation reads the same equations and rules -/")
    w("")
    w("kernel_rfl fnItems_withHooks : ∀ (c : Semantics) (H : HookParams), fnItems (c.withHooks H) = fnItems c")
    w("kernel_rfl ruleItems_withHooks : ∀ (c : Semantics) (H : HookParams), ruleItems (c.withHooks H) = ruleItems c")
    w("")
    w("theorem mem_Γ_fns {c : Semantics} {φ : P} (h : ΓFns c φ) : Γ c φ := Or.inl (Or.inl (Or.inr h))")
    w("")
    if fn_align:
        w(fn_align_section(fn_text, fn_nonlit))
    if fn_full:
        w(f"/-! ## Function equations ({len(fn_user)} sentences"
          + (f", and {numword(len(fn_pre))} of the prelude" if fn_pre else "") + ") -/")
        w("")
        w("/-- The axioms of Γ's equations, in `fnItems`'s order. -/")
        w("noncomputable def fnAxioms (c : Semantics) : List Kore.Axiom :=")
        w("  c.allFns.flatMap fun f => (fnEquationsK c f).filterMap fun")
        w("    | .axiom a => some a")
        w("    | _ => none")
        w("")
        w('theorem fnItems_eq : fnItems c = (fnAxioms c).map fun a => trAxiom [] [] ⟨0, "kernel", a⟩ := by kernel_rfl')
        w("")
        w(f"/-- The text sentences of Γ's {len(fn_text)} equations, in `fnItems`'s order. -/")
        w("noncomputable def fnText : List AxiomDecl :=")
        w("  " + ax_list(fn_text, pre={i: pre_mods[m] for i, m in fn_pre.items()}))
        w("")
        # the heartbeats of each block's decision count in the theorem's budget: each of the K + 1
        # decisions gets the budget of the single one
        w(f"set_option maxHeartbeats {1000000 * (nfn // fn_blocks + 1) if fn_blocks else 1000000} in")
        if fn_blocks:
            w("/-- **Γ's equations are the text's sentences' translations, pattern for pattern** (a kernel")
            w(f"decision per block of {fn_blocks} equations, each with the budget of the single one). -/")
        else:
            w("/-- **Γ's equations are the text's sentences' translations, pattern for pattern** (one kernel")
            w("decision). -/")
        w("theorem fn_shape : (fnItems c).map (·.pat) = fnText.map (trS · |>.pat) := by")
        w("  rw [fnItems_eq, List.map_map]")
        w(f"  exact (by decide_map_blocks {fn_blocks} {nfn // fn_blocks} :" if fn_blocks else "  exact (by decide +kernel :")
        w('    ((fnAxioms c).map fun a => (trAxiom [] [] ⟨0, "kernel", a⟩).pat) = fnText.map (trS · |>.pat))')
        w("")
        if fn_pre:
            for m, pn in pre_mods.items():
                w(f"/-- The axioms of the prelude module {m}, in text order. -/")
                w(f'theorem {pn[:1].lower() + pn[1:]}_eq : kore.axiomDecls.filter (·.module == "{m}") = {pn}.all := by kernel_rfl')
                w("")
            w("/-- **`fnText`'s user-module sentences are the account's function-equation class**: the same")
            w("indices, each once; its other sentences are the prelude's, which no user sentence is. -/")
            w("theorem fns_account :")
            w(f'    (classOf "function equation").isPerm ((fnText.filter (·.module == "{um}")).map (·.index)) = true ∧')
            w(f'    (fnText.filter (·.module != "{um}")).map (fun ad => (ad.index, ad.module)) =')
            w("      [" + ", ".join(f'({i}, "{fn_pre[i]}")' for i in fn_text if i in fn_pre) + "] := by decide +kernel")
        else:
            w("/-- **`fnText` is the account's function-equation class**: the same indices, each once. -/")
            w('theorem fns_account : (classOf "function equation").isPerm (fnText.map (·.index)) = true := by decide +kernel')
        w("")
        w("/-- **E for the equations**: Γ entails each, for every H. -/")
        w("theorem fns_entailed (H : HookParams) : ∀ ad ∈ fnText, Γ (cH H) ⊧ (trS ad).pat := by")
        w("  intro ad had M _ I hI")
        w("  have hmem : (trS ad).pat ∈ (fnItems c).map (·.pat) := by")
        w("    rw [fn_shape]; exact List.mem_map.mpr ⟨ad, had, rfl⟩")
        w("  obtain ⟨it, hit, he⟩ := List.mem_map.mp hmem")
        w("  exact hI _ (mem_Γ_fns (Or.inl ⟨it, by rw [fnItems_withHooks]; exact hit, he⟩))")
        w("")
        w("/-- **The converse for `fnItems`**: the j-th item is a consequence of `fnText[j]`. -/")
        w("theorem fns_from_text (H : HookParams) :")
        w("    ∀ (j : Nat) (it : Item), (fnItems (cH H))[j]? = some it →")
        w("      ∃ ad, fnText[j]? = some ad ∧ (itemsPremises [trS ad] ⊧ it.pat) := by")
        w("  intro j it hj")
        w("  rw [fnItems_withHooks] at hj")
        w("  have h1 : ((fnItems c).map (·.pat))[j]? = some it.pat := by rw [List.getElem?_map, hj]; rfl")
        w("  rw [fn_shape, List.getElem?_map] at h1")
        w("  cases hf : fnText[j]? with")
        w("  | none => rw [hf] at h1; cases h1")
        w("  | some ad =>")
        w("    rw [hf] at h1")
        w("    refine ⟨ad, rfl, fun {M} _ {I} hI => ?_⟩")
        w("    have he : (trS ad).pat = it.pat := Option.some.inj h1")
        w("    exact hI _ (Or.inl ⟨trS ad, List.mem_singleton_self _, he⟩)")
        w("")
        w("/-- The priority each function sentence's attributes state is the priority of the clause whose")
        w("item is the sentence's translation, item by item in `fnItems`'s order. -/")
        w("theorem fn_prios : fnText.map (fun ad => AttrsAgree.prioOf ad.ax.attributes) =")
        w("    c.allFns.flatMap (fun f => f.clauses.map (·.prio)) := by decide +kernel")
        w("")
    mark("Rules")
    if rules_full and nrules:
        w(ens_section("/-! ## The rule (sentence 155): W1 -/", "noncomputable def r0 : Rule").replace(
            "/-! ## The rule (sentence 155): W1 -/", f"/-! ## The rules ({nrules} sentences): W1 -/"))
        for j, i in rule_map:
            w(f"noncomputable def r{j} : Rule := c.rules[{j}]'(by decide +kernel)")
        w("")
        w("theorem ruleItems_eq : ruleItems c = [" + ",\n    ".join(
            f"trAxiom [] [] (kAx (prioRuleK c r{j}))" for j, _ in rule_map) + "] := by kernel_rfl")
        w("")
        w("/-- The text sentences of Γ's rules, in `ruleItems`'s order. -/")
        w("noncomputable def ruleText : List AxiomDecl :=")
        w("  " + ax_list(rule_text))
        w("")
        w("/-- **`ruleText` is the account's rewrite-rule class**: the same indices, each once. -/")
        w('theorem rules_account : (classOf "rewrite rule").isPerm (ruleText.map (·.index)) = true := by decide +kernel')
        w("")
        if comp_map:
            w(RULE_COMP_SECTION)
            w("/-- The priority each rule sentence's attributes state is its rule's priority, in `ruleItems`'")
            w("order: the competitors of a rule (the rules of a smaller priority, whose `applies` Γ's item")
            w("negates) are the rules whose sentences state a smaller priority. -/")
            w("theorem rule_prios : ruleText.map (fun ad => AttrsAgree.prioOf ad.ax.attributes) = c.rules.map (·.prio) := by")
            w("  decide +kernel")
            w("")
        comp_js = {j for j, _ in comp_map}
        for j, i in rule_map:
            if j in comp_js:
                w(f"theorem rule{j}_parts : (ruleCompParts (prioRuleK c r{j})).isSome = true := by decide +kernel")
                w(f"/-- Γ's item of rule {j} without its premises `¬ ⋁ competitors` and `⌈rhs ∧ ens⌉` is the text's")
                w(f"sentence {i}. -/")
                w(f"theorem rule{j}_text : (trS U.ax{i}).pat = minusComp (prioRuleK c r{j}) := by decide +kernel")
                w(f"/-- **W1 for rule {j}**: Γ's item is a consequence of sentence {i}. -/")
                w(f"theorem rule{j}_from_text : itemsPremises [trS U.ax{i}] ⊧ (trAxiom [] [] (kAx (prioRuleK c r{j}))).pat := by")
                w("  intro M _ I hI")
                w("  have hD : DefOK I := defOK_of fun x => hI _ (Or.inr ⟨x, rfl⟩)")
                w(f"  refine item_of_minusComp hD ?_")
                w(f"  rw [← rule{j}_text]")
                w(f"  exact hI _ (Or.inl ⟨trS U.ax{i}, List.mem_singleton_self _, rfl⟩)")
                w("")
                continue
            w(f"theorem rule{j}_parts : (ruleParts (prioRuleK c r{j})).isSome = true := by decide +kernel")
            w(f"theorem rule{j}_table : tableOf [] (prioRuleK c r{j}) = tableOf [] (dropThird (prioRuleK c r{j})) := by decide +kernel")
            w(f"theorem rule{j}_free : (freeOf [] (prioRuleK c r{j})).eraseDups = (freeOf [] (dropThird (prioRuleK c r{j}))).eraseDups := by")
            w("  decide +kernel")
            w(f"/-- Γ's item of rule {j} without its premise `⌈rhs ∧ ens⌉` is the text's sentence {i}. -/")
            w(f"theorem rule{j}_text : (trS U.ax{i}).pat = (trAxiom [] [] (kAx (dropThird (prioRuleK c r{j})))).pat := by decide +kernel")
            w(f"/-- **W1 for rule {j}**: Γ's item is a consequence of sentence {i}. -/")
            w(f"theorem rule{j}_from_text : itemsPremises [trS U.ax{i}] ⊧ (trAxiom [] [] (kAx (prioRuleK c r{j}))).pat := by")
            w("  intro M _ I hI")
            w("  have hD : DefOK I := defOK_of fun x => hI _ (Or.inr ⟨x, rfl⟩)")
            w(f"  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp rule{j}_parts")
            w("  obtain ⟨C, l, t, x, r⟩ := q")
            w(f"  refine rewrite_weaken hD hq rule{j}_table rule{j}_free ?_")
            w(f"  rw [← rule{j}_text]")
            w(f"  exact hI _ (Or.inl ⟨trS U.ax{i}, List.mem_singleton_self _, rfl⟩)")
            w("")
        w("set_option maxHeartbeats 4000000 in")
        w("/-- **W1 for the rules, and the converse for `ruleItems`**: each of Γ's rule items is a")
        w("consequence of a text sentence of `ruleText`, for every H. -/")
        w("theorem rule_from_text (H : HookParams) : ∀ it ∈ ruleItems (cH H), ∃ ad ∈ ruleText, itemsPremises [trS ad] ⊧ it.pat := by")
        w("  intro it hit")
        w("  rw [ruleItems_withHooks, ruleItems_eq] at hit")
        w("  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit")
        w("  rcases hit with " + " | ".join(["rfl"] * nrules))
        for k, (j, i) in enumerate(rule_map):
            mem = "List.mem_cons_self"
            for _ in range(k):
                mem = f"List.mem_cons_of_mem _ ({mem})"
            w(f"  · exact ⟨U.ax{i}, {mem}, rule{j}_from_text⟩")
        w("")
    # ---- no junk
    mark("NoJunk")
    w("/-! ## No junk -/")
    w("")
    if nj_triv:
        w("/-- `\\or{S}(\\top{S}(), \\bottom{S}())` as an axiom: `⊤ ⇒ (⊤_S ∨ ⊥_S ≡ ⟦S⟧)`. -/")
        w("def orTopBot (S : P) : P := conjList [] ⇒ (sOr S (sTop S) (sBot S) ≡ inhOf S)")
        w("")
        w("theorem orTopBot_valid {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I) {S : P}")
        w("    (hS : S.isFreeEvar topVar = false) : I ⊧ᴵ orTopBot S := by")
        w("  intro e m")
        w("  unfold orTopBot")
        w("  rw [interpret_impl]")
        w("  intro _")
        w("  rw [interp_equal hD]")
        w("  intro a")
        w("  rw [interp_sOr, interp_sTop hD hS]")
        w("  exact ⟨fun h => h.1, fun h => ⟨h, Or.inl h⟩⟩")
        w("")
        for i, s in nj_triv:
            w(f'theorem nj{i} : (trS U.ax{i}).pat = orTopBot (sym (.sort "{s}")) := by decide +kernel')
        w("")
        w("/-- **E for the no-junk sentences of the sorts without generators**: logical truths, entailed by")
        w("Γ for every H. -/")
        w("theorem nojunk_trivial_entailed (H : HookParams) :")
        w(f"    ∀ ad ∈ {ax_list([i for i, _ in nj_triv], 6)}, Γ (cH H) ⊧ (trS ad).pat := by")
        w("  intro ad had M _ I hI")
        w("  have hD := defOK hI")
        w("  simp only [List.mem_cons, List.not_mem_nil, or_false] at had")
        w("  rcases had with " + " | ".join(["rfl"] * len(nj_triv)))
        for i, _ in nj_triv:
            w(f"  · rw [nj{i}]; exact orTopBot_valid hD rfl")
        w("")
    nj_big = [i for i, e in nj_sorts if nojunk_blocks and e["ngens"] > nojunk_blocks]
    if (nojunk_eq and nj_items) or (nojunk_blocks and nj_kitem) or nj_big:
        w(NJ_ALIAS.replace("@ALIASES@", ", ".join(lean_str(a) for a in head["aliases"])))
    if (nojunk_blocks and nj_kitem) or nj_big:
        w(NJ_TR)
    if nj_items and nojunk_eq:
        miss = [i for i in nj_items if not head["njEq"].get(i)]
        if miss:
            raise Refused(f"{name}: --nojunk-eq: the no-junk sentences {miss} are constructor items of Γ but the probe "
                          f"finds no sort whose item over `Semantics.gens` they are")
        w("/-- The no-junk sentences that are Γ's constructor items, each with the sort whose no-junk item")
        w("over `Semantics.gens` it is. -/")
        w("noncomputable def njEq : List (AxiomDecl × Srt) :=")
        w("  [" + wrap_nums([f"(U.ax{i}, {head['njEq'][i][0][0]})" for i in nj_items], 3) + "]")
        w("")
        w("/-- The sentence `p.1` translates (with the alias names written out) to the no-junk item of the sort")
        w("`p.2` over `Semantics.gens`, and `p.2` is a constructor sort with generators. -/")
        w("noncomputable def njEqB (p : AxiomDecl × Srt) : Bool :=")
        w("  decide ((trAxiom kore.symbolDecls aliasLit p.1).pat =")
        w("      (KoreAML.Cons.noJunkItem (c.sortName p.2) ((c.gens p.2).map (Gen.toK c))).pat) &&")
        w("    decide (p.2 ∈ consSorts c) && !(c.gens p.2).isEmpty")
        w("")
        if chunk and len(nj_items) > chunk:
            thms, body = by_ranges("njEqE", "njEq", "njEqB", ranges(len(nj_items), 0, chunk), "tieAll", True)
            w(thms)
            w("theorem njEq_all : njEq.all njEqB = true :=")
            w("  " + body)
        else:
            w("theorem njEq_all : njEq.all njEqB = true := by decide +kernel")
        w("")
        w("/-- A sentence `njEqB` holds of is Γ's no-junk item of its sort, an item of `consItemsK c`")
        w("(`tnjItem_any_of_eq`). -/")
        w("theorem njEq_any {l : List (AxiomDecl × Srt)} (h : l.all njEqB = true) :")
        w("    ∀ ad ∈ l.map (·.1), (consItemsK c).any (·.pat == (trS ad).pat) = true := by")
        w("  intro ad had")
        w("  obtain ⟨⟨ad', N⟩, hm, rfl⟩ := List.mem_map.mp had")
        w("  have hb := List.all_eq_true.mp h _ hm")
        w("  simp only [njEqB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hb")
        w("  obtain ⟨⟨he, hN⟩, hg⟩ := hb")
        w("  rw [← aliasLit_eq] at he")
        w("  exact tnjItem_any_of_eq hN hg he")
        w("")
        w("/-- **No junk of the sorts with generators**: the translation of each sentence is the pattern of")
        w("one of Γ's constructor items, its sort's no-junk item (`njEq_any`). -/")
        w(f"theorem nojunk_items : ∀ ad ∈ {ax_list(nj_items, 6)},")
        w("    (consItemsK c).any (·.pat == (trS ad).pat) = true :=")
        w("  njEq_any njEq_all")
        w("")
    elif nj_items:
        w("set_option maxHeartbeats 1000000 in")
        w("/-- **No junk of the sorts with generators**: the translation of each sentence is the pattern of")
        w("one of Γ's constructor items. -/")
        w(f"theorem nojunk_items : ∀ ad ∈ {ax_list(nj_items, 6)},")
        w("    (consItemsK c).any (·.pat == (trS ad).pat) = true := by decide +kernel")
        w("")
    if nj_items:
        w("kernel_rfl consItemsK_withHooks : ∀ (c : Semantics) (H : HookParams), consItemsK (c.withHooks H) = consItemsK c")
        w("")
        w("/-- **E for those**: Γ entails each, for every H. -/")
        w(f"theorem nojunk_items_entailed (H : HookParams) : ∀ ad ∈ {ax_list(nj_items, 6)},")
        w("    Γ (cH H) ⊧ (trS ad).pat := by")
        w("  intro ad had M _ I hI")
        w("  obtain ⟨it, hit, he⟩ := List.any_eq_true.mp (nojunk_items ad had)")
        w("  rw [← of_decide_eq_true he]")
        w("  exact sat_cons hI (Or.inl ⟨it, by rw [consItemsK_withHooks]; exact hit, rfl⟩)")
        w("")
    for i in nj_kitem:
        w("/-- KItem's no-junk sentence is the item over KItem's generators in the text's order, the same")
        w("generators as `Semantics.gens` lists, in another order. -/")
        gk = "((gensInOrder c defn.pres Srt.kitem).map (Gen.toK c))"
        if nojunk_blocks:
            tabs = (head["tabT"].get(i), head["tabI"])
            if not tabs[0] or not tabs[1] or not head["kGens"] or \
                    any(k[2] == "?" for k in tabs[0] + tabs[1] if k[0] != "S"):
                raise Refused(f"{name}: --nojunk-blocks: the probe gives no table of KItem's no-junk sentence "
                              f"{i} or of its item, or a variable of a sort that is no sort constructor "
                              f"without arguments")
            kn = lean_str(head["kitemName"])
            w(f"theorem nojunk_kitem_name : c.sortName Srt.kitem = {kn} := by decide +kernel")
            w("")
            w("/-- KItem's generators in the text's order (`gensInOrder`), written out. -/")
            w("def nojunk_kitem_gens : List KoreAML.Gen :=")
            w("  [" + wrap_nums([gen_lit(g) for g in head["kGens"]], 3) + "]")
            w(f"theorem nojunk_kitem_gens_eq : {gk} = nojunk_kitem_gens := by decide +kernel")
            w("")
            thms, proof = nj_blocks("nojunk_kitem", i, kn, "nojunk_kitem_gens", len(head["kGens"]) + 1,
                                    nojunk_blocks, tabs)
            w(thms)
        w(f"theorem nojunk_kitem_order : (trS U.ax{i}).pat =")
        w(f"    (KoreAML.Cons.noJunkItem (c.sortName Srt.kitem) {gk}).pat := by")
        if nojunk_blocks:
            w("  rw [nojunk_kitem_name, nojunk_kitem_gens_eq]")
            w(proof)
        else:
            w("  decide +kernel")
        w("theorem nojunk_kitem_members :")
        w("    ((gensInOrder c defn.pres Srt.kitem).map (Gen.toK c)).isPerm ((c.gens Srt.kitem).map (Gen.toK c)) = true := by")
        w("  decide +kernel")
        w("")
        w(f"/-- **E for KItem's no junk ({i})**, for every H (`noJunkItem_of_subset`). -/")
        w(f"theorem nojunk_kitem_entailed (H : HookParams) : Γ (cH H) ⊧ (trS U.ax{i}).pat := by")
        w("  intro M _ I hI")
        w("  rw [nojunk_kitem_order]")
        w("  refine noJunkItem_of_subset (defOK hI) (gs := (c.gens Srt.kitem).map (Gen.toK c))")
        w("    (fun g hg => (List.isPerm_iff.mp nojunk_kitem_members).mem_iff.mpr hg) ?_")
        w("  exact sat_cons hI (Or.inl ⟨_, noJunkItem_mem (c := cH H) (N := Srt.kitem)")
        w("    (show Srt.kitem ∈ consSorts c by decide +kernel) (show (c.gens Srt.kitem).isEmpty = false by decide +kernel), rfl⟩)")
        w("")
    nj_names = []
    for i, e in nj_sorts:
        sec, nn = nojunk_sort_section(i, e, sn, rawd, e["srt"] in nj_sort_new, nojunk_blocks if i in nj_big else 0)
        w(sec)
        nj_names += nn
    # ---- cons
    mark("Cons")
    if cons_text:
        w("/-! ## The constructor sentences: functional, subsort, injectivity, distinctness -/")
        w("")
        dec = "tchConsB" if cons_head else "tieConsB"
        w(f"/-- The constructor sentences `{dec}` decides, in text order. -/")
        w("noncomputable def consText : List AxiomDecl :=")
        w("  " + ax_list(cons_text))
        w("")
        checked = "cons_checked_hd" if cons_head else "cons_checked"
        if chunk and len(cons_text) > chunk:
            thms, body = by_ranges("consE", "consText", f"(fun ad => {dec} c ad.ax)", ranges(len(cons_text), 0, chunk), "tieAll", True)
            w(thms)
            w(f"theorem {checked} : consText.all (fun ad => {dec} c ad.ax) = true :=")
            w("  " + body)
        else:
            w(f"theorem {checked} : consText.all (fun ad => {dec} c ad.ax) = true := by decide +kernel")
        if cons_head:
            w("")
            w("theorem cons_checked : consText.all (fun ad => tieConsB c ad.ax) = true := tchConsB_all cons_checked_hd")
        w("")
        if chunk and len(cons_text) > chunk:
            pr = "(fun ad => decide ((trS ad).pat = (trAxiom [] [] ad).pat))"
            thms, body = by_ranges("consT", "consText", pr, ranges(len(cons_text), 0, chunk), "tieAll", True)
            w(thms)
            w(f"theorem cons_trS : consText.all {pr} = true :=")
            w("  " + body)
        else:
            w("theorem cons_trS : consText.all (fun ad => decide ((trS ad).pat = (trAxiom [] [] ad).pat)) = true := by")
            w("  decide +kernel")
        w("")
        w("/-- **E for the constructor sentences**: Γ entails each, for every H. -/")
        w("theorem cons_entailed (H : HookParams) : ∀ ad ∈ consText, Γ (cH H) ⊧ (trS ad).pat := by")
        w("  intro ad had M _ I hI")
        w("  rw [of_decide_eq_true (List.all_eq_true.mp cons_trS ad had)]")
        w("  haveI : OvlOK (cH H) := ovlOK_of_core (coreOKH H)")
        w("  exact tieCons_entailed (c := cH H) (a := ad.ax)")
        w("    ((tieConsB_withHooks c H ad.ax).trans (List.all_eq_true.mp cons_checked ad had)) ad.index ad.module hI")
        w("")
    # ---- idem
    mark("Rest")
    if ovl_eq:
        w(ovl_eq_section(ovl_eq))
    if ovl_nc:
        w(ovl_nc_section(ovl_nc))
    if tok_omit:
        w(tok_omit_section(tok_omit[0], tok_sorts))
    if ovl_fn:
        w(ovl_fn_section(ovl_fn, ovl_fn_rows, ovl_fn_gens))
        w(HAND_SECTIONS["ovlfn"] + " (by hand) -/")
        w("")
        if ovl_fn_hand["refuted"]:
            w(ovl_fn_refuted_section())
    if idem is not None:
        sec = ens_section("/-! ## Set idempotence (61): refuted -/", "/-! ## Consistency for every H -/",
                          IDEM_DROP).replace("@I@", str(idem))
        if raw:
            for a, b in IDEM_RAW:
                if a not in sec:
                    raise Refused(f"test/TieEns.lean has changed: no {a[:60]!r} in its idempotence section")
                sec = sec.replace(a, b)
        w(sec)
    if own_idem:
        w(own_idem_section(own_idem))
    if lib166 is not None:
        w(ens_section("/-! ## Library sample: sentence 166", "/-! ## Symbols the text's sentences apply").replace("@I@", str(lib166)))
        w(ens_section("theorem shapesOK_c", "/-- The symbols the rule's sentence applies. -/").replace("@I@", str(lib166)))
    if law_idx:
        w(law_section(law_idx))
    if open_law:
        w(openlaw_section(open_law, rnames, need_rfl=not nj_items, law_of=open_law_of, one_gen=len(raw) == 1))
    if open_fun:
        w(open_functional_section(open_fun, rnames))
    if param_fun:
        w(param_functional_section(param_fun, total_names, len(idx), chunk, sq_pairs, sq_wit, tp_held))
    if param_lem:
        w(param_lemma_section(param_lem, reads_h))
    if user_lem or user_lem_v:
        w(user_lemma_section(user_lem, user_lem_v))
    if fn_pair:
        mark("Fns")
        wi = pair_text[pair_w]
        w(pair_section(pair_w, wi, sents[wi]["prio"], "non-executable{}()" in raws.get(wi, ""),
                       len(by_class["function equation"])))
        mark("Rest")
    if fn_pairs:
        mark("Fns")
        w(pairs_section([(j, pair_text[j], sents[pair_text[j]]["prio"]) for j in pair_ws],
                        [(j, pair_text[j]) for j in pair_ac], len(by_class["function equation"]),
                        len(by_class["priority equation"])))
        mark("Rest")
    if fn_rds:
        mark("Fns")
        w(readings_section([(j, pair_text[j], sents[pair_text[j]]["prio"]) for j in pair_ws],
                           [(j, pair_text[j]) for j in pair_ac], [(j, pair_text[j]) for j in pair_rd],
                           [(j, pair_text[j]) for j in pair_un], len(by_class["function equation"]),
                           len(by_class["priority equation"]), pair_cut_l, confined,
                           [(j, pair_text[j]) for j in pair_ens], [(j, pair_text[j]) for j in pair_sv],
                           pair_sp, fn_pins, pin_other, prios_out["split"] if prios_out else [], pair_om,
                           [(j, pair_text[j], head["fnEx"][j]) for j in pair_ex], runs_hand))
        mark("Rest")
    if gamma:
        w(GAMMA_ALIGN if fn_align else GAMMA_RULES if nrules else GAMMA)
    cnames = []
    if confined:
        sec, cnames = gamma_c_section(gamma, fn_align, nrules, fn_any, nj_triv, nj_items, nj_kitem, cons_text, idem,
                                      own_idem, ovl_eq, ovl_nc, tok_omit, tok_sorts, ovl_fn, ovl_fn_rows)
        w(sec)
    if runs_hand:
        # in place of the first, the hand section
        w(HAND_SECTIONS["runs"] + " (by hand) -/")
        w("")
        w(runs_entailed_section(pair_sp, runs_hand, confined))
    if rules_hand:
        # in place of it, the hand section
        w(HAND_SECTIONS["rules"] + " (by hand) -/")
        w("")
    w(f"end KCore.{ns}")
    w("")
    names = ["params_raw" if raw else "noRaw", "readsConfined_c", "userAxioms_eq", "coreOK"] + (["wf_defn"] if wf_ok else []) + \
        ["account", "account_sizes", "account_classes", "account_absent", "absent_closed"] + \
        (["absent_proj_below_c", "absent_proj_below"] if abs_proj else []) + ["lists_in_account"] + \
        (["attrs_parts", "attrs_prios_false", "attrs_prios_but"] +
         [n.format(j) for _, _, j, _ in prios_out["tie"] for n in
          (("prios_out_at{}", "ovlm{}_ok", "ovlm{}_inj", "ovlm{}_injFun", "ovlm{}_same", "prios_out_entailed{}")
           if j in prios_out["mem"] else ("prios_out_at{}", "prios_out_entailed{}"))]
         if prios_out else ["attrs_agree"]) + (["decl_counts"] if decl_parts else []) + \
        ["sig_origin_but_next" if head["sigAll"] != "true" else "sig_origin"] + \
        (["sig_inst_entailed"] if re.findall(r"\d+", head.get("sigInst", "")) else []) + ["decls_entailed",
         "consistent"] + (["text_nextless"] if head["sigAll"] != "true" else []) + \
        (["builtin_decls_entailed"] if builtin_decls else [])
    if fn_full:
        names += [n[:1].lower() + n[1:] + "_eq" for n in pre_mods.values()]
        names += ["fn_shape", "fns_account", "fns_entailed", "fns_from_text", "fn_prios"]
    if nj_triv:
        names.append("nojunk_trivial_entailed")
    if nj_items:
        names.append("nojunk_items_entailed")
    if nj_kitem:
        names.append("nojunk_kitem_entailed")
    if cons_text:
        names.append("cons_entailed")
    if ovl_eq:
        names += ["ovleq_account", "ovleq_entailed"]
    if ovl_nc:
        names += ["ovlnc_index", "ovlnc_refuted"]
    if tok_omit:
        names += ["tokkitem_index", "tokkitem_sorts_named", "tokkitem_sub", "tokkitem_text", "tokkitem_ok",
                  "tokkitem_entails_item", "tokkitem_item_in_gamma", "tokkitem_holds_iff_empty"]
        names += (["tokkitem_exhibit", "tokkitem_refuted"] if any(e["valued"] for e in tok_sorts) else
                  ["tokkitem_nonempty_in_text", "tokkitem_refuted_with_nonempty"])
    if ovl_fn:
        names += ["ovlfn_index"] + [f"ovlfn_{n}_{i}" for i in ovl_fn for n in ("text", "item_in_gamma", "entails_item")]
        names += ovl_fn_hand["names"] + (["ovlfn_refuted_sub"] if ovl_fn_hand["refuted"] else [])
    if rules_full and nrules:
        names += ["rules_account", "rule_from_text"]
    if comp_map:
        names += ["rule_prios"]
    if idem is not None:
        names.append("idem_refuted")
    names += [f"own_idem_refuted_{i}" for i, _, _ in own_idem]
    if lib166 is not None:
        names += ["lib166", "lib166_at_values"]
    if gamma and not fn_align:
        names += ["gamma_origin", "gamma_from"]
    after = []
    if held_total:
        after += (["held_named"] if ob.get("held") else []) + (["total_named"] if ob.get("total") else []) + \
            (["fnHypH"] if fnhyp_hand else []) + (["not_fnHypH"] if notfnhyp_hand else []) + \
            (["fnFun_indices", "fnFun_account", "fnFun_checked", "fnFun_trS", "fnFun_at_values",
              "fnFun_at_values_step"] if fnfun_hand else [])
    elif agree:
        after += ["agree_named"] + (["agree"] if "consistency" in hand else []) + ["facts"]
    if match_ref:
        after += (["held_named", "held"] if held_ref else []) + [n for n, _ in match_ref["refuted"]] + ["not_fnHypH"]
    if fnfun_gen:
        after += ["fnFun_indices", "fnFun_account", "fnFun_checked", "fnFun_trS", "fnFun_at_values",
                  "fnFun_at_values_step"]
    if tp_held:
        after += ["total_named", "paramsTotal_witness", "consistent_witness"]
    if fn_align:
        after += ["fn_shape_but_owise", "owise_not_literal", "fn_align", "fns_account", "fns_entailed",
                  "fns_from_text", "fn_prios"] + (["gamma_origin", "gamma_from"] if gamma else [])
    k = names.index("consistent") + 1
    names[k:k] = after
    if law_idx:
        names += ["law_indices", "law_text", "law_not_item", "law_account"]
    if raw_hand:
        names += ["names", "lawHooks_laws", "libAdmitted_lawHooks", "lawHooks_lib", "consistent_lawHooks"]
    elif raw:
        names += ["names", "facts", "lawHooks_laws", "consistent_lawHooks", "libAdmitted_lawHooks", "lawHooks_lib"] + (["openLaws_any", "consistent_any"] if no_law and len(raw) == 1 else [])
    names += nj_names
    if open_law:
        names += ["openlaw_item", "openlaw_cons", "openlaw_entailed", "openlaw_account"]
    if open_fun:
        names.append("open_functional_not_item")
    if param_fun:
        names += ["total_params"] + (["paramfunctional_inst"] if sq_pairs else []) + \
            ["paramfunctional_account", "paramfunctional_heads"] + \
            (["paramsTotal_witness", "consistent_witness"] if sq_wit else [])
    if param_lem:
        names += ["paramlemma_account", "paramlemma_heads"] + (["paramlemma_reads_h"] if reads_h else []) + \
            ["ParamLemmaWitnessAtValues"]
    if user_lem or user_lem_v:
        names += ["userlemma_account", "UserLemmaEntailed", "UserLemmaAtValues"]
    if facts_kind == "FnFacts" and not agree and not raw and not held_total:
        names += ["owed_rules", "owed_clauses", "openDecidedH"]
    names += cnames
    if runs_hand:
        names += [n.format(j0) for j0, _, _ in pair_sp for n in ("sp{}_of_items", "sp{}_entailed")]
    if rules_hand:
        names += rules_hand["names"]
    pair_names = ["fns_account", "aW_narrowed", "w_text", "w_differs", "w1", "shape", "fns_entailed",
                  "fns_from_text", "fn_prios", "gamma_from"] if fn_pair else []
    if fn_pairs:
        pair_names = ["fns_account"] + [n.format(j) for j in pair_ws for n in
                                        ("prio{}_narrowed", "prio{}_text", "prio{}_differs", "prio{}_w1")] + \
            [n.format(j) for j in pair_ac for n in ("ac{}_same", "ac{}_differs", "ac{}_iff", "ac{}_entailed")] + \
            ["shape", "fns_entailed", "fns_from_text", "fn_prios", "gamma_from"]
    if fn_rds:
        pair_names = readings_names(pair_ws, pair_ac, pair_rd, pair_un, pair_cut_l, pair_ens, pair_sv, pair_sp,
                                    prios_out["split"] if prios_out else [], pair_om,
                                    {j: head["fnEx"][j] for j in pair_ex})
    for block in (names, pair_names):
        for n in block:
            w(f"#check @KCore.{ns}.{n}")
        for n in block:
            w(f"#print axioms KCore.{ns}.{n}")
    blocks = (names, pair_names)
    names = names + pair_names
    offs = [0]
    for x in L:
        offs.append(offs[-1] + len(x) + 1)
    marks = [(offs[k], m) for k, m in marks]
    lean = "\n".join(L) + "\n"
    for sec, text in hand.items():
        start = HAND_SECTIONS[sec]
        a = lean.index("\n" + start) + 1
        b = (lean.index("\n/-! ## ", a) if "\n/-! ## " in lean[a:] else lean.index("\nend KCore.", a)) + 1
        new = text.rstrip("\n") + "\n\n"
        if split and any(a < o < b for o, _ in marks):
            raise Refused(f"{name}: --split: a section starts inside the hand-written {sec} section")
        marks = [(o if o <= a else o + len(new) - (b - a), m) for o, m in marks]
        lean = lean[:a] + new + lean[b:]
    owed = ([f"the agreement of {', '.join(ob['agree_names'])} (AgreeOwed)"] if agree and "consistency" not in hand else [])
    if match_ref and not fnfun_any:
        owed.append("FnHyp, the hypothesis the function functional sentences are owed under: false for every H "
                    "(not_fnHypH), as the match independence the package names is for the clause"
                    + ("s " if len(match_ref["refuted"]) > 1 else " ")
                    + ", ".join(f"{cl} ({n})" for n, cl in match_ref["refuted"]) + ": they are not shown by this tie")
    if held_total and not fnhyp_hand and not fnfun_any:
        owed.append("FnHyp, the hypothesis the function functional sentences are owed under (not stated: the "
                    "consistency section shows `consistent` without it)")
    if param_lem:
        owed.append(f"one H at which FnHyp holds and the parameter lemmas {', '.join(map(str, param_lem))} "
                    f"hold at values (ParamLemmaWitnessAtValues)")
    if user_lem:
        owed.append(f"Γ entails the user lemmas {', '.join(map(str, user_lem))} for every H (UserLemmaEntailed)")
    if user_lem_v:
        owed.append(f"the user lemmas {', '.join(map(str, user_lem_v))} hold at values for every H (UserLemmaAtValues)")
    if ovl_fn_hand.get("hypothesis"):
        owed.append(f"the sentence{'s' if len(ovl_fn_hand['hypothesis']) > 1 else ''} "
                    f"{', '.join(map(str, ovl_fn_hand['hypothesis']))} of a function-overloaded symbol "
                    f"at covered arguments, under the hypotheses on H the hand section names (OvlFnHyp<i>)")
    cut_not = [i for _, i, k in pair_cut_l if k["kind"] == "notCond"]
    if cut_not:
        owed.append(f"Bool closed in the model (`boolClosed`), a premise of the sentence{'s' if len(cut_not) > 1 else ''} "
                    f"{', '.join(map(str, cut_not))} read through `notAsCondition` (cut<j>_iff, cut<j>_entailed)")
    summary = dict(fixture=name, sentences=len(idx), mapped=len(mapped), unmapped=len(unmapped),
                   classes={c_: len(by_class[c_]) for c_ in classes_list}, fn_full=fn_full, fn_prelude=sorted(fn_pre), fn_align=fn_align,
                   fn_pair=fn_pair, **({"fn_pairs": dict(w1=pair_ws, ac=pair_ac)} if fn_pairs else {}),
                   **({"fn_readings": dict(w1=pair_ws, ac=pair_ac, or_empty=pair_rd, untied=pair_un,
                                           **({"cut": {j: dict(sentence=i, **k) for j, i, k in pair_cut_l}}
                                              if pair_cut_l else {}),
                                           **({"and_top": pair_ens} if pair_ens else {}),
                                           **({"setvar_in": pair_sv} if pair_sv else {}),
                                           **({"ex_clause": {j: dict(sentence=pair_text[j], shape=head["fnEx"][j]["kind"])
                                                             for j in pair_ex}} if pair_ex else {}),
                                           **({"split": {j0: dict(clauses=k_, sentence=i_, **({"entailed": "Γc" if confined else "Γ"}
                                                                                      if runs_hand else {}))
                                                        for j0, k_, i_ in pair_sp}}
                                              if pair_sp else {}))} if fn_rds else {}),
                   cons=len(cons_text), nojunk=[len(nj_triv), len(nj_items), len(nj_kitem), len(nj_sorts)],
                   idem=idem, own_idem=[i for i, _, _ in own_idem], lib166=lib166, gamma=gamma, laws=law_idx, open_generators=[k["name"] for k in raw],
                   confined=confined, uncovered=uncovered, owed=owed, theorems=names,
                   **({"match_refuted": dict(owed_refuted=[f"KCore.{ns}.{n}" for n, _ in match_ref["refuted"]],
                                             consistent=f"KCore.{ns}.consistent",
                                             not_fnhyp=f"KCore.{ns}.not_fnHypH",
                                             **({"held": f"KCore.{ns}.held"} if held_ref else {}))}
                      if match_ref else {}),
                   **({"under_premise": under_premise} if under_premise else {}),
                   **({"tok_kitem_apart": dict(sentence=tok_omit[0], sorts=[e["sort"] for e in tok_sorts],
                                               valued=[e["sort"] for e in tok_sorts if e["valued"]])}
                      if tok_omit else {}),
                   **({"ovl_fn_apart": dict(sentences=ovl_fn, kinds={i: ovl_fn_rows[i]["kind"] for i in ovl_fn},
                                            joint={i: ovl_fn_rows[i]["jf"] for i in ovl_fn if ovl_fn_rows[i]["jf"] != i},
                                            at_values=ovl_fn_hand["at_values"], refuted=ovl_fn_hand["refuted"],
                                            hypothesis=ovl_fn_hand["hypothesis"])}
                      if ovl_fn else {}),
                   law_search=[dict(law=law_idx[r["j"]], searched=r["searched"], valuations=r["tried"], refuted=False)
                               for r in head["lawRef"]])
    if split:
        summary["split_files"], summary["split"] = split_tie(ns, lean, marks, text_rel, cmd, blocks)
    return ns, lean, summary


# the files of `--split` beside the first, in this order; a file holds the sections `generate` marks
# with its name (`mark`), and the declarations of the later sections that read their decisions
SPLIT_PARTS = ["Attrs", "Sig", "Decls", "Fns", "Rules", "NoJunk", "Cons", "Absent", "DeclCounts"]
# the marks of the first file: `Head` and `Consistency` may be repeated where a part reads them, the
# account's decisions may not, `Rest` (the sections after the constructors) follows what it reads
SPLIT_FIRST = ["Head", "Account", "Consistency", "Rest"]
SPLIT_DECL = re.compile(r"(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
                        r"(theorem|lemma|def|abbrev|instance|kernel_rfl|inductive)\s+([^\s:({\[]+)")
SPLIT_DECIDES = re.compile(r"\bdecide(?:_cheap\b|_map_blocks\b|_all_blocks\b|\s*\+kernel\b)|\bby\s+decide\b")
SPLIT_IDENT = re.compile(r"(?<![\w'.!?])([^\W\d][\w'!?]*)")


def split_depth(line):
    """The brackets the line opens and does not close (strings and `--` comments dropped)."""
    t = re.sub(r"--.*", "", re.sub(r'"(?:[^"\\]|\\.)*"', "", line))
    return sum(t.count(x) for x in "([{⟨") - sum(t.count(x) for x in ")]}⟩")


def split_chunks(text):
    """The declarations of `text` (a part of the tie between the literals and `end`), in order, each
    `(text, names, kind)`: kind "decl" for a declaration with the `set_option ... in` lines and the
    doc comment before it, "note" for a comment by itself. The chunks concatenate to `text`."""
    lines = text.split("\n")
    out, i, n = [], 0, len(lines)
    while i < n and lines[i] == "":
        i += 1
    if i:
        out.append(["\n".join(lines[:i]) + "\n", [], "note"])
    while i < n:
        a = i
        pre_doc = False
        while True:
            s = lines[i]
            if s.startswith("/-"):
                depth = 0
                while True:
                    depth += lines[i].count("/-") - lines[i].count("-/")
                    i += 1
                    if depth <= 0 or i >= n:
                        break
                if s.startswith("/--"):
                    pre_doc = True
                    if i < n and (lines[i].startswith("set_option ") or SPLIT_DECL.match(lines[i])):
                        continue
                kind = "doc" if pre_doc else "note"
                break
            if re.match(r"set_option \S+ \S+ in$", s) or s.startswith("--"):
                i += 1
                continue
            m = re.match(r"section (\S+)$", s)
            if m:
                try:
                    i = lines.index(f"end {m[1]}", i) + 1
                except ValueError:
                    raise Refused(f"--split: no `end {m[1]}` for `{s}`")
                while i < n and lines[i] == "":
                    i += 1
                kind = "decl"
                break
            if SPLIT_DECL.match(s):
                depth = split_depth(s)
                i += 1
                while i < n and (lines[i].startswith((" ", "\t")) or lines[i] == "" or depth > 0):
                    depth += split_depth(lines[i])
                    i += 1
                kind = "decl"
                break
            raise Refused(f"--split: a line of the tie that is no declaration, comment or `set_option ... in`: {s[:80]!r}")
        while kind != "decl" and i < n and lines[i] == "":
            i += 1
        if kind == "doc":
            raise Refused(f"--split: a doc comment not followed by a declaration: {lines[a][:80]!r}")
        body = "\n".join(lines[a:i]) + ("\n" if i < n else "")
        names = [m[2].strip("«»") for l in lines[a:i] for m in [SPLIT_DECL.match(l)] if m] if kind == "decl" else []
        out.append([body, names if lines[a].startswith("section ") else names[:1], kind])
    if "".join(c[0] for c in out) != text:
        raise Refused("--split: the declarations of the tie do not make up its text")
    return out


def split_refs(body):
    """The identifiers a declaration's code names (comments and strings dropped), first components only."""
    s = re.sub(r"/-.*?-/", " ", body, flags=re.S)
    s = re.sub(r"--[^\n]*", " ", s)
    s = re.sub(r'"(?:[^"\\]|\\.)*"', " ", s)
    return set(SPLIT_IDENT.findall(s))


def split_tie(ns, lean, marks, text_rel, cmd, blocks):
    """The files of `--split`: `{file stem: text}`, the first `ns`, and the report (what each part
    repeats; the parts merged because one reads another's decision). `marks`: `(offset, mark)`
    in `lean`, each at the start of a line, in order; `blocks`: the lists of names the single file
    checks and prints, each block in turn."""
    end = f"end KCore.{ns}"
    a = lean.index("\nimport KcoreSpec\n") + 1
    b = lean.index("noncomputable abbrev cH (H : HookParams) : Semantics := c.withHooks H\n")
    b = lean.index("\n", b) + 1
    while lean[b:b + 1] == "\n":
        b += 1
    e = lean.index("\n" + end + "\n") + 1
    header, preamble = lean[:a], lean[a:b]
    bounds = [(max(o, b), m) for o, m in marks if o < e]
    if bounds[0][0] != b:
        bounds.insert(0, (b, "Head"))
    chunks = []
    for (o, m), (o2, _) in zip(bounds, bounds[1:] + [(e, None)]):
        if o2 > o:
            for body, names, kind in split_chunks(lean[o:o2]):
                chunks.append(dict(body=body, names=names, kind=kind, mark=m))
    defs = {}
    for k, ch in enumerate(chunks):
        for x in ch["names"]:
            defs.setdefault(x, k)
    for k, ch in enumerate(chunks):
        ch["refs"] = {defs[x] for x in split_refs(ch["body"]) if x in defs} - {k} if ch["kind"] == "decl" else set()
        ch["decides"] = ch["kind"] == "decl" and bool(SPLIT_DECIDES.search(re.sub(r"/-.*?-/", " ", ch["body"], flags=re.S)))
    clos = {}

    def closure(k):
        if k not in clos:
            seen, todo = set(), list(chunks[k]["refs"])
            while todo:
                j = todo.pop()
                if j not in seen:
                    seen.add(j)
                    todo += chunks[j]["refs"]
            clos[k] = seen
        return clos[k]

    file_of = lambda m: ns if m in SPLIT_FIRST else ns + m
    parent = {}

    def find(f):
        while parent.get(f, f) != f:
            f = parent[f]
        return f

    def union(fs):
        fs = sorted({find(f) for f in fs}, key=lambda f: (f != ns, [ns + p for p in SPLIT_PARTS].index(f) if f != ns else 0))
        for f in fs[1:]:
            parent[f] = fs[0]
        return fs[0]

    heavy = lambda j: chunks[j]["decides"] and chunks[j]["mark"] not in ("Head", "Consistency", "Rest")
    home = {}
    for _ in range(len(SPLIT_PARTS) + 2):
        changed = False
        for k, ch in enumerate(chunks):
            if ch["kind"] != "decl":
                continue
            own = None if ch["mark"] == "Rest" else find(file_of(ch["mark"]))
            hs = {find(home.get(j, file_of(chunks[j]["mark"]))) for j in closure(k) if heavy(j)}
            if own is not None:
                hs.add(own)
            h = union(hs) if hs else ns
            if home.get(k) != h:
                home[k], changed = h, True
        if not changed:
            break
    # a declaration of the later sections that reads no decision goes where all its readers are
    readers = {k: [j for j, ch in enumerate(chunks) if k in ch["refs"]] for k in home}
    for k in sorted(home, reverse=True):
        rs = {find(home[j]) for j in readers[k]}
        if chunks[k]["mark"] == "Rest" and find(home[k]) == ns and len(rs) == 1 and ns not in rs:
            home[k] = rs.pop()
    nxt = None
    for k in range(len(chunks) - 1, -1, -1):
        if chunks[k]["kind"] == "decl":
            nxt = home[k] = find(home[k])
        else:
            home[k] = nxt if nxt is not None and chunks[k]["mark"] == chunks[k + 1]["mark"] else find(file_of(chunks[k]["mark"]))
    files = [f for f in [ns] + [ns + p for p in SPLIT_PARTS] if find(f) == f and any(home[k] == f for k in home)]
    if ns not in files:
        files.insert(0, ns)
    merged = sorted({ns + p for p in SPLIT_PARTS if find(ns + p) != ns + p})
    owner = {x: home[k] for x, k in defs.items()}
    out, report = {}, {"merged": {m: find(m) for m in merged}, "repeats": {}}
    for f in files:
        own = [k for k in range(len(chunks)) if home[k] == f]
        need = set().union(*[closure(k) for k in own]) - set(own) if own else set()
        body = "".join(chunks[k]["body"] for k in range(len(chunks)) if k in need or k in set(own))
        if not body.endswith("\n\n"):
            body += "\n"
        rep = [x for k in sorted(need) for x in chunks[k]["names"]]
        dec = [x for k in sorted(need) if chunks[k]["decides"] for x in chunks[k]["names"]]
        if f != ns or rep:
            report["repeats"][f] = dict(names=rep, decided=dec)
        tail = [end, ""]
        for blk in blocks:
            mine = [x for x in blk if owner.get(x, ns) == f]
            tail += [f"#check @KCore.{ns}.{x}" for x in mine] + [f"#print axioms KCore.{ns}.{x}" for x in mine]
        if f == ns:
            parts = ", ".join(f"`test/{g}.lean`" for g in files[1:])
            para = (f"Written with `--split`: this file holds the literals, the names, `wf`, the account, the "
                    f"consistency and the sections that read none of the other files' decisions; the other sections "
                    f"are in {parts}, in this namespace, each of which repeats the literals and the definitions and "
                    f"facts it reads, as a test file imports no test file.")
            head = header[:header.rindex("-/")] + (
                textwrap.fill(para, width=100, initial_indent="  ", subsequent_indent="  ", break_on_hyphens=False,
                              break_long_words=False) + "\n" if files[1:] else "") + header[header.rindex("-/"):]
        else:
            head = (f"/-\n  Part {f[len(ns):]} of the tie (C14) on `{text_rel}`, test/{ns}.lean: the sections\n"
                    f"  `--split` puts here, in the tie's namespace. A test file imports no test file, so this one\n"
                    f"  repeats the literals and the definitions and facts it reads. Written by\n"
                    f"  `test/constructs/tiegen.py {cmd} --split`; run from the package root:\n"
                    f"  `lake env lean -j1 test/{f}.lean`.\n-/\n")
        out[f] = head + preamble + body + "\n".join(tail) + "\n"
    return out, report


# the sections a hand-written text may take the place of (`--hand NAME=FILE`), by their first line
HAND_SECTIONS = {"consistency": "/-! ## Consistency for every H",
                 "ovlfn": "/-! ## Sentences of a function-overloaded symbol: the covered part",
                 "rules": "/-! ## The rules",
                 "runs": "/-! ## The runs"}

# the statements of W1 for the rules a hand section (`--hand rules`) may give, by the theorem's name,
# each up to white space. The name says the premise set beside the sentence: `rule_from_text` the
# sentence alone (the generated statement, or by the position of each item); `rule_from_text_sig` the
# sentence and the text's signature (`ΓSig`); `rule_from_text_aux` these, other sentences of the text
# (`ruleAux`) and items of the text's signature that `ΓSig` leaves out (`ruleSigAux`);
# `rule_from_text_closed` these and `boolClosed`, `rule_from_text_dom` these and items of the domains
# (`ruleDomAux`): a premise that no sentence of the text is shown to state, under which the sentence is tied
# (RULES_PREMISE)
RULES_AUX_PRE = "TiePair.Texts ((trS ad).pat :: (ruleAux.map (fun a => (trS a).pat) ++ ruleSigAux.map (·.pat)"
RULES_W1_FORMS = {
    "rule_from_text": [
        "(H : HookParams) : ∀ it ∈ ruleItems (cH H), ∃ ad ∈ ruleText, itemsPremises [trS ad] ⊧ it.pat",
        "(H : HookParams) : ∀ (j : Nat) (it : Item), (ruleItems (cH H))[j]? = some it → ∃ ad, ruleText[j]? = some ad ∧ "
        "(TiePair.Texts [(trS ad).pat] ⊧ it.pat)"],
    "rule_from_text_sig": [
        "(H : HookParams) : ∀ it ∈ ruleItems (cH H), ∃ ad ∈ ruleText, itemsPremises [trS ad] ∪ ΓSig (cH H) ⊧ it.pat",
        "(H : HookParams) : ∀ (j : Nat) (it : Item), (ruleItems (cH H))[j]? = some it → ∃ ad, ruleText[j]? = some ad ∧ "
        "(TiePair.Texts [(trS ad).pat] ∪ ΓSig (cH H) ⊧ it.pat)"],
    "rule_from_text_aux": [
        f"(H : HookParams) : ∀ it ∈ ruleItems (cH H), ∃ ad ∈ ruleText, {RULES_AUX_PRE})) ∪ ΓSig (cH H) ⊧ it.pat"],
    "rule_from_text_closed": [
        f"(H : HookParams) : ∀ it ∈ ruleItems (cH H), ∃ ad ∈ ruleText, {RULES_AUX_PRE} ++ [boolClosed (cH H)])) ∪ "
        "ΓSig (cH H) ⊧ it.pat"],
    "rule_from_text_dom": [
        f"(H : HookParams) : ∀ it ∈ ruleItems (cH H), ∃ ad ∈ ruleText, {RULES_AUX_PRE} ++ ruleDomAux H)) ∪ "
        "ΓSig (cH H) ⊧ it.pat"],
}
# the forms whose premises hold the text's signature, and those that also read `ruleAux` and `ruleSigAux`
RULES_SIG_FORMS = ("rule_from_text_sig", "rule_from_text_aux", "rule_from_text_closed", "rule_from_text_dom")
RULES_AUX_FORMS = ("rule_from_text_aux", "rule_from_text_closed", "rule_from_text_dom")
RULES_SIGAUX_TEXT = ": ∀ it ∈ ruleSigAux, it ∈ (Theory.ofDefinition kore).signature"
# the forms with a premise no sentence of the text is shown to state: the premise's name in `underPremise`, and
# what the header says of it (what it states, its ground)
RULES_PREMISE = {
    "rule_from_text_closed": ("boolClosed", "every element of Bool is `true`'s or `false`'s",
                              "the builtin domain Bool, whose values are `true` and `false`"),
    "rule_from_text_dom": ("ruleDomAux", "the items of the domains `ruleDomAux`, each that a value is one element "
                           "of its sort or that two values of a sort are apart",
                           "Γ's account of the values of the builtin domains (`ΓDomains`)"),
}
# beside `rule_from_text_closed`: W1 without the premise does not hold (`¬`, over the other premises)
RULES_NOT_WITHOUT = (f"(H : HookParams) : ¬ ∀ it ∈ ruleItems (cH H), ∃ ad ∈ ruleText, {RULES_AUX_PRE})) ∪ "
                     "ΓSig (cH H) ⊧ it.pat")
# beside either: the other direction, Γ (or Γc) entails the sentence, at every valuation or at values
RULES_CONVERSE = re.compile(r"\(H : HookParams\) : (?:(?:Γ|Γc) \(cH H\) ⊧ \(trS U\.ax(\d+)\)\.pat|"
                            r"EntailsAtValues(?:Γc)? \(cH H\) U\.ax(\d+) \(trS U\.ax(\d+)\)\.pat)")
# beside `rule_from_text_dom`: each item of `ruleDomAux` is one of `ΓDomains`, and is a value item or a
# value distinctness (ΓDomains' third and fourth disjuncts, as written there; not a hook's graph)
RULES_DOMAUX_MEM = "(H : HookParams) : ∀ φ ∈ ruleDomAux H, ΓDomains (cH H) φ"
RULES_DOMAUX_VALUES = (
    "(H : HookParams) : ∀ φ ∈ ruleDomAux H, (∃ (v : GroundTerm) (s : Srt), (cH H).sortOf v = some s ∧ "
    "φ = KoreAML.sExists ⟨1⟩ (sortP ((cH H).sortName s)) (den (cH H) v ≡ .evar ⟨1⟩)) ∨ "
    "(∃ (v w : GroundTerm) (s : Srt), (distinctSorts (cH H)).contains s = true ∧ (cH H).sortOf v = some s ∧ "
    "(cH H).sortOf w = some s ∧ GroundTerm.cmp v w ≠ .eq ∧ φ = ∼(den (cH H) v ⋀ den (cH H) w))")
# premise sets that are Γ's own and no consequence of the text: a W1 statement naming one is refused
RULES_GAMMA_NAMES = re.compile(r"(?<![\w'.])(ΓDomains|ΓCons|ΓColls|ΓFallback|Γcl|Γc|Γ)(?![\w'])")
# the names the accepted statements read, which the section must not declare (a declaration of one
# in the section's namespace would change what the statement says), and commands that define notation
RULES_READ_NAMES = {"ΓSig", "itemsPremises", "ruleItems", "trS", "cH", "c", "kore", "defn", "U", "Texts", "TiePair",
                    "Theory", "classOf", "HookParams", "Item", "AxiomDecl", "boolClosed", "ΓDomains", "Γ", "Γc",
                    "EntailsAtValues", "EntailsAtValuesΓc", "GroundTerm", "Srt", "sortP", "den", "distinctSorts"}
RULES_DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|private|protected|partial|unsafe)\s+)*"
                        r"(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom|kore_term|"
                        r"definition_of|user_axioms)\s+([^\s(:{]+)", re.M)
# a hypothesis a statement can take without writing it: an `include`d variable, or an instance binder
# of a `variable` (included where the statement mentions what it depends on)
RULES_HIDDEN_HYP = re.compile(r"^\s*(?:include\b|variable\b.*\[)", re.M)
# the declarations tiegen reads by their first occurrence in the section, which must be the only one
RULES_ONCE = ("ruleText", "rules_account", "ruleAux", "ruleSigAux", "ruleSigAux_text", "ruleDomAux", "ruleDomAux_mem",
              "ruleDomAux_values")
RULES_NOTATION = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:local |scoped )?(?:notation|infix|infixl|infixr|prefix|postfix|"
                            r"macro|macro_rules|syntax|elab)\b", re.M)


def lean_list(text, head):
    """The items of the literal list that the declaration starting `head` is defined as, split at its
    top-level commas (brackets, parentheses and ⟨⟩ nested), or None where it is no literal list (the
    definition is more than the list, up to the next blank line)."""
    m = re.search(r"^(?:noncomputable )?" + re.escape(head) + r"\s*:=\s*\[", text, re.M)
    if not m:
        return None
    depth, items, cur = 0, [], ""
    for k, ch in enumerate(text[m.end():]):
        if ch in "[(⟨{":
            depth += 1
        elif ch in "])⟩}":
            if depth == 0:
                if cur.strip():
                    items.append(" ".join(cur.split()))
                elif items:
                    return None
                # the definition ends with the list
                return items if not text[m.end() + k + 1:].split("\n\n", 1)[0].strip() else None
            depth -= 1
        elif ch == "," and depth == 0:
            if not cur.strip():
                return None
            items.append(" ".join(cur.split()))
            cur = ""
            continue
        cur += ch
    return None


# the names the statements of `--hand runs` read, which the section must not declare (in any namespace)
RUNS_READ_NAMES = {"HookParams", "Inhabited", "Interpretation", "Sym", "KoreAML", "HoldsShape", "NodeFacts", "Faithful",
                   "TermsInSort", "boolClosed", "cH", "c", "defn", "trS", "U", "pat", "P", "Γ", "Γc"}


def runs_stmt(j0, k, i, closed):
    """The statement of `sp<j0>_of_items` (`--hand runs`), from its name to `:=`."""
    items = ", ".join(f"spItem{j0 + m}" for m in range(k))
    return (f"theorem sp{j0}_of_items (H : HookParams) {{M : Type}} [Inhabited M] {{I : Interpretation KoreAML.Sym M}} "
            f"(N : HoldsShape.NodeFacts (cH H) I) (hTS : Faithful.TermsInSort (cH H) I) "
            + ("(hcl : I ⊧ᴵ Faithful.boolClosed (cH H)) " if closed else "")
            + f"(hs : ∀ φ ∈ [{items}], I ⊧ᴵ φ) : I ⊧ᴵ (trS U.ax{i}).pat :=")


def runs_hand_of(name, text, sps, confined, split=False):
    """What the hand section on the sentences read as several clauses (`--hand runs`) states: for each
    run `(j0, k, i)` of `sps`, whether `sp<j0>_of_items` takes `boolClosed` (`{j0: closed}`). The
    statement is compared up to white space with `runs_stmt`, and stands at the top level (outside
    the namespaces the section opens, which are closed where it ends). Refused: a text without such a
    run, --split, a section that does not state the form for each run, one that takes `boolClosed`
    on a text that reads no confined sort, and one with `sorry`, an `axiom` or `native_decide`."""
    if split:
        raise Refused(f"{name}: --hand runs adds a section after the others; --split does not place it")
    if not sps:
        raise Refused(f"{name}: --hand runs: no equation of the text is read as several clauses (--fn-readings, `fnPins`)")
    if not text.startswith(HAND_SECTIONS["runs"]):
        raise Refused(f"{name}: --hand runs: the section starts with `{HAND_SECTIONS['runs']}`")
    if "\n/-! ## " in text:
        raise Refused(f"{name}: --hand runs: the section holds a second `/-! ## ` heading")
    code = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    code = re.sub(r"--[^\n]*", " ", code)
    for bad in ("sorry", "native_decide"):
        if re.search(rf"\b{bad}\b", code):
            raise Refused(f"{name}: --hand runs: the section holds `{bad}`")
    if re.search(r"^\s*(?:private\s+|protected\s+)?axiom\b", code, re.M):
        raise Refused(f"{name}: --hand runs: the section declares an axiom")
    if re.search(r"^\s*(?:local\s+|scoped\s+)?(?:notation|infixl?|infixr|prefix|postfix|macro|macro_rules|syntax|elab)\b",
                 code, re.M):
        raise Refused(f"{name}: --hand runs: the section defines notation, which can change what a statement reads")
    declared = re.findall(r"^\s*(?:noncomputable\s+|private\s+|protected\s+)*(?:def|abbrev|theorem|lemma|structure|"
                          r"inductive|class|opaque|instance|kernel_rfl)\s+([^\s:({\[]+)", code, re.M)
    shadow = sorted({n for n in declared if n.split(".")[-1] in RUNS_READ_NAMES or re.fullmatch(r"spItem\d+", n.split(".")[-1])})
    if shadow:
        raise Refused(f"{name}: --hand runs: the section declares {', '.join(f'`{n}`' for n in shadow)}, a name the "
                      f"statements read")
    # the namespaces and sections open at each statement
    stack, at = [], {}
    for m in re.finditer(r"^(namespace|section|end)\b|^theorem (sp\d+_of_items)\b", code, re.M):
        if m.group(2):
            at.setdefault(m.group(2), []).append((stack.count("namespace"), m.start()))
        elif m.group(1) == "end":
            if not stack:
                raise Refused(f"{name}: --hand runs: an `end` closes nothing the section opens")
            stack.pop()
        else:
            stack.append(m.group(1))
    if stack:
        raise Refused(f"{name}: --hand runs: a namespace or section of the section is not closed")
    norm = lambda t: re.sub(r"\s+", " ", t).strip()
    out = {}
    for j0, k, i in sps:
        got = at.get(f"sp{j0}_of_items", [])
        if len(got) != 1:
            raise Refused(f"{name}: --hand runs: the section states `sp{j0}_of_items` {len(got)} times, not once "
                          f"(items {j0} to {j0 + k - 1}, sentence {i})")
        ns_depth, pos = got[0]
        if ns_depth:
            raise Refused(f"{name}: --hand runs: `sp{j0}_of_items` is inside a namespace of the section")
        stmt = norm(code[pos:code.index(":=", pos) + 2])
        forms = {norm(runs_stmt(j0, k, i, c)): c for c in (False, True)}
        if stmt not in forms:
            raise Refused(f"{name}: --hand runs: `sp{j0}_of_items` states {stmt!r}, not {norm(runs_stmt(j0, k, i, False))!r} "
                          f"(or with `(hcl : I ⊧ᴵ Faithful.boolClosed (cH H))` before `hs`)")
        if forms[stmt] and not confined:
            raise Refused(f"{name}: --hand runs: `sp{j0}_of_items` takes `boolClosed`, and the definition reads no "
                          f"confined sort: `boolClosed` is no sentence of its theory")
        out[j0] = forms[stmt]
    extra = sorted(set(at) - {f"sp{j0}_of_items" for j0, _, _ in sps})
    if extra:
        raise Refused(f"{name}: --hand runs: the section states {', '.join(f'`{x}`' for x in extra)}, of no run of the text")
    return out


def runs_entailed_section(sps, runs_hand, confined):
    """The section after the hand section on the runs: `spItem_sat`, and `sp<j0>_entailed` for every H
    from `sp<j0>_of_items`, over Γ, or over `Γc` where that statement takes `boolClosed`."""
    theory = lambda j0: "`Γc`" if confined else "Γ"
    L = ["/-! ## E for the sentences read as several clauses, from all the items of a run together", "",
         textwrap.fill(
             "The items of a run are Γ's (`spItem<j>_at`), so a model of Γ satisfies each (`spItem_sat`); a model "
             "of the theory has the constructors' facts (`HoldsShape.nodeFacts_of_core`) and its terms' elements "
             "lie in their sorts (`Faithful.termsInSort_of_core`), and, where the statement takes it, `boolClosed` "
             "is the item of `Γcl` (`gammaCl_eq`). With those, `sp<j0>_of_items` gives the sentence: "
             + "; ".join(f"sentence {i} over {theory(j0)} (`sp{j0}_entailed`, items {j0} to {j0 + k - 1})"
                         for j0, k, i in sps)
             + ". The converse is not stated: the sentence gives the application every element of each alternative "
             "that applies, which is an item only where the application is one element.", width=100,
             break_on_hyphens=False, break_long_words=False) + " -/", "",
         "/-- A model of Γ satisfies each of Γ's equations, for every H. -/",
         "theorem spItem_sat (H : HookParams) {M : Type} {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP Γ (cH H))",
         "    {j : Nat} {φ : P} (h : (TiePair.gammaPats c)[j]? = some φ) : I ⊧ᴵ φ := by",
         "  unfold TiePair.gammaPats at h",
         "  rw [List.getElem?_map] at h",
         "  cases hj : (fnItems c)[j]? with",
         "  | none => rw [hj] at h; cases h",
         "  | some it =>",
         "    rw [hj] at h",
         "    rw [← Option.some.inj h]",
         "    exact hI _ (TiePair.mem_Γ_fns (Or.inl ⟨it, by rw [TiePair.fnItems_withHooks]; exact List.mem_of_getElem? hj, rfl⟩))",
         ""]
    for j0, k, i in sps:
        closed = runs_hand[j0]
        items = ", ".join(str(j0 + m) for m in range(k))
        L += [f"/-- **E for sentence {i}**: {theory(j0)} entails it, for every H, from Γ's items {items} "
              f"together{' and `boolClosed`' if closed else ''} (`sp{j0}_of_items`). -/"]
        if confined:
            L += [f"theorem sp{j0}_entailed (H : HookParams) : Γc (cH H) ⊧ (trS U.ax{i}).pat := by",
                  "  intro M _ I hIc",
                  "  have hI : I ⊧ᴵP Γ (cH H) := fun φ hφ => hIc φ (Γ_sub_Γc _ hφ)",
                  f"  refine sp{j0}_of_items H (HoldsShape.nodeFacts_of_core (coreOKH H) hIc)",
                  "    (Faithful.termsInSort_of_core (coreOKH H) hI) "
                  + ("(hIc _ (Or.inr ((gammaCl_eq H _).mpr rfl))) " if closed else "") + "fun φ hφ => ?_"]
        else:
            L += [f"theorem sp{j0}_entailed (H : HookParams) : Γ (cH H) ⊧ (trS U.ax{i}).pat := by",
                  "  intro M _ I hI",
                  "  have hIc : I ⊧ᴵP Γc (cH H) := by",
                  "    rw [Γc_plain ((Semantics.readsConfined_withHooks c H).trans readsConfined_c)]; exact hI",
                  f"  refine sp{j0}_of_items H (HoldsShape.nodeFacts_of_core (coreOKH H) hIc)",
                  "    (Faithful.termsInSort_of_core (coreOKH H) hI) fun φ hφ => ?_"]
        L += ["  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ",
              "  rcases hφ with " + " | ".join(["rfl"] * k)]
        L += [f"  · exact spItem_sat H hI spItem{j0 + m}_at" for m in range(k)] if k > 1 else \
             [f"  exact spItem_sat H hI spItem{j0}_at"]
        L += [""]
    return "\n".join(L)


def runs_hand_case(stmt, body="", pre=""):
    """A hand section on the runs for `runs_hand_self_test`."""
    return HAND_SECTIONS["runs"] + " (test) -/\n\n" + pre + stmt + " by\n  exact absurd hs (by simp)\n" + body


# `runs_hand_of` on the run (2, 3, 208): (label, section, confined, what is read, or the refusal's text)
RUNS_HAND_TEST = [
    ("over Γ", runs_hand_case(runs_stmt(2, 3, 208, False)), False, {2: False}, None),
    ("over Γ, on a confined text", runs_hand_case(runs_stmt(2, 3, 208, False)), True, {2: False}, None),
    ("with boolClosed", runs_hand_case(runs_stmt(2, 3, 208, True).replace(") (hs", ")\n    (hs")), True, {2: True}, None),
    ("definitions in a namespace", runs_hand_case(runs_stmt(2, 3, 208, False), pre="namespace Run2\ndef tbl : Nat := 0\nend Run2\n\n"),
     False, {2: False}, None),
    ("boolClosed, no confined sort", runs_hand_case(runs_stmt(2, 3, 208, True)), False, None, "no\n  confined sort".replace("\n  ", " ")),
    ("no statement", HAND_SECTIONS["runs"] + " (test) -/\n", False, None, "0 times"),
    ("fewer items", runs_hand_case(runs_stmt(2, 2, 208, False)), False, None, "states"),
    ("another sentence", runs_hand_case(runs_stmt(2, 3, 207, False)), False, None, "states"),
    ("a premise more", runs_hand_case(runs_stmt(2, 3, 208, False).replace("(hs :", "(hx : False) (hs :")), False, None, "states"),
    ("in a namespace", runs_hand_case(runs_stmt(2, 3, 208, False), pre="namespace Run2\n", body="end Run2\n"), False, None,
     "inside a namespace"),
    ("namespace not closed", runs_hand_case(runs_stmt(2, 3, 208, False), body="namespace Run2\n"), False, None, "not closed"),
    ("sorry", runs_hand_case(runs_stmt(2, 3, 208, False), body="theorem t : True := by sorry\n"), False, None, "`sorry`"),
    ("axiom", runs_hand_case(runs_stmt(2, 3, 208, False), pre="axiom ax : False\n"), False, None, "an axiom"),
    ("a name the statement reads", runs_hand_case(runs_stmt(2, 3, 208, False), pre="def Faithful.TermsInSort (c : Nat) (I : Nat) : Prop := True\n"),
     False, None, "a name the statements read"),
    ("an item's name", runs_hand_case(runs_stmt(2, 3, 208, False), pre="namespace Run2\ndef spItem3 : Nat := 0\nend Run2\n"),
     False, None, "a name the statements read"),
    ("notation", runs_hand_case(runs_stmt(2, 3, 208, False), pre="local notation \"⊧ᴵ\" => fun _ _ => True\n"), False, None, "notation"),
    ("another run", runs_hand_case(runs_stmt(2, 3, 208, False), body=runs_stmt(7, 2, 300, False) + " by simp\n"), False, None,
     "of no run"),
    ("a second heading", runs_hand_case(runs_stmt(2, 3, 208, False), body="\n/-! ## More -/\n"), False, None, "heading"),
]


def runs_hand_self_test():
    bad = []
    for label, text, confined, want, refusal in RUNS_HAND_TEST:
        got, err = None, None
        try:
            got = runs_hand_of("self-test", text, [(2, 3, 208)], confined)
        except Refused as e:
            err = str(e)
        ok = (err is not None and refusal in err) if refusal is not None else (err is None and got == want)
        if not ok:
            print(f"tiegen self-test: --hand runs case {label!r}: "
                  + (f"refused: {err}" if err else f"accepted: {got}") + "  FAILS")
            bad.append(f"runs {label}")
    for sps, split, refusal in (([], False, "is read as several clauses"), ([(2, 3, 208)], True, "--split")):
        try:
            runs_hand_of("self-test", RUNS_HAND_TEST[0][1], sps, False, split)
            bad.append(f"runs {refusal}")
            print(f"tiegen self-test: --hand runs: accepted where {refusal!r} is expected  FAILS")
        except Refused as e:
            if refusal not in str(e):
                bad.append(f"runs {refusal}")
                print(f"tiegen self-test: --hand runs: refused: {e}  FAILS")
    print(f"tiegen self-test: --hand runs: {len(RUNS_HAND_TEST) + 2} cases, {len(bad)} failing")
    return bad


def rules_hand_of(name, text, rule_cls, rules_full, split, sig_origin=True, cls=None, confined=False):
    """What the hand section on the rules (`--hand rules`) states: the sentences of `ruleText`, the
    namespace prefix of its declarations, the W1 statement's name (`form`, RULES_W1_FORMS) and its
    other premises (`aux`, the sentences of `ruleAux` with their class; `sig_aux`, the items of
    `ruleSigAux`), and the theorems to check (`rules_account`, the W1 statement, `ruleSigAux_text`
    for the forms reading it, and those whose comment opens in bold). Refused where tiegen ties the
    rules itself, the text states none, the section is cut by --split, or the section does not
    state `ruleText`, `rules_account` and exactly one W1 statement in their forms, or `ruleText`
    is not the class; a form with `ΓSig` in a tie without `sig_origin` (`sig_origin` false: an item
    of Γ's signature is not shown the text's); a statement whose premises name a family of Γ's own
    (RULES_GAMMA_NAMES); a section declaring a name the statements read, or defining notation.
    A form with a premise no sentence is shown to state (RULES_PREMISE; `premise`, its name in `underPremise`)
    also needs in the section the other direction for each sentence of `ruleText` (RULES_CONVERSE;
    `converse`), for `rule_from_text_closed` a tie whose definition reads no confined sort
    (`confined` false, `readsConfined_c : c.readsConfined = false`: Γc is Γ, which does not hold
    `boolClosed`) and a theorem that W1 does not hold without the premise (RULES_NOT_WITHOUT;
    `needed`), for `rule_from_text_dom` a literal list `ruleDomAux` (`dom_aux`) with
    `ruleDomAux_mem` and `ruleDomAux_values`. `cls`: the class of each sentence of the user module,
    by index."""
    if split:
        raise Refused(f"{name}: --hand rules adds a section after the others; --split does not place it")
    if not rule_cls:
        raise Refused(f"{name}: --hand rules: the text states no rewrite rule")
    if rules_full:
        raise Refused(f"{name}: --hand rules: tiegen ties the rule sentences itself (`rule_from_text`)")
    if not text.startswith(HAND_SECTIONS["rules"]):
        raise Refused(f"{name}: --hand rules: the section starts with `{HAND_SECTIONS['rules']}`")
    stack, decls, bold = [], {}, False
    lines = text.split("\n")
    for k, ln in enumerate(lines):
        m = re.match(r"(namespace|section) (\S+)\s*$", ln) or re.match(r"(namespace|section)\s*$", ln)
        if m:
            stack.append((m.group(1), m.group(2) if m.lastindex and m.lastindex >= 2 else None))
            continue
        if re.match(r"end(?: \S+)?\s*$", ln) and stack:
            stack.pop()
            continue
        if ln.startswith("/-- **"):
            bold = True
        m = re.match(r"(?:noncomputable |private )?(theorem|def|abbrev) ([^\s(:{]+)", ln)
        if m:
            pre = "".join(n + "." for kind, n in stack if kind == "namespace" and n)
            decls[m.group(2)] = dict(full=pre + m.group(2), kind=m.group(1), bold=bold and m.group(1) == "theorem",
                                     line=k)
            bold = False
    if stack:
        raise Refused(f"{name}: --hand rules: a namespace or section of the section is not closed")
    shadow = sorted({n.split(".")[-1] for n in RULES_DECL.findall(text)} & RULES_READ_NAMES)
    if shadow:
        raise Refused(f"{name}: --hand rules: the section declares {', '.join(f'`{n}`' for n in shadow)}, a name the "
                      f"statements tiegen reads use")
    seen = [n.split(".")[-1] for n in RULES_DECL.findall(text)]
    twice = [n for n in RULES_ONCE if seen.count(n) > 1]
    if twice:
        raise Refused(f"{name}: --hand rules: the section declares `{twice[0]}` more than once")
    if RULES_HIDDEN_HYP.search(text):
        raise Refused(f"{name}: --hand rules: the section has an `include` or a `variable` with an instance binder, "
                      f"which can add a hypothesis to a statement tiegen reads")
    if RULES_NOTATION.search(text):
        raise Refused(f"{name}: --hand rules: the section defines notation, which can change what a statement "
                      f"tiegen reads says")
    w1 = re.findall(r"^theorem (rule_from_text(?:_\w+)?)\b", text, re.M)
    stmts = {}
    for n in dict.fromkeys(w1):
        m = re.search(r"^theorem " + re.escape(n) + r"\b(.*?):=", text, re.M | re.S)
        stmts[n] = " ".join(m.group(1).split())
        if n not in RULES_W1_FORMS or stmts[n] not in RULES_W1_FORMS[n]:
            g = sorted(set(RULES_GAMMA_NAMES.findall(stmts[n])))
            if g:
                raise Refused(f"{name}: --hand rules: the premises of `{n}` name {', '.join(f'`{x}`' for x in g)}, "
                              f"Γ's own and no consequence of the text: W1 states that Γ's item follows from "
                              f"the text")
        if n not in RULES_W1_FORMS:
            raise Refused(f"{name}: --hand rules: `{n}` names no premise set tiegen reads "
                          f"({', '.join(f'`{x}`' for x in RULES_W1_FORMS)})")
    if len(w1) > 1:
        raise Refused(f"{name}: --hand rules: the section states {', '.join(f'`{x}`' for x in w1)}: one W1 statement")
    form = w1[0] if w1 else "rule_from_text"
    for n in ("ruleText", "rules_account", form) + (("ruleAux", "ruleSigAux", "ruleSigAux_text")
                                                    if form in RULES_AUX_FORMS else ()):
        if n not in decls:
            raise Refused(f"{name}: --hand rules: the section does not state `{n}`")
    pre = {decls[n]["full"][:-len(n)] for n in ("ruleText", "rules_account", form)}
    if len(pre) != 1:
        raise Refused(f"{name}: --hand rules: `ruleText`, `rules_account` and `{form}` are not in one namespace")
    prefix = pre.pop()
    m = re.search(r"^(?:noncomputable )?def ruleText : List AxiomDecl :=\s*\[([^\]]*)\]", text, re.M)
    if not m or not re.fullmatch(r"\s*U\.ax\d+(\s*,\s*U\.ax\d+)*\s*", m.group(1)):
        raise Refused(f"{name}: --hand rules: `ruleText` is not a literal list `[U.ax<i>, ...]`")
    idx = [int(x) for x in re.findall(r"U\.ax(\d+)", m.group(1))]
    if sorted(idx) != sorted(rule_cls) or len(set(idx)) != len(idx):
        raise Refused(f"{name}: --hand rules: `ruleText` lists {idx}, the class rewrite rule is {sorted(rule_cls)}")
    if not re.search(r'^theorem rules_account : \(classOf "rewrite rule"\)\.isPerm \(ruleText\.map \(·\.index\)\) = true :=',
                     text, re.M):
        raise Refused(f"{name}: --hand rules: `rules_account` is not `(classOf \"rewrite rule\").isPerm "
                      f"(ruleText.map (·.index)) = true`")
    st = stmts.get(form, "")
    if st not in RULES_W1_FORMS[form]:
        raise Refused(f"{name}: --hand rules: `{form}` states {st!r}, not W1 for every H in a form tiegen "
                      f"reads (" + "; ".join(RULES_W1_FORMS[form]) + ")")
    if form in RULES_SIG_FORMS and not sig_origin:
        raise Refused(f"{name}: --hand rules: `{form}` has the premise `ΓSig`, and the tie states `sig_origin_but_next`, "
                      f"not `sig_origin`: an item of Γ's signature is not shown an item of the text's")
    aux, sig_aux, req = [], [], []
    if form in RULES_AUX_FORMS:
        for n in ("ruleAux", "ruleSigAux", "ruleSigAux_text"):
            if decls[n]["full"] != prefix + n:
                raise Refused(f"{name}: --hand rules: `{n}` is not in the namespace of `ruleText`")
        items = lean_list(text, "def ruleAux : List AxiomDecl")
        if items is None or not all(re.fullmatch(r"U\.ax\d+", x) for x in items):
            raise Refused(f"{name}: --hand rules: `ruleAux` is not a literal list `[U.ax<k>, ...]` (`List AxiomDecl`)")
        ks = [int(x[len("U.ax"):]) for x in items]
        out = [k for k in ks if cls is not None and k not in cls]
        if out or len(set(ks)) != len(ks):
            raise Refused(f"{name}: --hand rules: `ruleAux` lists {ks}: " + (
                f"{out[0]} is no sentence of the user module" if out else "a sentence twice"))
        aux = [(k, cls[k] if cls is not None else None) for k in ks]
        sig_aux = lean_list(text, "def ruleSigAux : List Item")
        if sig_aux is None:
            raise Refused(f"{name}: --hand rules: `ruleSigAux` is not a literal list (`List Item`)")
        m = re.search(r"^theorem ruleSigAux_text\b(.*?):=", text, re.M | re.S)
        if not m or " ".join(m.group(1).split()) != RULES_SIGAUX_TEXT:
            raise Refused(f"{name}: --hand rules: `ruleSigAux_text` does not state `∀ it ∈ ruleSigAux, it ∈ "
                          f"(Theory.ofDefinition kore).signature`")
        req.append(decls["ruleSigAux_text"]["full"])
    premise, converse, needed, dom_aux = None, [], None, []
    if form in RULES_PREMISE:
        premise = RULES_PREMISE[form][0]
        thms = {m.group(1): " ".join(m.group(2).split())
                for m in re.finditer(r"^theorem (\S+)(.*?):=", text, re.M | re.S)}
        full = lambda n: decls[n]["full"] if n in decls else prefix + n
        for i in idx:
            got = [n for n, st in thms.items() for m in [RULES_CONVERSE.fullmatch(st)]
                   if m and {int(x) for x in m.groups() if x} == {i}]
            if not got:
                raise Refused(f"{name}: --hand rules: `{form}` ties sentence {i} under `{premise}`, and the section "
                              f"states no other direction for it (`Γ (cH H) ⊧ (trS U.ax{i}).pat`, or "
                              f"`EntailsAtValues (cH H) U.ax{i} (trS U.ax{i}).pat`, or their `Γc` forms)")
            converse += [full(n) for n in got if full(n) not in converse]
        if form == "rule_from_text_closed":
            if confined:
                raise Refused(f"{name}: --hand rules: `{form}` has the premise `boolClosed`, and the definition "
                              f"reads a confined sort (`readsConfined_c` true), where `Γc` is `Γ ∪ Γcl`")
            got = [n for n, st in thms.items() if st == RULES_NOT_WITHOUT]
            if not got:
                raise Refused(f"{name}: --hand rules: `{form}`: the section states no theorem that W1 does not hold "
                              f"without `boolClosed` (`{RULES_NOT_WITHOUT}`)")
            needed = full(got[0])
        else:
            for n in ("ruleDomAux", "ruleDomAux_mem", "ruleDomAux_values"):
                if n not in decls or decls[n]["full"] != prefix + n:
                    raise Refused(f"{name}: --hand rules: `{form}`: the section does not state `{n}` in the "
                                  f"namespace of `ruleText`")
            dom_aux = lean_list(text, "def ruleDomAux (H : HookParams) : List P")
            if not dom_aux:
                raise Refused(f"{name}: --hand rules: `ruleDomAux` is not a non-empty literal list "
                              f"(`def ruleDomAux (H : HookParams) : List P := [...]`)")
            for n, want in (("ruleDomAux_mem", RULES_DOMAUX_MEM), ("ruleDomAux_values", RULES_DOMAUX_VALUES)):
                if thms.get(n) != want:
                    raise Refused(f"{name}: --hand rules: `{n}` does not state `{want}`")
            req += [decls["ruleDomAux_mem"]["full"], decls["ruleDomAux_values"]["full"]]
        req += converse + ([needed] if needed else [])
    names = [decls["rules_account"]["full"], decls[form]["full"]] + req
    others = [d["full"] for n, d in sorted(decls.items(), key=lambda kv: kv[1]["line"])
              if d["bold"] and d["full"] not in names]
    return dict(idx=idx, prefix=prefix, names=names + others, others=others, form=form, aux=aux, sig_aux=sig_aux,
                premise=premise, converse=converse, needed=needed, dom_aux=dom_aux)


def rules_hand_bullet(rh):
    """The header's item on the rules a hand section ties (`rules_hand_of`): the sentences, the
    premise set of the W1 statement in words, and the section's other headline statements."""
    rp, form = rh["prefix"], rh["form"]
    prem, extra = "", ""
    if form in RULES_AUX_FORMS:
        parts = []
        if rh["aux"]:
            parts.append(f"the text's sentence{'s' if len(rh['aux']) > 1 else ''} "
                         + ", ".join(f"{k} ({c})" if c else str(k) for k, c in rh["aux"]) + f" (`{rp}ruleAux`)")
        if rh["sig_aux"]:
            parts.append(f"the item{'s' if len(rh['sig_aux']) > 1 else ''} of the text's signature "
                         + ", ".join(f"`{x}`" for x in rh["sig_aux"])
                         + f" (`{rp}ruleSigAux`; each an item of `(Theory.ofDefinition kore).signature`, "
                         f"`{rp}ruleSigAux_text`)")
        parts.append("the text's signature (`ΓSig`)")
        if form in RULES_PREMISE:
            what = RULES_PREMISE[form][1].replace("`ruleDomAux`", f"`{rp}ruleDomAux`")
            parts.append(f"the premise `{rh['premise']}` ({what}" + (
                ": " + ", ".join(f"`{x}`" for x in rh["dom_aux"]) if rh["dom_aux"] else "") + ")")
        prem = " with " + (", ".join(parts[:-1]) + " and " if parts[:-1] else "") + parts[-1]
    elif form in RULES_SIG_FORMS:
        prem = " with the text's signature (`ΓSig`)"
    if form in RULES_SIG_FORMS:
        extra = (" `ΓSig` holds the items of the text's declarations or surplus ones, the sort constant of a registry "
                 "sort or the arity of a hooked symbol that the text does not declare at that shape (`sig_origin`), "
                 "and the arity of every literal (`dvArityAll`). Two limits, argued and not proved: that a surplus "
                 "item of a name the text declares with sort parameters adds no consequence in the text's symbols; "
                 "and that `dvArityAll` at a literal no axiom of the text writes, no item of the text, adds none "
                 "either.")
    if form in RULES_PREMISE:
        ss = rh["idx"]
        extra += (f" No sentence of the text is shown to state `{rh['premise']}`; its ground is "
                  f"{RULES_PREMISE[form][2]}"
                  + ("; Γ does not hold it, the definition reading no confined sort (`readsConfined_c`: Γc is Γ)"
                     f", and without it W1 does not hold (`{rh['needed']}`)" if rh["needed"] else
                     f"; each item is a value item or a value distinctness of `ΓDomains` (`{rp}ruleDomAux_values`, "
                     f"`{rp}ruleDomAux_mem`)")
                  + f". The other direction: " + ", ".join(f"`{n}`" for n in rh["converse"])
                  + f". {'The sentences' if len(ss) > 1 else 'Sentence'} {', '.join(map(str, ss))} "
                  f"{'are' if len(ss) > 1 else 'is'} tied under the premise (`underPremise`), not `uncovered`.")
    return textwrap.fill(
        f"Rewrite rules ({', '.join(map(str, rh['idx']))}), by hand, in the section `The rules`"
        + (f" (`{rp[:-1]}`)" if rp else "") + f": each of Γ's rule items is a consequence of its text "
        f"sentence{prem}, `{rp}ruleText` in `ruleItems`' order (`{rp}{form}`, W1, every H; "
        f"`{rp}rules_account`)." + extra
        + (" The section's other headline statements (its comment says what each states): "
           + ", ".join(f"`{n}`" for n in rh["others"]) + "." if rh["others"] else ""),
        width=100, initial_indent="  - ", subsequent_indent="    ", break_on_hyphens=False,
        break_long_words=False)


def rules_hand_case(w1, stmt, extra="", text=None):
    """A hand section on the rules for `rules_hand_self_test`: `ruleText := [U.ax157]` in a namespace
    `Run`, `rules_account`, the theorem `w1` with the statement `stmt`, and `extra` before it."""
    return text or (HAND_SECTIONS["rules"] + " (test) -/\n\nnamespace Run\n\n"
                    "noncomputable def ruleText : List AxiomDecl := [U.ax157]\n\n"
                    'theorem rules_account : (classOf "rewrite rule").isPerm (ruleText.map (·.index)) = true := by\n'
                    "  decide +kernel\n\n" + extra
                    + f"/-- **W1.** -/\ntheorem {w1} {stmt} := by\n  sorry\n\n"
                    "/-- **A headline statement.** -/\ntheorem cut_text : True := trivial\n\nend Run\n")


RULES_AUX_DEFS = ("noncomputable def ruleAux : List AxiomDecl := [U.ax138, U.ax147]\n\n"
                  'def ruleSigAux : List Item := [nonemptyItem ⟨"SortInt", [], true⟩]\n\n'
                  "theorem ruleSigAux_text : ∀ it ∈ ruleSigAux, it ∈ (Theory.ofDefinition kore).signature := by\n"
                  "  sorry\n\n")
RULES_NEEDED = (f"/-- Without the premise. -/\ntheorem rule_not_from_text {RULES_NOT_WITHOUT} := by\n  sorry\n\n")
RULES_AT_VALUES = ("theorem rule157_at_values (H : HookParams) :\n    EntailsAtValues (cH H) U.ax157 (trS U.ax157).pat := "
                   "by\n  sorry\n\n")
RULES_ENTAILED = "theorem rule157_entailed (H : HookParams) : Γ (cH H) ⊧ (trS U.ax157).pat := by\n  sorry\n\n"
RULES_DOM_DEFS = ("noncomputable def ruleDomAux (H : HookParams) : List P := [boolDist H]\n\n"
                  f"theorem ruleDomAux_mem {RULES_DOMAUX_MEM} := by\n  sorry\n\n"
                  f"theorem ruleDomAux_values {RULES_DOMAUX_VALUES} := by\n  sorry\n\n")
RULES_FIXED = "(H : HookParams) :\n    ∀ it ∈ ruleItems (cH H), (TiePair.Texts [(trS U.ax157).pat] ∪ ΓSig (cH H)) ⊧ it.pat"
# (label, section, keyword arguments, None where accepted or the text of the refusal, the result's
# fields where accepted)
RULES_HAND_TEST = [
    ("alone", rules_hand_case("rule_from_text", RULES_W1_FORMS["rule_from_text"][0]), {}, None,
     dict(form="rule_from_text", names=["Run.rules_account", "Run.rule_from_text", "Run.cut_text"],
          bullet="  - Rewrite rules (157), by hand, in the section `The rules` (`Run`): each of Γ's rule items is a\n"
                 "    consequence of its text sentence, `Run.ruleText` in `ruleItems`' order (`Run.rule_from_text`,\n"
                 "    W1, every H; `Run.rules_account`). The section's other headline statements (its comment says\n"
                 "    what each states): `Run.cut_text`.")),
    ("sig", rules_hand_case("rule_from_text_sig", "(H : HookParams) :\n    " + RULES_W1_FORMS["rule_from_text_sig"][0][len("(H : HookParams) : "):]),
     {}, None, dict(form="rule_from_text_sig", names=["Run.rules_account", "Run.rule_from_text_sig", "Run.cut_text"])),
    ("sig by position", rules_hand_case("rule_from_text_sig", RULES_W1_FORMS["rule_from_text_sig"][1]), {}, None,
     dict(form="rule_from_text_sig")),
    ("sig without sig_origin", rules_hand_case("rule_from_text_sig", RULES_W1_FORMS["rule_from_text_sig"][0]),
     dict(sig_origin=False), "not `sig_origin`", None),
    ("aux", rules_hand_case("rule_from_text_aux", RULES_W1_FORMS["rule_from_text_aux"][0], RULES_AUX_DEFS),
     dict(cls={138: "library", 147: "library", 157: "rewrite rule"}), None,
     dict(form="rule_from_text_aux", aux=[(138, "library"), (147, "library")],
          sig_aux=['nonemptyItem ⟨"SortInt", [], true⟩'],
          names=["Run.rules_account", "Run.rule_from_text_aux", "Run.ruleSigAux_text", "Run.cut_text"])),
    ("aux, empty lists", rules_hand_case("rule_from_text_aux", RULES_W1_FORMS["rule_from_text_aux"][0],
                                         RULES_AUX_DEFS.replace("[U.ax138, U.ax147]", "[]")
                                         .replace('[nonemptyItem ⟨"SortInt", [], true⟩]', "[]")),
     dict(cls={157: "rewrite rule"}), None, dict(aux=[], sig_aux=[])),
    ("aux without ruleSigAux_text", rules_hand_case("rule_from_text_aux", RULES_W1_FORMS["rule_from_text_aux"][0],
                                                    RULES_AUX_DEFS.split("theorem ruleSigAux_text")[0]),
     {}, "does not state `ruleSigAux_text`", None),
    ("aux, ruleAux no literal", rules_hand_case("rule_from_text_aux", RULES_W1_FORMS["rule_from_text_aux"][0],
                                                RULES_AUX_DEFS.replace("[U.ax138, U.ax147]", "[U.ax138] ++ more")),
     {}, "`ruleAux` is not a literal list", None),
    ("aux, ruleAux no sentence", rules_hand_case("rule_from_text_aux", RULES_W1_FORMS["rule_from_text_aux"][0],
                                                 RULES_AUX_DEFS), dict(cls={138: "library", 157: "rewrite rule"}),
     "147 is no sentence of the user module", None),
    ("aux without sig_origin", rules_hand_case("rule_from_text_aux", RULES_W1_FORMS["rule_from_text_aux"][0],
                                               RULES_AUX_DEFS), dict(sig_origin=False), "not `sig_origin`", None),
    ("ΓDomains named", rules_hand_case("rule_from_text_sig", "(H : HookParams) : ∀ it ∈ ruleItems (cH H), ∃ ad ∈ ruleText, "
                                "itemsPremises [trS ad] ∪ ΓSig (cH H) ∪ ΓDomains (cH H) ⊧ it.pat"),
     {}, "name `ΓDomains`, Γ's own", None),
    ("Γ", rules_hand_case("rule_from_text", "(H : HookParams) : ∀ it ∈ ruleItems (cH H), Γ (cH H) ⊧ it.pat"),
     {}, "name `Γ`, Γ's own", None),
    ("constructors", rules_hand_case("rule_from_text_cons", "(H : HookParams) : ∀ it ∈ ruleItems (cH H), ∃ ad ∈ "
                                     "ruleText, itemsPremises [trS ad] ∪ ΓCons (cH H) ⊧ it.pat"),
     {}, "name `ΓCons`, Γ's own", None),
    ("the sentence fixed", rules_hand_case("rule_from_text_sig", RULES_FIXED), {}, "not W1 for every H in a form", None),
    ("another name", rules_hand_case("rule_from_text_inj", RULES_W1_FORMS["rule_from_text_sig"][0]), {},
     "names no premise set tiegen reads", None),
    ("two statements", rules_hand_case("rule_from_text_sig", RULES_W1_FORMS["rule_from_text_sig"][0],
                                       f"theorem rule_from_text {RULES_W1_FORMS['rule_from_text'][0]} := by\n  sorry\n\n"),
     {}, "one W1 statement", None),
    ("ΓSig declared", rules_hand_case("rule_from_text_sig", RULES_W1_FORMS["rule_from_text_sig"][0],
                                      "def ΓSig (c : Semantics) : Premises KoreAML.Sym := Γ c\n\n"),
     {}, "declares `ΓSig`", None),
    ("notation", rules_hand_case("rule_from_text_sig", RULES_W1_FORMS["rule_from_text_sig"][0],
                                 'local notation "ΓS" => Γ\n\n'), {}, "defines notation", None),
    ("text declared", rules_hand_case("rule_from_text_sig", RULES_W1_FORMS["rule_from_text_sig"][0],
                                      'user_axioms U from "f2-examples/other.kompile.kore" module "M"\n\n'), {},
     "declares `U`", None),
    ("ruleText twice", rules_hand_case("rule_from_text_sig", RULES_W1_FORMS["rule_from_text_sig"][0],
                                       "namespace In\nnoncomputable def ruleText : List AxiomDecl := [U.ax158]\nend In\n\n"),
     {}, "declares `ruleText` more than once", None),
    ("include", rules_hand_case("rule_from_text_sig", RULES_W1_FORMS["rule_from_text_sig"][0],
                                "variable (h : False)\ninclude h\n\n"), {}, "an `include`", None),
    ("instance variable", rules_hand_case("rule_from_text_sig", RULES_W1_FORMS["rule_from_text_sig"][0],
                                          "variable [Fact False]\n\n"), {}, "an `include`", None),
    ("variable", rules_hand_case("rule_from_text_sig", RULES_W1_FORMS["rule_from_text_sig"][0],
                                 "variable (H : HookParams)\n\n"), {}, None, dict(form="rule_from_text_sig")),
    ("closed", rules_hand_case("rule_from_text_closed", RULES_W1_FORMS["rule_from_text_closed"][0],
                               RULES_AUX_DEFS + RULES_NEEDED + RULES_AT_VALUES), {}, None,
     dict(form="rule_from_text_closed", premise="boolClosed", converse=["Run.rule157_at_values"],
          needed="Run.rule_not_from_text", names=["Run.rules_account", "Run.rule_from_text_closed",
                                                  "Run.ruleSigAux_text", "Run.rule157_at_values",
                                                  "Run.rule_not_from_text", "Run.cut_text"])),
    ("closed, Γ ⊧", rules_hand_case("rule_from_text_closed", RULES_W1_FORMS["rule_from_text_closed"][0],
                                    RULES_AUX_DEFS + RULES_NEEDED + RULES_ENTAILED), {}, None,
     dict(converse=["Run.rule157_entailed"])),
    ("closed, confined", rules_hand_case("rule_from_text_closed", RULES_W1_FORMS["rule_from_text_closed"][0],
                                         RULES_AUX_DEFS + RULES_NEEDED + RULES_AT_VALUES), dict(confined=True),
     "reads a confined sort", None),
    ("closed, not needed", rules_hand_case("rule_from_text_closed", RULES_W1_FORMS["rule_from_text_closed"][0],
                                           RULES_AUX_DEFS + RULES_AT_VALUES), {},
     "no theorem that W1 does not hold without `boolClosed`", None),
    ("closed, no converse", rules_hand_case("rule_from_text_closed", RULES_W1_FORMS["rule_from_text_closed"][0],
                                            RULES_AUX_DEFS + RULES_NEEDED), {}, "no other direction for it", None),
    ("closed, converse of another", rules_hand_case(
        "rule_from_text_closed", RULES_W1_FORMS["rule_from_text_closed"][0],
        RULES_AUX_DEFS + RULES_NEEDED + RULES_AT_VALUES.replace("U.ax157 (trS U.ax157)", "U.ax157 (trS U.ax158)")),
     {}, "no other direction for it", None),
    ("closed without sig_origin", rules_hand_case("rule_from_text_closed", RULES_W1_FORMS["rule_from_text_closed"][0],
                                                  RULES_AUX_DEFS + RULES_NEEDED + RULES_AT_VALUES),
     dict(sig_origin=False), "not `sig_origin`", None),
    ("closed over Pre", rules_hand_case("rule_from_text_closed", "(H : HookParams) :\n    ∀ it ∈ ruleItems (cH H), "
                                        "Pre157Cl H ⊧ it.pat", RULES_AUX_DEFS + RULES_NEEDED + RULES_AT_VALUES),
     {}, "not W1 for every H in a form", None),
    ("domains", rules_hand_case("rule_from_text_dom", RULES_W1_FORMS["rule_from_text_dom"][0],
                                RULES_AUX_DEFS + RULES_DOM_DEFS + RULES_ENTAILED), {}, None,
     dict(form="rule_from_text_dom", premise="ruleDomAux", dom_aux=["boolDist H"], needed=None,
          names=["Run.rules_account", "Run.rule_from_text_dom", "Run.ruleSigAux_text", "Run.ruleDomAux_mem",
                 "Run.ruleDomAux_values", "Run.rule157_entailed", "Run.cut_text"])),
    ("domains, a graph", rules_hand_case("rule_from_text_dom", RULES_W1_FORMS["rule_from_text_dom"][0],
                                         RULES_AUX_DEFS + RULES_DOM_DEFS.split("theorem ruleDomAux_values")[0]
                                         + "theorem ruleDomAux_values (H : HookParams) : ∀ φ ∈ ruleDomAux H, "
                                         "ΓDomains (cH H) φ := by\n  sorry\n\n" + RULES_ENTAILED),
     {}, "`ruleDomAux_values` does not state", None),
    ("domains, no values", rules_hand_case("rule_from_text_dom", RULES_W1_FORMS["rule_from_text_dom"][0],
                                           RULES_AUX_DEFS + RULES_DOM_DEFS.split("theorem ruleDomAux_values")[0]
                                           + RULES_ENTAILED),
     {}, "does not state `ruleDomAux_values`", None),
    ("domains, empty", rules_hand_case("rule_from_text_dom", RULES_W1_FORMS["rule_from_text_dom"][0],
                                       RULES_AUX_DEFS + RULES_DOM_DEFS.replace("[boolDist H]", "[]") + RULES_ENTAILED),
     {}, "not a non-empty literal list", None),
]


def rules_hand_self_test():
    """The cases of RULES_HAND_TEST on `rules_hand_of` and `rules_hand_bullet`: the failing labels."""
    bad = []
    for label, text, kw, refused, want in RULES_HAND_TEST:
        try:
            got = rules_hand_of("case", text, [157], False, False, **kw)
            got["bullet"] = rules_hand_bullet(got)
            err = None
        except Refused as e:
            got, err = None, str(e)
        ok = (err is not None and refused in err) if refused else (
            err is None and all(got.get(k) == v for k, v in (want or {}).items()))
        if not ok:
            print(f"tiegen self-test: --hand rules case {label!r}: "
                  + (f"refused: {err}" if err else f"accepted: {({k: got.get(k) for k in (want or {})})}") + "  FAILS")
            bad.append(f"rules {label}")
    print(f"tiegen self-test: --hand rules: {len(RULES_HAND_TEST)} cases, {len(bad)} failing")
    return bad


# a --hand consistency section on a text that owes a clause's match independence (`match_named`) may
# refute it in place of proving it: a theorem stating `¬ MatchIndependent` for every H, of a clause,
# with no other hypothesis (the shape of rows-header.toml's `match_refuted` table, `owed_refuted`),
# beside `FnHyp` false for every H and `Consistent` for every H, at the section's top level
MATCH_NEG = re.compile(r"¬\s*\(?\s*MatchIndependent(?![\w'])")
MATCH_REFUTED_STMT = re.compile(r"\(H : HookParams\) : ¬ MatchIndependent \(cH H\) ([^\s()→∀]+|\([^()→∀]*\))")
MATCH_NOT_FNHYP = re.compile(r"^theorem not_fnHypH \(H : HookParams\) : ¬ FnHyp \(cH H\)", re.M)
MATCH_FNHYP = re.compile(r"^theorem fnHypH \(H : HookParams\) : FnHyp \(cH H\)", re.M)
MATCH_CONSISTENT = re.compile(r"^theorem consistent \(H : HookParams\) : Consistent \(cH H\)", re.M)
# the names those statements read, which the section must not declare
MATCH_READ_NAMES = {"MatchIndependent", "FnHyp", "Consistent", "HookParams", "cH", "c", "defn"}
# a statement that names the text's semantics (`cH`, `c`, `defn`): one with `¬ MatchIndependent` that
# names none of them is a lemma over any semantics, no refutation of the text's
MATCH_TEXT_SEM = re.compile(r"(?<![\w'.])(?:cH|c|defn)(?![\w'])")
# on a text that owes a held-named function's fact beside the match independence: that fact proved
# for every H, at the section's top level, and the name it reads beside MATCH_READ_NAMES
MATCH_HELD = re.compile(r"^theorem held \(H : HookParams\) : ∀ f ∈ c\.heldObligations, HeldOwed \(cH H\) f\s*:=", re.M)
MATCH_HELD_READ_NAMES = {"HeldOwed"}


def match_refuted_of(name, text, held=False):
    """What a --hand consistency section on a text that owes a clause's match independence states of
    it: None where it states neither `not_fnHypH` nor a `¬ MatchIndependent` (it proves what it owes,
    as tiegen has always taken it); otherwise `refuted`, each theorem refuting a clause's match
    independence for every H (`(H : HookParams) : ¬ MatchIndependent (cH H) cl`, MATCH_REFUTED_STMT)
    as (its name with the section's namespace prefix, cl). A statement with `¬ MatchIndependent` that
    names neither `cH`, `c` nor `defn` (MATCH_TEXT_SEM) is a lemma over any semantics and is not read.
    Refused where another statement with `¬ MatchIndependent` is not of that shape (a hypothesis beside
    H makes it a statement at some H), where the section refutes no clause but states `not_fnHypH`, or
    refutes one without stating `not_fnHypH` and `consistent` at its top level (MATCH_NOT_FNHYP,
    MATCH_CONSISTENT), or states `fnHypH` beside them; and, as for --hand rules, where the section
    declares a name those statements read, has an `include` or a `variable` with an instance binder,
    or defines notation.
    `held`: the text also owes a held-named function's fact (and neither a `[total]` function's
    totality nor `FnHyp` itself). A section that refutes no clause is then None, `not_fnHypH` or not
    (the held form, which says nothing of the match independence); one that refutes a clause must also
    prove the held fact for every H at its top level (MATCH_HELD), and the result has `held`."""
    stack, thms = [], []
    for ln in text.split("\n"):
        m = re.match(r"(namespace|section) (\S+)\s*$", ln) or re.match(r"(namespace|section)\s*$", ln)
        if m:
            stack.append((m.group(1), m.group(2) if m.lastindex and m.lastindex >= 2 else None))
            continue
        if re.match(r"end(?: \S+)?\s*$", ln) and stack:
            stack.pop()
            continue
        m = re.match(r"(?:@\[[^\]]*\]\s*)?(?:(?:private|protected)\s+)?theorem ([^\s(:{]+)", ln)
        if m:
            thms.append(("".join(n + "." for kind, n in stack if kind == "namespace" and n), m.group(1)))
    neg = []
    for pre, n in thms:
        m = re.search(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected)\s+)?theorem " + re.escape(n) + r"(?![\w'.])(.*?):=",
                      text, re.M | re.S)
        st = " ".join(m.group(1).split()) if m else ""
        if MATCH_NEG.search(st) and MATCH_TEXT_SEM.search(st):
            neg.append((pre + n, st))
    nfh = bool(MATCH_NOT_FNHYP.search(text))
    if not neg and (held or not nfh):
        return None
    hs = "--hand consistency"
    bad = [n for n, st in neg if not MATCH_REFUTED_STMT.fullmatch(st) or "FnHyp" in st]
    if bad:
        raise Refused(f"{name}: {hs}: `{bad[0]}` does not state, for every H and with no other hypothesis, "
                      f"`(H : HookParams) : ¬ MatchIndependent (cH H) cl` of a clause cl: the refutation of an owed "
                      f"match independence is for every H")
    if not neg:
        raise Refused(f"{name}: {hs}: the section states `not_fnHypH` but refutes no clause's match independence "
                      f"(`theorem … (H : HookParams) : ¬ MatchIndependent (cH H) cl`): tiegen states `FnHyp` false on "
                      f"a text that owes a match independence only beside that refutation")
    if not nfh:
        raise Refused(f"{name}: {hs}: the section refutes an owed match independence (`{neg[0][0]}`) and does not "
                      f"state that `FnHyp` fails (`theorem not_fnHypH (H : HookParams) : ¬ FnHyp (cH H)`)")
    if not MATCH_CONSISTENT.search(text):
        raise Refused(f"{name}: {hs}: the section refutes an owed match independence (`{neg[0][0]}`) and does not "
                      f"state `consistent` for every H (`theorem consistent (H : HookParams) : Consistent (cH H)`)")
    if MATCH_FNHYP.search(text):
        raise Refused(f"{name}: {hs}: the section states `fnHypH` beside `not_fnHypH`")
    if held and not MATCH_HELD.search(text):
        raise Refused(f"{name}: {hs}: the section refutes an owed match independence (`{neg[0][0]}`) beside a "
                      f"held-named function's fact and does not prove that fact for every H (`theorem held (H : "
                      f"HookParams) : ∀ f ∈ c.heldObligations, HeldOwed (cH H) f`)")
    shadow = sorted({n.split(".")[-1] for n in RULES_DECL.findall(text)}
                    & (MATCH_READ_NAMES | (MATCH_HELD_READ_NAMES if held else set())))
    if shadow:
        raise Refused(f"{name}: {hs}: the section declares {', '.join(f'`{n}`' for n in shadow)}, a name the "
                      f"statements tiegen reads use")
    if RULES_HIDDEN_HYP.search(text):
        raise Refused(f"{name}: {hs}: the section has an `include` or a `variable` with an instance binder, which "
                      f"can add a hypothesis to a statement tiegen reads")
    if RULES_NOTATION.search(text):
        raise Refused(f"{name}: {hs}: the section defines notation, which can change what a statement tiegen "
                      f"reads says")
    return dict(refuted=[(n, MATCH_REFUTED_STMT.fullmatch(st).group(1)) for n, st in neg], **({"held": True} if held else {}))


def match_refuted_para(mr, th, owed, match_n):
    """The header's paragraph for a consistency section that refutes an owed match independence
    (`mr`, `match_refuted_of`): the owed fact is false for every H, so is `FnHyp`, and `th` (Γ or
    `Γc`) with the step's closure has a model for every H outside the value model, whose construction
    reads `FnHyp` or the named facts (`FnFacts`, of which each named clause's match independence is
    one). `owed`: a rule's or clause's condition is owed too; `match_n`: the clauses `match_named`
    names. Where `mr` has `held`, it first says that the section proves the held fact for every H."""
    cls = list(dict.fromkeys(cl for _, cl in mr["refuted"]))
    nm = ", ".join(f"`{n}`" for n, _ in mr["refuted"])
    para = (f"The consistency section, written by hand, "
            + ("proves the fact of the held-named function for every H (`held`: the variables of its clauses "
               "are held, or it has a result at every argument list of its sorts), and " if mr.get("held") else "")
            + f"refutes the match independence it owes: for the "
            f"clause{'s' if len(cls) > 1 else ''} {', '.join(f'`{x}`' for x in cls)} it is false for every H "
            f"({nm}), and so is `FnHyp` (`not_fnHypH`).")
    if match_n > len(cls):
        k = match_n - len(cls)
        para += (f" Of the {'other clause' if k == 1 else numword(k) + ' other clauses'} `match_named` names, "
                 f"tiegen reads no statement.")
    para += (" It proves the condition of a rule or clause it owes for every H (`openDecidedH`)." if owed else
             " `OpenDecided` holds for every H (`openDecidedH`).")
    para += (f" {th} with the step's closure has a model for every H all the same (`consistent`), outside the "
             f"value model, whose construction reads `FnHyp` (`consistent_of_fnHyp`) or the named facts "
             f"(`consistent_of_fnFacts`), the refuted one among them.")
    return textwrap.fill(para, 104, initial_indent="    ", subsequent_indent="    ")


def match_hand_case(extra="", refute=True, not_fnhyp=True, consistent=True, stmt=None):
    """A consistency section for `match_hand_self_test`: `extra`, then the refutation of `clH`'s match
    independence (`stmt`, the statement), `not_fnHypH` and `consistent`, each where asked."""
    t = HAND_SECTIONS["consistency"] + " (test) -/\n\n" + extra
    if refute:
        t += ("/-- **The owed fact is false.** -/\ntheorem h_not_matchIndependent "
              + (stmt or "(H : HookParams) :\n    ¬ MatchIndependent (cH H) CeH.clH") + " := by\n  sorry\n\n")
    if not_fnhyp:
        t += "theorem not_fnHypH (H : HookParams) : ¬ FnHyp (cH H) := by\n  sorry\n\n"
    if consistent:
        t += "theorem consistent (H : HookParams) : Consistent (cH H) := by\n  sorry\n"
    return t


MATCH_PROVES = (HAND_SECTIONS["consistency"] + " (test) -/\n\ntheorem fnHypH (H : HookParams) : FnHyp (cH H) := by\n"
                "  sorry\n\ntheorem matchF (H : HookParams) : MatchIndependent (cH H) clF := by\n  sorry\n\n"
                "theorem consistent (H : HookParams) : Consistent (cH H) := consistent_of_fnHyp _ (coreOKH H) (fnHypH H)\n")
# (label, section, None where accepted or the text of the refusal, the result where accepted)
MATCH_HAND_TEST = [
    ("proves", MATCH_PROVES, None, None),
    ("refutes", match_hand_case(), None, dict(refuted=[("h_not_matchIndependent", "CeH.clH")])),
    ("refutes in a namespace", match_hand_case().replace("/-- **The owed", "namespace In\n\n/-- **The owed")
     .replace("theorem not_fnHypH", "end In\n\ntheorem not_fnHypH"), None,
     dict(refuted=[("In.h_not_matchIndependent", "CeH.clH")])),
    ("refutes a parenthesized clause", match_hand_case(stmt="(H : HookParams) : ¬ MatchIndependent (cH H) (fnH.clauses[0]!)"),
     None, dict(refuted=[("h_not_matchIndependent", "(fnH.clauses[0]!)")])),
    ("two refutations", match_hand_case("theorem g_refuted (H : HookParams) : ¬ MatchIndependent (cH H) CeH.clG := by\n"
                                        "  sorry\n\n"), None,
     dict(refuted=[("g_refuted", "CeH.clG"), ("h_not_matchIndependent", "CeH.clH")])),
    ("no not_fnHypH", match_hand_case(not_fnhyp=False), "does not state that `FnHyp` fails", None),
    ("no consistent", match_hand_case(consistent=False), "does not state `consistent` for every H", None),
    ("not_fnHypH alone", match_hand_case(refute=False), "refutes no clause's match independence", None),
    ("beside fnHypH", match_hand_case("theorem fnHypH (H : HookParams) : FnHyp (cH H) := by\n  sorry\n\n"),
     "states `fnHypH` beside `not_fnHypH`", None),
    ("a hypothesis", match_hand_case(stmt="(H : HookParams) (hf : FnHyp (cH H)) : ¬ MatchIndependent (cH H) CeH.clH"),
     "with no other hypothesis", None),
    ("an implication", match_hand_case(stmt="(H : HookParams) : FnHyp (cH H) → ¬ MatchIndependent (cH H) CeH.clH"),
     "with no other hypothesis", None),
    ("at one H", match_hand_case(stmt=": ¬ MatchIndependent (cH HookParams.lib) CeH.clH"), "with no other hypothesis",
     None),
    ("cH declared", match_hand_case("noncomputable abbrev cH (H : HookParams) : Semantics := c\n\n"), "declares `cH`",
     None),
    ("include", match_hand_case("variable (h : False)\ninclude h\n\n"), "an `include`", None),
    ("notation", match_hand_case('local notation "MI" => MatchIndependent\n\n'), "defines notation", None),
    ("a lemma over any semantics", match_hand_case("theorem not_mi_any {d : Semantics} (h : P d) :\n"
                                                   "    ¬ MatchIndependent d CeH.clH := by\n  sorry\n\n"),
     None, dict(refuted=[("h_not_matchIndependent", "CeH.clH")])),
    ("a statement at c", match_hand_case("theorem not_mi_c : ¬ MatchIndependent c CeH.clH := by\n  sorry\n\n"),
     "with no other hypothesis", None),
]
# the cases where the text also owes a held-named function's fact (`match_refuted_of`'s `held`), and
# the paragraph's opening there; the held fact as the section proves it
MATCH_HELD_THM = ("theorem held (H : HookParams) : ∀ f ∈ c.heldObligations, HeldOwed (cH H) f := by\n"
                  "  sorry\n\n")
MATCH_HELD_TEST = [
    ("held proved, refuted", match_hand_case(MATCH_HELD_THM), None,
     dict(refuted=[("h_not_matchIndependent", "CeH.clH")], held=True)),
    ("held not proved, refuted", match_hand_case(), "does not prove that fact for every H", None),
    ("held at one H, refuted", match_hand_case(MATCH_HELD_THM.replace("(H : HookParams) : ∀ f", ": ∀ f")
                                               .replace("(cH H)", "c")),
     "does not prove that fact for every H", None),
    ("not_fnHypH alone", match_hand_case(refute=False), None, None),
    ("held proved, not_fnHypH alone", match_hand_case(MATCH_HELD_THM, refute=False), None, None),
    ("proves", MATCH_PROVES, None, None),
    ("held proved, HeldOwed declared", match_hand_case(MATCH_HELD_THM + "def HeldOwed := True\n\n"),
     "declares `HeldOwed`", None),
]
MATCH_HELD_PARA_OPEN = ("The consistency section, written by hand, proves the fact of the held-named function for "
                        "every H (`held`: the variables of its clauses are held, or it has a result at every argument "
                        "list of its sorts), and refutes the match independence it owes: for the clause `CeH.clH` it "
                        "is false for every H (`h_not_matchIndependent`), and so is `FnHyp` (`not_fnHypH`).")
# the header's paragraph where the section refutes `clH`'s match independence on a text owing it only
MATCH_REFUTED_PARA = (
    "    The consistency section, written by hand, refutes the match independence it owes: for the clause\n"
    "    `CeH.clH` it is false for every H (`h_not_matchIndependent`), and so is `FnHyp` (`not_fnHypH`).\n"
    "    `OpenDecided` holds for every H (`openDecidedH`). `Γc` with the step's closure has a model for every\n"
    "    H all the same (`consistent`), outside the value model, whose construction reads `FnHyp`\n"
    "    (`consistent_of_fnHyp`) or the named facts (`consistent_of_fnFacts`), the refuted one among them.")


def match_hand_self_test():
    """The cases of MATCH_HAND_TEST on `match_refuted_of`, and `match_refuted_para` on the accepted
    refutation: the failing labels. The paragraph must say that the owed fact and `FnHyp` are false
    and that the theory has a model, and must not say that the section proves what it owes."""
    bad = []
    for label, text, refused, want in MATCH_HAND_TEST:
        try:
            got, err = match_refuted_of("case", text), None
        except Refused as e:
            got, err = None, str(e)
        ok = (err is not None and refused in err) if refused else (err is None and got == want)
        if not ok:
            print(f"tiegen self-test: --hand consistency (match) case {label!r}: "
                  + (f"refused: {err}" if err else f"accepted: {got}") + "  FAILS")
            bad.append(f"match {label}")
    mr = match_refuted_of("case", match_hand_case())
    paras = [(match_refuted_para(mr, "`Γc`", False, 1), MATCH_REFUTED_PARA)]
    two = " ".join(match_refuted_para(mr, "Γ", True, 2).split())
    for got, want in paras:
        if got != want:
            print(f"tiegen self-test: match_refuted_para is\n{got}\nnot\n{want}  FAILS")
            bad.append("match paragraph")
    if "proves what it owes" in two or "other clause `match_named` names, tiegen reads no statement" not in two \
            or "It proves the condition of a rule or clause it owes" not in two:
        print(f"tiegen self-test: match_refuted_para with a second clause and an owed condition is\n{two}  FAILS")
        bad.append("match paragraph, two clauses")
    for label, text, refused, want in MATCH_HELD_TEST:
        try:
            got, err = match_refuted_of("case", text, held=True), None
        except Refused as e:
            got, err = None, str(e)
        ok = (err is not None and refused in err) if refused else (err is None and got == want)
        if not ok:
            print(f"tiegen self-test: --hand consistency (match, held) case {label!r}: "
                  + (f"refused: {err}" if err else f"accepted: {got}") + "  FAILS")
            bad.append(f"match held {label}")
    held = " ".join(match_refuted_para(match_refuted_of("case", match_hand_case(MATCH_HELD_THM), held=True),
                                       "`Γc`", False, 1).split())
    if not held.startswith(MATCH_HELD_PARA_OPEN) or "proves what it owes" in held:
        print(f"tiegen self-test: match_refuted_para with the held fact is\n{held}  FAILS")
        bad.append("match paragraph, held")
    print(f"tiegen self-test: --hand consistency (match): {len(MATCH_HAND_TEST)} cases and "
          f"{len(MATCH_HELD_TEST)} beside a held fact, {len(bad)} failing")
    return bad


NEX_TIE = os.path.join(KS, "test/NonExecOwiseTie.lean")


def fnfun_section(idx, chunk=0):
    """The function functional sentences, each a sort predicate's `functional` sentence as written, at
    values in every model of `Γc` for every H (`LibEv.sortPredFun_evC_withHooks`). `chunk`: `fnFun_checked`
    and `fnFun_trS` decided by ranges of that many sentences (0: one decision each)."""
    t = fnfun_text(idx)
    if chunk:
        rs = ranges(len(idx), chunk, chunk)
        trp = "(fun ad => decide ((trS ad).pat = (trAxiom [] [] ad).pat))"
        for old, prefix, stmt, pred in (
                ("theorem fnFun_checked : fnFunText.all fnFunOK = true := by decide +kernel\n", "fnFunE",
                 "theorem fnFun_checked : fnFunText.all fnFunOK = true :=", "fnFunOK"),
                ("theorem fnFun_trS : fnFunText.all (fun ad => decide ((trS ad).pat = (trAxiom [] [] ad).pat)) = true := by\n  decide +kernel\n",
                 "fnFunTrE", f"theorem fnFun_trS : fnFunText.all {trp} = true :=", trp)):
            thms, body = by_ranges(prefix, "fnFunText", pred, rs, lem="tieAll")
            assert t.count(old) == 1
            t = t.replace(old, f"{thms}\n\n{stmt}\n  {body}\n")
    return t


def fnfun_text(idx):
    n = len(idx)
    return f"""/-! ## Function functional ({n}): the sort predicates' `functional` sentences, at values in every model of Γc -/

/- The class holds the `functional` sentences of {n} sort predicates `isX`,
`\\exists{{R}}(Val:SortBool{{}}, \\equals{{SortBool{{}}, R}}(Val:SortBool{{}}, LblisX{{}}(K0:SortK{{}})))`. KCore builds
the sort predicates (`Semantics.sortPreds`): each has a value at every K, and a model of `Γc` reads
its application at a value's element as that value's element (`LibEv.sortPredFun_evC`, under
`coreOK`, the clauses' predicates `\\top`, no `\\exists` in a clause, and no condition over a
variable the patterns leave open). So each sentence holds in every model of `Γc`, and of `Γc` with
the step's closure, at every valuation sending K0 to a value, for every H, from the sort predicates'
own results and without `FnHyp`. -/

/-- The sentences' indices. -/
def fnFunIdx : List Nat := [{wrap_nums(idx, 3)}]

/-- The sentences, in text order. -/
noncomputable def fnFunText : List AxiomDecl := U.all.filter fun ad => fnFunIdx.contains ad.index

theorem fnFun_indices : fnFunText.map (·.index) = fnFunIdx := by decide +kernel

/-- **`fnFunText` is the account's function functional class**: the same indices, each once. -/
theorem fnFun_account : (classOf "function functional").isPerm (fnFunText.map (·.index)) = true := by
  decide +kernel

/-- The sentence is the `functional` sentence of a sort predicate of `c`, over the one sort
variable `R`, with its variables' sorts the registry's. -/
noncomputable def fnFunOK (ad : AxiomDecl) : Bool :=
  decide (ad.ax.sortVars = [Rv]) &&
    c.sortPreds.any fun fn => decide (ad.ax.pattern = LibEv.funPat c fn.sig) && LibEv.predFunReg c fn.sig

theorem fnFun_checked : fnFunText.all fnFunOK = true := by decide +kernel

/-- None of the {n} reads a declaration or an alias. -/
theorem fnFun_trS : fnFunText.all (fun ad => decide ((trS ad).pat = (trAxiom [] [] ad).pat)) = true := by
  decide +kernel

/-- The clauses' predicates are `\\top`, no clause binds a variable by `\\exists`, and no clause has
a condition over a variable its patterns leave open. -/
theorem fnFun_clauses : c.clausesPreTop = true ∧
    (c.fns.all fun f => f.clauses.all fun cl => cl.exs.isEmpty) = true ∧
    (c.fns.all fun f => f.clauses.all fun cl => !cl.reqOpen) = true := by
  decide +kernel

theorem fnFun_noWitH (H : HookParams) : ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, cl.needsWitness (cH H) = false := by
  intro fn hfn cl hcl
  have h := List.all_eq_true.mp (List.all_eq_true.mp fnFun_clauses.2.2 fn hfn) cl hcl
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h
  simp [Clause.needsWitness, h]

/-- **The function functional sentences hold at values in every model of `Γc`, for every H**
(`EntailsAtValuesΓc`), without `FnHyp`. -/
theorem fnFun_at_values (H : HookParams) : ∀ ad ∈ fnFunText, EntailsAtValuesΓc (cH H) ad (trS ad).pat := by
  intro ad had
  rw [of_decide_eq_true (List.all_eq_true.mp fnFun_trS ad had)]
  have hok := List.all_eq_true.mp fnFun_checked ad had
  simp only [fnFunOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hsv, hany⟩ := hok
  obtain ⟨fn, hfn, hfp⟩ := List.any_eq_true.mp hany
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfp
  exact LibEv.sortPredFun_evC_withHooks H coreOK fnFun_clauses.1 (Semantics.fnsNoExs_of_all fnFun_clauses.2.1)
    (fun fn hfn cl hcl hw => absurd hw (by rw [fnFun_noWitH H fn hfn cl hcl]; decide)) hfn hfp.2 ad hfp.1 hsv

/-- The same in every model of `Γc` with the step's closure, the theory `Consistent` asks a model of. -/
theorem fnFun_at_values_step (H : HookParams) : ∀ ad ∈ fnFunText,
    ∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M), I ⊧ᴵP (Γc (cH H) ∪ Γstep (cH H)) →
      ∀ e, AtValues (cH H) I e ad.ax → ∀ m, (trS ad).pat.interpret I e m :=
  fun ad had M hM I hI => fnFun_at_values H ad had M hM I (fun φ hφ => hI φ (Or.inl hφ))
"""


def fnfun_section_fnhyp(idx, user):
    """The function functional sentences where the tie states `FnHyp` for every H (`fnHypH`): each a
    sort predicate's `functional` sentence, at values in every model of `Γc` from the sort predicates'
    results (`LibEv.sortPredFun_evC_withHooks`), or that of a function of the text declared total,
    from the values `FnHyp` gives it (`LibEv.fnFun_evC_withHooks`); the clauses' conditions are
    decided where `needsWitness` holds by `FnHyp`'s `OpenDecided`."""
    n, u = len(idx), len(user)
    if user:
        kinds = (f"{n - u} of sort predicates `isX` (KCore builds them, `Semantics.sortPreds`) and {u} of "
                 f"functions of the text declared total ({', '.join(map(str, user))})")
        ok = """noncomputable def fnFunOK (ad : AxiomDecl) : Bool :=
  decide (ad.ax.sortVars = [Rv]) &&
    ((c.sortPreds.any fun fn => decide (ad.ax.pattern = LibEv.funPat c fn.sig) && LibEv.predFunReg c fn.sig) ||
      c.fns.any fun fn => fn.total && decide (ad.ax.pattern = LibEv.funPat c fn.sig) && LibEv.predFunRegS c fn.sig)"""
        okdoc = """/-- The sentence is the `functional` sentence of a sort predicate of `c`, with its variables' sorts
the registry's, or of a function of `c` declared total, with its variables' sorts sorts of `c`, over
the one sort variable `R`. -/"""
        prf = """  simp only [fnFunOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hsv, hany | hany⟩ := hok
  · obtain ⟨fn, hfn, hfp⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfp
    exact LibEv.sortPredFun_evC_withHooks H coreOK fnFun_clauses.1 (Semantics.fnsNoExs_of_all fnFun_clauses.2)
      (fnHypH H).2.2.2.2.1.2 hfn hfp.2 ad hfp.1 hsv
  · obtain ⟨fn, hfn, hfp⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfp
    exact LibEv.fnFun_evC_withHooks H coreOK fnFun_clauses.1 (Semantics.fnsNoExs_of_all fnFun_clauses.2)
      (fnHypH H) hfn hfp.1.1 hfp.2 ad hfp.1.2 hsv"""
    else:
        kinds = "each that of a sort predicate `isX` (KCore builds them, `Semantics.sortPreds`)"
        ok = """noncomputable def fnFunOK (ad : AxiomDecl) : Bool :=
  decide (ad.ax.sortVars = [Rv]) &&
    c.sortPreds.any fun fn => decide (ad.ax.pattern = LibEv.funPat c fn.sig) && LibEv.predFunReg c fn.sig"""
        okdoc = """/-- The sentence is the `functional` sentence of a sort predicate of `c`, over the one sort
variable `R`, with its variables' sorts the registry's. -/"""
        prf = """  simp only [fnFunOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hsv, hany⟩ := hok
  obtain ⟨fn, hfn, hfp⟩ := List.any_eq_true.mp hany
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfp
  exact LibEv.sortPredFun_evC_withHooks H coreOK fnFun_clauses.1 (Semantics.fnsNoExs_of_all fnFun_clauses.2)
    (fnHypH H).2.2.2.2.1.2 hfn hfp.2 ad hfp.1 hsv"""
    com = textwrap.fill(
        f"The class holds {n} `functional` sentences, `\\exists{{R}}(Val:S, \\equals{{S, R}}(Val:S, f(K0, …)))`: "
        f"{kinds}. A model of `Γc` reads the application of a function with a value at every argument list of "
        "its sorts, at values' elements, as that value's element (`LibEv.fnFun_evC`, under `coreOK`, the "
        "clauses' predicates `\\top`, no `\\exists` in a clause, and the clauses' conditions decided where "
        "`needsWitness` holds). A sort predicate has those values from its own clauses "
        "(`LibEv.sortPredFun_evC`)" + ("; a function declared total has them from `FnHyp` "
                                       "(`LibEv.fnFun_evC_withHooks`)" if user else "") +
        ". `FnHyp`, which the tie states for every H (`fnHypH`), decides the conditions (its `OpenDecided`). "
        "So each sentence holds in every model of `Γc`, and of `Γc` with the step's closure, at every valuation "
        "sending its variables to values, for every H.", 100, initial_indent="/- ", break_long_words=False,
        break_on_hyphens=False) + " -/"
    return f"""/-! ## Function functional ({n}): the `functional` sentences, at values in every model of Γc, from `FnHyp` -/

{com}

/-- The sentences' indices. -/
def fnFunIdx : List Nat := [{wrap_nums(idx, 3)}]

/-- The sentences, in text order. -/
noncomputable def fnFunText : List AxiomDecl := U.all.filter fun ad => fnFunIdx.contains ad.index

theorem fnFun_indices : fnFunText.map (·.index) = fnFunIdx := by decide +kernel

/-- **`fnFunText` is the account's function functional class**: the same indices, each once. -/
theorem fnFun_account : (classOf "function functional").isPerm (fnFunText.map (·.index)) = true := by
  decide +kernel

{okdoc}
{ok}

theorem fnFun_checked : fnFunText.all fnFunOK = true := by decide +kernel

/-- None of the {n} reads a declaration or an alias. -/
theorem fnFun_trS : fnFunText.all (fun ad => decide ((trS ad).pat = (trAxiom [] [] ad).pat)) = true := by
  decide +kernel

/-- The clauses' predicates are `\\top` and no clause binds a variable by `\\exists`. -/
theorem fnFun_clauses : c.clausesPreTop = true ∧
    (c.fns.all fun f => f.clauses.all fun cl => cl.exs.isEmpty) = true := by
  decide +kernel

/-- **The function functional sentences hold at values in every model of `Γc`, for every H**
(`EntailsAtValuesΓc`), from `FnHyp` (`fnHypH`). -/
theorem fnFun_at_values (H : HookParams) : ∀ ad ∈ fnFunText, EntailsAtValuesΓc (cH H) ad (trS ad).pat := by
  intro ad had
  rw [of_decide_eq_true (List.all_eq_true.mp fnFun_trS ad had)]
  have hok := List.all_eq_true.mp fnFun_checked ad had
{prf}

/-- The same in every model of `Γc` with the step's closure, the theory `Consistent` asks a model of. -/
theorem fnFun_at_values_step (H : HookParams) : ∀ ad ∈ fnFunText,
    ∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M), I ⊧ᴵP (Γc (cH H) ∪ Γstep (cH H)) →
      ∀ e, AtValues (cH H) I e ad.ax → ∀ m, (trS ad).pat.interpret I e m :=
  fun ad had M hM I hI => fnFun_at_values H ad had M hM I (fun φ hφ => hI φ (Or.inl hφ))
"""


def pair_section(j, i, prio, nonexec, nfe):
    """The function equations where Γ's item `j` is sentence `i` with the premise that the clauses of
    a smaller priority that are not `aside` do not apply (W1), and every other item is its sentence's
    translation (`TiePair.shapeB`), with the converse over Γ's content (`TiePair.gamma_from`)."""
    nx = ", the `non-executable` one" if nonexec else ""
    intro = textwrap.fill(
        f"`fnItems`'s item {j} is the equation of the clause of priority {prio}{nx}: Γ holds it under the "
        f"negation of the clauses of a smaller priority that are not `aside` (`prioEquation`, "
        f"`competingEquation`), a premise the sentence does not state. Sentence {i} entails it (`w1`, the "
        f"direction of the class priority equation) and is the item without that premise (`w_text`); it "
        f"is not the item (`w_differs`). Every other item is the translation of its function sentence "
        f"(`shape`). -/", width=100, break_on_hyphens=False, break_long_words=False)
    return f'''/-! ## Function equations ({nfe} sentences) and the priority equation (sentence {i})

{intro}

/-- The text sentences of Γ's equations, in `fnItems`'s order: found by head symbol and priority
(`TiePair.fnTextOf`); `shape` is what makes them the equations' sentences. -/
noncomputable def fnText : List AxiomDecl := TiePair.fnTextOf c U.all

/-- **`fnText` is the account's function-equation and priority-equation classes**: the same
indices, each once. -/
theorem fns_account :
    (classOf "function equation" ++ classOf "priority equation").isPerm (fnText.map (·.index)) = true := by
  decide +kernel

/-- Γ's axiom of the narrowed equation. -/
noncomputable def aW : Kore.Axiom := ((TiePair.fnAxioms c)[{j}]?).getD ⟨[], .top KoreAML.R, []⟩

theorem aW_at : (TiePair.fnAxioms c)[{j}]? = some aW := by decide +kernel

/-- Γ's item of it. -/
noncomputable def gW : P := (trAxiom [] [] ⟨0, "kernel", aW⟩).pat

theorem gW_at : (TiePair.gammaPats c)[{j}]? = some gW := TiePair.gammaPats_at aW_at

kernel_rfl fnText_W : fnText[{j}]? = some U.ax{i}

/-- Its premise has the negated conjunct. -/
theorem aW_narrowed : (TiePair.negParts aW.pattern).isSome = true := by decide +kernel

/-- **Γ's item without the priority premise is the text's sentence {i}** (`TiePair.minusNeg`, up to
the indices of its variables: `TiePair.sameB`; kernel). -/
theorem w_text : TiePair.sameB (TiePair.minusNeg aW) (trS U.ax{i}).pat = true := by decide +kernel

/-- **Γ's item is not the sentence.** -/
theorem w_differs : gW ≠ (trS U.ax{i}).pat := by decide +kernel

/-- **W1**: the text's sentence {i} entails Γ's item, in every model of definedness. -/
theorem w1 : TiePair.Texts [(trS U.ax{i}).pat] ⊧ gW :=
  fun {{M}} _ {{I}} hI => TiePair.item_of_sentence (TiePair.defOK_texts hI) w_text
    (hI _ (Or.inl (List.mem_singleton_self _)))

/-- The premise set's equations, in `fnItems`'s order: each text sentence's translation, and for
sentence {i} Γ's item. -/
noncomputable def textPats : List P := (fnText.map (trS · |>.pat)).set {j} gW

/-- **Each of Γ's equations but item {j} is the translation of its text sentence** (kernel); item
{j} is `gW`. -/
theorem shape : TiePair.shapeB (TiePair.gammaPats c) textPats = true := by decide +kernel

theorem shapeH (H : HookParams) : TiePair.shapeB (TiePair.gammaPats (cH H)) textPats = true := by
  rw [TiePair.gammaPats_withHooks]; exact shape

/-- **E for the function equations**: Γ entails each sentence of `fnText` but sentence {i}, for
every H. -/
theorem fns_entailed (H : HookParams) : ∀ (j : Nat) (ad : AxiomDecl), fnText[j]? = some ad → j ≠ {j} →
    Γ (cH H) ⊧ (trS ad).pat := by
  intro j ad hj hne
  refine TiePair.entailed (shapeH H) _ (List.mem_of_getElem? (i := j) ?_)
  unfold textPats
  rw [List.getElem?_set_ne (Ne.symm hne), List.getElem?_map, hj]; rfl

/-- **The converse for `fnItems`**: each item is a consequence of a text sentence, the j-th of
`fnText`; item {j} by W1, the others by their translation. -/
theorem fns_from_text (H : HookParams) :
    ∀ (j : Nat) (it : Item), (fnItems (cH H))[j]? = some it →
      ∃ ad, fnText[j]? = some ad ∧ (TiePair.Texts [(trS ad).pat] ⊧ it.pat) := by
  intro j it hj
  by_cases hJ : j = {j}
  · subst hJ
    refine ⟨U.ax{i}, fnText_W, ?_⟩
    have hg : (TiePair.gammaPats (cH H))[{j}]? = some it.pat := by
      unfold TiePair.gammaPats; rw [List.getElem?_map, hj]; rfl
    rw [TiePair.gammaPats_withHooks, gW_at] at hg
    rw [← Option.some.inj hg]
    intro M _ I hI
    exact w1 hI
  · obtain ⟨t, ht, hent⟩ := TiePair.from_text (shapeH H) j it hj
    unfold textPats at ht
    rw [List.getElem?_set_ne (Ne.symm hJ), List.getElem?_map] at ht
    cases hf : fnText[j]? with
    | none => rw [hf] at ht; cases ht
    | some ad => rw [hf] at ht; cases ht; exact ⟨ad, rfl, hent⟩

/-- The priority each function sentence's attributes state is the priority of the clause whose
item it gives, item by item in `fnItems`'s order. -/
theorem fn_prios : fnText.map (fun ad => AttrsAgree.prioOf ad.ax.attributes) =
    c.allFns.flatMap (fun f => f.clauses.map (·.prio)) := by decide +kernel

/-! ## The converse over Γ's content -/

/-- **Every premise of Γ is a consequence of the text's function sentences** (sentence {i} through
W1), Γ's rule items and the five parts Γ defines by predicates (`TiePair.Pre`), for every H. -/
theorem gamma_from (H : HookParams) : ∀ φ, Γ (cH H) φ → TiePair.Pre (cH H) textPats ⊧ φ :=
  TiePair.gamma_from (shapeH H)
'''


def pairs_section(ws, acs, nfe, npe):
    """The function equations where Γ's items `ws` (each `(j, i, prio)`: item `j`, sentence `i`) are
    their sentences with the premise that the clauses of a smaller priority that are not `aside` do
    not apply (W1), the items `acs` (each `(j, i)`) are their sentences up to the order of the
    operands of sorted disjunctions and the names of variables (`TieAlpha.acEqB`), and every other
    item is its sentence's translation (`TiePair.shapeB`), with the converse over Γ's content."""
    at = sorted([j for j, _, _ in ws] + [j for j, _ in acs])
    wjs = [j for j, _, _ in ws]
    wl = ", ".join(f"{j} (sentence {i}, priority {p})" for j, i, p in ws)
    al = ", ".join(f"{j} (sentence {i})" for j, i in acs)
    parts = []
    if ws:
        parts.append(f"Γ's item{'s' if len(ws) > 1 else ''} {wl} {'are' if len(ws) > 1 else 'is'} the clause's "
                     f"equation under the negation of the clauses of a smaller priority that are not `aside` "
                     f"(`prioEquation`, `competingEquation`), a premise the sentence does not state: the sentence "
                     f"entails the item (`prio<j>_w1`, the direction of the class priority equation) and is the item "
                     f"without that premise (`prio<j>_text`); it is not the item (`prio<j>_differs`).")
    if acs:
        parts.append(f"Γ's item{'s' if len(acs) > 1 else ''} {al} and {'their sentences' if len(acs) > 1 else 'its sentence'} "
                     f"agree up to the order of the operands of their sorted disjunctions and the names of their "
                     f"variables (`ac<j>_same`, `TieAlpha.acEqB`): a sorted disjunction is, in every model, the union "
                     f"of its operands within the sort, whatever their order, and the index of a variable is a name, "
                     f"so the two are satisfied by the same interpretations (`ac<j>_iff`). Such an item is not its "
                     f"sentence as written (`ac<j>_differs`).")
    parts.append("Every other item is the translation of its function sentence (`shape`). -/")
    intro = "\n\n".join(textwrap.fill(x, width=100, break_on_hyphens=False, break_long_words=False) for x in parts)
    out = [f"/-! ## Function equations ({nfe} sentences) and priority equations ({npe} sentences)", "", intro, "",
           "/-- The text sentences of Γ's equations, in `fnItems`'s order: found by head symbol and priority",
           "(`TiePair.fnTextOf`); `shape` is what makes them the equations' sentences. -/",
           "noncomputable def fnText : List AxiomDecl := TiePair.fnTextOf c U.all", "",
           "/-- **`fnText` is the account's function-equation and priority-equation classes**: the same",
           "indices, each once. -/",
           "theorem fns_account :",
           '    (classOf "function equation" ++ classOf "priority equation").isPerm (fnText.map (·.index)) = true := by',
           "  decide +kernel", ""]
    if acs:
        out += ["/-- A model of Γ satisfies each of Γ's equations. -/",
                "theorem fnItem_sat {H : HookParams} {M : Type} {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP Γ (cH H))",
                "    {j : Nat} {g : P} (hg : (TiePair.gammaPats c)[j]? = some g) : I ⊧ᴵ g := by",
                "  obtain ⟨it, hit, rfl⟩ : ∃ it ∈ fnItems c, it.pat = g := by",
                "    unfold TiePair.gammaPats at hg",
                "    rw [List.getElem?_map] at hg",
                "    cases h : (fnItems c)[j]? with",
                "    | none => rw [h] at hg; cases hg",
                "    | some it => rw [h] at hg; exact ⟨it, List.mem_of_getElem? h, Option.some.inj hg⟩",
                "  exact hI _ (TiePair.mem_Γ_fns (Or.inl ⟨it, by rw [TiePair.fnItems_withHooks]; exact hit, rfl⟩))", ""]
    for j, i, p in ws:
        out += [f"/-- Γ's axiom of item {j} (sentence {i}, priority {p}). -/",
                f"noncomputable def prioAx{j} : Kore.Axiom := ((TiePair.fnAxioms c)[{j}]?).getD ⟨[], .top KoreAML.R, []⟩",
                f"theorem prioAx{j}_at : (TiePair.fnAxioms c)[{j}]? = some prioAx{j} := by decide +kernel",
                f"noncomputable def prioItem{j} : P := (trAxiom [] [] ⟨0, \"kernel\", prioAx{j}⟩).pat",
                f"theorem prioItem{j}_at : (TiePair.gammaPats c)[{j}]? = some prioItem{j} := TiePair.gammaPats_at prioAx{j}_at",
                f"kernel_rfl fnText_at{j} : fnText[{j}]? = some U.ax{i}",
                "/-- Its premise has the negated conjunct, the clauses of a smaller priority. -/",
                f"theorem prio{j}_narrowed : (TiePair.negParts prioAx{j}.pattern).isSome = true := by decide +kernel",
                f"/-- **Γ's item without the priority premise is the text's sentence {i}** (`TiePair.minusNeg`, up",
                "to the indices of its variables: `TiePair.sameB`; kernel), and it is not the sentence. -/",
                f"theorem prio{j}_text : TiePair.sameB (TiePair.minusNeg prioAx{j}) (trS U.ax{i}).pat = true := by decide +kernel",
                f"theorem prio{j}_differs : prioItem{j} ≠ (trS U.ax{i}).pat := by decide +kernel",
                f"/-- **W1**: the text's sentence {i} entails Γ's item {j}, in every model of definedness. -/",
                f"theorem prio{j}_w1 : TiePair.Texts [(trS U.ax{i}).pat] ⊧ prioItem{j} :=",
                f"  fun {{M}} _ {{I}} hI => TiePair.item_of_sentence (TiePair.defOK_texts hI) prio{j}_text",
                "    (hI _ (Or.inl (List.mem_singleton_self _)))", ""]
    for j, i in acs:
        out += [f"/-- Γ's item {j} (sentence {i}). -/",
                f"noncomputable def acItem{j} : P := (TiePair.gammaPats c).getD {j} ⊥",
                f"theorem acItem{j}_at : (TiePair.gammaPats c)[{j}]? = some acItem{j} := by decide +kernel",
                f"kernel_rfl fnText_at{j} : fnText[{j}]? = some U.ax{i}",
                f"/-- **Γ's item {j} and sentence {i} agree** up to the order of the operands of their sorted",
                "disjunctions and the names of their variables (`TieAlpha.acEqB`; kernel), and the item is not the",
                "sentence as written. -/",
                f"theorem ac{j}_same : TieAlpha.acEqB acItem{j} (trS U.ax{i}).pat = true := by decide +kernel",
                f"theorem ac{j}_differs : acItem{j} ≠ (trS U.ax{i}).pat := by decide +kernel",
                f"/-- **Sentence {i} and Γ's item {j} are satisfied by the same interpretations.** -/",
                f"theorem ac{j}_iff {{M : Type}} {{I : Interpretation KoreAML.Sym M}} : (I ⊧ᴵ (trS U.ax{i}).pat) ↔ (I ⊧ᴵ acItem{j}) :=",
                f"  (TieAlpha.acEqB_sat ac{j}_same).symm", ""]
    for j, i in acs:
        out += [f"/-- **E for sentence {i}**: Γ entails it, for every H (`ac{j}_iff`). -/",
                f"theorem ac{j}_entailed (H : HookParams) : Γ (cH H) ⊧ (trS U.ax{i}).pat := by",
                "  intro M _ I hI",
                f"  exact ac{j}_iff.mpr (fnItem_sat hI acItem{j}_at)", ""]
    item = {j: f"prioItem{j}" for j, _, _ in ws} | {j: f"acItem{j}" for j, _ in acs}
    tp = "(fnText.map (trS · |>.pat))"
    for j in at:
        tp = f"({tp}.set {j} {item[j]})"
    sl = ", ".join(map(str, at))
    hs = ", ".join(f"h{j}" for j in at)
    ne = ", ".join(f"List.getElem?_set_ne (Ne.symm h{j})" for j in reversed(at))
    split_hn = (f"  obtain ⟨{hs}⟩ := hn" if len(at) > 1 else f"  have h{at[0]} := hn")
    out += ["/-- The premise set's equations, in `fnItems`'s order: each text sentence's translation, and Γ's",
            f"item at {'positions' if len(at) > 1 else 'position'} {sl}. -/",
            f"noncomputable def textPats : List P := {tp[1:-1]}", "",
            "/-- **Each of Γ's equations is the translation of its text sentence**, but the ones set to Γ's",
            "items (kernel). -/",
            "theorem shape : TiePair.shapeB (TiePair.gammaPats c) textPats = true := by decide +kernel", "",
            "theorem shapeH (H : HookParams) : TiePair.shapeB (TiePair.gammaPats (cH H)) textPats = true := by",
            "  rw [TiePair.gammaPats_withHooks]; exact shape", "",
            "/-- The positions set to Γ's items. -/",
            f"def pairSetAt : List Nat := [{sl}]", "",
            "theorem textPats_of {j : Nat} {ad : AxiomDecl} (hj : fnText[j]? = some ad) (hn : j ∉ pairSetAt) :",
            "    textPats[j]? = some (trS ad).pat := by",
            "  simp only [pairSetAt, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn",
            split_hn,
            "  unfold textPats",
            f"  rw [{ne}, List.getElem?_map, hj]",
            "  rfl", "",
            ]
    wl2 = ", ".join(map(str, wjs))
    out += [f"/-- **E for the function equations**: Γ entails each sentence of `fnText`"
            + (f" but the narrowed ones (items {wl2})" if ws else "") + ", for every H"
            + ("; " + ", ".join(f"item {j}" for j, _ in acs) + " through " + ", ".join(f"`ac{j}_iff`" for j, _ in acs) if acs else "")
            + ". -/",
            "theorem fns_entailed (H : HookParams) : ∀ (j : Nat) (ad : AxiomDecl), fnText[j]? = some ad →",
            f"    j ∉ ([{wl2}] : List Nat) → Γ (cH H) ⊧ (trS ad).pat := by",
            "  intro j ad hj hn"]
    for j, i in acs:
        out += [f"  by_cases h{j} : j = {j}",
                f"  · subst h{j}",
                f"    rw [fnText_at{j}] at hj",
                f"    rw [← Option.some.inj hj]",
                f"    exact ac{j}_entailed H"]
    out += ["  have hn' : j ∉ pairSetAt := by",
            "    simp only [pairSetAt, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢",
            "    omega",
            "  exact TiePair.entailed (shapeH H) _ (List.mem_of_getElem? (textPats_of hj hn'))", ""]
    out += ["/-- **The converse for `fnItems`**: each item is a consequence of a text sentence, the j-th of",
            "`fnText`" + ("; the narrowed ones by W1" if ws else "") + ("; " + ", ".join(f"item {j}" for j, _ in acs) + " by "
            + ", ".join(f"`ac{j}_iff`" for j, _ in acs) if acs else "") + "; the others by their translation. -/",
            "theorem fns_from_text (H : HookParams) :",
            "    ∀ (j : Nat) (it : Item), (fnItems (cH H))[j]? = some it →",
            "      ∃ ad, fnText[j]? = some ad ∧ (TiePair.Texts [(trS ad).pat] ⊧ it.pat) := by",
            "  intro j it hj",
            "  have hg : (TiePair.gammaPats c)[j]? = some it.pat := by",
            "    rw [← TiePair.gammaPats_withHooks c H]",
            "    unfold TiePair.gammaPats; rw [List.getElem?_map, hj]; rfl",
            "  have pick : ∀ {i : Nat} {g : P} {ad : AxiomDecl}, (TiePair.gammaPats c)[i]? = some g → fnText[i]? = some ad →",
            "      (TiePair.Texts [(trS ad).pat] ⊧ g) → j = i →",
            "      ∃ ad, fnText[j]? = some ad ∧ (TiePair.Texts [(trS ad).pat] ⊧ it.pat) := by",
            "    intro i g ad hgi hti hent hji",
            "    subst hji",
            "    rw [hgi] at hg",
            "    exact ⟨ad, hti, (Option.some.inj hg) ▸ hent⟩"]
    for j in at:
        out.append(f"  by_cases h{j} : j = {j}")
        if j in wjs:
            out.append(f"  · exact pick prioItem{j}_at fnText_at{j} prio{j}_w1 h{j}")
        else:
            out.append(f"  · exact pick acItem{j}_at fnText_at{j}")
            out.append(f"      (fun {{M}} _ {{I}} hI => ac{j}_iff.mp (hI _ (Or.inl (List.mem_singleton_self _)))) h{j}")
    out += ["  obtain ⟨t, ht, hent⟩ := TiePair.from_text (shapeH H) j it hj",
            "  unfold textPats at ht",
            f"  rw [{ne}, List.getElem?_map] at ht",
            "  cases hf : fnText[j]? with",
            "  | none => rw [hf] at ht; cases ht",
            "  | some ad => rw [hf] at ht; cases ht; exact ⟨ad, rfl, hent⟩", "",
            "/-- The priority each function sentence's attributes state is the priority of the clause whose",
            "item it gives, item by item in `fnItems`'s order. -/",
            "theorem fn_prios : fnText.map (fun ad => AttrsAgree.prioOf ad.ax.attributes) =",
            "    c.allFns.flatMap (fun f => f.clauses.map (·.prio)) := by decide +kernel", "",
            "/-! ## The converse over Γ's content -/", "",
            "/-- **Every premise of Γ is a consequence of the text's function sentences** (the items set to",
            "Γ's through their sentences), Γ's rule items and the five parts Γ defines by predicates",
            "(`TiePair.Pre`), for every H. -/",
            "theorem gamma_from (H : HookParams) : ∀ φ, Γ (cH H) φ → TiePair.Pre (cH H) textPats ⊧ φ :=",
            "  TiePair.gamma_from (shapeH H)", ""]
    return "\n".join(out) + "\n"


def cut_form(k):
    """The kind of a cut item (`fnCut`): `andApp` at the equation's own premise, `andApp` under a
    competitor's negation, or `notCond`."""
    return "not" if k["kind"] == "notCond" else "own" if k["place"] == ("own",) else "under"


def cut_lits(k):
    """The Lean literals of a cut item's `TieCutEq.Cut` and `TieCutEq.Place`."""
    kl = ".notCond" if k["kind"] == "notCond" else f"(.andApp [{', '.join(map(str, k['path']))}])"
    pl = ".own" if k["place"] == ("own",) else f"(.under {k['place'][1]} {k['place'][2]})"
    return kl, pl


def cut_in_entailed(k, confined):
    """Whether `fns_entailed` (over Γ) holds the cut item's sentence: an `andApp` cut, the one at the
    equation's own premise only on a text whose theory is Γ (its entailment reads the constructors'
    facts, which a model of the theory has)."""
    return cut_form(k) == "under" or (cut_form(k) == "own" and not confined)


def runs_tied_txt(sps, runs, confined=False):
    """How the runs' sentences are tied (`--hand runs`), for the header and the section's comment."""
    cl = [j0 for j0, _, _ in sps if runs[j0]]
    return ("in an interpretation with the facts of a model of the theory"
            + (f", and with `boolClosed`, the item of `Γcl`, for the run{'s' if len(cl) > 1 else ''} at "
               f"{', '.join(map(str, cl))} (the sentence's binder ranges over every element of Bool, the items' cases "
               f"are `true`, `false` and none)" if cl else "")
            + ", all the items of a run together give its sentence (`sp<j0>_of_items`, in the section on the runs, by "
            "hand), so "
            + "; ".join(f"{'`Γc`' if confined else 'Γ'} entails sentence {i} for every H (`sp{j0}_entailed`)"
                        for j0, _, i in sps))


def readings_header(by_class, pair_text, ws, acs, rds, uns, cuts=(), confined=False, enss=(), svs=(), sps=(), pns=(),
                    exs=(), runs=None):
    """The header's paragraph of the function equations `readings_section` ties."""
    nfe, npe = len(by_class["function equation"]), len(by_class["priority equation"])
    lst = lambda js: ", ".join(f"{j} ({pair_text[j]})" for j in js)
    pl = lambda js, a, b: a if len(js) > 1 else b
    spjs = [j0 + m for j0, k, _ in sps for m in range(k)]
    pnjs = [j for j, _, _ in pns]
    txt_ = (f"Function equations ({nfe}) and priority equations ({npe}), in the order `fnText` lists them "
            f"(`fns_account`): each of Γ's items but "
            f"{', '.join(map(str, sorted(ws + acs + rds + uns + [j for j, _, _ in cuts] + list(enss) + list(svs) + spjs + pnjs + list(exs))))} is the "
            f"translation of one sentence (`shape`), so Γ entails it (`fns_entailed`).")
    if pns:
        txt_ += (f" Item{pl(pnjs, 's', '')} {lst(pnjs)} {pl(pnjs, 'are clauses', 'is the clause')} read from a "
                 f"`symbol-overload` axiom, pinned to {pl(pnjs, 'their axioms', 'its axiom')} (`fnPins`): Γ's item "
                 f"binds the argument by a membership, the axiom applies the function to the argument pattern, an "
                 f"injection, and is the item's text form (`TieOvlMem.textItem`, `ovlm<j>_same`; not the item, "
                 f"`ovlm<j>_differs`). Γ entails the axiom (`prios_out_entailed<j>`, in `fns_entailed`), and the axiom "
                 f"gives the item in a model with the constructors' facts and Cons-Fun of the injection "
                 f"(`ovlm<j>_from_text`), which `fns_from_text` leaves out.")
    if sps:
        txt_ += (" " + "; ".join(f"Items {j0} to {j0 + k - 1} are the {k} clauses sentence {i} is read as" for j0, k, i in sps)
                 + " (`fnPins`: the alignment holds the sentence at each of those positions, `TiePair.fnTextMany`, "
                 "`fnPins_ok`, `fnText_all`). No such item is its sentence (`sp<j>_differs`); the sentence gives an "
                 "item only with the function's functional sentence, "
                 + (f"which is not stated here; {runs_tied_txt(sps, runs, confined)}. `fns_entailed` and `fns_from_text` "
                    f"leave those items out." if runs else
                    "and Γ gives the sentence only from all the "
                    "items of the run together, which no form here states: the sentence is `uncovered`, and "
                    "`fns_entailed` and `fns_from_text` leave those items out."))
    if ws:
        txt_ += (f" Item{pl(ws, 's', '')} {lst(ws)} (sentence in parentheses) {pl(ws, 'are', 'is')} the clause "
                 f"under the negation of the clauses of a smaller priority that are not `aside`, which the sentence "
                 f"entails (`prio<j>_w1`, W1) and is without that premise (`prio<j>_text`).")
    if acs:
        txt_ += (f" Item{pl(acs, 's', '')} {lst(acs)} and {pl(acs, 'their sentences', 'its sentence')} agree up to "
                 f"the order of the operands of their sorted disjunctions and the names of their variables "
                 f"(`ac<j>_same`, `TieAlpha.acEqB`), so they are satisfied by the same interpretations (`ac<j>_iff`) "
                 f"and Γ entails the sentence.")
    if rds:
        txt_ += (f" Item{pl(rds, 's', '')} {lst(rds)} {pl(rds, 'are', 'is')} the equation whose right side's first "
                 f"conjunct the sentence writes with an alternative that holds nothing (`\\bottom`, or an application "
                 f"with a `\\bottom` argument: `TieRhs.emptyAltOf`, `TieRhs.emptyB`), which the reader drops "
                 f"(`orBottom`): the sentence is the item so written (`rd<j>_text`, up to the indices of its "
                 f"variables; `rd<j>_ok`), the two hold in the same models of definedness (`rd<j>_iff`, "
                 f"`TieRhs.orEmptyOK_iff`), so Γ entails the sentence (`rd<j>_entailed`) and it gives the item.")
    if cuts:
        cjs = [j for j, _, _ in cuts]
        txt_ += (f" Item{pl(cjs, 's', '')} {lst(cjs)} {pl(cjs, 'are equations', 'is the equation')} whose premise Γ writes "
                 f"through a cut of the clause's `requires` (`andUnderAppCut`, `notAsCondition`): each sentence is its "
                 f"item with the premise as the text writes it (`cut<j>_same`, `TieCutEq.textItem`, up to the names "
                 f"of its variables).")
        for j, i, k in cuts:
            f = cut_form(k)
            if f == "own":
                txt_ += (f" Item {j}: the sentence gives the item in every model of definedness (`cut{j}_from_text`), "
                         f"and {'Γc' if confined else 'Γ'} entails the sentence (`cut{j}_entailed`, its models "
                         f"having the constructors' facts).")
            elif f == "under":
                txt_ += (f" Item {j}, the cut premise a competitor's under the negation: Γ entails the sentence "
                         f"(`cut{j}_entailed`, definedness only) and the sentence gives the item in a model with the "
                         f"constructors' facts (`cut{j}_from_text`), which `fns_from_text` leaves out.")
            else:
                txt_ += (f" Item {j}: the two hold in the same models with the constructors' facts in which every "
                         f"element of Bool is `true` or `false` (`cut{j}_iff`; `boolClosed`, a premise named there, "
                         f"is not Γ's), so the sentence holds in a model of the theory in which Bool is closed "
                         f"(`cut{j}_entailed`); `fns_entailed` and `fns_from_text` leave it out.")
    if enss:
        txt_ += (f" Item{pl(enss, 's', '')} {lst(enss)} {pl(enss, 'are equations', 'is the equation')} whose right side r "
                 f"the sentence writes `\\and{{s}}(r, \\top{{s}}())` (`andAsEnsures`): the sentence is the item so "
                 f"written (`ens<j>_text`, `TieRhs.rhsMap TieRhs.andTop`, up to the indices of its variables), the two "
                 f"hold in the same models of definedness (`ens<j>_iff`, `TieRhs.rhsMap_iff`, `TieRhs.andTop_agree`), "
                 f"so Γ entails the sentence (`ens<j>_entailed`) and it gives the item.")
    if svs:
        txt_ += (f" Item{pl(svs, 's', '')} {lst(svs)} {pl(svs, 'are equations', 'is the equation')} whose sentence binds "
                 f"two arguments by memberships in one set variable where Γ's item binds them by two element variables "
                 f"(`setVarInDropped`; test/NoteSetVarIn.lean's `nsvAxS`, `nsvAxG`): the two hold in the same models of "
                 f"definedness, of the definition of `\\ceil` and of the sort constant `SortExp` (`sv<j>_iff`, "
                 f"`nsv_iff`), items of Γ (`sv_sig_pats`), so Γ entails the sentence (`sv<j>_entailed`), and the "
                 f"sentence with those two items gives the item (`sv<j>_w1`), which `fns_from_text` leaves out.")
    if exs:
        txt_ += (f" Item{pl(exs, 's', '')} {lst(exs)} {pl(exs, 'are equations', 'is the equation')} read as a clause with "
                 f"existential variables (`existentialClause`), not {pl(exs, 'their sentences', 'its sentence')} "
                 f"(`ex<j>_differs`): the two hold in the same interpretations with the signature's facts (`ex<j>_iff`, "
                 f"by a lemma of KcoreSpec/TieExClause.lean), so Γ entails the sentence (`ex<j>_entailed`) and the "
                 f"sentence with `ΓSig` gives the item (`ex<j>_from_text`, W1), which `fns_from_text` leaves out.")
    if uns:
        txt_ += (f" Item{pl(uns, 's', '')} {lst(uns)} {pl(uns, 'are', 'is')} not {pl(uns, 'their sentences', 'its sentence')} "
                 f"(`un<j>_differs`) and no reading here ties {pl(uns, 'them', 'it')}: {pl(uns, 'those sentences are', 'the sentence is')} "
                 f"`uncovered`, and `fns_entailed` and `fns_from_text` leave {pl(uns, 'them', 'it')} out.")
    txt_ += (" `fns_from_text` (the converse), "
             + ("`fn_prios_but` (the priorities the sentences state are the clauses' but at the overload clauses)."
                if pns else "`fn_prios` (the priorities the sentences state are the clauses')."))
    return textwrap.fill(txt_, width=100, initial_indent="  - ", subsequent_indent="    ", break_on_hyphens=False,
                         break_long_words=False)


def readings_gamma_header(pair_text, ws, acs, rds, uns, cuts=(), enss=(), svs=(), sps=(), pns=(), exs=(), runs=None):
    """The header's paragraph of `readings_section`'s converse over Γ's content."""
    cno = [j for j, _, k in cuts if cut_form(k) != "own"]
    spjs = [j0 + m for j0, k, _ in sps for m in range(k)]
    via = (([f"{', '.join(str(pair_text[j]) for j in ws)} through W1"] if ws else [])
           + [f"{pair_text[j]} through `ac{j}_iff`" for j in acs] + [f"{pair_text[j]} through `rd{j}_iff`" for j in rds]
           + [f"{i} through `cut{j}_from_text`" for j, i, k in cuts if cut_form(k) == "own"]
           + [f"{pair_text[j]} through `ens{j}_iff`" for j in enss])
    txt_ = ("The converse over Γ's content: each premise is a consequence of the function sentences"
            + (f" ({', '.join(via)})" if via else "")
            + (f", Γ's own item{'s' if len(uns) > 1 else ''} {', '.join(map(str, uns))} (whose sentence"
               f"{'s are' if len(uns) > 1 else ' is'} uncovered)" if uns else "")
            + (f", Γ's own item{'s' if len(cno) > 1 else ''} {', '.join(map(str, cno))} (whose sentence"
               f"{'s give' if len(cno) > 1 else ' gives'} it with the constructors' facts: `cut<j>_from_text`, "
               f"`cut<j>_iff`)" if cno else "")
            + (f", Γ's own item{'s' if len(svs) > 1 else ''} {', '.join(map(str, svs))} (whose sentence"
               f"{'s give' if len(svs) > 1 else ' gives'} it with the definition of `\\ceil` and the sort constant "
               f"`SortExp`: `sv<j>_w1`)" if svs else "")
            + (f", Γ's own item{'s' if len(spjs) > 1 else ''} {', '.join(map(str, spjs))} (the clauses one sentence is "
               f"read as, whose sentence {'the items of the run give together' if runs else 'is uncovered'})" if sps else "")
            + (f", Γ's own item{'s' if len(pns) > 1 else ''} {', '.join(str(j) for j, _, _ in pns)} (whose sentence"
               f"{'s give' if len(pns) > 1 else ' gives'} it with the constructors' facts and Cons-Fun of the injection: "
               f"`ovlm<j>_from_text`)" if pns else "")
            + (f", Γ's own item{'s' if len(exs) > 1 else ''} {', '.join(map(str, exs))} (whose sentence"
               f"{'s give' if len(exs) > 1 else ' gives'} it with `ΓSig`: `ex<j>_from_text`)" if exs else "")
            + ", Γ's rule items, the five parts Γ defines by predicates, or definedness (`gamma_from`).")
    return textwrap.fill(txt_, width=100, initial_indent="  - ", subsequent_indent="    ", break_on_hyphens=False,
                         break_long_words=False)


def readings_names(ws, acs, rds, uns, cuts=(), enss=(), svs=(), sps=(), split_at=(), pns=(), exw=None):
    """The theorems `readings_section` states, in its order."""
    dirs = {"own": ("cut{}_from_text", "cut{}_entailed"), "under": ("cut{}_entailed", "cut{}_from_text"),
            "not": ("cut{}_iff", "cut{}_entailed")}
    sat = {j for _, _, j, _ in split_at}
    return ((["fnPins_ok", "fnText_all"] if sps or pns else []) + ["fns_account"] + [n.format(j) for j in ws for n in
                               ("prio{}_narrowed", "prio{}_text", "prio{}_differs", "prio{}_w1")] +
            [n.format(j) for j in acs for n in ("ac{}_same", "ac{}_differs", "ac{}_iff", "ac{}_entailed")] +
            [n.format(j) for j in rds for n in ("rd{}_ok", "rd{}_text", "rd{}_differs", "rd{}_iff", "rd{}_entailed")] +
            [n.format(j) for j, _, k in cuts for n in
             ("cut{}_shape", "cut{}_facts", "cut{}_same", "cut{}_differs") + dirs[cut_form(k)]] +
            [n.format(j) for j in enss for n in ("ens{}_sort", "ens{}_table", "ens{}_free", "ens{}_srt", "ens{}_text",
                                                 "ens{}_differs", "ens{}_iff", "ens{}_entailed")] +
            (["nsv_iff", "sv_sig_pats"] if svs else []) +
            [n.format(j) for j in svs for n in ("sv{}_text", "sv{}_differs", "sv{}_iff", "sv{}_w1", "sv{}_entailed")] +
            [n for j, wx in sorted((exw or {}).items()) for n in ex_names(j, wx)] +
            [f"un{j}_differs" for j in uns] +
            [n.format(j0 + m) for j0, k, _ in sps for m in range(k)
             for n in (("sp{}_differs", "prios_split_at{}") if j0 + m in sat else ("sp{}_differs",))] +
            [n.format(j) for j, _, _ in pns for n in ("ovlm{}_differs", "ovlm{}_from_text")] +
            ["shape", "fns_entailed", "fns_from_text", "fn_prios_but" if pns else "fn_prios", "gamma_from"])


def readings_section(ws, acs, rds, uns, nfe, npe, cuts=(), confined=False, enss=(), svs=(), sps=(), pins=(),
                     pin_other=(), split_at=(), pns=(), exs=(), runs=None):
    """`pairs_section` with two more kinds of Γ's items beside the narrowed ones `ws` and those `acs`
    equal up to the operands' order and the variables' names: the items `rds` (each `(j, i)`: item
    `j`, sentence `i`), whose sentence writes an alternative that holds nothing beside the right
    side's first conjunct (`TieRhs.orEmptyOK_iff`, every model of definedness: E and its converse),
    and the items `uns`, which no reading here ties: their sentences are left out of `fns_entailed`
    and `fns_from_text` (uncovered), and the premise set holds Γ's item there. And the items `cuts`
    (each `(j, i, k)`, `k` the probe's `fnCut`), whose premise Γ writes through a cut of the clause's
    `requires` (`TieCutEq`): each direction is stated over what it reads, definedness, the
    constructors' facts of a model of the theory (Γ, or `Γc` on a text that reads a confined sort), and
    for `notCond` the closure of Bool as a named premise; the sentences whose direction reads more than
    definedness are left out of `fns_entailed` or `fns_from_text`. And the items `enss` (each `(j, i)`),
    whose sentence writes the right side r as `\\and{s}(r, \\top{s}())` (`TieRhs.rhsMap_iff`,
    `TieRhs.andTop_agree`, every model of definedness), and `svs` (each `(j, i)`), test/NoteSetVarIn.lean's
    literal sentence and item (`nsv_iff`, with two signature items of Γ: in `fns_entailed`, and left out of
    `fns_from_text`, whose premise set is the sentence alone). And, with `pins` (`(position, sentence)`),
    the alignment many to one (`TiePair.fnTextMany`): the runs `sps` (each `(first item, count,
    sentence)`), the clauses one equation is read as, all aligned with that sentence; their items are
    Γ's in the premise set, left out of `fns_entailed` and `fns_from_text`, and the sentence is uncovered;
    `pin_other` the pinned sentences of another account class; `split_at` (each `(function, clause,
    item, sentence)`) the clauses of a run layer 1 leaves out (`prios_split_at<j>`); `pns` (each `(item,
    sentence, the probe's `WO` fields)`) the clauses read from a `symbol-overload` axiom, pinned to it,
    whose item layer 1 defines (`ovlmItem<j>`) and whose sentence it shows entailed by Γ
    (`prios_out_entailed<j>`): the sentence gives the item with the constructors' facts and Cons-Fun of
    the injection (`ovlm<j>_from_text`, left out of `fns_from_text`), and the priorities agree but at
    those positions (`fn_prios_but`). And the items `exs` (each `(item, sentence, the probe's `WX`
    fields)`) an existential clause gives (`existentialClause`), in a shape of EX_SHAPES: the two hold in
    the same interpretations with the signature's facts (`ex<j>_iff`), so Γ entails the sentence
    (`ex<j>_entailed`, in `fns_entailed`) and the sentence with `ΓSig` gives the item (`ex<j>_from_text`,
    W1, left out of `fns_from_text`, whose premise set is the sentence alone)."""
    spjs = [j0 + m for j0, k, _ in sps for m in range(k)]
    pnjs = [j for j, _, _ in pns]
    exjs = [j for j, _, _ in exs]
    at = sorted([j for j, _, _ in ws] + [j for j, _ in acs] + [j for j, _ in rds] + [j for j, _ in uns] +
                [j for j, _, _ in cuts] + [j for j, _ in enss] + [j for j, _ in svs] + spjs + pnjs + exjs)
    wjs = [j for j, _, _ in ws]
    ujs = [j for j, _ in uns]
    parts = []
    if ws:
        wl = ", ".join(f"{j} (sentence {i}, priority {p})" for j, i, p in ws)
        parts.append(f"Γ's item{'s' if len(ws) > 1 else ''} {wl} {'are' if len(ws) > 1 else 'is'} the clause's "
                     f"equation under the negation of the clauses of a smaller priority that are not `aside` "
                     f"(`prioEquation`, `competingEquation`), a premise the sentence does not state: the sentence "
                     f"entails the item (`prio<j>_w1`, the direction of the class priority equation) and is the item "
                     f"without that premise (`prio<j>_text`); it is not the item (`prio<j>_differs`).")
    if acs:
        al = ", ".join(f"{j} (sentence {i})" for j, i in acs)
        parts.append(f"Γ's item{'s' if len(acs) > 1 else ''} {al} and {'their sentences' if len(acs) > 1 else 'its sentence'} "
                     f"agree up to the order of the operands of their sorted disjunctions and the names of their "
                     f"variables (`ac<j>_same`, `TieAlpha.acEqB`), so the two are satisfied by the same "
                     f"interpretations (`ac<j>_iff`). Such an item is not its sentence as written (`ac<j>_differs`).")
    if rds:
        rl = ", ".join(f"{j} (sentence {i})" for j, i in rds)
        parts.append(f"Γ's item{'s' if len(rds) > 1 else ''} {rl} {'are' if len(rds) > 1 else 'is'} the equation whose "
                     f"right side `\\and{{s'}}(x, y)` the sentence writes `\\and{{s'}}(\\or{{s}}(p, x), y)` or "
                     f"`\\and{{s'}}(\\or{{s}}(x, p), y)`, with an alternative p that holds nothing: `\\bottom{{S}}()`, or "
                     f"an application one of whose arguments is `\\bottom{{S}}()`, an application holding the "
                     f"elements its function part gives at an element of each argument (`TieRhs.emptyB`, "
                     f"`TieRhs.tr_empty`). The reader drops such an alternative (`orBottom`, `Parse.dropEmptyAlts`). "
                     f"The sentence is the item so written (`rd<j>_text`, `TieRhs.orEmptyIn`, up to the indices of "
                     f"its variables), with one variable table, guard list and sort (`rd<j>_ok`), so the two hold in "
                     f"the same models of definedness (`rd<j>_iff`, `TieRhs.orEmptyOK_iff`): Γ entails the sentence "
                     f"(`rd<j>_entailed`) and the sentence entails the item. It is not the item as written "
                     f"(`rd<j>_differs`).")
    if uns:
        ul = ", ".join(f"{j} (sentence {i})" for j, i in uns)
        parts.append(f"Γ's item{'s' if len(uns) > 1 else ''} {ul} {'are' if len(uns) > 1 else 'is'} not "
                     f"{'their sentences' if len(uns) > 1 else 'its sentence'} (`un<j>_differs`), and no reading here "
                     f"gives {'them' if len(uns) > 1 else 'it'} from the sentence or the sentence from "
                     f"{'them' if len(uns) > 1 else 'it'}: the sentence{'s are' if len(uns) > 1 else ' is'} uncovered, "
                     f"`fns_entailed` and `fns_from_text` leave {'them' if len(uns) > 1 else 'it'} out, and the premise "
                     f"set of `gamma_from` holds Γ's item there.")
    if cuts:
        cl = ", ".join(f"{j} (sentence {i}, {'`notAsCondition`' if k['kind'] == 'notCond' else '`andUnderAppCut`'}"
                       f"{'' if k['place'] == ('own',) else ', under a competitor' + chr(39) + 's negation'})"
                       for j, i, k in cuts)
        th = "Γc" if confined else "Γ"
        parts.append(f"Γ's item{'s' if len(cuts) > 1 else ''} {cl} {'are equations' if len(cuts) > 1 else 'is the equation'} "
                     f"whose premise Γ writes through a cut of the clause's `requires` (`KcoreSpec/TieCutEq.lean`): "
                     f"`andUnderAppCut` reads `K[\\and{{S}}(x, u)]` as `K[x]` with the membership `x ∈ u`, and "
                     f"`notAsCondition` reads `\\not{{SortBool{{}}}}(b)` as `b = false`. The sentence is the item "
                     f"with the premise as the text writes it (`cut<j>_same`: `TieCutEq.textItem`, up to the names of "
                     f"its variables, free and bound), and it is not the item (`cut<j>_differs`). Of the two "
                     f"premises, Γ's is inside the text's in every model; the text's is inside Γ's where definedness "
                     f"is read and, for `notAsCondition`, every element of Bool is `true` or `false`; under a "
                     f"competitor's negation the inclusions swap sides. So for `andUnderAppCut` one direction reads "
                     f"definedness only and the other the constructors' facts (`HoldsShape.NodeFacts`, which a model "
                     f"of {th} has: `cut_nodeFacts`), and for `notAsCondition` both read the constructors' facts and "
                     f"the closure of Bool (`boolClosed`), a premise named in `cut<j>_iff` and `cut<j>_entailed`, "
                     f"not Γ's.")
    if enss:
        el = ", ".join(f"{j} (sentence {i})" for j, i in enss)
        parts.append(f"Γ's item{'s' if len(enss) > 1 else ''} {el} {'are equations' if len(enss) > 1 else 'is the equation'} "
                     f"whose right side r the sentence writes `\\and{{s}}(r, \\top{{s}}())`, s the result sort "
                     f"(`andAsEnsures`: the clause's right side with its `ensures`, the conjunction kompile writes "
                     f"under `\\top`). The sentence is the item so written (`ens<j>_text`, `TieRhs.rhsMap "
                     f"TieRhs.andTop`, up to the indices of its variables), with one variable table, free variable "
                     f"list and sort (`ens<j>_table`, `ens<j>_free`, `ens<j>_srt`), and s a sort whose translation "
                     f"leaves the variable of `\\top` unbound (`ens<j>_sort`), so the two hold in the same models of "
                     f"definedness (`ens<j>_iff`, `TieRhs.rhsMap_iff` with `TieRhs.andTop_agree`): Γ entails the "
                     f"sentence (`ens<j>_entailed`) and the sentence entails the item. It is not the item as written "
                     f"(`ens<j>_differs`).")
    if svs:
        sl_ = ", ".join(f"{j} (sentence {i})" for j, i in svs)
        parts.append(f"Γ's item{'s' if len(svs) > 1 else ''} {sl_} {'are' if len(svs) > 1 else 'is'} test/NoteSetVarIn.lean's "
                     f"`nsvAxG`, `X0 ∈ V0 ∧ X1 ∈ V1 → f(X0, X1) = r` with V0 and V1 element variables, and "
                     f"{'their sentences are' if len(svs) > 1 else 'its sentence is'} `nsvAxS`, `X0 ∈ @S ∧ X1 ∈ @S → "
                     f"f(X0, X1) = r` with the set variable `@S` free (`setVarInDropped`; `sv<j>_text`, kernel). Each "
                     f"holds exactly where `f(X0, X1) = r` holds at every pair of elements of `SortExp`, the sentence "
                     f"by `KCore.setvar_in_drop` (the set of the two elements holds both), the item by "
                     f"`nsv_evar_in_drop`: the two hold in the same models of definedness, of the definition of "
                     f"`\\ceil` and of the sort constant `SortExp` (`sv<j>_iff`, `nsv_iff`, the section `Bridge` "
                     f"as test/NoteSetVarIn.lean writes it). Those two items are Γ's (`sv_sig_pats`), so Γ entails "
                     f"the sentence (`sv<j>_entailed`), and the sentence with them gives the item (`sv<j>_w1`), "
                     f"which `fns_from_text` leaves out (its premise set is the sentence alone). It is not the item "
                     f"(`sv<j>_differs`).")
    if sps:
        gl = "; ".join(f"items {j0} to {j0 + k - 1}, sentence {i}" for j0, k, i in sps)
        parts.append(f"One equation read as several clauses ({gl}): the equation's right side holds alternatives "
                     f"(an `\\or`, or an `\\exists` over a Bool, read case by case), and the reading gives a clause "
                     f"for each alternative, with its condition, and one where none applies. The alignment holds "
                     f"the sentence at each of the clauses' positions (`fnPins`, `TiePair.fnTextMany`: a pinned "
                     f"position holds its sentence, every other position the first sentence of its function and "
                     f"priority; `fnPins_ok`, `fnText_all`). No such item is its sentence (`sp<j>_differs`). The "
                     f"sentence gives an item only together with the function's functional sentence (where an "
                     f"alternative applies, the sentence gives the application every element that alternative "
                     f"holds, and the item one element), and the items give the sentence only all together"
                     + (f": the first is not stated here, and {runs_tied_txt(sps, runs, confined)}; `fns_entailed` and "
                        f"`fns_from_text` leave the items out, and the premise set of `gamma_from` holds Γ's items there."
                        if runs else
                        "; no "
                        "form here states either, so the sentence is uncovered, `fns_entailed` and `fns_from_text` "
                        "leave its items out, and the premise set of `gamma_from` holds Γ's items there."))
    if pns:
        ol = ", ".join(f"{j} (sentence {i})" for j, i, _ in pns)
        parts.append(f"Γ's item{'s' if len(pns) > 1 else ''} {ol} {'are clauses' if len(pns) > 1 else 'is the clause'} "
                     f"read from a `symbol-overload` axiom, pinned to {'their axioms' if len(pns) > 1 else 'its axiom'} "
                     f"(`fnPins`). Γ's item states the equation with a variable x at the argument, bound by the "
                     f"membership of x in the argument pattern `inj{{A, N}}(v)`, and the axiom applies the function to "
                     f"that pattern itself: the axiom is the item's text form (`TieOvlMem.textItem`, up to the names of "
                     f"its variables: `ovlm<j>_same`, in layer 1), and it is not the item (`ovlm<j>_differs`). The two "
                     f"hold in the same models with the constructors' facts in which the argument is one element of N, "
                     f"which Cons-Fun of the injection gives (`TieOvlMem.ovlMem_iff`, `TieOvlMem.argOne_inj`). A model "
                     f"of Γ has both, so Γ entails the axiom (`prios_out_entailed<j>`, layer 1), and the axiom gives the "
                     f"item in a model with both (`ovlm<j>_from_text`), which `fns_from_text` leaves out (its premise "
                     f"set is the sentence alone). The priority 0 the reading gives such a clause is stated by no "
                     f"attribute, so the priorities agree at every position but those (`fn_prios_but`).")
    if exs:
        xl = ", ".join(f"{j} (sentence {i}, `{wx['kind']}`)" for j, i, wx in exs)
        parts.append(f"Γ's item{'s' if len(exs) > 1 else ''} {xl} {'are equations' if len(exs) > 1 else 'is the equation'} "
                     f"read as a clause with existential variables (`existentialClause`): Γ's right side binds "
                     f"the clause's variables under `\\exists` with `\\top` beside the term, where the text writes its own "
                     f"right side, so the item is not the sentence (`ex<j>_differs`). Both are `eqnPat` over one "
                     f"guard list, premise, sort and left side (`ex<j>_text_shape`, `ex<j>_gamma_shape`, read off the "
                     f"sentence by KcoreSpec/TieExClause.lean's parts), and the two right sides hold the same "
                     f"elements of the sort, by the lemma of KcoreSpec/TieExClause.lean each item's comment names, "
                     f"so the two hold in the same interpretations among those with the signature's facts "
                     f"(`ex<j>_iff`; `TieFRSig.SigFacts`: definedness, the item of `⌈_⌉`, each numbered sort one "
                     f"sort): Γ entails the sentence (`ex<j>_entailed`) and the sentence with definedness and "
                     f"`ΓSig` gives the item (`ex<j>_from_text`, W1), which `fns_from_text` leaves out.")
        inh = [(j, i, wx) for j, i, wx in exs if ex_spec(wx["kind"], wx["k"]).get("inh")]
        if inh:
            parts.append("Where the binder's sort is another than the equation's and the body does not hold its "
                         "variable (`unheldAt`: " + ", ".join(f"item {j}, binder sort {wx['B']}" for j, _, wx in inh)
                         + "), the two right sides agree only where that sort has an element: `ex<j>_iff` is stated "
                         "in the interpretations where it has one, the text's theory gives it one (its signature's "
                         "nonemptiness item, `ex<j>_nonempty_text`), which `ex<j>_from_text` holds beside the sentence "
                         "(W1), and Γ gives it one through a value the reader exhibits (`ex<j>_exhibit`, "
                         "`Faithful.inhabited_of_exhibit_withHooks`, in `ex<j>_entailed`).")
    parts.append("Every other item is the translation of its function sentence (`shape`). -/")
    intro = "\n\n".join(textwrap.fill(x, width=100, break_on_hyphens=False, break_long_words=False) for x in parts)
    out = [f"/-! ## Function equations ({nfe} sentences) and priority equations ({npe} sentences)", "", intro, ""]
    pin_what = ("each clause of a run one equation is read as, at that equation" if sps else "") + \
        ("; " if sps and pns else "") + ("each clause read from a `symbol-overload` axiom, at that axiom" if pns else "")
    if not pins:
        out += ["/-- The text sentences of Γ's equations, in `fnItems`'s order: found by head symbol and priority",
                "(`TiePair.fnTextOf`); `shape` is what makes them the equations' sentences. -/",
                "noncomputable def fnText : List AxiomDecl := TiePair.fnTextOf c U.all", "",
                "/-- **`fnText` is the account's function-equation and priority-equation classes**: the same",
                "indices, each once. -/",
                "theorem fns_account :",
                '    (classOf "function equation" ++ classOf "priority equation").isPerm (fnText.map (·.index)) = true := by',
                "  decide +kernel", ""]
    else:
        po = ' ++ fnPinOther' if pin_other else ''
        out += (["/-- The pins of the alignment, `(item, sentence index)`: each clause of a run one equation is read",
                 "as, at that equation. -/"] if not pns else
                [textwrap.fill("/-- The pins of the alignment, `(item, sentence index)`: " + pin_what + ". -/",
                               width=100, break_on_hyphens=False, break_long_words=False)]) + [
                "def fnPins : List (Nat × Nat) := [" + ", ".join(f"({j}, {i})" for j, i in pins) + "]", ""]
        if pin_other:
            out += ["/-- The pinned sentences of another account class than the function and priority equations. -/",
                    "def fnPinOther : List Nat := [" + ", ".join(map(str, pin_other)) + "]", ""]
        out += ["/-- The text sentences of Γ's equations, in `fnItems`'s order: a pinned position holds its",
                "sentence, every other one the first sentence of its head symbol and priority that no earlier",
                "position took (`TiePair.fnTextMany`); `shape` is what makes them the equations' sentences. -/",
                "noncomputable def fnTextO : List (Option AxiomDecl) := TiePair.fnTextMany c U.all fnPins", "",
                "/-- **Each pin names a clause position and an equation of that clause's function, no position",
                "twice, the positions of one sentence consecutive** (kernel). -/",
                "theorem fnPins_ok : TiePair.pinsOK c U.all fnPins = true := by decide +kernel", "",
                "/-- **Every position holds a sentence, one per item of `fnItems`** (kernel). -/",
                "theorem fnText_all : TiePair.manyAllSomeB fnTextO = true ∧ TiePair.manyLengthB c fnTextO = true := by",
                "  decide +kernel", "",
                "noncomputable def fnText : List AxiomDecl := fnTextO.filterMap id", "",
                "/-- **`fnText` is the account's function-equation and priority-equation classes**"
                + (", with the pinned sentences of another class" if pin_other else "") + ": the same",
                "indices, each once, a pinned sentence at each position of its run. -/",
                "theorem fns_account :",
                f'    (classOf "function equation" ++ classOf "priority equation"{po}).isPerm',
                "      (fnText.map (·.index)).eraseDups = true := by",
                "  decide +kernel", ""]
    if svs:
        out += [setvar_bridge_block().replace("\n/-! ## ", "\n/-! ### ")]
    if acs or rds or cuts or enss or svs:
        out += ["/-- A model of Γ satisfies each of Γ's equations. -/",
                "theorem fnItem_sat {H : HookParams} {M : Type} {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP Γ (cH H))",
                "    {j : Nat} {g : P} (hg : (TiePair.gammaPats c)[j]? = some g) : I ⊧ᴵ g := by",
                "  obtain ⟨it, hit, rfl⟩ : ∃ it ∈ fnItems c, it.pat = g := by",
                "    unfold TiePair.gammaPats at hg",
                "    rw [List.getElem?_map] at hg",
                "    cases h : (fnItems c)[j]? with",
                "    | none => rw [h] at hg; cases hg",
                "    | some it => rw [h] at hg; exact ⟨it, List.mem_of_getElem? h, Option.some.inj hg⟩",
                "  exact hI _ (TiePair.mem_Γ_fns (Or.inl ⟨it, by rw [TiePair.fnItems_withHooks]; exact hit, rfl⟩))", ""]
    for j, i, p in ws:
        out += [f"/-- Γ's axiom of item {j} (sentence {i}, priority {p}). -/",
                f"noncomputable def prioAx{j} : Kore.Axiom := ((TiePair.fnAxioms c)[{j}]?).getD ⟨[], .top KoreAML.R, []⟩",
                f"theorem prioAx{j}_at : (TiePair.fnAxioms c)[{j}]? = some prioAx{j} := by decide +kernel",
                f"noncomputable def prioItem{j} : P := (trAxiom [] [] ⟨0, \"kernel\", prioAx{j}⟩).pat",
                f"theorem prioItem{j}_at : (TiePair.gammaPats c)[{j}]? = some prioItem{j} := TiePair.gammaPats_at prioAx{j}_at",
                f"kernel_rfl fnText_at{j} : fnText[{j}]? = some U.ax{i}",
                "/-- Its premise has the negated conjunct, the clauses of a smaller priority. -/",
                f"theorem prio{j}_narrowed : (TiePair.negParts prioAx{j}.pattern).isSome = true := by decide +kernel",
                f"/-- **Γ's item without the priority premise is the text's sentence {i}** (`TiePair.minusNeg`, up",
                "to the indices of its variables: `TiePair.sameB`; kernel), and it is not the sentence. -/",
                f"theorem prio{j}_text : TiePair.sameB (TiePair.minusNeg prioAx{j}) (trS U.ax{i}).pat = true := by decide +kernel",
                f"theorem prio{j}_differs : prioItem{j} ≠ (trS U.ax{i}).pat := by decide +kernel",
                f"/-- **W1**: the text's sentence {i} entails Γ's item {j}, in every model of definedness. -/",
                f"theorem prio{j}_w1 : TiePair.Texts [(trS U.ax{i}).pat] ⊧ prioItem{j} :=",
                f"  fun {{M}} _ {{I}} hI => TiePair.item_of_sentence (TiePair.defOK_texts hI) prio{j}_text",
                "    (hI _ (Or.inl (List.mem_singleton_self _)))", ""]
    for j, i in acs:
        out += [f"/-- Γ's item {j} (sentence {i}). -/",
                f"noncomputable def acItem{j} : P := (TiePair.gammaPats c).getD {j} ⊥",
                f"theorem acItem{j}_at : (TiePair.gammaPats c)[{j}]? = some acItem{j} := by decide +kernel",
                f"kernel_rfl fnText_at{j} : fnText[{j}]? = some U.ax{i}",
                f"/-- **Γ's item {j} and sentence {i} agree** up to the order of the operands of their sorted",
                "disjunctions and the names of their variables (`TieAlpha.acEqB`; kernel), and the item is not the",
                "sentence as written. -/",
                f"theorem ac{j}_same : TieAlpha.acEqB acItem{j} (trS U.ax{i}).pat = true := by decide +kernel",
                f"theorem ac{j}_differs : acItem{j} ≠ (trS U.ax{i}).pat := by decide +kernel",
                f"/-- **Sentence {i} and Γ's item {j} are satisfied by the same interpretations.** -/",
                f"theorem ac{j}_iff {{M : Type}} {{I : Interpretation KoreAML.Sym M}} : (I ⊧ᴵ (trS U.ax{i}).pat) ↔ (I ⊧ᴵ acItem{j}) :=",
                f"  (TieAlpha.acEqB_sat ac{j}_same).symm", "",
                f"/-- **E for sentence {i}**: Γ entails it, for every H (`ac{j}_iff`). -/",
                f"theorem ac{j}_entailed (H : HookParams) : Γ (cH H) ⊧ (trS U.ax{i}).pat := by",
                "  intro M _ I hI",
                f"  exact ac{j}_iff.mpr (fnItem_sat hI acItem{j}_at)", ""]
    for j, i in rds:
        out += [f"/-- Γ's axiom of item {j} (sentence {i}). -/",
                f"noncomputable def rdAx{j} : Kore.Axiom := ((TiePair.fnAxioms c)[{j}]?).getD ⟨[], .top KoreAML.R, []⟩",
                f"theorem rdAx{j}_at : (TiePair.fnAxioms c)[{j}]? = some rdAx{j} := by decide +kernel",
                f"noncomputable def rdItem{j} : P := (trAxiom [] [] ⟨0, \"kernel\", rdAx{j}⟩).pat",
                f"theorem rdItem{j}_at : (TiePair.gammaPats c)[{j}]? = some rdItem{j} := TiePair.gammaPats_at rdAx{j}_at",
                f"kernel_rfl fnText_at{j} : fnText[{j}]? = some U.ax{i}",
                f"/-- The alternative of sentence {i}'s right side that holds nothing (`TieRhs.emptyAltOf`): whether it",
                "is the first, and it. -/",
                f"noncomputable def rdAlt{j} : Bool × Kore.Pattern :=",
                f"  (TieRhs.emptyAltOf U.ax{i}.ax.pattern).getD (false, .bottom KoreAML.R)",
                f"kernel_rfl rdAlt{j}_eq : TieRhs.emptyAltOf U.ax{i}.ax.pattern = some rdAlt{j}",
                f"/-- The alternative holds nothing, item {j} is an equation whose right side is a conjunction of two,",
                "and the item with the alternative written beside its first conjunct has the item's variable",
                "table, guards and sort (kernel). -/",
                f"theorem rd{j}_ok : TieRhs.orEmptyOK rdAlt{j}.1 rdAlt{j}.2 rdAx{j} = true := by decide +kernel",
                f"/-- **The text's sentence {i} is Γ's item {j} with the alternative written beside its right side's",
                "first conjunct** (`TieRhs.orEmptyIn`, up to the indices of its variables; kernel), and the item is",
                "not the sentence. -/",
                f"theorem rd{j}_text : TiePair.sameB",
                f"    (trAxiom [] [] ⟨0, \"kernel\", TieRhs.rhsMap (TieRhs.orEmptyIn rdAlt{j}.1 rdAlt{j}.2) rdAx{j}⟩).pat",
                f"    (trS U.ax{i}).pat = true := by decide +kernel",
                f"theorem rd{j}_differs : rdItem{j} ≠ (trS U.ax{i}).pat := by decide +kernel",
                f"/-- **Sentence {i} and Γ's item {j} hold in the same models of definedness.** -/",
                f"theorem rd{j}_iff {{M : Type}} {{I : Interpretation KoreAML.Sym M}} (hD : DefOK I) :",
                f"    (I ⊧ᴵ (trS U.ax{i}).pat) ↔ (I ⊧ᴵ rdItem{j}) :=",
                f"  (TiePair.sameB_iff rd{j}_text).trans (TieRhs.orEmptyOK_iff hD rd{j}_ok)", "",
                f"/-- **E for sentence {i}**: Γ entails it, for every H (`rd{j}_iff`). -/",
                f"theorem rd{j}_entailed (H : HookParams) : Γ (cH H) ⊧ (trS U.ax{i}).pat := by",
                "  intro M _ I hI",
                f"  exact (rd{j}_iff (defOK hI)).mpr (fnItem_sat hI rdItem{j}_at)", ""]
    if cuts:
        th = "Γc" if confined else "Γ"
        out += ["theorem cut_sortOf_true (H : HookParams) : (cH H).sortOf (KCore.bool true) = some Srt.bool := by",
                "  rw [Semantics.sortOf_withHooks _ _ noRaw]; decide +kernel"]
        if any(k["kind"] == "notCond" for _, _, k in cuts):
            out += ["theorem cut_sortOf_false (H : HookParams) : (cH H).sortOf (KCore.bool false) = some Srt.bool := by",
                    "  rw [Semantics.sortOf_withHooks _ _ noRaw]; decide +kernel"]
        out += ["", f"/-- A model of {th} has the constructors' facts. -/",
                "theorem cut_nodeFacts (H : HookParams) {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}",
                f"    (hI : I ⊧ᴵP {th} (cH H)) : HoldsShape.NodeFacts (cH H) I :="]
        out += (["  HoldsShape.nodeFacts_of_core (coreOKH H) hI", ""] if confined else
                ["  HoldsShape.nodeFacts_of_core (coreOKH H)",
                 "    (by rw [Γc_plain ((Semantics.readsConfined_withHooks c H).trans readsConfined_c)]; exact hI)", ""])
    # a model of the theory as a model of Γ, for `fnItem_sat`
    gm = "(fun φ hφ => hI φ (Or.inl hφ))" if confined else "hI"
    for j, i, k in cuts:
        kl, pl = cut_lits(k)
        f = cut_form(k)
        what = ("the `requires` `\\not{SortBool{}}(b)`" if f == "not" else
                "the conjunction at the argument path " + str(k["path"]) + " of the `requires`")
        where = ("" if k["place"] == ("own",) else
                 f", the cut premise the competitor {k['place'][1]}'s under its {k['place'][2]} binders")
        out += [f"/-- Γ's axiom of item {j} (sentence {i}). -/",
                f"noncomputable def cutAx{j} : Kore.Axiom := ((TiePair.fnAxioms c)[{j}]?).getD ⟨[], .top KoreAML.R, []⟩",
                f"theorem cutAx{j}_at : (TiePair.fnAxioms c)[{j}]? = some cutAx{j} := by decide +kernel",
                f"noncomputable def cutItem{j} : P := (trAxiom [] [] ⟨0, \"kernel\", cutAx{j}⟩).pat",
                f"theorem cutItem{j}_at : (TiePair.gammaPats c)[{j}]? = some cutItem{j} := TiePair.gammaPats_at cutAx{j}_at",
                f"kernel_rfl fnText_at{j} : fnText[{j}]? = some U.ax{i}",
                f"/-- The text's form of item {j}: {what}{where}. -/",
                f"noncomputable def cutText{j} : P := (TieCutEq.textItem {kl} {pl} cutAx{j}).getD .bottom",
                f"kernel_rfl cut{j}_text_eq : TieCutEq.textItem {kl} {pl} cutAx{j} = some cutText{j}",
                "/-- The two forms have the same free variables, and the cut premise is of the form the converse",
                "inclusions read (kernel). -/",
                f"theorem cut{j}_shape : TieCutEq.shapeOK {kl} {pl} cutAx{j} = true := by decide +kernel",
                f"theorem cut{j}_facts : TieCutEq.factsOK c {kl} {pl} cutAx{j} = true := by decide +kernel",
                f"/-- **Sentence {i} is the text's form of item {j}** up to the names of the variables (kernel), and",
                "is not the item. -/",
                f"theorem cut{j}_same : TieAlpha.acEqB cutText{j} (trS U.ax{i}).pat = true := by decide +kernel",
                f"theorem cut{j}_differs : cutItem{j} ≠ (trS U.ax{i}).pat := by decide +kernel", ""]
        facts = f"((TieCutEq.factsOK_withHooks c H _ _ _).trans cut{j}_facts)"
        if f == "own":
            out += [f"/-- **Sentence {i} gives Γ's item {j}** in every model of definedness. -/",
                    f"theorem cut{j}_from_text {{M : Type}} {{I : Interpretation KoreAML.Sym M}} (hD : DefOK I)",
                    f"    (h : I ⊧ᴵ (trS U.ax{i}).pat) : I ⊧ᴵ cutItem{j} :=",
                    f"  TieCutEq.cutEq_from_text_pure hD cut{j}_text_eq cut{j}_shape ((TieAlpha.acEqB_sat cut{j}_same).mpr h)", "",
                    f"/-- **E for sentence {i}**: {th} entails it, for every H (`cut_nodeFacts`). -/",
                    f"theorem cut{j}_entailed (H : HookParams) : {th} (cH H) ⊧ (trS U.ax{i}).pat := by",
                    "  intro M _ I hI",
                    f"  exact (TieAlpha.acEqB_sat cut{j}_same).mp (TieCutEq.cutEq_entailed (k := {kl}) (cut_nodeFacts H hI)",
                    f"    (cut_sortOf_true H) (fun h => nomatch h) cut{j}_text_eq cut{j}_shape {facts}",
                    f"    (fnItem_sat {gm} cutItem{j}_at))", ""]
        elif f == "under":
            out += [f"/-- **E for sentence {i}**: Γ entails it, for every H; of the model only definedness is read. -/",
                    f"theorem cut{j}_entailed (H : HookParams) : Γ (cH H) ⊧ (trS U.ax{i}).pat := by",
                    "  intro M _ I hI",
                    f"  exact (TieAlpha.acEqB_sat cut{j}_same).mp",
                    f"    (TieCutEq.cutEq_entailed_pure (defOK hI) cut{j}_text_eq cut{j}_shape (fnItem_sat hI cutItem{j}_at))", "",
                    f"/-- **Sentence {i} gives Γ's item {j}** in a model with the constructors' facts, for every H. -/",
                    f"theorem cut{j}_from_text (H : HookParams) {{M : Type}} [Inhabited M] {{I : Interpretation KoreAML.Sym M}}",
                    f"    (N : HoldsShape.NodeFacts (cH H) I) (h : I ⊧ᴵ (trS U.ax{i}).pat) : I ⊧ᴵ cutItem{j} :=",
                    f"  TieCutEq.cutEq_from_text (k := {kl}) N (cut_sortOf_true H) (fun h => nomatch h) cut{j}_text_eq cut{j}_shape",
                    f"    {facts} ((TieAlpha.acEqB_sat cut{j}_same).mpr h)", ""]
        else:
            out += [f"/-- **Sentence {i} and Γ's item {j} hold in the same models** among those with the constructors'",
                    "facts in which every element of Bool is `true` or `false`, for every H. -/",
                    f"theorem cut{j}_iff (H : HookParams) {{M : Type}} [Inhabited M] {{I : Interpretation KoreAML.Sym M}}",
                    "    (N : HoldsShape.NodeFacts (cH H) I) (hcl : I ⊧ᴵ boolClosed (cH H)) :",
                    f"    (I ⊧ᴵ (trS U.ax{i}).pat) ↔ (I ⊧ᴵ cutItem{j}) :=",
                    f"  (TieAlpha.acEqB_sat cut{j}_same).symm.trans (TieCutEq.cutEq_iff N (cut_sortOf_true H)",
                    f"    (fun _ => ⟨cut_sortOf_false H, hcl⟩) cut{j}_text_eq cut{j}_shape {facts})", "",
                    f"/-- Sentence {i} holds in a model of {th} in which Bool is closed, for every H. -/",
                    f"theorem cut{j}_entailed (H : HookParams) {{M : Type}} [Inhabited M] {{I : Interpretation KoreAML.Sym M}}",
                    f"    (hI : I ⊧ᴵP {th} (cH H)) (hcl : I ⊧ᴵ boolClosed (cH H)) : I ⊧ᴵ (trS U.ax{i}).pat :=",
                    f"  (cut{j}_iff H (cut_nodeFacts H hI) hcl).mpr (fnItem_sat {gm} cutItem{j}_at)", ""]
    for j, i in enss:
        out += [f"/-- Γ's axiom of item {j} (sentence {i}). -/",
                f"noncomputable def ensAx{j} : Kore.Axiom := ((TiePair.fnAxioms c)[{j}]?).getD ⟨[], .top KoreAML.R, []⟩",
                f"theorem ensAx{j}_at : (TiePair.fnAxioms c)[{j}]? = some ensAx{j} := by decide +kernel",
                f"noncomputable def ensItem{j} : P := (trAxiom [] [] ⟨0, \"kernel\", ensAx{j}⟩).pat",
                f"theorem ensItem{j}_at : (TiePair.gammaPats c)[{j}]? = some ensItem{j} := TiePair.gammaPats_at ensAx{j}_at",
                f"kernel_rfl fnText_at{j} : fnText[{j}]? = some U.ax{i}",
                f"/-- Its parts `\\implies{{R}}(prem, \\equals{{s, R'}}(l, r))`. -/",
                f"noncomputable def ensParts{j} : Kore.KSort × Kore.Pattern × Kore.KSort × Kore.KSort × Kore.Pattern × Kore.Pattern :=",
                f"  (TieRhs.eqParts ensAx{j}.pattern).getD",
                "    (KoreAML.R, .top KoreAML.R, KoreAML.R, KoreAML.R, .top KoreAML.R, .top KoreAML.R)",
                f"kernel_rfl ensParts{j}_eq : TieRhs.eqParts ensAx{j}.pattern = some ensParts{j}",
                f"theorem ensAx{j}_pattern : ensAx{j}.pattern = .implies ensParts{j}.1 ensParts{j}.2.1",
                f"    (.equals ensParts{j}.2.2.1 ensParts{j}.2.2.2.1 ensParts{j}.2.2.2.2.1 ensParts{j}.2.2.2.2.2) :=",
                f"  TieRhs.eqParts_eq ensParts{j}_eq",
                f"/-- The result sort's translation leaves the variable of `\\top` unbound (kernel). -/",
                f"theorem ens{j}_sort : (trSort (tableOf ensAx{j}.sortVars ensAx{j}.pattern) ensParts{j}.2.2.1).isFreeEvar topVar",
                "    = false := by decide +kernel",
                f"/-- The item with its right side written `\\and{{s}}(r, \\top{{s}}())` has the item's variable table, free",
                "variables and sort (kernel). -/",
                f"theorem ens{j}_table : tableOf (TieRhs.rhsMap TieRhs.andTop ensAx{j}).sortVars",
                f"    (TieRhs.rhsMap TieRhs.andTop ensAx{j}).pattern = tableOf ensAx{j}.sortVars ensAx{j}.pattern := by decide +kernel",
                f"theorem ens{j}_free : ((TieRhs.rhsMap TieRhs.andTop ensAx{j}).sortVars.map sortVarKey ++",
                f"    freeOf [] (TieRhs.rhsMap TieRhs.andTop ensAx{j}).pattern).eraseDups =",
                f"    (ensAx{j}.sortVars.map sortVarKey ++ freeOf [] ensAx{j}.pattern).eraseDups := by decide +kernel",
                f"theorem ens{j}_srt : sortOf [] (TieRhs.rhsMap TieRhs.andTop ensAx{j}).pattern = sortOf [] ensAx{j}.pattern := by",
                "  decide +kernel",
                f"/-- **The text's sentence {i} is Γ's item {j} with its right side r written `\\and{{s}}(r, \\top{{s}}())`**",
                "(up to the indices of its variables; kernel), and the item is not the sentence. -/",
                f"theorem ens{j}_text : TiePair.sameB (trAxiom [] [] ⟨0, \"kernel\", TieRhs.rhsMap TieRhs.andTop ensAx{j}⟩).pat",
                f"    (trS U.ax{i}).pat = true := by decide +kernel",
                f"theorem ens{j}_differs : ensItem{j} ≠ (trS U.ax{i}).pat := by decide +kernel",
                f"/-- **Sentence {i} and Γ's item {j} hold in the same models of definedness.** -/",
                f"theorem ens{j}_iff {{M : Type}} {{I : Interpretation KoreAML.Sym M}} (hD : DefOK I) :",
                f"    (I ⊧ᴵ (trS U.ax{i}).pat) ↔ (I ⊧ᴵ ensItem{j}) :=",
                f"  (TiePair.sameB_iff ens{j}_text).trans",
                f"    (TieRhs.rhsMap_iff hD ensAx{j}_pattern (fun e b hb => TieRhs.andTop_agree hD ens{j}_sort e b hb)",
                f"      ens{j}_table ens{j}_free ens{j}_srt)", "",
                f"/-- **E for sentence {i}**: Γ entails it, for every H (`ens{j}_iff`). -/",
                f"theorem ens{j}_entailed (H : HookParams) : Γ (cH H) ⊧ (trS U.ax{i}).pat := by",
                "  intro M _ I hI",
                f"  exact (ens{j}_iff (defOK hI)).mpr (fnItem_sat hI ensItem{j}_at)", ""]
    if svs:
        out += ["/-- The two signature items `nsv_iff` reads: the definition of `\\ceil` and the sort constant `SortExp`. -/",
                "noncomputable def svSigPats : List P := [ceilDefItem.pat, (sortConstantItem ⟨\"SortExp\", [], false⟩).pat]", "",
                "kernel_rfl sv_sigItems_withHooks : ∀ (c : Semantics) (H : HookParams), sigItems (c.withHooks H) = sigItems c", "",
                "theorem sv_sig_exp : (sigItems c).any",
                "    (fun it => decide (it.pat = (sortConstantItem ⟨\"SortExp\", [], false⟩).pat)) = true := by decide +kernel", "",
                "/-- **The two signature items are items of Γ** (`ΓSig`; kernel for the sort constant). -/",
                "theorem sv_sig_pats (H : HookParams) : ∀ φ ∈ svSigPats, ΓSig (cH H) φ := by",
                "  intro φ hφ",
                "  simp only [svSigPats, List.mem_cons, List.mem_nil_iff, or_false] at hφ",
                "  refine Or.inl (Or.inl ?_)",
                "  rw [sv_sigItems_withHooks]",
                "  rcases hφ with rfl | rfl",
                "  · exact ⟨_, sig_ceilDef, rfl⟩",
                "  · obtain ⟨it, hit, h⟩ := List.any_eq_true.mp sv_sig_exp",
                "    exact ⟨it, hit, of_decide_eq_true h⟩", ""]
    for j, i in svs:
        out += [f"/-- **Γ's axiom of item {j} (sentence {i}) is `nsvAxG`**, the clause with two distinct variables (kernel). -/",
                f"theorem svAx{j}_at : (TiePair.fnAxioms c)[{j}]? = some nsvAxG := by decide +kernel",
                f"noncomputable def svItem{j} : P := (trAxiom [] [] ⟨0, \"kernel\", nsvAxG⟩).pat",
                f"theorem svItem{j}_at : (TiePair.gammaPats c)[{j}]? = some svItem{j} := TiePair.gammaPats_at svAx{j}_at",
                f"kernel_rfl fnText_at{j} : fnText[{j}]? = some U.ax{i}",
                f"/-- **The translation of the text's sentence {i} is that of `nsvAxS`**, the axiom with the two memberships",
                "in the set variable `@VarS` (kernel), and the sentence is not Γ's item. -/",
                f"theorem sv{j}_text : (trS U.ax{i}).pat = (trAxiom [] [] ⟨0, \"kernel\", nsvAxS⟩).pat := by decide +kernel",
                f"theorem sv{j}_differs : svItem{j} ≠ (trS U.ax{i}).pat := by decide +kernel",
                f"/-- **Sentence {i} and Γ's item {j} hold in the same models** of definedness, of the definition of",
                "`\\ceil` and of the sort constant `SortExp`. -/",
                f"theorem sv{j}_iff {{M : Type}} [Inhabited M] {{I : Interpretation KoreAML.Sym M}} (hD : DefOK I)",
                "    (hc : I ⊧ᴵ ceilDefItem.pat) (hE : I ⊧ᴵ (sortConstantItem ⟨\"SortExp\", [], false⟩).pat) :",
                f"    (I ⊧ᴵ (trS U.ax{i}).pat) ↔ (I ⊧ᴵ svItem{j}) := by",
                f"  rw [sv{j}_text]; exact nsv_iff hD hc hE",
                f"/-- **W1**: the sentence, with the definition of `\\ceil` and the sort constant `SortExp`, entails",
                f"Γ's item {j}. -/",
                f"theorem sv{j}_w1 : TiePair.Texts ((trS U.ax{i}).pat :: svSigPats) ⊧ svItem{j} :=",
                f"  fun {{M}} _ {{I}} hI => (sv{j}_iff (TiePair.defOK_texts hI)",
                "    (hI _ (Or.inl (by simp [svSigPats]))) (hI _ (Or.inl (by simp [svSigPats])))).mp",
                "    (hI _ (Or.inl (List.mem_cons_self ..)))", "",
                f"/-- **E for sentence {i}**: Γ entails it, for every H (`sv{j}_iff`, `sv_sig_pats`). -/",
                f"theorem sv{j}_entailed (H : HookParams) : Γ (cH H) ⊧ (trS U.ax{i}).pat := by",
                "  intro M _ I hI",
                "  have hs : ∀ φ ∈ svSigPats, I ⊧ᴵ φ := fun φ hφ =>",
                "    hI _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (sv_sig_pats H φ hφ)))))))",
                f"  exact (sv{j}_iff (defOK hI) (hs _ (by simp [svSigPats])) (hs _ (by simp [svSigPats]))).mpr",
                f"    (fnItem_sat hI svItem{j}_at)", ""]
    if exs:
        out += ["section", "", "open KoreAML.TieFR KCore.TieExClause", ""]
        for j, i, wx in exs:
            out += ex_block(j, i, wx)
        out += ["end", ""]
    for j, i in uns:
        out += [f"/-- Γ's item {j} (sentence {i}): no reading here ties it. -/",
                f"noncomputable def unItem{j} : P := (TiePair.gammaPats c).getD {j} ⊥",
                f"theorem unItem{j}_at : (TiePair.gammaPats c)[{j}]? = some unItem{j} := by decide +kernel",
                f"kernel_rfl fnText_at{j} : fnText[{j}]? = some U.ax{i}",
                f"/-- **Γ's item {j} is not the text's sentence {i}** (kernel): the sentence is uncovered. -/",
                f"theorem un{j}_differs : unItem{j} ≠ (trS U.ax{i}).pat := by decide +kernel", ""]
    sat = {j: (n_, ci) for n_, ci, j, _ in split_at}
    for j0, k, i in sps:
        for m in range(k):
            j = j0 + m
            out += [f"/-- Γ's item {j}, the clause {m} of the {k} that sentence {i} is read as. -/",
                    f"noncomputable def spItem{j} : P := (TiePair.gammaPats c).getD {j} ⊥",
                    f"theorem spItem{j}_at : (TiePair.gammaPats c)[{j}]? = some spItem{j} := by decide +kernel",
                    f"kernel_rfl fnText_at{j} : fnText[{j}]? = some U.ax{i}",
                    f"/-- **Γ's item {j} is not the text's sentence {i}** (kernel)"
                    + (f": the run's items give the sentence together (`sp{j0}_entailed`). -/" if runs else
                       ": the sentence is uncovered. -/"),
                    f"theorem sp{j}_differs : spItem{j} ≠ (trS U.ax{i}).pat := by decide +kernel", ""]
            if j in sat:
                n_, ci = sat[j]
                out += [f"/-- **The clause {ci} of `{n_}`, which `attrs_prios_but` leaves out, is Γ's item {j}**, aligned with",
                        f"sentence {i}, and its priority is the one that sentence states (kernel). -/",
                        f"theorem prios_split_at{j} : ((c.allFns.takeWhile (c.symName ·.label != \"{n_}\")).map (·.clauses.length)).sum + {ci} = {j} ∧",
                        f"    (fnText[{j}]?).map (·.index) = some {i} ∧",
                        f"    (c.allFns.flatMap (fun f => f.clauses.map (·.prio)))[{j}]? = some (AttrsAgree.prioOf U.ax{i}.ax.attributes) := by",
                        "  decide +kernel", ""]
    for j, i, om in pns:
        out += [f"kernel_rfl fnText_at{j} : fnText[{j}]? = some U.ax{i}",
                f"/-- **Γ's item {j} is not the text's sentence {i}** (kernel). -/",
                f"theorem ovlm{j}_differs : ovlmItem{j} ≠ (trS U.ax{i}).pat := by decide +kernel", "",
                f"/-- **Sentence {i} gives Γ's item {j}** in a model with the constructors' facts and Cons-Fun of the",
                "injection, for every H (`TieOvlMem.ovlMem_from_text`). -/",
                f"theorem ovlm{j}_from_text (H : HookParams) {{M : Type}} [Inhabited M] {{I : Interpretation KoreAML.Sym M}}",
                f"    (N : HoldsShape.NodeFacts (cH H) I) (hf : I ⊧ᴵ (Cons.funItem \"{om['sort']}\" (.inj \"{om['arg']}\")).pat)",
                f"    (h : I ⊧ᴵ (trS U.ax{i}).pat) : I ⊧ᴵ ovlmItem{j} :=",
                f"  TieOvlMem.ovlMem_from_text N ovlm{j}_text_eq ((TieOvlMem.okB_withHooks c H _).trans ovlm{j}_ok)",
                f"    (TieOvlMem.argOne_inj N.defOK hf ovlm{j}_inj) ((TieAlpha.acEqB_sat ovlm{j}_same).mpr h)", ""]
    item = ({j: f"prioItem{j}" for j, _, _ in ws} | {j: f"acItem{j}" for j, _ in acs} |
            {j: f"rdItem{j}" for j, _ in rds} | {j: f"unItem{j}" for j, _ in uns} | {j: f"cutItem{j}" for j, _, _ in cuts} |
            {j: f"ensItem{j}" for j, _ in enss} | {j: f"svItem{j}" for j, _ in svs} | {j: f"spItem{j}" for j in spjs} |
            {j: f"ovlmItem{j}" for j in pnjs} | {j: f"exItem{j}" for j in exjs})
    tp = "(fnText.map (trS · |>.pat))"
    for j in at:
        tp = f"({tp}.set {j} {item[j]})"
    sl = ", ".join(map(str, at))
    hs = ", ".join(f"h{j}" for j in at)
    ne = ", ".join(f"List.getElem?_set_ne (Ne.symm h{j})" for j in reversed(at))
    split_hn = (f"  obtain ⟨{hs}⟩ := hn" if len(at) > 1 else f"  have h{at[0]} := hn")
    out += ["/-- The premise set's equations, in `fnItems`'s order: each text sentence's translation, and Γ's",
            f"item at {'positions' if len(at) > 1 else 'position'} {sl}. -/",
            f"noncomputable def textPats : List P := {tp[1:-1]}", "",
            "/-- **Each of Γ's equations is the translation of its text sentence**, but the ones set to Γ's",
            "items (kernel). -/",
            "theorem shape : TiePair.shapeB (TiePair.gammaPats c) textPats = true := by decide +kernel", "",
            "theorem shapeH (H : HookParams) : TiePair.shapeB (TiePair.gammaPats (cH H)) textPats = true := by",
            "  rw [TiePair.gammaPats_withHooks]; exact shape", "",
            "/-- The positions set to Γ's items. -/",
            f"def pairSetAt : List Nat := [{sl}]", "",
            "theorem textPats_of {j : Nat} {ad : AxiomDecl} (hj : fnText[j]? = some ad) (hn : j ∉ pairSetAt) :",
            "    textPats[j]? = some (trS ad).pat := by",
            "  simp only [pairSetAt, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn",
            split_hn,
            "  unfold textPats",
            f"  rw [{ne}, List.getElem?_map, hj]",
            "  rfl", ""]
    # the cut items whose sentence Γ entails (`fns_entailed` holds them), the others; those whose sentence
    # gives the item in every model of definedness (`fns_from_text` holds them), the others
    ce = [(j, i) for j, i, k in cuts if cut_in_entailed(k, confined)]
    cx = [j for j, _, k in cuts if not cut_in_entailed(k, confined)]
    cf = [j for j, _, k in cuts if cut_form(k) == "own"]
    cy = [j for j, _, k in cuts if cut_form(k) != "own"]
    svjs = [j for j, _ in svs]
    ex_f = sorted(ujs + cy + svjs + spjs + pnjs + exjs)
    out_l = ", ".join(map(str, sorted(wjs + ujs + cx + spjs)))
    via = [f"item {j} through `ac{j}_iff`" for j, _ in acs] + [f"item {j} through `rd{j}_iff`" for j, _ in rds] + \
        [f"item {j} through `ens{j}_iff`" for j, _ in enss]
    via_e = via + [f"item {j} by `cut{j}_entailed`" for j, _ in ce] + [f"item {j} by `sv{j}_entailed`" for j in svjs] + \
        [f"item {j} by `prios_out_entailed{j}`" for j in pnjs] + [f"item {j} by `ex{j}_entailed`" for j in exjs]
    via_f = via + [f"item {j} by `cut{j}_from_text`" for j in cf]
    but = ([f"the narrowed ones (items {', '.join(map(str, wjs))})"] if ws else []) + \
        ([f"the untied ones (items {', '.join(map(str, ujs))})"] if uns else []) + \
        ([f"the cut ones whose entailment reads more than Γ (items {', '.join(map(str, cx))})"] if cx else []) + \
        ([f"the clauses of one equation (items {', '.join(map(str, spjs))})"] if sps else [])
    but_f = ([f"the untied ones (items {', '.join(map(str, ujs))})"] if uns else []) + \
        ([f"the cut ones given with the constructors' facts (items {', '.join(map(str, cy))})"] if cy else []) + \
        ([f"the set-variable ones given with two signature items (items {', '.join(map(str, svjs))})"] if svs else []) + \
        ([f"the clauses of one equation (items {', '.join(map(str, spjs))})"] if sps else []) + \
        ([f"the overload clauses given with the constructors' facts and Cons-Fun of the injection (items "
          f"{', '.join(map(str, pnjs))})"] if pns else []) + \
        ([f"the existential clauses given with `ΓSig` (items {', '.join(map(str, exjs))})"] if exs else [])
    out += [f"/-- **E for the function equations**: Γ entails each sentence of `fnText`"
            + (f" but {' and '.join(but)}" if but else "") + ", for every H"
            + ("; " + ", ".join(via_e) if via_e else "") + ". -/",
            "theorem fns_entailed (H : HookParams) : ∀ (j : Nat) (ad : AxiomDecl), fnText[j]? = some ad →",
            f"    j ∉ ([{out_l}] : List Nat) → Γ (cH H) ⊧ (trS ad).pat := by",
            "  intro j ad hj hn"]
    pnl = [(j, i) for j, i, _ in pns]
    exl = [(j, i) for j, i, _ in exs]
    for j, i in acs + rds + ce + list(enss) + list(svs) + pnl + exl:
        ent = f"ac{j}_entailed" if (j, i) in acs else f"rd{j}_entailed" if (j, i) in rds else \
            f"ens{j}_entailed" if (j, i) in enss else f"sv{j}_entailed" if (j, i) in svs else \
            f"prios_out_entailed{j}" if (j, i) in pnl else f"ex{j}_entailed" if (j, i) in exl else f"cut{j}_entailed"
        out += [f"  by_cases h{j} : j = {j}",
                f"  · subst h{j}",
                f"    rw [fnText_at{j}] at hj",
                f"    rw [← Option.some.inj hj]",
                f"    exact {ent} H"]
    # with no case before it (every item set to Γ's narrowed or untied), the entailment as the goal of
    # `exact` leaves `Inhabited ?M` stuck: the model is taken apart first there
    out += ["  have hn' : j ∉ pairSetAt := by",
            "    simp only [pairSetAt, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢",
            "    omega"]
    out += (["  exact TiePair.entailed (shapeH H) _ (List.mem_of_getElem? (textPats_of hj hn'))", ""]
            if acs or rds or ce or enss or svs or pns or exs else
            ["  intro M _ I hI",
             "  exact TiePair.entailed (shapeH H) _ (List.mem_of_getElem? (textPats_of hj hn')) hI", ""])
    out += ["/-- **The converse for `fnItems`**: each item"
            + (f" but {' and '.join(but_f)}" if but_f else "")
            + " is a consequence of a text sentence, the j-th of `fnText`"
            + ("; the narrowed ones by W1" if ws else "") + ("; " + ", ".join(via_f) if via_f else "")
            + "; the others by their translation. -/",
            "theorem fns_from_text (H : HookParams) :",
            "    ∀ (j : Nat) (it : Item), (fnItems (cH H))[j]? = some it →"
            + (f" j ∉ ([{', '.join(map(str, ex_f))}] : List Nat) →" if ex_f else ""),
            "      ∃ ad, fnText[j]? = some ad ∧ (TiePair.Texts [(trS ad).pat] ⊧ it.pat) := by",
            "  intro j it hj" + (" hu" if ex_f else "")]
    # `hg` and `pick` only where an item set to Γ's is given by its sentence (unused, `pick`'s statement
    # does not elaborate)
    if len(at) > len(ex_f):
        out += ["  have hg : (TiePair.gammaPats c)[j]? = some it.pat := by",
                "    rw [← TiePair.gammaPats_withHooks c H]",
                "    unfold TiePair.gammaPats; rw [List.getElem?_map, hj]; rfl",
                "  have pick : ∀ {i : Nat} {g : P} {ad : AxiomDecl}, (TiePair.gammaPats c)[i]? = some g → fnText[i]? = some ad →",
                "      (TiePair.Texts [(trS ad).pat] ⊧ g) → j = i →",
                "      ∃ ad, fnText[j]? = some ad ∧ (TiePair.Texts [(trS ad).pat] ⊧ it.pat) := by",
                "    intro i g ad hgi hti hent hji",
                "    subst hji",
                "    rw [hgi] at hg",
                "    exact ⟨ad, hti, (Option.some.inj hg) ▸ hent⟩"]
    for j in at:
        out.append(f"  by_cases h{j} : j = {j}")
        if j in wjs:
            out.append(f"  · exact pick prioItem{j}_at fnText_at{j} prio{j}_w1 h{j}")
        elif j in ex_f:
            out.append(f"  · subst h{j}; simp at hu")
        elif j in cf:
            out.append(f"  · exact pick cutItem{j}_at fnText_at{j}")
            out.append(f"      (fun {{M}} _ {{I}} hI => cut{j}_from_text (TiePair.defOK_texts hI)")
            out.append(f"        (hI _ (Or.inl (List.mem_singleton_self _)))) h{j}")
        elif j in [x for x, _ in acs]:
            out.append(f"  · exact pick acItem{j}_at fnText_at{j}")
            out.append(f"      (fun {{M}} _ {{I}} hI => ac{j}_iff.mp (hI _ (Or.inl (List.mem_singleton_self _)))) h{j}")
        elif j in [x for x, _ in enss]:
            out.append(f"  · exact pick ensItem{j}_at fnText_at{j}")
            out.append(f"      (fun {{M}} _ {{I}} hI => (ens{j}_iff (TiePair.defOK_texts hI)).mp")
            out.append(f"        (hI _ (Or.inl (List.mem_singleton_self _)))) h{j}")
        else:
            out.append(f"  · exact pick rdItem{j}_at fnText_at{j}")
            out.append(f"      (fun {{M}} _ {{I}} hI => (rd{j}_iff (TiePair.defOK_texts hI)).mp")
            out.append(f"        (hI _ (Or.inl (List.mem_singleton_self _)))) h{j}")
    out += ["  obtain ⟨t, ht, hent⟩ := TiePair.from_text (shapeH H) j it hj",
            "  unfold textPats at ht",
            f"  rw [{ne}, List.getElem?_map] at ht",
            "  cases hf : fnText[j]? with",
            "  | none => rw [hf] at ht; cases ht",
            "  | some ad => rw [hf] at ht; cases ht; exact ⟨ad, rfl, hent⟩", "",
            ] + ([
            "/-- The priority each function sentence's attributes state is the priority of the clause whose",
            "item it gives, item by item in `fnItems`'s order. -/",
            "theorem fn_prios : fnText.map (fun ad => AttrsAgree.prioOf ad.ax.attributes) =",
            "    c.allFns.flatMap (fun f => f.clauses.map (·.prio)) := by decide +kernel", ""] if not pns else [
            "/-- The positions of the clauses read from a `symbol-overload` axiom. -/",
            f"def priosOutJ : List Nat := [{', '.join(map(str, pnjs))}]", "",
            "/-- The priority each function sentence's attributes state is the priority of the clause whose",
            "item it gives, item by item in `fnItems`'s order, but at the clauses read from a `symbol-overload`",
            "axiom (`priosOutJ`): the axiom states no priority, read as 50, and the reading gives the clause 0. -/",
            "theorem fn_prios_but : fnText.length = (c.allFns.flatMap (fun f => f.clauses.map (·.prio))).length ∧",
            "    ((fnText.map (fun ad => AttrsAgree.prioOf ad.ax.attributes)).zip",
            "      (c.allFns.flatMap (fun f => f.clauses.map (·.prio)))).zipIdx.all",
            "      (fun x => x.1.1 == x.1.2 || priosOutJ.contains x.2) = true := by decide +kernel", ""]) + [

            "/-! ## The converse over Γ's content -/", "",
            "/-- **Every premise of Γ is a consequence of the text's function sentences** (the items set to",
            "Γ's through their sentences" + (", the untied ones as Γ's own" if uns else "")
            + (", the clauses of one equation as Γ's own" if sps else "")
            + (", the overload clauses as Γ's own" if pns else "")
            + (", the existential clauses as Γ's own, which their sentences give with `ΓSig`" if exs else "")
            + "), Γ's rule items and the five parts Γ defines by predicates",
            "(`TiePair.Pre`), for every H. -/",
            "theorem gamma_from (H : HookParams) : ∀ φ, Γ (cH H) φ → TiePair.Pre (cH H) textPats ⊧ φ :=",
            "  TiePair.gamma_from (shapeH H)", ""]
    return "\n".join(out) + "\n"


NSV_TIE = os.path.join(KS, "test/NoteSetVarIn.lean")


def setvar_bridge_block():
    """test/NoteSetVarIn.lean's section `Bridge`, as written there: the sentence `nsvAxS` (two memberships
    in one set variable, `KCore.svinAx`) and Γ's axiom `nsvAxG` (two distinct element variables) hold in
    the same models of definedness, of the definition of `\\ceil` and of the sort constant `SortExp`
    (`nsv_iff`)."""
    t = open(NSV_TIE).read()
    try:
        a = t.index("\nsection Bridge\n") + 1
        b = t.index("\nend Bridge\n", a) + len("\nend Bridge\n")
    except ValueError:
        raise Refused("test/NoteSetVarIn.lean has changed: no section Bridge to copy")
    s = t[a:b]
    if "def nsvAxS" not in s or "def nsvAxG" not in s or "theorem nsv_iff" not in s:
        raise Refused("test/NoteSetVarIn.lean has changed: its section Bridge lacks nsvAxS, nsvAxG or nsv_iff")
    return s


# ---------------------------------------------------------------------------------------------
# with --fn-readings: Γ's item of an equation read as a clause with existential variables
# (`existentialClause`, `Parse.ceRead`) against the sentence. Each shape gives the right side the text
# writes (`text`) and Γ's (`item`) from the parts of the sentence (KcoreSpec/TieExClause.lean's
# `rhsK`, `argK`, `exBK`, ...), the side conditions (`facts`, kernel decisions) and the proof that the
# two equations hold in the same interpretations with the signature's facts (`TieFRSig.SigFacts`), by
# the lemma `lemma` of KcoreSpec/TieExClause.lean. In an expression `@n` is a definition of the item's
# block, `#n` a theorem of it, `AD` the sentence, `KA` the text's alias names, `«SN»` and `«BN»` the
# names of the equation's sort and of the outer binder's, `$z` and `$y` the indices of the variables
# the clause binds that the sentence does not name, `$k` the number of alternatives.
EX_COMMON = [("tbl", "VarTable", "tableOf AD.ax.sortVars AD.ax.pattern"),
             ("ctx", "Ctx", "⟨@tbl, KA⟩"),
             ("ws", "List P", "guardsOf AD.ax"),
             ("r", "EVar", "@tbl.ev (sortVarKey Rv)"),
             ("prem", "P", "tr @ctx (premK AD.ax.pattern)"),
             ("S", "P", "trSort @tbl (srt «SN»)"),
             ("F", "P", "tr @ctx (lhsK AD.ax.pattern)"),
             ("ens", "P", "tr @ctx (ensK AD.ax.pattern)"),
             ("K", "Kore.Pattern", "rhsK AD.ax.pattern")]


def ex_body(call, pre=""):
    return (f"  obtain ⟨σ, hS⟩ := sortAtN F (#nameS H) (#ltS H) @tbl\n{pre}"
            f"  exact eqnPat_of_body F.defOK F.ceilDef hS #guard_r (guardsOf_pred F.defOK AD.ax) fun e m hat a ha =>\n"
            f"    {call}")


def ex_or_many(k):
    """`k` alternatives, nested to the left as the text nests them: definitions, text, item, facts, proof."""
    def part(i):
        e = "@K"
        for _ in range(k - max(i, 2)):
            e = f"(argK 0 {e})"
        return f"tr @ctx (argK {0 if i == 1 else 1} {e})"
    defs = [("z", "EVar", "⟨$z⟩")] + [(f"t{i}_", "P", part(i)) for i in range(1, k + 1)]
    text, item, prf = "@t1_", "sIn @S @S (.evar @z) @t1_", "(cutOf_mem F.defOK F.ceilDef hS #t1_free)"
    for i in range(2, k + 1):
        text = f"sOr @S ({text}) @t{i}_"
        item = f"sOr @S ({item}) (sIn @S @S (.evar @z) @t{i}_)"
        prf = f"(cutOf_or hS {prf}\n      (cutOf_mem F.defOK F.ceilDef hS #t{i}_free))"
    return dict(defs=defs, text=text, item=f"sExists @z @S (sAnd (.evar @z) (sAnd (sTop @S) ({item})))",
                facts=[(f"t{i}_free", f"@t{i}_.isFreeEvar @z = false") for i in range(1, k + 1)],
                proof=ex_body(f"cutOf_body F.defOK hS\n      {prf} ha"))


# in the order the probe tries them; `params` the indices it searches, `noF` where no fact of the
# signature is read, `sB` where the outer binder's sort is named
EX_SHAPES = [
    dict(kind="ensTop", lemma="ExEnsTop.eqnPat_ensTop", noF=True,
         what="`∃x. x ∧ ψ` against the clause's `∃x. x ∧ (⊤ ∧ ψ)`",
         defs=[("x", "EVar", "exVK @tbl @K"), ("psi", "P", "tr @ctx (argK 1 (exBK @K))")],
         text="sExists @x @S (sAnd (.evar @x) @psi)",
         item="sExists @x @S (sAnd (.evar @x) (sAnd (sTop @S) @psi))",
         facts=[("top_free", "@S.isFreeEvar topVar = false")],
         proof="  exact ExEnsTop.eqnPat_ensTop #top_free"),
    dict(kind="ensTopEx", lemma="ensTop_ex_body", sB=True,
         what="`∃x:B. t ∧ ψ` against `∃x:B. t ∧ (⊤ ∧ ψ)`",
         defs=[("x", "EVar", "exVK @tbl @K"), ("sB", "P", "trSort @tbl (srt «BN»)"),
               ("t", "P", "tr @ctx (argK 0 (exBK @K))"), ("psi", "P", "tr @ctx (argK 1 (exBK @K))")],
         text="sExists @x @sB (sAnd @t @psi)", item="sExists @x @sB (sAnd @t (sAnd (sTop @S) @psi))",
         proof=ex_body("ensTop_ex_body F.defOK hS ha")),
    dict(kind="memTerm", lemma="memTerm_body",
         what="`∃x. x ∧ t` against `∃x. x ∧ (⊤ ∧ x ∈ t)`",
         defs=[("x", "EVar", "exVK @tbl @K"), ("t", "P", "tr @ctx (argK 1 (exBK @K))")],
         text="sExists @x @S (sAnd (.evar @x) @t)",
         item="sExists @x @S (sAnd (.evar @x) (sAnd (sTop @S) (sIn @S @S (.evar @x) @t)))",
         proof=ex_body("memTerm_body F.defOK F.ceilDef hS ha")),
    dict(kind="andRight", lemma="andRight_body",
         what="`u ∧ ∃x. (x ∧ ψ)` against `∃x. x ∧ (⊤ ∧ (ψ ∧ x ∈ u))`",
         defs=[("x", "EVar", "exVK @tbl (argK 1 @K)"), ("u", "P", "tr @ctx (argK 0 @K)"),
               ("psi", "P", "tr @ctx (argK 1 (exBK (argK 1 @K)))")],
         text="sAnd @u (sExists @x @S (sAnd (.evar @x) @psi))",
         item="sExists @x @S (sAnd (.evar @x) (sAnd (sTop @S) (sAnd @psi (sIn @S @S (.evar @x) @u))))",
         facts=[("u_free", "@u.isFreeEvar @x = false")],
         proof=ex_body("andRight_body F.defOK F.ceilDef hS #u_free ha")),
    dict(kind="underApp", lemma="underApp_body",
         what="`h(∃x. (x ∧ (l = r)))` against `∃x. h(x) ∧ (⊤ ∧ (l = r))`",
         defs=[("x", "EVar", "exVK @tbl (argK 0 @K)"), ("hd", "P", "sym (.symbol (headK @K))"),
               ("pl", "P", "tr @ctx (eqLK (argK 1 (exBK (argK 0 @K))))"),
               ("pr", "P", "tr @ctx (eqRK (argK 1 (exBK (argK 0 @K))))")],
         text="@hd ⬝ sExists @x @S (sAnd (.evar @x) (sEquals @S @S @pl @pr))",
         item="sExists @x @S (sAnd (@hd ⬝ .evar @x) (sAnd (sTop @S) (sEquals @S @S @pl @pr)))",
         facts=[("hd_free", "@hd.isFreeEvar @x = false")],
         proof=ex_body("underApp_body F.defOK hS #hd_free (fun b _ => sEquals_predOn F.defOK F.ceilDef hS hS _) ha")),
    dict(kind="twoBinders", lemma="twoBinders_body", sB=True,
         what="`∃y:B. ∃z. ((z ∧ t) ∧ u) ∧ ψ` against `∃y:B. ∃z. z ∧ (⊤ ∧ (ψ ∧ (z ∈ t ∧ z ∈ u)))`",
         defs=[("y", "EVar", "exVK @tbl @K"), ("z", "EVar", "exVK @tbl (exBK @K)"),
               ("sB", "P", "trSort @tbl (srt «BN»)"),
               ("t", "P", "tr @ctx (argK 1 (argK 0 (argK 0 (exBK (exBK @K)))))"),
               ("u", "P", "tr @ctx (argK 1 (argK 0 (exBK (exBK @K))))"),
               ("psi", "P", "tr @ctx (argK 1 (exBK (exBK @K)))")],
         text="sExists @y @sB (sExists @z @S (sAnd (sAnd (sAnd (.evar @z) @t) @u) @psi))",
         item="sExists @y @sB (sExists @z @S (sAnd (.evar @z) (sAnd (sTop @S) (sAnd @psi (sAnd (sIn @S @S (.evar @z) @t) "
              "(sIn @S @S (.evar @z) @u))))))",
         proof=ex_body("twoBinders_body F.defOK F.ceilDef hB hS ha",
                       "  obtain ⟨τ, hB⟩ := sortAtN F (#nameB H) (#ltB H) @tbl\n")),
    dict(kind="cutAnd", lemma="cutAnd_body", params="z",
         what="`t ∧ u` against `∃z. z ∧ (⊤ ∧ (z ∈ t ∧ z ∈ u))`",
         defs=[("z", "EVar", "⟨$z⟩"), ("t", "P", "tr @ctx (argK 0 @K)"), ("u", "P", "tr @ctx (argK 1 @K)")],
         text="sAnd @t @u",
         item="sExists @z @S (sAnd (.evar @z) (sAnd (sTop @S) (sAnd (sIn @S @S (.evar @z) @t) (sIn @S @S (.evar @z) @u))))",
         facts=[("t_free", "@t.isFreeEvar @z = false"), ("u_free", "@u.isFreeEvar @z = false")],
         proof=ex_body("cutAnd_body F.defOK F.ceilDef hS #t_free #u_free ha")),
    dict(kind="cutOr", lemma="cutOr_body", params="z",
         what="`t ∨ u` against `∃z. z ∧ (⊤ ∧ (z ∈ t ∨ z ∈ u))`",
         defs=[("z", "EVar", "⟨$z⟩"), ("t", "P", "tr @ctx (argK 0 @K)"), ("u", "P", "tr @ctx (argK 1 @K)")],
         text="sOr @S @t @u",
         item="sExists @z @S (sAnd (.evar @z) (sAnd (sTop @S) (sOr @S (sIn @S @S (.evar @z) @t) (sIn @S @S (.evar @z) @u))))",
         facts=[("t_free", "@t.isFreeEvar @z = false"), ("u_free", "@u.isFreeEvar @z = false")],
         proof=ex_body("cutOr_body F.defOK F.ceilDef hS #t_free #u_free ha")),
    dict(kind="inOr", lemma="inOr_body", params="z",
         what="`X ∨ ∃y. (y ∧ ψ)` against `∃y. ∃z. z ∧ (⊤ ∧ (z ∈ X ∨ (z ∈ y ∧ ψ)))`",
         defs=[("y", "EVar", "exVK @tbl (argK 1 @K)"), ("z", "EVar", "⟨$z⟩"), ("X", "P", "tr @ctx (argK 0 @K)"),
               ("psi", "P", "tr @ctx (argK 1 (exBK (argK 1 @K)))")],
         text="sOr @S @X (sExists @y @S (sAnd (.evar @y) @psi))",
         item="sExists @y @S (sExists @z @S (sAnd (.evar @z) (sAnd (sTop @S) (sOr @S (sIn @S @S (.evar @z) @X) "
              "(sAnd (sIn @S @S (.evar @z) (.evar @y)) @psi)))))",
         facts=[("Xy_free", "@X.isFreeEvar @y = false"), ("Xz_free", "@X.isFreeEvar @z = false"),
                ("psi_free", "@psi.isFreeEvar @z = false"), ("zy", "@z ≠ @y")],
         proof=ex_body("inOr_body F.defOK F.ceilDef hS #Xy_free #Xz_free #psi_free #zy ha")),
    dict(kind="inOrEx", lemma="inOrEx_body, renamed_body", params="y",
         what="`X ∨ ∃y. (y ∧ ψ)` against `∃y. y ∧ (⊤ ∧ (y ∈ X ∨ ∃y'. (y ∈ y' ∧ ψ[y'/y])))`",
         defs=[("y", "EVar", "exVK @tbl (argK 1 @K)"), ("y2", "EVar", "⟨$y⟩"), ("X", "P", "tr @ctx (argK 0 @K)"),
               ("psi", "P", "tr @ctx (argK 1 (exBK (argK 1 @K)))")],
         text="sOr @S @X (sExists @y @S (sAnd (.evar @y) @psi))",
         item="sExists @y @S (sAnd (.evar @y) (sAnd (sTop @S) (sOr @S (sIn @S @S (.evar @y) @X) (sExists @y2 @S "
              "(sAnd (sIn @S @S (.evar @y) (.evar @y2)) (@psi.substEvar @y (.evar @y2)))))))",
         facts=[("X_free", "@X.isFreeEvar @y = false"), ("yy", "@y ≠ @y2"),
                ("ren_ok", "Faithful.renOK @y @y2 @psi = true"), ("y2_free", "@psi.isFreeEvar @y2 = false")],
         proof=ex_body("inOrEx_body F.defOK F.ceilDef hS #X_free #yy\n"
                       "      (fun v w m => renamed_body #ren_ok #y2_free (Or.inr (Or.inl rfl)) e v w m) ha")),
    dict(kind="twice", lemma="ensTop_ex_body, exVac_body",
         what="`∃x. ∃x. (x ∧ ψ)` against `∃x. x ∧ (⊤ ∧ ψ)`",
         defs=[("x", "EVar", "exVK @tbl @K"), ("psi", "P", "tr @ctx (argK 1 (exBK (exBK @K)))")],
         text="sExists @x @S (sExists @x @S (sAnd (.evar @x) @psi))",
         item="sExists @x @S (sAnd (.evar @x) (sAnd (sTop @S) @psi))",
         facts=[("inner_free", "(sExists @x @S (sAnd (.evar @x) @psi)).isFreeEvar @x = false")],
         proof=ex_body("(ensTop_ex_body F.defOK hS ha).trans (exVac_body F.defOK hS #inner_free ha).symm")),
    dict(kind="argName", lemma="exVarTop_body, exVar_body", params="z",
         what="`∃x. x` against `∃z. z ∧ ⊤`",
         defs=[("x", "EVar", "exVK @tbl @K"), ("z", "EVar", "⟨$z⟩")],
         text="sExists @x @S (.evar @x)", item="sExists @z @S (sAnd (.evar @z) (sTop @S))",
         proof=ex_body("iff_of_true (exVarTop_body F.defOK hS ha) (exVar_body F.defOK hS ha)")),
    dict(kind="unheld", lemma="exVac_body",
         what="`∃x. X`, X not holding x, against X",
         defs=[("x", "EVar", "exVK @tbl @K"), ("X", "P", "tr @ctx (exBK @K)")],
         text="sExists @x @S @X", item="@X",
         facts=[("X_free", "@X.isFreeEvar @x = false")],
         proof=ex_body("(exVac_body F.defOK hS #X_free ha).symm")),
    # a binder of another sort than the equation's, whose variable the body does not hold: the two agree
    # where the binder's sort has an element (`inh`: `ex<j>_iff` takes one, `ex<j>_from_text` has the
    # text's nonemptiness item of the sort beside the sentence, `ex<j>_entailed` an exhibited value)
    dict(kind="unheldAt", lemma="exVac_of", sB=True, inh=True,
         what="`∃x:B. X`, X not holding x, against X, where B has an element",
         defs=[("x", "EVar", "exVK @tbl @K"), ("sB", "P", "trSort @tbl (srt «BN»)"), ("X", "P", "tr @ctx (exBK @K)")],
         text="sExists @x @sB @X", item="@X",
         facts=[("X_free", "@X.isFreeEvar @x = false")],
         proof=ex_body("(hb e).elim fun _ hb' => (exVac_of F.defOK hB #X_free hb').symm",
                       "  obtain ⟨τ, hB⟩ := sortAtN F (#nameB H) (#ltB H) @tbl\n"
                       "  have hb : ∀ e : Valuation M, ∃ b, Inh I τ b := fun e => by\n"
                       "    obtain ⟨b, h⟩ := hN e\n"
                       "    rw [#nameB H, Cons.sortP, ← Faithful.trSort_srt (tbl := @tbl), interp_inhOf_of (hB.den e)] at h\n"
                       "    exact ⟨b, h⟩\n")),
    dict(kind="topCut", lemma="topCut_body", params="z",
         what="`X ∧ ψ` against `∃z. z ∧ (⊤ ∧ (z ∈ X ∧ ψ))`",
         defs=[("z", "EVar", "⟨$z⟩"), ("X", "P", "tr @ctx (argK 0 @K)"), ("psi", "P", "tr @ctx (argK 1 @K)")],
         text="sAnd @X @psi",
         item="sExists @z @S (sAnd (.evar @z) (sAnd (sTop @S) (sAnd (sIn @S @S (.evar @z) @X) @psi)))",
         facts=[("X_free", "@X.isFreeEvar @z = false"), ("psi_free", "@psi.isFreeEvar @z = false")],
         proof=ex_body("topCut_body F.defOK F.ceilDef hS #X_free #psi_free ha Iff.rfl")),
    dict(kind="nestedApp", lemma="nestedApp_body, exEqVar_body", params="z",
         what="`∃y. h(∃c. (c ∧ c = y))` against `∃z. h(z) ∧ ⊤`",
         defs=[("y", "EVar", "exVK @tbl @K"), ("c", "EVar", "exVK @tbl (argK 0 (exBK @K))"), ("z", "EVar", "⟨$z⟩"),
               ("hd", "P", "sym (.symbol (headK (exBK @K)))")],
         text="sExists @y @S (@hd ⬝ sExists @c @S (sAnd (.evar @c) (sEquals @S @S (.evar @c) (.evar @y))))",
         item="sExists @z @S (sAnd (@hd ⬝ .evar @z) (sTop @S))",
         facts=[("cy", "@c ≠ @y"), ("hd_free_y", "@hd.isFreeEvar @y = false"), ("hd_free_z", "@hd.isFreeEvar @z = false")],
         proof=ex_body("nestedApp_body F.defOK F.ceilDef hS #cy #hd_free_y #hd_free_z ha")),
    dict(kind="orMany", lemma="cutOf_body, cutOf_or, cutOf_mem", params="zk",
         what="`t₁ ∨ … ∨ tₖ` against `∃z. z ∧ (⊤ ∧ (z ∈ t₁ ∨ … ∨ z ∈ tₖ))`"),
]
EX_BY_KIND = {s["kind"]: s for s in EX_SHAPES}
# the indices the probe searches for the variables the clause binds that the sentence does not name,
# and the numbers of alternatives
EX_VARS, EX_ALTS = 16, range(3, 13)


def ex_spec(kind, k=0):
    s = dict(EX_BY_KIND[kind])
    if kind == "orMany":
        s.update(ex_or_many(k))
    s.setdefault("facts", [])
    return s


def ex_subst(e, local, fact, ad, ka, sn, bn, z, y):
    e = re.sub(r"@(\w+)", lambda m: local(m.group(1)), e)
    e = re.sub(r"#(\w+)", lambda m: fact(m.group(1)), e)
    return (e.replace("AD", ad).replace("KA", ka).replace("«SN»", sn).replace("«BN»", bn)
            .replace("$z", z).replace("$y", y))


def ex_probe_defs():
    """The probe's search for the shape of each item an existential clause gives (`WX` lines): a
    function of the sentence, Γ's item and the variable indices, trying each shape of EX_SHAPES with
    the expressions the test states, and `orMany` for each number of alternatives."""
    out = ["open KoreAML.TieFR KCore.TieExClause in",
           "/-- The first shape of the existential-clause readings that ties Γ's item `g` to the sentence `ad`",
           "(its text `t`): the shape and the indices, or the empty string. -/",
           "def tgExShape (k : Kore.Definition) (ad : AxiomDecl) (t g : P) (sn bn : String) : String := Id.run do",
           "  let mut found := \"\""]
    loc = lambda n: f"{n}_"
    for d in EX_COMMON:
        out.append(f"  let {d[0]}_ : {d[1]} := " + ex_subst(d[2], loc, loc, "ad", "k.aliasNames", "sn", "bn", "0", "0"))
    out.append("  let eqB := fun (tx it : P) => decide (t = eqnPat ws_ r_ prem_ S_ F_ (sAnd tx ens_)) &&")
    out.append("    decide (g = eqnPat ws_ r_ prem_ S_ F_ (sAnd it ens_))")
    for s0 in EX_SHAPES:
        ks = list(EX_ALTS) if s0["kind"] == "orMany" else [0]
        ps = s0.get("params", "")
        for k in ks:
            s = ex_spec(s0["kind"], k)
            sub = lambda e: ex_subst(e, loc, loc, "ad", "k.aliasNames", "sn", "bn", "zi", "yi")
            ind = "  "
            body = []
            if "z" in ps:
                body.append(f"{ind}for zi in List.range {EX_VARS} do"); ind += "  "
            if "y" in ps:
                body.append(f"{ind}for yi in List.range {EX_VARS} do"); ind += "  "
            body.append(f"{ind}if found == \"\" then")
            ind += "  "
            for n, ty, e in s["defs"]:
                body.append(f"{ind}let {n}_ : {ty} := {sub(e)}")
            cond = [f"eqB ({sub(s['text'])}) ({sub(s['item'])})"] + [f"decide ({sub(st)})" for _, st in s["facts"]]
            body.append(f"{ind}if " + " &&\n{ind}    ".replace("{ind}", ind).join(cond) + " then")
            zs = "zi" if "z" in ps else "0"
            ys = "yi" if "y" in ps else "0"
            body.append(f"{ind}  found := s!\"{s['kind']}\\t{{{zs}}}\\t{{{ys}}}\\t{k}\"")
            out += body
    out.append("  return found")
    return "\n".join(out) + "\n"


PROBE_EX = r'''  for j in List.range fis.length do
    match pairText[j]?, fis[j]? with
    | some ad, some it =>
      let t := (trS ad).pat
      if it.pat != t then
        let sn := tgExEqSort ad.ax.pattern
        let bn := tgExBinderSort (KCore.TieExClause.rhsK ad.ax.pattern)
        let f := tgExShape k ad t it.pat sn bn
        if f != "" then
          let no := fun (n : String) => ((List.range (nRegSorts + c.sortNames.length)).find? (c.sortName · == n)).getD 0
          -- whether the text declares the binder's sort a hooked sort (its nonemptiness item's flag)
          let hk := k.modules.any fun m => m.sentences.any fun s => match s with
            | .hookedSort x => x.sort.ident.name == "Sort" ++ bn
            | _ => false
          IO.println s!"WX {j}\t{ad.index}\t{f}\t{sn}\t{no sn}\t{bn}\t{no bn}\t{hk}"
    | _, _ => pure ()'''

PROBE_EX_SORT = r'''/-- The name a sort takes among the semantics' names: `X` for `SortX{}`; empty otherwise. -/
def tgExSortName : Kore.KSort → String
  | .ctor h [] =>
    let l := h.ident.name.toList
    if l.take 4 == ['S', 'o', 'r', 't'] then String.ofList (l.drop 4) else ""
  | _ => ""
/-- The name of an equation sentence's sort. -/
def tgExEqSort : Kore.Pattern → String
  | .implies _ _ (.equals s _ _ _) => tgExSortName s
  | _ => ""
/-- The name of the sort an `\\exists` binds. -/
def tgExBinderSort : Kore.Pattern → String
  | .exist _ x _ => tgExSortName x.sort
  | _ => ""
'''


def ex_block(j, i, wx):
    """The theorems of Γ's item `j`, an existential clause, against its sentence `i`, in the shape the
    probe found (`wx`: the `WX` fields)."""
    s = ex_spec(wx["kind"], wx["k"])
    loc = lambda n: f"ex{j}{n}"
    fct = lambda n: f"ex{j}_{n}"
    sub = lambda e: ex_subst(e, loc, fct, f"U.ax{i}", "kore.aliasNames", f'"{wx["S"]}"', f'"{wx["B"]}"',
                             str(wx["z"]), str(wx["y"]))
    out = [f"/-- Γ's item {j} (sentence {i}): an existential clause, {s['what']} (`{s['lemma']}`). -/",
           f"noncomputable def exItem{j} : P := (TiePair.gammaPats c).getD {j} ⊥",
           f"theorem exItem{j}_at : (TiePair.gammaPats c)[{j}]? = some exItem{j} := by decide +kernel",
           f"kernel_rfl fnText_at{j} : fnText[{j}]? = some U.ax{i}",
           f"/-- **Γ's item {j} is not the text's sentence {i}** (kernel). -/",
           f"theorem ex{j}_differs : exItem{j} ≠ (trS U.ax{i}).pat := by decide +kernel", ""]
    for n, ty, e in EX_COMMON + s["defs"]:
        kw = "noncomputable abbrev" if n == "ctx" else "noncomputable def"
        out.append(f"{kw} {loc(n)} : {ty} := {sub(e)}")
    eq = lambda r: f"eqnPat {loc('ws')} {loc('r')} {loc('prem')} {loc('S')} {loc('F')} (sAnd ({sub(r)}) {loc('ens')})"
    out += ["", f"/-- The translated sentence {i} is `eqnPat` with the right side the text writes (kernel). -/",
            f"theorem {fct('text_shape')} : (trS U.ax{i}).pat = {eq(s['text'])} := by",
            "  decide +kernel", "",
            f"/-- Γ's item {j} is `eqnPat` over the same guards, premise, sort and left side, with the clause's right",
            "side (kernel). -/",
            f"theorem {fct('gamma_shape')} : (TiePair.gammaPats c)[{j}]? = some ({eq(s['item'])}) := by",
            "  decide +kernel", "",
            f"theorem {fct('guard_r')} : sortGuard {loc('r')} ∈ {loc('ws')} := by decide +kernel"]
    for n, st in s["facts"]:
        out.append(f"theorem {fct(n)} : {sub(st)} := by decide +kernel")
    sorts = [] if s.get("noF") else [("S", wx["S"], wx["SNo"])]
    if s.get("sB"):
        sorts.append(("B", wx["B"], wx["BNo"]))
    for tag, nm, no in sorts:
        out += [f"theorem {fct('name' + tag)} (H : HookParams) : (cH H).sortName ({no} : Srt) = \"{nm}\" :=",
                f"  (by decide +kernel : c.sortName ({no} : Srt) = \"{nm}\")",
                f"theorem {fct('lt' + tag)} (H : HookParams) : ({no} : Srt) < nRegSorts + (cH H).sortNames.length :=",
                f"  (by decide +kernel : ({no} : Srt) < nRegSorts + c.sortNames.length)"]
    fname = "_F" if s.get("noF") else "F"
    if s.get("inh"):
        bno, bnm = wx["BNo"], wx["B"]
        out += ["", f"/-- **Sentence {i} and Γ's item {j} hold in the same interpretations** among those with the",
                f"signature's facts (definedness, the item of `⌈_⌉`, each numbered sort one sort) in which {bnm}, the",
                "binder's sort, has an element, for every H. -/",
                f"theorem {fct('iff')} (H : HookParams) {{M : Type}} [Inhabited M] {{I : Interpretation KoreAML.Sym M}}",
                f"    ({fname} : TieFRSig.SigFacts (cH H) I)",
                f"    (hN : ∀ e : Valuation M, ∃ a, (inhOf (Cons.sortP ((cH H).sortName ({bno} : Srt)))).interpret I e a) :",
                f"    (I ⊧ᴵ {eq(s['item'])}) ↔ (I ⊧ᴵ (trS U.ax{i}).pat) := by",
                f"  rw [{fct('text_shape')}]",
                sub(s["proof"]), "",
                f"/-- The reader exhibits a value of {bnm} (`Parse.exhibit?`): `Γ` entails an element of it. -/",
                f"theorem {fct('exhibit')} : (Parse.exhibit? c ({bno} : Srt)).isSome = true := by decide +kernel", "",
                f"/-- The nonemptiness item of {bnm} is an item of the text's signature (`Theory.ofDefinition`). -/",
                f"theorem {fct('nonempty_text')} : (Theory.ofDefinition kore).signature.any",
                f"    (·.pat == (nonemptyItem ⟨\"Sort\" ++ \"{bnm}\", [], {wx['Bhooked']}⟩).pat) = true := by decide +kernel", "",
                f"/-- **W1**: Γ's item {j} is a consequence of sentence {i} with definedness, `ΓSig (cH H)` and the",
                f"text's nonemptiness item of {bnm} (`{fct('nonempty_text')}`), for every H. -/",
                f"theorem {fct('from_text')} (H : HookParams) : ∀ it, (Faithful.fnItems (cH H))[{j}]? = some it →",
                f"    (TiePair.Texts [(trS U.ax{i}).pat, (nonemptyItem ⟨\"Sort\" ++ \"{bnm}\", [], {wx['Bhooked']}⟩).pat] ∪",
                f"      Faithful.ΓSig (cH H)) ⊧ it.pat := by",
                f"  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp {fct('exhibit')}",
                f"  have h := (tie_of_iff_inh H (coreOKH H) {wx['Bhooked']} hv",
                f"    (by rw [TiePair.gammaPats_withHooks]; exact {fct('gamma_shape')}) (fun F _ hN => {fct('iff')} H F hN)).1",
                f"  rwa [{fct('nameB')} H] at h", "",
                f"/-- **E**: Γ entails sentence {i}, for every H: {bnm} has an element in Γ's models. -/",
                f"theorem {fct('entailed')} (H : HookParams) : Faithful.Γ (cH H) ⊧ (trS U.ax{i}).pat := by",
                f"  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp {fct('exhibit')}",
                f"  exact (tie_of_iff_inh H (coreOKH H) {wx['Bhooked']} hv",
                f"    (by rw [TiePair.gammaPats_withHooks]; exact {fct('gamma_shape')}) (fun F _ hN => {fct('iff')} H F hN)).2", ""]
        return out
    out += ["", f"/-- **Sentence {i} and Γ's item {j} hold in the same interpretations** among those with the",
            "signature's facts (definedness, the item of `⌈_⌉`, each numbered sort one sort), for every H. -/",
            f"theorem {fct('iff')} (H : HookParams) {{M : Type}} [Inhabited M] {{I : Interpretation KoreAML.Sym M}}",
            f"    ({fname} : TieFRSig.SigFacts (cH H) I) :",
            f"    (I ⊧ᴵ {eq(s['item'])}) ↔ (I ⊧ᴵ (trS U.ax{i}).pat) := by",
            f"  rw [{fct('text_shape')}]",
            sub(s["proof"]), "",
            f"/-- **W1**: Γ's item {j} is a consequence of sentence {i} with definedness and `ΓSig (cH H)`, for every H. -/",
            f"theorem {fct('from_text')} (H : HookParams) : ∀ it, (Faithful.fnItems (cH H))[{j}]? = some it →",
            f"    (TiePair.Texts [(trS U.ax{i}).pat] ∪ Faithful.ΓSig (cH H)) ⊧ it.pat :=",
            f"  (tie_of_iff (coreOKH H) (by rw [TiePair.gammaPats_withHooks]; exact {fct('gamma_shape')})",
            f"    (fun F _ => {fct('iff')} H F)).1", "",
            f"/-- **E**: Γ entails sentence {i}, for every H. -/",
            f"theorem {fct('entailed')} (H : HookParams) : Faithful.Γ (cH H) ⊧ (trS U.ax{i}).pat :=",
            f"  (tie_of_iff (coreOKH H) (by rw [TiePair.gammaPats_withHooks]; exact {fct('gamma_shape')})",
            f"    (fun F _ => {fct('iff')} H F)).2", ""]
    return out


def ex_names(j, wx):
    s = ex_spec(wx["kind"], wx["k"])
    sorts = ([] if s.get("noF") else ["S"]) + (["B"] if s.get("sB") else [])
    return ([f"ex{j}_differs", f"ex{j}_text_shape", f"ex{j}_gamma_shape", f"ex{j}_guard_r"] +
            [f"ex{j}_{n}" for n, _ in s["facts"]] + [f"ex{j}_{p}{t}" for t in sorts for p in ("name", "lt")] +
            [f"ex{j}_iff"] + ([f"ex{j}_exhibit", f"ex{j}_nonempty_text"] if s.get("inh") else []) +
            [f"ex{j}_from_text", f"ex{j}_entailed"])


def setvar_probe_defs():
    """The definitions of `nsvAxS` and `nsvAxG` from test/NoteSetVarIn.lean's section `Bridge`, for the
    probe (`WE` lines)."""
    s = setvar_bridge_block()
    try:
        a = s.index("\ndef nsvRv") + 1
        b = s.index("\ndef nsvCtxG", a) + 1
    except ValueError:
        raise Refused("test/NoteSetVarIn.lean has changed: its section Bridge lacks nsvRv or nsvCtxG")
    return "section\nopen Kore (KSort Pattern)\n" + s[a:b] + "end\n"


def alpha_block():
    """test/NonExecOwiseTie.lean's patterns equal up to a renaming of element variables (`alphaB`,
    `satisfies_of_alphaB`) and its alignment of items with sentences (`alignB`), as written there."""
    t = open(NEX_TIE).read()
    try:
        a = t.index("\n/-! ## Patterns equal up to the names of their element variables -/") + 1
        b = t.index("\nkernel_rfl fnItems_withHooks", a) + 1
    except ValueError:
        raise Refused("test/NonExecOwiseTie.lean has changed: no alphaB section to copy")
    s = t[a:b]
    if "/-! ## Shared -/\n\n" not in s or "def alignB" not in s or "theorem satisfies_of_alphaB" not in s:
        raise Refused("test/NonExecOwiseTie.lean has changed: its alphaB section lacks alignB or satisfies_of_alphaB")
    return s.replace("/-! ## Shared -/\n\n", "").rstrip("\n") + "\n"


def erase_chain(base, js, piped):
    """`base` without the members at the sorted indices `js`, each erased in turn (an index moves
    down by the members erased before it)."""
    es = [j - k for k, j in enumerate(js)]
    if piped:
        return f"({base}.eraseIdx {es[0]}" + "".join(f" |>.eraseIdx {e}" for e in es[1:]) + ")"
    s = f"{base}.eraseIdx {es[0]}"
    for e in es[1:]:
        s = f"({s}).eraseIdx {e}"
    return f"({s})"


def fn_align_section(fn_text, nonlit):
    a, n = nonlit[0], len(nonlit)
    if nonlit != list(range(a, a + n)):
        raise Refused("the [owise] equations whose items are not their sentences as written are not consecutive in fnItems")
    ow = f"the {numword(n)} `[owise]` equations" if n > 1 else "the `[owise]` equation"
    return f"""/-! ## Function equations ({len(fn_text)} sentences) -/

/-- The axioms of Γ's equations, in `fnItems`'s order. -/
noncomputable def fnAxioms (c : Semantics) : List Kore.Axiom :=
  c.allFns.flatMap fun f => (fnEquationsK c f).filterMap fun
    | .axiom a => some a
    | _ => none

theorem fnItems_eq : fnItems c = (fnAxioms c).map fun a => trAxiom [] [] ⟨0, "kernel", a⟩ := by kernel_rfl

/-- The text sentences of Γ's {len(fn_text)} equations, in `fnItems`'s order. -/
noncomputable def fnText : List AxiomDecl :=
  {ax_list(fn_text)}

/-- **The items of the other equations are their sentences' translations, pattern for pattern**
(one kernel decision). -/
theorem fn_shape_but_owise : {erase_chain("(fnItems c)", nonlit, True)}.map (·.pat) =
    {erase_chain("fnText", nonlit, False)}.map (trS · |>.pat) := by
  rw [fnItems_eq]; decide +kernel

/-- The items of {ow} are not their sentences' translations as written: the text
writes the exclusion's bound variable under its own name. -/
theorem owise_not_literal : ((fnItems c).drop {a} |>.take {n}).map (·.pat) ≠
    ((fnText.drop {a}).take {n}).map (trS · |>.pat) := by
  rw [fnItems_eq]; decide +kernel

/-- **Each of Γ's equations is the translation of its text sentence up to a renaming of element
variables, free and bound**, both ways (one kernel decision). -/
theorem fn_align : alignB trS (fnItems c) fnText = true := by
  rw [fnItems_eq]; decide +kernel

/-- **`fnText` is the account's function-equation class**: the same indices, each once. -/
theorem fns_account : (classOf "function equation").isPerm (fnText.map (·.index)) = true := by decide +kernel

/-- **E for the equations**: Γ entails each, for every H. -/
theorem fns_entailed (H : HookParams) : ∀ ad ∈ fnText, Γ (cH H) ⊧ (trS ad).pat := by
  intro ad had M _ I hI
  obtain ⟨it, hit, _, hα⟩ := align_text fn_align had
  exact satisfies_of_alphaB hα (hI _ (mem_Γ_fns (Or.inl ⟨it, by rw [fnItems_withHooks]; exact hit, rfl⟩)))

/-- **The converse for `fnItems`**: the j-th item is a consequence of `fnText[j]`. -/
theorem fns_from_text (H : HookParams) :
    ∀ (j : Nat) (it : Item), (fnItems (cH H))[j]? = some it →
      ∃ ad, fnText[j]? = some ad ∧ (itemsPremises [trS ad] ⊧ it.pat) := by
  intro j it hj
  rw [fnItems_withHooks] at hj
  have hl : (fnItems c).length = fnText.length := by
    have := fn_align; simp only [alignB, Bool.and_eq_true, beq_iff_eq] at this; exact this.1
  obtain ⟨hjl, hjit⟩ := List.getElem?_eq_some_iff.mp hj
  have hjt : j < fnText.length := hl ▸ hjl
  refine ⟨fnText[j], List.getElem?_eq_getElem hjt, fun {{M}} _ {{I}} hI => ?_⟩
  have hα := (align_pair fn_align j hjl hjt).2
  rw [hjit] at hα
  exact satisfies_of_alphaB hα (hI _ (Or.inl ⟨trS fnText[j], List.mem_singleton_self _, rfl⟩))

/-- The priority each function sentence's attributes state is the priority of the clause whose
item is the sentence's translation, item by item in `fnItems`'s order. -/
theorem fn_prios : fnText.map (fun ad => AttrsAgree.prioOf ad.ax.attributes) =
    c.allFns.flatMap (fun f => f.clauses.map (·.prio)) := by decide +kernel
"""


NJ_ALIAS = """/-- The text's alias names, written out. -/
def aliasLit : List String := [@ALIASES@]

theorem aliasLit_eq : kore.aliasNames = aliasLit := by decide +kernel
"""

NJ_TR = """/-- The pattern is a `\\or` at the sort `S`. -/
def njIsOr (S : Kore.KSort) : Kore.Pattern → Bool
  | .or S' _ => decide (S' = S)
  | _ => false

/-- The disjuncts of a `\\or`. -/
def njOrArgs : Kore.Pattern → List Kore.Pattern
  | .or _ ds => ds
  | _ => []

theorem njOr_eq {S : Kore.KSort} {p : Kore.Pattern} (h : njIsOr S p = true) : p = .or S (njOrArgs p) := by
  cases p <;> simp_all [njIsOr, njOrArgs]

/-- Two disjunctions whose operands translate to the same patterns translate to the same pattern. -/
theorem njTrOrList_eq {c1 c2 : Ctx} {s : P} : ∀ {ds1 ds2 : List Kore.Pattern},
    ds1.map (tr c1) = ds2.map (tr c2) → trOrList c1 s ds1 = trOrList c2 s ds2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | [_], [_], h => by simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h; simp [trOrList, h]
  | [_], _ :: _ :: _, h => by simp at h
  | _ :: _ :: _, [_], h => by simp at h
  | p1 :: q1 :: qs1, p2 :: q2 :: qs2, h => by
    rw [List.map_cons, List.map_cons] at h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    have ih := njTrOrList_eq (c1 := c1) (c2 := c2) (s := s) (ds1 := q1 :: qs1) (ds2 := q2 :: qs2) h2
    simp only [trOrList] at ih ⊢
    rw [h1, ih]

/-- **Two `\\or` sentences at a sort `N` translate to the same pattern** where neither has a sort
variable or a free variable and their disjuncts translate to the same patterns, each under its own
sentence's table: the guards are none, the sort is `N`'s, and the disjunction is the operands'. The
disjuncts need not be equal: the table makes the variables' names positions. -/
theorem njTrOr_pat {d1 d2 : List SymbolDecl} {al1 al2 : List String} {a1 a2 : AxiomDecl} {N : String}
    {ds1 ds2 : List Kore.Pattern}
    (hsv1 : a1.ax.sortVars = []) (hsv2 : a2.ax.sortVars = [])
    (hp1 : a1.ax.pattern = .or (KoreAML.srt N) ds1) (hp2 : a2.ax.pattern = .or (KoreAML.srt N) ds2)
    (hf1 : freeOfList [] ds1 = []) (hf2 : freeOfList [] ds2 = [])
    (hds : ds1.map (tr ⟨tableOf [] (.or (KoreAML.srt N) ds1), al1⟩) =
      ds2.map (tr ⟨tableOf [] (.or (KoreAML.srt N) ds2), al2⟩)) :
    (trAxiom d1 al1 a1).pat = (trAxiom d2 al2 a2).pat := by
  simp only [trAxiom, hsv1, hsv2, hp1, hp2, List.map_nil, List.nil_append, freeOf, hf1, hf2, sortOf, tr]
  rw [njTrOrList_eq hds]
  simp [trSort, trSortApp, KoreAML.srt]
"""


def key_lit(k):
    """A `VarKey` the probe printed (`S`, `E` or `V`, the name, the sort's name), as a Lean literal."""
    kind, n, srt = k
    if kind == "S":
        return f".sortVar {lean_str(n)}"
    return f".{'evar' if kind == 'E' else 'svar'} {lean_str(n)} (.ctor ⟨⟨{lean_str(srt)}⟩⟩ [])"


def gen_lit(g):
    """A `KoreAML.Gen` the probe printed, as a Lean literal."""
    if g[0] == "inj":
        return f".inj {lean_str(g[1])}"
    return f".ctor ⟨{lean_str(g[1])}, [{', '.join(lean_str(x) for x in g[3])}], {lean_str(g[2])}⟩"


def nj_blocks(nm, i, srt_name, gs, ndisj, n, tabs=None):
    """The no-junk sentence `i`'s translation is the item over `gs` at the sort named `srt_name`
    (`njTrOr_pat`), the translations of its `ndisj` disjuncts compared with the item's by ranges of
    `n` (`tieEq_range`): the definitions and range theorems, and the tactic lines that prove the
    equation from them. `tabs`: the sentence's and the item's tables as the probe printed them,
    written out with an equation each (`{nm}_tabT_eq`, `{nm}_tabI_eq`) so that no range recomputes
    them; `srt_name` and `gs` are then literals."""
    ds_t, ds_i = f"(njOrArgs U.ax{i}.ax.pattern)", f"(KoreAML.noJunkDisjuncts {srt_name} [] {gs})"
    tab_t = f"tableOf [] (.or (KoreAML.srt {srt_name}) {ds_t})"
    tab_i = f"tableOf [] (.or (KoreAML.srt {srt_name}) {ds_i})"
    lt, li = f"{nm}_trT", f"{nm}_trI"
    out = [f"theorem {nm}_sv : U.ax{i}.ax.sortVars = [] := by decide +kernel",
           f"theorem {nm}_or : njIsOr (KoreAML.srt {srt_name}) U.ax{i}.ax.pattern = true := by decide +kernel",
           f"theorem {nm}_free : freeOfList [] {ds_t} = [] := by decide +kernel",
           f"theorem {nm}_ifree : freeOfList [] {ds_i} = [] := by decide +kernel",
           ""]
    if tabs:
        out += ["/-- The tables of the sentence and of the item, written out. -/",
                f"def {nm}_tabT : VarTable :=",
                "  [" + wrap_nums([key_lit(k) for k in tabs[0]], 3) + "]",
                f"theorem {nm}_tabT_eq : {tab_t} = {nm}_tabT := by",
                "  decide +kernel",
                f"def {nm}_tabI : VarTable :=",
                "  [" + wrap_nums([key_lit(k) for k in tabs[1]], 3) + "]",
                f"theorem {nm}_tabI_eq :",
                f"    {tab_i} = {nm}_tabI := by",
                "  decide +kernel",
                ""]
        tab_t, tab_i = f"{nm}_tabT", f"{nm}_tabI"
    out += ["/-- The translations of the sentence's disjuncts, under its table, and of the item's. -/",
            f"noncomputable def {lt} : List P :=",
            f"  {ds_t}.map (tr ⟨{tab_t}, aliasLit⟩)",
            f"noncomputable def {li} : List P :=",
            f"  {ds_i}.map",
            f"    (tr ⟨{tab_i}, []⟩)",
            ""]
    rs = ranges(ndisj, 0, n)
    for a, ln in rs:
        if ln is None:
            out.append(f"theorem {nm}_d{a} : {lt}.drop {a} = {li}.drop {a} := by decide +kernel")
        else:
            out.append(f"theorem {nm}_d{a} : ({lt}.drop {a}).take {ln} = ({li}.drop {a}).take {ln} := by decide +kernel")
    out += [f"/-- The translations of the disjuncts are the item's, by ranges of {n}. -/",
            f"theorem {nm}_ds : {lt} = {li} :="]
    chain = "".join(f"    tieEq_range (l := {lt}) (m := {li}) (a := {a}) (n := {ln}) {nm}_d{a} <|\n"
                    for a, ln in rs[:-1])
    out[-1] += "\n" + (chain + f"    {nm}_d{rs[-1][0]}")[2:]
    out.append("")
    rw = f"rw [{nm}_tabT_eq, {nm}_tabI_eq, aliasLit_eq]" if tabs else "rw [aliasLit_eq]"
    proof = (f"  exact njTrOr_pat (d2 := []) (al2 := []) (a2 := ⟨0, \"kernel\", KoreAML.Cons.noJunkAx {srt_name} {gs}⟩)\n"
             f"    {nm}_sv rfl (njOr_eq {nm}_or) rfl {nm}_free {nm}_ifree (by {rw}; exact {nm}_ds)")
    return "\n".join(out), proof


def nojunk_sort_section(i, e, sn, rawd, new, blocks=0):
    """The no-junk sentence `i` of a sort with generators other than KItem (`e`: the probe's
    match): the item over the sort's generators in the text's order, entailed by Γ for every H.
    `blocks`: the order by ranges of that many disjuncts (`nj_blocks`; 0: one decision)."""
    s, S = sn[e["srt"]], e["sort"]
    gr = [(k, r) for k, r, _ in rawd if k["res"] == e["srt"]]
    srt = lambda x: sn.get(x, str(x))
    out = []
    if new:
        out += [f"/-- {S}, a sort with generators. -/", f"def {s} : Srt := {e['srt']}", "",
                f'theorem {s}_name : c.sortName {s} = "{S}" := by decide +kernel', ""]
    if e["form"] == "perm":
        pm = e["perm"]
        gs = ", ".join(f"g{j}" for j in range(len(pm)))
        # a list pattern of many elements is no pattern Lean takes: past 5 generators (the probe's
        # enumeration) the order is the generators' positions
        body = [f"  match (c.gens {s}).map (Gen.toK c) with",
                f"  | [{gs}] => [{', '.join(f'g{j}' for j in pm)}]",
                "  | gs => gs"] if len(pm) <= 5 else \
            [f"  ([{wrap_nums([str(j) for j in pm], 4)}] : List Nat).filterMap",
             f"    (((c.gens {s}).map (Gen.toK c))[·]?)"]
        out += [f"/-- {S}'s generators in the order the text's no-junk sentence ({i}) lists them, a permutation",
                "of those `Semantics.gens` lists. -/",
                f"noncomputable def {s}TextGens : List KoreAML.Gen :="] + body + ["",
                ] + ([nj_blocks(f"nojunk_{s}", i, f"(c.sortName {s})", f"{s}TextGens", e["ngens"] + 1, blocks)[0]]
                     if blocks else []) + [
                f"/-- {S}'s no-junk sentence ({i}) is the item over {S}'s generators in the text's order. -/",
                f"theorem nojunk_{s}_order : (trS U.ax{i}).pat = (KoreAML.Cons.noJunkItem (c.sortName {s}) {s}TextGens).pat := by",
                nj_blocks(f"nojunk_{s}", i, f"(c.sortName {s})", f"{s}TextGens", e["ngens"] + 1, blocks)[1]
                if blocks else "  decide +kernel",
                f"theorem nojunk_{s}_members : {s}TextGens.isPerm ((c.gens {s}).map (Gen.toK c)) = true := by",
                "  decide +kernel"]
    else:
        go = f"((gensInOrder c defn.pres {s}).map (Gen.toK c))"
        nb = nj_blocks(f"nojunk_{s}", i, f"(c.sortName {s})", go, e["ngens"] + 1, blocks) if blocks else None
        out += ([nb[0]] if blocks else []) + [
                f"/-- {S}'s no-junk sentence ({i}) is the item over {S}'s generators in the text's order, the same",
                "generators as `Semantics.gens` lists. -/",
                f"theorem nojunk_{s}_order : (trS U.ax{i}).pat =",
                f"    (KoreAML.Cons.noJunkItem (c.sortName {s}) {go}).pat := by",
                nb[1] if blocks else "  decide +kernel",
                f"theorem nojunk_{s}_members :",
                f"    ((gensInOrder c defn.pres {s}).map (Gen.toK c)).isPerm ((c.gens {s}).map (Gen.toK c)) = true := by",
                "  decide +kernel"]
    names = [f"nojunk_{s}_order", f"nojunk_{s}_members"]
    if gr:
        og = " ∧ ".join(f"c.isOpenGen (.ctor ⟨{r}, [{', '.join(srt(a) for a in k['args'])}], {s}⟩) = true" for k, r in gr)
        nm = f"nojunk_{s}_{gr[0][1]}" if len(gr) == 1 else f"nojunk_{s}_open"
        out += [f"theorem {nm} : ((c.gens {s}).map (Gen.toK c)).length = {e['ngens']} ∧ {og} := by",
                "  decide +kernel"]
        names.append(nm)
    members = ("(List.isPerm_iff.mp nojunk_" + s + "_members).mem_iff.mpr hg")
    out += ["",
            f"/-- **E for {S}'s no junk ({i})**, for every H (`noJunkItem_of_subset`). -/",
            f"theorem nojunk_{s}_entailed (H : HookParams) : Γ (cH H) ⊧ (trS U.ax{i}).pat := by",
            "  intro M _ I hI",
            f"  rw [nojunk_{s}_order]",
            f"  refine noJunkItem_of_subset (defOK hI) (gs := (c.gens {s}).map (Gen.toK c))",
            f"    (fun g hg => {members}) ?_",
            f"  exact sat_cons hI (Or.inl ⟨_, noJunkItem_mem (c := cH H) (N := {s})",
            f"    (show {s} ∈ consSorts c by decide +kernel) (show (c.gens {s}).isEmpty = false by decide +kernel), rfl⟩)",
            ""]
    names.append(f"nojunk_{s}_entailed")
    return "\n".join(out), names


IDEM_RAW = [
    ("theorem s1_sort : (cH H).sortOf s1 = some Srt.set := by rw [Semantics.sortOf_withHooks _ _ noRaw]; decide +kernel",
     "theorem s1_sort : (cH H).sortOf s1 = some Srt.set := by\n  rw [Semantics.sortOf_withHooks_rawFree c H (by decide +kernel)]; decide +kernel"),
    ("  rw [Semantics.sortsOf_withHooks _ _ noRaw]; decide +kernel", "  simp only [Semantics.sortsOf, s1_sort H]"),
]


def ovl_eq_section(ovl_eq):
    """The overload axioms: each `tieOvlEqB` (kernel), Γ entails it for every H."""
    return "\n".join([
        "/-! ## The overload axioms -/",
        "",
        "/-- The sentences of the class overload equation, in text order. -/",
        "noncomputable def ovlEqText : List AxiomDecl :=",
        "  " + ax_list(ovl_eq),
        "",
        "theorem ovleq_account : (classOf \"overload equation\").isPerm (ovlEqText.map (·.index)) = true := by",
        "  decide +kernel",
        "",
        "/-- Each is an overload axiom of the semantics: of an overloading symbol over a symbol it overloads,",
        "in the form `tieOvlEq_entailed` reads (`tieOvlEqB`; kernel). -/",
        "theorem ovleq_checked : ovlEqText.all (fun ad => tieOvlEqB c ad.ax) = true := by decide +kernel",
        "",
        "theorem ovleq_trS : ovlEqText.all (fun ad => decide ((trS ad).pat = (trAxiom [] [] ad).pat)) = true := by",
        "  decide +kernel",
        "",
        "/-- **E for the overload axioms**: Γ entails each, for every H. Γ's overload equation states, at",
        "every element of the overloaded symbol's argument sorts, that the overloading symbol applied to",
        "their lifts is the lift of the overloaded symbol applied to them (`tieOvlEq_entailed`). -/",
        "theorem ovleq_entailed (H : HookParams) : ∀ ad ∈ ovlEqText, Γ (cH H) ⊧ (trS ad).pat := by",
        "  intro ad had M _ I hI",
        "  rw [of_decide_eq_true (List.all_eq_true.mp ovleq_trS ad had)]",
        "  haveI : OvlOK (cH H) := ovlOK_of_core (coreOKH H)",
        "  exact tieOvlEq_entailed (c := cH H) (a := ad.ax)",
        "    ((tieOvlEqB_withHooks c H ad.ax).trans (List.all_eq_true.mp ovleq_checked ad had)) ad.index ad.module hI",
        ""])


def ovl_nc_section(ovl_nc):
    """The no-confusion sentences of two symbols that meet at values: each `tieOvlNcB` (kernel), refuted
    by every model of Γ for every H."""
    return "\n".join([
        "/-! ## The no-confusion sentences of two symbols that meet: refuted -/",
        "",
        "/-- The sentences of `ovlRefuted`, in text order. -/",
        "noncomputable def ovlNcText : List AxiomDecl :=",
        "  " + ax_list(ovl_nc),
        "",
        "theorem ovlnc_index : ovlNcText.map (·.index) = ovlRefuted := by decide +kernel",
        "",
        "/-- Each is the no-confusion sentence of two symbols, at values of whose argument sorts the two",
        "have one normal form: values of the overloaded symbol's argument sorts and their lifts to the",
        "overloading symbol's (`tieOvlNcB`; kernel). -/",
        "theorem ovlnc_checked : ovlNcText.all (fun ad => tieOvlNcB c ad.ax) = true := by decide +kernel",
        "",
        "kernel_rfl ovlnc_wh : ∀ H : HookParams,",
        "  ovlNcText.all (fun ad => tieOvlNcB (cH H) ad.ax) = ovlNcText.all (fun ad => tieOvlNcB c ad.ax)",
        "",
        "theorem ovlnc_trS : ovlNcText.all (fun ad => decide ((trS ad).pat = (trAxiom [] [] ad).pat)) = true := by",
        "  decide +kernel",
        "",
        "/-- **Γ refutes each**, for every H: in every model of Γ the two symbols build the element of the",
        "values' normal form from the values' elements (`Faithful.norm_gs`, by the overload equation), so the",
        "sentence's conjunction holds of it at the valuation sending its variables to those elements",
        "(`tieOvlNc_refuted`): Γ with the sentence has no model. -/",
        "theorem ovlnc_refuted (H : HookParams) {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}",
        "    (hI : I ⊧ᴵP Γ (cH H)) : ∀ ad ∈ ovlNcText, ¬ (I ⊧ᴵ (trS ad).pat) := by",
        "  intro ad had",
        "  rw [of_decide_eq_true (List.all_eq_true.mp ovlnc_trS ad had)]",
        "  haveI : OvlOK (cH H) := ovlOK_of_core (coreOKH H)",
        "  exact tieOvlNc_refuted hI (List.all_eq_true.mp ((ovlnc_wh H).trans ovlnc_checked) ad had) ad.index ad.module",
        ""])


def tok_omit_doc(i, sorts):
    """The header's paragraph on KItem's no-junk sentence `i`, which leaves out the injections from the
    sorts `sorts` (the probe's), listed apart."""
    names = ", ".join(e["sort"] for e in sorts)
    valued = [e["sort"] for e in sorts if e["valued"]]
    para = (f"- KItem's no-junk sentence ({i}), weaker under tokKItem, listed apart: it lists KItem's generators "
            f"but `inj{{X, KItem}}` for X in `tokKItemSorts` ({names}), {'sorts' if len(sorts) > 1 else 'a sort'} "
            "the definition holds below KItem (`Parse.ReadingNote.tokKItem`, `tokkitem_sub`; `tokkitem_text`). "
            "It entails Γ's no-junk item of KItem in every interpretation with definedness "
            "(`tokkitem_entails_item`), an item of Γ for every H (`tokkitem_item_in_gamma`). In a model of Γ it "
            "holds exactly where no sort of `tokKItemSorts` has an element (`tokkitem_holds_iff_empty`): Γ's "
            "Cons-Fun item of `inj{X, KItem}` gives an element of X an image in KItem, and Γ's Cons-Dist items, "
            "which it holds through the reading's subsort, put that image apart from the image of each injection "
            "the sentence lists; the text states neither that the image is apart from those nor that it meets them. ")
    if valued:
        para += (f"{', '.join(valued)} {'have values' if len(valued) > 1 else 'has a value'} the reader exhibits "
                 "(`tokkitem_exhibit`), so Γ with the sentence has no model, for every H (`tokkitem_refuted`).")
    else:
        para += ("No model of Γ satisfies it together with the text's G-nonempty item of a sort of "
                 "`tokKItemSorts` (`tokkitem_nonempty_in_text`, `tokkitem_refuted_with_nonempty`), for every H.")
    return textwrap.fill(para, width=100, initial_indent="  ", subsequent_indent="    ", break_on_hyphens=False,
                         break_long_words=False)


def tok_omit_section(i, sorts):
    """KItem's no-junk sentence `i`, which leaves out the injections from the sorts `sorts` (the probe's
    `omit`, with `kitemOmitB`): the theorems of KcoreSpec/TieTokKItem.lean at the text's literals."""
    ids = ", ".join(str(e["srt"]) for e in sorts)
    names = ", ".join(lean_str(e["sort"]) for e in sorts)
    valued = [e for e in sorts if e["valued"]]
    L = [f"/-! ## KItem's no-junk sentence ({i}) without the injections from sorts below KItem: weaker under",
         "tokKItem, listed apart -/",
         "",
         f"/-- The sorts of the definition whose injections into KItem sentence {i} does not list. -/",
         f"def tokKItemSorts : List Srt := [{ids}]",
         "",
         f"theorem tokkitem_index : tokKItemApart = [{i}] := by decide +kernel",
         f"theorem tokkitem_sorts_named : tokKItemSorts.map c.sortName = [{names}] := by decide +kernel",
         "",
         "/-- Each is a sort of the definition below KItem (`Parse.ReadingNote.tokKItem`). -/",
         "theorem tokkitem_sub : tokKItemSorts.all (fun x => c.subsorts.contains (x, Srt.kitem)) = true := by",
         "  decide +kernel",
         "",
         f"/-- The generators of KItem sentence {i} lists: KItem's generators in kompile's order but the",
         "injections from `tokKItemSorts`. -/",
         "noncomputable def tokKItemGens : List Gen := kitemOmitGens c defn.pres tokKItemSorts",
         "",
         f"/-- Sentence {i} is the no-junk sentence of KItem over `tokKItemGens`. -/",
         f"theorem tokkitem_text : (trS U.ax{i}).pat =",
         "    (KoreAML.Cons.noJunkItem (c.sortName Srt.kitem) (tokKItemGens.map (Gen.toK c))).pat := by decide +kernel",
         "",
         "/-- The left-out sorts and the listed generators are as the lemmas of `kitemOmitB` ask: each",
         "listed generator an injection that is not open, from a sort incomparable with each left-out sort",
         "and with no lower bound in common with it; each generator of KItem listed or from a left-out sort. -/",
         "theorem tokkitem_ok : kitemOmitB c tokKItemSorts tokKItemGens = true := by decide +kernel",
         "theorem tokkitem_kitem_cons : Srt.kitem ∈ consSorts c := by decide +kernel",
         "theorem tokkitem_noFnOvl : c.fnOvlSyms = [] := by decide +kernel",
         "",
         "/-- **The sentence entails Γ's no-junk item of KItem, in every interpretation with definedness**",
         "(`kitemOmit_entails_item`). -/",
         "theorem tokkitem_entails_item {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hD : KoreAML.DefOK I)",
         f"    (h : I ⊧ᴵ (trS U.ax{i}).pat) :",
         "    I ⊧ᴵ (KoreAML.Cons.noJunkItem (c.sortName Srt.kitem) ((c.gens Srt.kitem).map (Gen.toK c))).pat := by",
         "  rw [tokkitem_text] at h",
         "  exact kitemOmit_entails_item tokkitem_ok hD h",
         "",
         "/-- That item is Γ's, for every H. -/",
         "theorem tokkitem_item_in_gamma (H : HookParams) :",
         "    KoreAML.Cons.noJunkItem (c.sortName Srt.kitem) ((c.gens Srt.kitem).map (Gen.toK c)) ∈ consItemsK (cH H) :=",
         "  kitemOmit_item_in_gamma tokkitem_ok tokkitem_kitem_cons H",
         "",
         f"/-- **In a model of Γ, sentence {i} holds exactly where no sort of `tokKItemSorts` has an element**,",
         "for every H (`kitemOmit_holds_iff_empty`). -/",
         "theorem tokkitem_holds_iff_empty (H : HookParams) {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}",
         f"    (hI : I ⊧ᴵP Γ (cH H)) : (I ⊧ᴵ (trS U.ax{i}).pat) ↔ ∀ x ∈ tokKItemSorts, ¬ ∃ y, InS I (c.sortName x) y := by",
         "  rw [tokkitem_text]",
         "  exact kitemOmit_holds_iff_empty tokkitem_ok tokkitem_kitem_cons tokkitem_noFnOvl H hI",
         ""]
    if valued:
        x = valued[0]
        L += [f"/-- The reader exhibits a value of {x['sort']} (`Parse.exhibit?`). -/",
              f"theorem tokkitem_exhibit : (Parse.exhibit? c {x['srt']}).isSome = true := by decide +kernel",
              "",
              f"/-- **Γ with sentence {i} has no model**, for every H: the exhibited value's element is an element of",
              f"{x['sort']} in every model of Γ (`kitemOmit_refuted_exhibit`). -/",
              "theorem tokkitem_refuted (H : HookParams) : ∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M),",
              f"    I ⊧ᴵP Γ (cH H) → ¬ (I ⊧ᴵ (trS U.ax{i}).pat) := by",
              "  intro M _ I hI",
              "  rw [tokkitem_text]",
              "  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp tokkitem_exhibit",
              f"  exact kitemOmit_refuted_exhibit tokkitem_ok tokkitem_kitem_cons tokkitem_noFnOvl H (x := {x['srt']})",
              "    (by decide) hv hI",
              ""]
    else:
        L += ["/-- The text's G-nonempty item of each sort of `tokKItemSorts` is one of its translation's",
              "signature items. -/",
              "theorem tokkitem_nonempty_in_text : tokKItemSorts.all (fun x => (Theory.ofDefinition kore).signature.any",
              "    (·.pat == (nonemptyItem ⟨\"Sort\" ++ c.sortName x, [], false⟩).pat)) = true := by",
              "  decide +kernel",
              "",
              f"/-- **For every H, no model of Γ satisfies sentence {i} together with the text's G-nonempty item",
              "of a sort of `tokKItemSorts`** (`kitemOmit_refuted_nonempty`). -/",
              "theorem tokkitem_refuted_with_nonempty (H : HookParams) {M : Type} [Inhabited M]",
              f"    {{I : Interpretation KoreAML.Sym M}} (hI : I ⊧ᴵP Γ (cH H)) (h : I ⊧ᴵ (trS U.ax{i}).pat) :",
              "    ∀ x ∈ tokKItemSorts, ¬ (I ⊧ᴵ (nonemptyItem ⟨\"Sort\" ++ c.sortName x, [], false⟩).pat) := by",
              "  intro x hx hne",
              "  rw [tokkitem_text] at h",
              "  exact kitemOmit_refuted_nonempty tokkitem_ok tokkitem_kitem_cons tokkitem_noFnOvl H hx hI hne h",
              ""]
    return "\n".join(L)


# the forms of the covered part of a sentence of `ovlFnApart` the hand section (`--hand ovlfn`) states,
# each by the names it defines: at values for every H; refuted for every H (the sentence also in
# `ovlFnRefuted`); or owed under a hypothesis on H, with an H at which it holds and one at which it fails
OVL_FN_FORMS = {"at_values": ("ovlfn_at_values_{}",),
                "refuted": ("ovlfn_refuted_{}",),
                "hypothesis": ("OvlFnHyp{}", "ovlfn_hyp_at_values_{}", "ovlfn_hyp_holds_{}", "ovlfn_hyp_fails_{}")}
OVL_FN_KIND = {"fun": "the `functional` sentence", "inj": "the same-constructor sentence",
               "dist": "a different-constructors sentence"}


def ovl_fn_rows_of(name, ovl_fn, head, sents):
    """Per sentence of `ovlFnApart`, from the probe's `OF` rows: its kind, sort, generators, and the
    `functional` sentence of `ovlFnApart` it is joint with (`jf`, the sentence itself for a `functional`
    one) with the position of that sentence's generator among the sentence's (`gf`); and the distinct
    generators, in order of first appearance. Refused where a sentence has no row or several, where
    its sort is not one of the semantics', or where no `functional` sentence of the text that
    `tieOvlFnFunAtB` accepts at the generator, with Γ's arity item of it (`tieOvlFnArityB`), is there
    to be joint with."""
    rows, gens = {}, []
    of = head.get("ovlFn", {})
    for i in ovl_fn:
        rs = of.get(i, [])
        if len(rs) != 1 or rs[0]["kind"] != sents[i]["ovlFn"]:
            raise Refused(f"{name}: sentence {i} is of a function-overloaded symbol, but the probe gives "
                          f"{len(rs)} sorts and generators it is that sentence at (one is stated)")
        r = rs[0]
        if not r["numbered"]:
            raise Refused(f"{name}: sentence {i}: its sort {r['sort']} is not one of the semantics' numbered sorts")
        for g in r["gens"]:
            if g["lit"] not in gens:
                gens.append(g["lit"])
        funs = [j for j in ovl_fn if j in of and of[j][0]["kind"] == "fun" and of[j][0]["srt"] == r["srt"]]
        cands = [(p, j) for p, g in enumerate(r["gens"]) if g["fnOvl"]
                 for j in funs if of[j][0]["gens"][0]["lit"] == g["lit"]]
        if r["kind"] == "fun":
            cands = [(0, i)]
        if not cands:
            raise Refused(f"{name}: sentence {i} ({r['kind']}) is joint with the `functional` sentence of its "
                          f"function-overloaded generator, which the text does not state")
        p, j = cands[0]
        if not r["gens"][p]["arity"]:
            raise Refused(f"{name}: sentence {i}: Γ holds no arity item of the generator {r['gens'][p]['sym']} in "
                          f"the form `tieOvlFnArityB` reads")
        rows[i] = dict(kind=r["kind"], srt=r["srt"], sort=r["sort"], gens=[g["lit"] for g in r["gens"]],
                       syms=[g["sym"] for g in r["gens"]], jf=j, gf=p)
    return rows, gens


def ovl_fn_hand_of(name, ovl_fn, text):
    """The form of the covered part the hand section states for each sentence of `ovlFnApart`, read
    from the names it defines (`OVL_FN_FORMS`), and those names. Refused where it states none or
    several for a sentence, or where `ovlFnRefuted` lists a sentence it does not refute."""
    if text is None:
        raise Refused(f"{name}: sentences {', '.join(map(str, ovl_fn))} are of a function-overloaded symbol "
                      f"(`ovlFnApart`): what each says at covered arguments is stated by hand (--hand ovlfn=FILE)")
    has = lambda n: re.search(r"^(?:noncomputable )?(?:theorem|def|abbrev) " + re.escape(n) + r"(?![\w'])", text, re.M)
    m = re.search(r"^(?:noncomputable )?def ovlFnRefuted : List Nat := \[([^\]]*)\]", text, re.M)
    listed = [int(x) for x in re.findall(r"\d+", m.group(1))] if m else []
    out = {"at_values": [], "refuted": [], "hypothesis": [], "names": [] + (["ovlFnRefuted"] if m else [])}
    for i in ovl_fn:
        forms = [f for f, ns in OVL_FN_FORMS.items() if all(has(n.format(i)) for n in ns)
                 and (f != "refuted" or i in listed)]
        if len(forms) != 1:
            raise Refused(f"{name}: --hand ovlfn " + ("leaves" if not forms else f"states {' and '.join(forms)} for")
                          + f" sentence {i}" + (" without its covered part: one of " + "; ".join(
                              ", ".join(n.format(i) for n in ns) + (f" (with {i} in `ovlFnRefuted`)" if f == "refuted" else "")
                              for f, ns in OVL_FN_FORMS.items()) if not forms else ": one is stated"))
        out[forms[0]].append(i)
        out["names"] += [n.format(i) for n in OVL_FN_FORMS[forms[0]]]
    stray = [i for i in listed if i not in out["refuted"]]
    if stray:
        raise Refused(f"{name}: --hand ovlfn: `ovlFnRefuted` lists {', '.join(map(str, stray))}, no sentence of "
                      f"`ovlFnApart` the section refutes (`ovlfn_refuted_<i>`)")
    if out["refuted"] and listed != out["refuted"]:
        raise Refused(f"{name}: --hand ovlfn: `ovlFnRefuted` is not in text order")
    return out


def ovl_fn_doc(ovl_fn, rows, hand):
    """The header's paragraph on the sentences of a function-overloaded symbol, listed apart."""
    what = "; ".join(f"{i}, {OVL_FN_KIND[rows[i]['kind']]} of `{rows[i]['syms'][0]}`"
                     + (f" and `{rows[i]['syms'][1]}`" if rows[i]["kind"] == "dist" else "") for i in ovl_fn)
    para = (f"- Sentences of a function-overloaded symbol ({what}), weaker under overloadFunction, listed apart "
            "(`ovlFnApart`): Γ holds each at the arguments no overload covers only. Part 1, for every H: in a "
            "model of Γ the sentence, with the `functional` sentence it is joint with, entails Γ's item at "
            "uncovered arguments (`ovlfn_text_<i>`, `ovlfn_entails_item_<i>`), which is Γ's "
            "(`ovlfn_item_in_gamma_<i>`). Part 2, what it says at covered arguments, by hand: ")
    parts = []
    if hand["at_values"]:
        parts.append(f"at values for every H ({', '.join(map(str, hand['at_values']))}; `ovlfn_at_values_<i>`)")
    if hand["refuted"]:
        parts.append(f"refuted for every H ({', '.join(map(str, hand['refuted']))}; `ovlFnRefuted`, "
                     "`ovlfn_refuted_<i>`)")
    if hand["hypothesis"]:
        parts.append(f"owed under a hypothesis on H ({', '.join(map(str, hand['hypothesis']))}; `OvlFnHyp<i>`, "
                     "`ovlfn_hyp_at_values_<i>`, with an H at which it holds, `ovlfn_hyp_holds_<i>`, and one at "
                     "which it fails, `ovlfn_hyp_fails_<i>`)")
    para += "; ".join(parts) + "."
    return textwrap.fill(para, width=100, initial_indent="  ", subsequent_indent="    ", break_on_hyphens=False,
                         break_long_words=False)


def ovl_fn_item(kind, srt, ga, gb=None, h="(cH H)"):
    """Γ's item at uncovered arguments of a sentence of the kind, over the generators' definitions."""
    if kind == "fun" or kind == "inj":
        it = "funUncItem" if kind == "fun" else "injUncItem"
        return (f"(KoreAML.Cons.{it} ({h}.sortName {srt}) (Gen.toK {h} {ga}) ((ovlArgsOf {h} {ga}).getD [])).pat")
    return (f"(KoreAML.Cons.distUncItem ({h}.sortName {srt}) (Gen.toK {h} {ga}) (Gen.toK {h} {gb}) "
            f"(ovlArgsOf {h} {ga}) (ovlArgsOf {h} {gb})).pat")


def ovl_fn_entails(i, r, gname):
    """The binders and the conclusion of `ovlfn_entails_item_<i>`, after `H`, `M` and `I`, and before
    the model hypothesis (`hI`)."""
    ga = gname[r["gens"][0]]
    gb = gname[r["gens"][1]] if r["kind"] == "dist" else None
    hyps = ([f"(hf : I ⊧ᴵ (trS U.ax{r['jf']}).pat) "] if r["jf"] != i else []) + [f"(h : I ⊧ᴵ (trS U.ax{i}).pat)"]
    if r["kind"] == "dist":
        concl = (f"(I ⊧ᴵ {ovl_fn_item('dist', r['srt'], ga, gb)}) ∧\n"
                 f"    (I ⊧ᴵ {ovl_fn_item('dist', r['srt'], gb, ga)})")
    else:
        concl = f"I ⊧ᴵ {ovl_fn_item(r['kind'], r['srt'], ga)}"
    return "".join(hyps), concl


def ovl_fn_section(ovl_fn, rows, gens):
    """Part 1 of the sentences of `ovlFnApart`, for every H: each is the sentence of its kind of a
    function-overloaded generator (`tieOvlFnFunAtB`, `tieOvlFnInjAtB`, `tieOvlFnDistAtB`; kernel), Γ holds
    its item at uncovered arguments (`tieOvlFn*_item_withHooks`), and in a model of Γ it entails that
    item with the `functional` sentence it is joint with (`tieOvlFn*_weaker_Γ`)."""
    gname = {g: f"ovlFnGen{k}" for k, g in enumerate(gens)}
    srts = sorted({r["srt"] for r in rows.values()})
    L = [f"/-! ## Sentences of a function-overloaded symbol ({', '.join(map(str, ovl_fn))}): weaker under",
         "overloadFunction, listed apart",
         "",
         "Γ holds each sentence at the arguments no overload of its generator covers only (Γ's items",
         "`funUncItem`, `injUncItem`, `distUncItem`). This section states what holds for every H on every",
         "text: the sentence entails that item in a model of Γ, the same-constructor and",
         "different-constructors sentences with the `functional` sentence of their function-overloaded",
         "generator. What a sentence says at covered arguments is the next section's, by hand. -/",
         "",
         "/-- The sentences of `ovlFnApart`, in text order. -/",
         "noncomputable def ovlFnText : List AxiomDecl :=",
         "  " + ax_list(ovl_fn),
         "",
         "theorem ovlfn_index : ovlFnText.map (·.index) = ovlFnApart := by decide +kernel",
         ""]
    for g in gens:
        sym = next(r["syms"][k] for r in rows.values() for k, x in enumerate(r["gens"]) if x == g)
        L += [f"/-- The generator `{sym}`. -/", f"def {gname[g]} : Gen := {g}", ""]
    names = " ∧ ".join(f"c.sortName {x} = {lean_str(next(r['sort'] for r in rows.values() if r['srt'] == x))}" for x in srts)
    L += ["/-- The sorts of these generators are the semantics' sorts, named: -/",
          f"theorem ovlfn_sorts : {' ∧ '.join(f'{x} < nRegSorts + c.sortNames.length' for x in srts)} := by decide +kernel",
          f"theorem ovlfn_sort_names : {names} := by decide +kernel",
          "",
          "/-- Γ holds the G-arity item of each generator whose `functional` sentence the others are joint",
          "with (`tieOvlFnArityB`). -/"]
    fgens = []
    for i in ovl_fn:
        r = rows[i]
        key = (r["srt"], r["gens"][r["gf"]])
        if key not in fgens:
            fgens.append(key)
    arity = {k: f"ovlfn_arity_{n}" for n, k in enumerate(fgens)}
    for (x, g), n in arity.items():
        L.append(f"theorem {n} : tieOvlFnArityB c {x} {gname[g]} = true := by decide +kernel")
    L.append("")
    srt_ix = {x: k for k, x in enumerate(srts)}
    numbered = lambda x: "ovlfn_sorts" + ".2" * srt_ix[x] + (".1" if srt_ix[x] < len(srts) - 1 else "")
    pred = {"fun": "Fun", "inj": "Inj", "dist": "Dist"}
    for i in ovl_fn:
        r = rows[i]
        P = pred[r["kind"]]
        x = r["srt"]
        ga = gname[r["gens"][0]]
        gb = gname[r["gens"][1]] if r["kind"] == "dist" else None
        gargs = f"{ga} {gb}" if gb else ga
        j, gf = r["jf"], gname[r["gens"][r["gf"]]]
        hyps, concl = ovl_fn_entails(i, r, gname)
        L += [f"/-- Sentence {i} is {OVL_FN_KIND[r['kind']]} of `{r['syms'][0]}`"
              + (f" and `{r['syms'][1]}`" if gb else "") + f" of {r['sort']}"
              + ("" if j == i else f", joint with the `functional` sentence {j}") + ". -/",
              f"theorem ovlfn_text_{i} : tieOvlFn{P}AtB c {x} {gargs} U.ax{i}.ax = true := by decide +kernel",
              f"theorem ovlfn_trS_{i} : (trS U.ax{i}).pat = (trAxiom [] [] U.ax{i}).pat := by decide +kernel",
              "",
              f"/-- Γ holds its item at uncovered arguments, for every H{'' if gb else ''}"
              + (" (in one of the two orders)" if gb else "") + ". -/",
              f"theorem ovlfn_item_in_gamma_{i} (H : HookParams) :"]
        if gb:
            L += [f"    (∃ it ∈ consItemsK (cH H), it.pat = {ovl_fn_item('dist', x, ga, gb)}) ∨",
                  f"    (∃ it ∈ consItemsK (cH H), it.pat = {ovl_fn_item('dist', x, gb, ga)}) :="]
        else:
            L += [f"    ∃ it ∈ consItemsK (cH H), it.pat = {ovl_fn_item(r['kind'], x, ga)} :="]
        L += [f"  tieOvlFn{P}_item_withHooks ovlfn_text_{i} H",
              "",
              f"/-- **In a model of Γ, sentence {i}"
              + ("" if j == i else f" with sentence {j}") + " entails that item**"
              + (", in both orders" if gb else "") + ", for every H. -/",
              f"theorem ovlfn_entails_item_{i} (H : HookParams) {{M : Type}} [Inhabited M] {{I : Interpretation KoreAML.Sym M}}",
              f"    (hI : I ⊧ᴵP Γ (cH H)) {hyps} :",
              f"    {concl} := by"]
        if j != i:
            L.append(f"  rw [ovlfn_trS_{j}] at hf")
        L.append(f"  rw [ovlfn_trS_{i}] at h")
        hA = f"((tieOvlFnArityB_withHooks c H _ _).trans {arity[(x, r['gens'][r['gf']])]})"
        if r["kind"] == "fun":
            L += [f"  exact tieOvlFnFun_weaker_Γ hI ((tieOvlFnFunAtB_withHooks c H _ _ _).trans ovlfn_text_{i}) {numbered(x)}",
                  f"    {hA} h _"]
        elif r["kind"] == "inj":
            L += [f"  exact tieOvlFnInj_weaker_Γ hI ((tieOvlFnFunAtB_withHooks c H _ _ _).trans ovlfn_text_{j})",
                  f"    ((tieOvlFnInjAtB_withHooks c H _ _ _).trans ovlfn_text_{i}) {numbered(x)} {hA} hf h _"]
        else:
            L += [f"  have hfa := (tieOvlFnFunAtB_withHooks c H _ _ _).trans ovlfn_text_{j}",
                  "  simp only [tieOvlFnFunAtB, Bool.and_eq_true] at hfa",
                  f"  exact tieOvlFnDist_weaker_Γ hI (gf := {gf}) ({'.inl' if r['gf'] == 0 else '.inr'} rfl) hfa.1.2",
                  f"    ((tieOvlFnDistAtB_withHooks c H _ _ _ _).trans ovlfn_text_{i}) {numbered(x)} {hA} hf h _ _"]
        L.append("")
    return "\n".join(L)


def ovl_fn_refuted_section():
    """`ovlFnRefuted`, which the hand section defines, is a sublist of `ovlFnApart`."""
    return "\n".join([
        "/-! ## The refuted sentences of a function-overloaded symbol -/",
        "",
        "/-- The sentences the hand section refutes for every H are sentences of `ovlFnApart`, in its order. -/",
        "theorem ovlfn_refuted_sub : ovlFnRefuted.isSublist ovlFnApart = true := by decide +kernel",
        ""])

def law_section(law_idx):
    il = ", ".join(map(str, law_idx))
    lt = ", ".join(f"U.ax{i}" for i in law_idx)
    return f"""/-! ## The law sentences ({il}): owed as `FnLaws` -/

/-- The text's law sentences of functions, in the order of the reader's laws (`Definition.laws`). -/
noncomputable def lawText : List AxiomDecl := [{lt}]

theorem law_indices : lawText.map (·.index) = lawIdx := by decide +kernel

/-- **Each law sentence is, as written, the sentence of the reader's law** (`lawPattern`), in
`Definition.laws`' order: what `consistent_with_laws` states in a model of Γ with the step's
closure, where the interpretation satisfies the laws at values (`FnLaws`). -/
theorem law_text : lawText.map (trS · |>.pat) = defn.laws.map (lawPattern c) := by decide +kernel

/-- **No law sentence is a function equation's item or a constructor item of Γ** (`fnItems`,
`consItemsK`). -/
theorem law_not_item : lawText.all (fun ad => !(fnItems c).any (·.pat == (trS ad).pat) &&
    !(consItemsK c).any (·.pat == (trS ad).pat)) = true := by decide +kernel

/-- The law sentences are the account's class `{LAW_FN_CLASS}`, of the direction `hypothesis` (Γ does
not hold the sentence; it is owed as `FnLaws`). -/
theorem law_account : lawText.map (·.index) = classOf "{LAW_FN_CLASS}" := by
  decide +kernel
"""


def total_params_doc(tp_held):
    """What `total_params`' docstring says of `ParamsTotal`: the hypothesis the tie's statements take
    (`tp_held`), or a fact of H that none of them takes."""
    if tp_held:
        return ("The statements take `ParamsTotal c defn.totalParams H`, that `H` gives\n"
                "each a value of its result sort at every argument list of its argument sorts.")
    return ("`ParamsTotal c defn.totalParams H` is that `H` gives each a value\n"
            "of its result sort at every argument list of its argument sorts: a fact of H that no statement here\n"
            "takes as a hypothesis.")


def param_functional_section(param_fun, total_names, n, chunk, sq_pairs=(), sq_wit=False, tp_held=True):
    """The section of the class parameter functional. `sq_pairs`: the sort-quantified sentences of the class,
    each with a parameter declared total that is an instance of its head (`paramFunctionalSQ`, written
    before `account_absent`); `sq_wit`: also state that one H meets `ParamsTotal` and that Γ has a model
    under it (the plain consistency section, `consistent` for every H)."""
    if sq_pairs:
        return param_functional_section_sq(param_fun, total_names, sq_pairs, sq_wit, tp_held)
    tp_doc = total_params_doc(tp_held)
    il = ", ".join(map(str, param_fun))
    lt = ", ".join(f"U.ax{i}" for i in param_fun)
    tn = ", ".join(f'"{x}"' for x in total_names)
    pred = f'(fun ad => !functionalOfNamed [{tn}] ad.ax || (classOf "{PARAM_FUNCTIONAL_CLASS}").contains ad.index)'
    if chunk:
        thms, body = by_ranges("paramFunE", "U.all", "paramFunP", ranges(n, 0, chunk), "tieAll", True)
        heads = (f"""/-- The sentence is no parameter's functional sentence, or it is of the class
`{PARAM_FUNCTIONAL_CLASS}`. -/
noncomputable def paramFunP (ad : AxiomDecl) : Bool :=
  !functionalOfNamed [{tn}] ad.ax || (classOf "{PARAM_FUNCTIONAL_CLASS}").contains ad.index

{thms}

""", "  rw [userAxioms_eq]; exact\n    " + body.replace("\n    ", "\n      "))
    else:
        heads = ("", "  rw [userAxioms_eq]; decide +kernel")
    return f"""/-! ## The parameter functional sentences ({il}): owed as `ParamsTotal` -/

/-- The parameter symbols no registry hook interprets that the text declares total
(`Definition.totalParams`). {tp_doc} -/
theorem total_params : defn.totalParams.map c.symName = [{tn}] := by decide +kernel

/-- The text's `functional` sentences of those parameters (`isParamFunctional`). -/
noncomputable def paramFunctionalText : List AxiomDecl := [{lt}]

/-- The parameter functional sentences are the account's class `{PARAM_FUNCTIONAL_CLASS}`, of the
direction `hypothesis`: Γ states a parameter's graph at values from the interpretation (`ΓDomains`),
so it holds the sentence at values exactly where `H` gives the parameter a value at the values of its
argument sorts, which is `ParamsTotal` at that parameter. -/
theorem paramfunctional_account : paramFunctionalText.map (·.index) = classOf "{PARAM_FUNCTIONAL_CLASS}" ∧
    paramFunctionalText.all (fun ad => functionalOfNamed [{tn}] ad.ax) = true := by
  decide +kernel

{heads[0]}/-- Every `functional` sentence of the user module of a parameter the text declares total
(`total_params`) is of the class `{PARAM_FUNCTIONAL_CLASS}`. -/
theorem paramfunctional_heads : userAxioms.all {pred} = true := by
{heads[1]}
"""


def param_functional_section_sq(param_fun, total_names, sq_pairs, sq_wit, tp_held=True):
    tp_doc = total_params_doc(tp_held)
    il = ", ".join(map(str, param_fun))
    lt = ", ".join(f"U.ax{i}" for i in param_fun)
    tn = ", ".join(f'"{x}"' for x in total_names)
    pairs = ", ".join(f'(U.ax{i}, "{q}")' for i, q in sq_pairs)
    sql = ", ".join(map(str, sorted({i for i, _ in sq_pairs})))
    ofb = f"functionalOfNamed [{tn}] ad.ax || [{tn}].any (fun p => functionalSQ p ad.ax)"
    wit = ""
    if sq_wit:
        wit = """
/-- A value of the result sort of the parameters the text declares total, exhibited by the
search over the definition's data (`Parse.exhibit?`). -/
noncomputable def totalWitnessV : GroundTerm :=
  ((c.params.find? fun k => defn.totalParams.contains k.sig.name).bind fun k =>
    Parse.exhibit? c k.sig.result).getD default

/-- **The owed fact is met**: the interpretation answering `totalWitnessV` everywhere is total on the
parameters the text declares total. -/
theorem paramsTotal_witness : ParamsTotal c defn.totalParams (ParamSchema.constH totalWitnessV) :=
  ParamSchema.paramsTotal_constH (by decide +kernel)

/-- **Γ with the step's closure has a model under an interpretation that meets the owed fact**
(`paramsTotal_witness`), from `consistent`, which holds for every H. -/
theorem consistent_witness : Consistent (cH (ParamSchema.constH totalWitnessV)) :=
  consistent _
"""
    return f"""/-! ## The parameter functional sentences ({il}): owed as `ParamsTotal` -/

/-- The parameter symbols no registry hook interprets that the text declares total
(`Definition.totalParams`). {tp_doc} -/
theorem total_params : defn.totalParams.map c.symName = [{tn}] := by decide +kernel

/-- The text's `functional` sentences of those parameters (`isParamFunctional`), and those of a
sort-parametric symbol over its sort variables of which one is an instance (`functionalSQ`). -/
noncomputable def paramFunctionalText : List AxiomDecl := [{lt}]

/-- The sort-quantified sentences of the class ({sql}), each with a parameter the text declares total
that is an instance of its head. -/
noncomputable def paramFunctionalInst : List (AxiomDecl × String) := [{pairs}]

/-- **The instances**: each sentence of `paramFunctionalInst` is the `functional` sentence of a
sort-parametric symbol over its sort variables, of which the named parameter, one the text declares
total (`total_params`), is an instance; read at that instance's sorts the sentence is that
parameter's `functional` sentence, which holds at values exactly where `H` gives it a value of its
result sort at every argument list of its argument sorts: `ParamsTotal` at that parameter. They are
the sentences `paramFunctionalSQ` holds apart in `account_absent`. -/
theorem paramfunctional_inst :
    paramFunctionalInst.all (fun x => functionalSQ x.2 x.1.ax && (defn.totalParams.map c.symName).contains x.2) = true ∧
    (paramFunctionalInst.map (·.1.index)).eraseDups = paramFunctionalSQ := by
  decide +kernel

/-- The parameter functional sentences are the account's class `{PARAM_FUNCTIONAL_CLASS}`, of the
direction `hypothesis`: Γ states a parameter's graph at values from the interpretation (`ΓDomains`),
so it holds the sentence at values exactly where `H` gives the parameter a value at the values of its
argument sorts, which is `ParamsTotal` at that parameter. -/
theorem paramfunctional_account : paramFunctionalText.map (·.index) = classOf "{PARAM_FUNCTIONAL_CLASS}" ∧
    paramFunctionalText.all (fun ad => {ofb}) = true := by
  decide +kernel

/-- Every `functional` sentence of the user module of a parameter the text declares total
(`total_params`), or of a sort-parametric symbol over its sort variables of which one is an instance,
is of the class `{PARAM_FUNCTIONAL_CLASS}`. -/
theorem paramfunctional_heads : userAxioms.all (fun ad => !({ofb}) ||
    (classOf "{PARAM_FUNCTIONAL_CLASS}").contains ad.index) = true := by
  rw [userAxioms_eq]; decide +kernel
{wit}"""


def param_lemma_section(param_lem, reads_h=()):
    il = ", ".join(map(str, param_lem))
    lt = ", ".join(f"U.ax{i}" for i in param_lem)
    rl = ", ".join(map(str, reads_h))
    if reads_h:
        doc = ("""The text's lemmas whose truth at values reads a value the interpretation gives: those that apply
a parameter symbol no registry hook interprets (`isParamLemma`, or a `simplification` sentence of
K's builtin library applying one), and those `--reads-h` names (""" + rl + """), which apply a symbol
through which evaluation may read the interpretation (`paramlemma_reads_h`).""")
        rh = f"""
/-- The lemmas `--reads-h` names ({rl}) apply, at a head Γ has, a symbol through which evaluation may
read the interpretation (`appliesHRead`): the necessary condition of their class. -/
theorem paramlemma_reads_h : [{", ".join(f"U.ax{i}" for i in reads_h)}].all (fun ad => appliesHRead c ad.ax.pattern) = true := by
  decide +kernel
"""
    else:
        doc = """The text's lemmas that apply a parameter symbol no registry hook interprets (`isParamLemma`, or a
`simplification` sentence of K's builtin library applying one)."""
        rh = ""
    return f"""/-! ## The parameter lemmas ({il}): owed as a hypothesis on H -/

/-- {doc} -/
noncomputable def paramLemmaText : List AxiomDecl := [{lt}]

/-- The parameter lemmas are the account's class `{PARAM_LEMMA_CLASS}`, of the direction `hypothesis`
(Γ does not hold the sentence; at the member `cH H` it is owed at values). -/
theorem paramlemma_account : paramLemmaText.map (·.index) = classOf "{PARAM_LEMMA_CLASS}" := by
  decide +kernel

/-- **What the tie owes of the parameter lemmas**: one interpretation `H` at which `FnHyp` holds
and every parameter lemma holds in every model of Γ at the valuations sending its
free element variables to values (`EntailsAtValues`), so that the text with its hypotheses has a
model. Γ states a parameter's graph at values only (`ΓDomains`), so the lemma is owed there. Stated,
not proved here: the proof is owed. -/
def ParamLemmaWitnessAtValues : Prop :=
  ∃ H : HookParams, FnHyp (cH H) ∧
    ∀ ad ∈ paramLemmaText, EntailsAtValues (cH H) ad (trS ad).pat

/-- Every sentence of the user module that carries `simplification`, is an equation
(`AttrsAgree.eqnHead`) and has at the head of its left side a parameter symbol no registry hook
interprets (`impl = none`) is of the class `{PARAM_LEMMA_CLASS}`: the sentences `attrsAgree` does not
count as equations of such a parameter are held by the account as hypotheses on `H`. -/
theorem paramlemma_heads : userAxioms.all (fun ad =>
    !(AttrsAgree.has ad.ax.attributes "simplification" &&
      (AttrsAgree.eqnHead ad.ax.pattern).any (fun n =>
        c.params.any fun k => k.impl.isNone && c.symName k.sig.name == n)) ||
    (classOf "{PARAM_LEMMA_CLASS}").contains ad.index) = true := by
  rw [userAxioms_eq]; decide +kernel
{rh}"""


def user_lemma_section(user_lem, user_lem_v):
    il = ", ".join(map(str, user_lem + user_lem_v))
    lt = ", ".join(f"U.ax{i}" for i in user_lem)
    lv = ", ".join(f"U.ax{i}" for i in user_lem_v)
    return f"""/-! ## The user lemmas ({il}): owed, by hand -/

/-- The lemmas of a user's file that the reader leaves out of Γ and that apply no parameter symbol
without `impl`, of the class `{USER_LEMMA_CLASS}`. -/
noncomputable def userLemmaText : List AxiomDecl := [{lt}]

/-- Those of the class `{USER_LEMMA_VALUES_CLASS}`. -/
noncomputable def userLemmaValuesText : List AxiomDecl := [{lv}]

/-- The two lists are the account's classes `{USER_LEMMA_CLASS}`, of the direction `entailed`, and
`{USER_LEMMA_VALUES_CLASS}`, of the direction `atValues`. -/
theorem userlemma_account : userLemmaText.map (·.index) = classOf "{USER_LEMMA_CLASS}" ∧
    userLemmaValuesText.map (·.index) = classOf "{USER_LEMMA_VALUES_CLASS}" := by
  decide +kernel

/-- **What the tie owes of the user lemmas of the class `{USER_LEMMA_CLASS}`**: Γ entails each, for
every interpretation `H`. Stated, not proved here: the proof is owed. -/
def UserLemmaEntailed : Prop :=
  ∀ (H : HookParams), ∀ ad ∈ userLemmaText, Γ (cH H) ⊧ (trS ad).pat

/-- **What the tie owes of the user lemmas of the class `{USER_LEMMA_VALUES_CLASS}`**: each holds in
every model of Γ at the valuations sending its free element variables to values, for every
interpretation `H`. Stated, not proved here: the proof is owed. -/
def UserLemmaAtValues : Prop :=
  ∀ (H : HookParams), ∀ ad ∈ userLemmaValuesText, EntailsAtValues (cH H) ad (trS ad).pat
"""


def openlaw_section(open_law, rnames, need_rfl, law_of, one_gen):
    """The law sentences of the open generators, Γ's law items as written; `law_of`: the generator and
    the law of each."""
    i = open_law[0]
    rfl = ("kernel_rfl consItemsK_withHooks : ∀ (c : Semantics) (H : HookParams), consItemsK (c.withHooks H) = consItemsK c\n\n"
           if need_rfl else "")
    if len(open_law) > 1 or not one_gen:
        whose = "; ".join(f"{j}: the {law} of `{r}`" for j, (r, law) in zip(open_law, law_of))
        il = ", ".join(map(str, open_law))
        many = len(open_law) > 1
        lst = ax_list(open_law, 4)
        owners = " and ".join(dict.fromkeys(f"`{r}`" for r, _ in law_of))
        doc = textwrap.fill(f"/-- **Γ's law item{'s are the translations of the sentences' if many else ' is the translation of sentence'} "
                            f"{il}, as written** ({whose}; `lawItemsK`, a part of the constructors' items). -/",
                            width=100, break_on_hyphens=False, break_long_words=False)
        return f"""/-! ## The law sentence{'s' if many else ''} of {owners} ({il}): {'items' if many else 'an item'} of Γ -/

{rfl}{doc}
theorem openlaw_item : (lawItemsK c).map (·.pat) = {lst}.map (fun ad => (trS ad).pat) := by decide +kernel
theorem openlaw_cons : {lst}.all (fun ad => (consItemsK c).any (·.pat == (trS ad).pat)) = true := by
  decide +kernel

/-- **E for the law sentences**: Γ entails each, for every H. -/
theorem openlaw_entailed (H : HookParams) : ∀ ad ∈ {lst}, Γ (cH H) ⊧ (trS ad).pat := by
  intro ad had M _ I hI
  obtain ⟨it, hit, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp openlaw_cons ad had)
  rw [← of_decide_eq_true he]
  exact sat_cons hI (Or.inl ⟨it, by rw [consItemsK_withHooks]; exact hit, rfl⟩)

/-- The law sentences are the account's class `{LAW_OPEN_CLASS}` (direction `equal`: Γ's law items
are their translations, `openlaw_item`, and Γ entails each, `openlaw_entailed`). -/
theorem openlaw_account : classOf "{LAW_OPEN_CLASS}" = [{il}] := by decide +kernel
"""
    return f"""/-! ## The law sentence of {rnames} ({i}): an item of Γ -/

{rfl}/-- **Γ's one law item is the translation of sentence {i}, as written** (`lawItemsK`, a part of
the constructors' items). -/
theorem openlaw_item : (lawItemsK c).map (·.pat) = [(trS U.ax{i}).pat] := by decide +kernel
theorem openlaw_cons : (consItemsK c).any (·.pat == (trS U.ax{i}).pat) = true := by decide +kernel

/-- **E for the law sentence**: Γ entails it, for every H. -/
theorem openlaw_entailed (H : HookParams) : Γ (cH H) ⊧ (trS U.ax{i}).pat := by
  intro M _ I hI
  obtain ⟨it, hit, he⟩ := List.any_eq_true.mp openlaw_cons
  rw [← of_decide_eq_true he]
  exact sat_cons hI (Or.inl ⟨it, by rw [consItemsK_withHooks]; exact hit, rfl⟩)

/-- The law sentence is the account's class `{LAW_OPEN_CLASS}` (direction `equal`: Γ's law item is
its translation, `openlaw_item`, and Γ entails it, `openlaw_entailed`). -/
theorem openlaw_account : classOf "{LAW_OPEN_CLASS}" = [{i}] := by decide +kernel
"""


def open_functional_section(open_fun, rnames):
    if len(open_fun) == 1:
        i = open_fun[0]
        return f"""/-! ## The functional sentence of {rnames} ({i}): owed as `OpenTotal` -/

/-- **Γ holds no item for {rnames}'s functional sentence**: the constructors' items state the
functionality of the generators that are no open generator only. The sentence is owed, at values,
as `OpenTotal`, which `lawHooks c H` satisfies (`lawHooks_laws`). -/
theorem open_functional_not_item : !(consItemsK c).any (·.pat == (trS U.ax{i}).pat) &&
    !(fnItems c).any (·.pat == (trS U.ax{i}).pat) &&
    (classOf "{OPEN_FUNCTIONAL_CLASS}" == [{i}]) = true := by
  decide +kernel
"""
    return f"""/-! ## The functional sentences of {rnames} ({', '.join(map(str, open_fun))}): owed as `OpenTotal` -/

/-- **Γ holds no item for the open generators' functional sentences**: the constructors' items
state the functionality of the generators that are no open generator only. The sentences are owed,
at values, as `OpenTotal`, which `lawHooks c H` satisfies (`lawHooks_laws`). -/
theorem open_functional_not_item : {ax_list(open_fun, 4)}.all (fun ad => !(consItemsK c).any (·.pat == (trS ad).pat) &&
    !(fnItems c).any (·.pat == (trS ad).pat)) &&
    (classOf "{OPEN_FUNCTIONAL_CLASS}" == [{', '.join(map(str, open_fun))}]) = true := by
  decide +kernel
"""


def gamma_c_section(gamma, fn_align, nrules, fn_any, nj_triv, nj_items, nj_kitem, cons_text, idem, own_idem=(),
                    ovl_eq=(), ovl_nc=(), tok_omit=(), tok_sorts=(), ovl_fn=(), ovl_fn_rows=None):
    """The statements over `Γc = Γ ∪ Γcl`, the theory of a definition that reads a confined sort: each
    entailment over Γ holds over `Γc`; `Γcl` holds `boolClosed` alone; the origin of `Γc`'s premises."""
    L = ["/-! ## Over `Γc`, the theory the statements are about -/", "",
         "/-- `Γc` holds every premise of Γ. -/",
         "theorem Γ_sub_Γc (c : Semantics) {φ : P} (h : Γ c φ) : Γc c φ := Or.inl h", "",
         "/-- What Γ entails, `Γc` entails. -/",
         "theorem entails_c {c : Semantics} {ψ : P} (h : Γ c ⊧ ψ) : Γc c ⊧ ψ :=",
         "  fun hI => h fun φ hφ => hI φ (Γ_sub_Γc c hφ)", "",
         "/-- Bool holds only its literals here, and the definition reads a confined sort: `Γcl` holds its",
         "one item, `boolClosed`. -/",
         "theorem gammaCl_eq (H : HookParams) (φ : P) : Γcl (cH H) φ ↔ φ = boolClosed (cH H) :=",
         "  ⟨fun h => h.2.2, fun h => ⟨readsConfined_c, (by decide +kernel : c.litSort Srt.bool = true), h⟩⟩", ""]
    names = ["gammaCl_eq"]
    if gamma:
        if fn_align:
            fnd = "(∃ ad ∈ fnText, ∃ env, alphaB env (trS ad).pat φ = true)"
        else:
            fnd = "(∃ ad ∈ fnText, (trS ad).pat = φ)"
        if nrules:
            body = (f"    ({fnd} ∨ (ΓRules (cH H) φ ∧ ∃ ad ∈ ruleText, itemsPremises [trS ad] ⊧ φ) ∨\n"
                    "      Families H φ ∨ (∃ x : EVar, φ = @definedness KoreAML.Sym _ x)) ∨ φ = boolClosed (cH H) := by")
        else:
            body = (f"    ({fnd} ∨ Families H φ ∨\n"
                    "      (∃ x : EVar, φ = @definedness KoreAML.Sym _ x)) ∨ φ = boolClosed (cH H) := by")
        L += ["/-- **The origin of each premise of `Γc`**: one of Γ's (`gamma_origin`), or `boolClosed`, the item",
              "of `Γcl`: every element of Bool is `true` or `false`, a family of the reading of a definition that",
              "reads a confined sort, which no sentence of the text states. -/",
              "theorem gamma_origin_c (H : HookParams) : ∀ φ, Γc (cH H) φ →", body,
              "  intro φ h", "  rcases h with h | h", "  · exact Or.inl (gamma_origin H φ h)",
              "  · exact Or.inr ((gammaCl_eq H φ).mp h)", "",
              "/-- Every premise of `Γc` is a consequence of `Pre` with `Γcl`. -/",
              "theorem gamma_from_c (H : HookParams) : ∀ φ, Γc (cH H) φ → (Pre H ∪ Γcl (cH H)) ⊧ φ := by",
              "  intro φ h M _ I hI", "  rcases h with h | h",
              "  · exact gamma_from H φ h (fun ψ hψ => hI ψ (Or.inl hψ))", "  · exact hI _ (Or.inr h)", ""]
        names += ["gamma_origin_c", "gamma_from_c"]
    L += ["theorem decls_entailed_c (H : HookParams) : ∀ it ∈ declItems, Γc (cH H) ⊧ it.pat :=",
          "  fun it hit => entails_c (decls_entailed H it hit)"]
    names.append("decls_entailed_c")
    if fn_any:
        L += ["theorem fns_entailed_c (H : HookParams) : ∀ ad ∈ fnText, Γc (cH H) ⊧ (trS ad).pat :=",
              "  fun ad had => entails_c (fns_entailed H ad had)"]
        names.append("fns_entailed_c")
    if nj_triv:
        L += ["theorem nojunk_trivial_entailed_c (H : HookParams) :",
              f"    ∀ ad ∈ {ax_list([i for i, _ in nj_triv], 6)}, Γc (cH H) ⊧ (trS ad).pat :=",
              "  fun ad had => entails_c (nojunk_trivial_entailed H ad had)"]
        names.append("nojunk_trivial_entailed_c")
    if nj_items:
        L += [f"theorem nojunk_items_entailed_c (H : HookParams) : ∀ ad ∈ {ax_list(nj_items, 6)},",
              "    Γc (cH H) ⊧ (trS ad).pat :=",
              "  fun ad had => entails_c (nojunk_items_entailed H ad had)"]
        names.append("nojunk_items_entailed_c")
    for i in nj_kitem:
        L += [f"theorem nojunk_kitem_entailed_c (H : HookParams) : Γc (cH H) ⊧ (trS U.ax{i}).pat :=",
              "  entails_c (nojunk_kitem_entailed H)"]
        names.append("nojunk_kitem_entailed_c")
    if cons_text:
        L += ["theorem cons_entailed_c (H : HookParams) : ∀ ad ∈ consText, Γc (cH H) ⊧ (trS ad).pat :=",
              "  fun ad had => entails_c (cons_entailed H ad had)"]
        names.append("cons_entailed_c")
    if idem is not None:
        L += [f"/-- **Sentence {idem} is refuted over `Γc`, for every H**: a model of `Γc` is one of Γ. -/",
              "theorem idem_refuted_c (H : HookParams) : ∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M),",
              f"    I ⊧ᴵP Γc (cH H) → ¬ (I ⊧ᴵ (trS U.ax{idem}).pat) :=",
              "  fun M hM I hI => idem_refuted H M hM I fun φ hφ => hI φ (Γ_sub_Γc _ hφ)"]
        names.append("idem_refuted_c")
    for i, _, _ in own_idem:
        L += [f"/-- **Sentence {i} is refuted over `Γc`, for every H**: a model of `Γc` is one of Γ. -/",
              f"theorem own_idem_refuted_{i}_c (H : HookParams) : ∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M),",
              f"    I ⊧ᴵP Γc (cH H) → ¬ (I ⊧ᴵ (trS U.ax{i}).pat) :=",
              f"  fun M hM I hI => own_idem_refuted_{i} H M hM I fun φ hφ => hI φ (Γ_sub_Γc _ hφ)"]
        names.append(f"own_idem_refuted_{i}_c")
    if ovl_eq:
        L += ["theorem ovleq_entailed_c (H : HookParams) : ∀ ad ∈ ovlEqText, Γc (cH H) ⊧ (trS ad).pat :=",
              "  fun ad had => entails_c (ovleq_entailed H ad had)"]
        names.append("ovleq_entailed_c")
    if ovl_nc:
        L += ["/-- **The sentences of `ovlRefuted` are refuted over `Γc`, for every H**: a model of `Γc` is one of Γ. -/",
              "theorem ovlnc_refuted_c (H : HookParams) {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}",
              "    (hI : I ⊧ᴵP Γc (cH H)) : ∀ ad ∈ ovlNcText, ¬ (I ⊧ᴵ (trS ad).pat) :=",
              "  @ovlnc_refuted H M _ I fun φ hφ => hI φ (Γ_sub_Γc _ hφ)"]
        names.append("ovlnc_refuted_c")
    if tok_omit:
        i = tok_omit[0]
        L += [f"/-- **Over `Γc`, sentence {i} holds exactly where no sort of `tokKItemSorts` has an element**, for",
              "every H: a model of `Γc` is one of Γ. -/",
              "theorem tokkitem_holds_iff_empty_c (H : HookParams) {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}",
              f"    (hI : I ⊧ᴵP Γc (cH H)) : (I ⊧ᴵ (trS U.ax{i}).pat) ↔ ∀ x ∈ tokKItemSorts, ¬ ∃ y, InS I (c.sortName x) y :=",
              "  tokkitem_holds_iff_empty H fun φ hφ => hI φ (Γ_sub_Γc _ hφ)"]
        names.append("tokkitem_holds_iff_empty_c")
    if ovl_fn:
        gname = {}
        for r in ovl_fn_rows.values():
            for g in r["gens"]:
                gname.setdefault(g, f"ovlFnGen{len(gname)}")
        for i in ovl_fn:
            r = ovl_fn_rows[i]
            hyps, concl = ovl_fn_entails(i, r, gname)
            args = " hf h" if r["jf"] != i else " h"
            L += [f"/-- **Over `Γc`, sentence {i}" + ("" if r["jf"] == i else f" with sentence {r['jf']}") +
                  " entails Γ's item at uncovered arguments**, for every H: a model of `Γc` is one of Γ. -/",
                  f"theorem ovlfn_entails_item_{i}_c (H : HookParams) {{M : Type}} [Inhabited M] {{I : Interpretation KoreAML.Sym M}}",
                  f"    (hI : I ⊧ᴵP Γc (cH H)) {hyps} :",
                  f"    {concl} :=",
                  f"  ovlfn_entails_item_{i} H (fun φ hφ => hI φ (Γ_sub_Γc _ hφ)){args}"]
            names.append(f"ovlfn_entails_item_{i}_c")
    return "\n".join(L) + "\n", names


OWN_IDEM_RE = re.compile(r"axiom ?\{R\} ?\\equals\{Sort([\w']+)\{\}, ?R\} ?\(([^\s{}(),]+)\{\}\("
                         r"(\w+):Sort\1\{\}, ?\3:Sort\1\{\}\), ?\3:Sort\1\{\}\) ?\[idem\{\}\(\)\]")


def own_idem_shape(raw):
    """`(concatenation symbol, variable)` of an idempotence sentence `\\equals{S, R}(f(K, K), K)`
    with nothing but `idem` among its attributes, or None."""
    m = OWN_IDEM_RE.match(raw.strip())
    return (m.group(2), m.group(3)) if m else None


def own_idem_section(own_idem):
    """The refutation of each idempotence sentence of a set collection other than the library's
    `Set` (`Faithful.setColl_idem_refuted_text`)."""
    L = ["/-! ## Set idempotence of the definition's own set collections: refuted",
         "",
         "Each sentence is the idempotence sentence of a set collection of the definition, whose key sort",
         "has a value the search exhibits (`setIdemTextOK`, a kernel decision). At the element `x` of a",
         "one-member set `{w}` the sentence says `concat(x, x)` holds `x`; `ΓColls` (`setElemAtomAx`) then",
         "makes `x` the unit's, which `setElemNotUnitAx` denies (`Faithful.setColl_idem_refuted_text`). -/",
         ""]
    for i, f, v in own_idem:
        L += [f"theorem own_idem_ok_{i} : setIdemTextOK c \"{f}\" \"{v}\" U.ax{i} = true := by decide +kernel",
              f"theorem own_idem_trS_{i} : (trS U.ax{i}).pat = (trAxiom [] [] U.ax{i}).pat := by decide +kernel",
              "",
              f"/-- **Sentence {i} is refuted, for every H**: Γ with it has no model. -/",
              f"theorem own_idem_refuted_{i} (H : HookParams) : ∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M),",
              f"    I ⊧ᴵP Γ (cH H) → ¬ (I ⊧ᴵ (trS U.ax{i}).pat) := by",
              "  haveI : OvlOK (cH H) := ovlOK_of_core (coreOKH H)",
              "  intro M hM I hI hax",
              f"  rw [own_idem_trS_{i}] at hax",
              f"  exact setColl_idem_refuted_text c H own_idem_ok_{i} M hM I hI hax",
              ""]
    return "\n".join(L)



RULE_COMP_SECTION = """/-- A rule axiom with a negated conjunct, `\\rewrites{C}(\\and{C}(l, t, ¬ n, x), r)`, read as its parts:
the axiom of a rule that has rules of a smaller priority, `n` their `applies`. -/
def ruleCompParts : Kore.Pattern → Option (Kore.KSort × Kore.Pattern × Kore.Pattern × Kore.Pattern × Kore.Pattern × Kore.Pattern)
  | .rewrites C (.and _ [l, t, .not _ n, x]) r => some (C, l, t, n, x, r)
  | _ => none

theorem ruleCompParts_eq {p : Kore.Pattern} {C : Kore.KSort} {l t n x r : Kore.Pattern}
    (h : ruleCompParts p = some (C, l, t, n, x, r)) : ∃ C' C'', p = .rewrites C (.and C' [l, t, .not C'' n, x]) r := by
  unfold ruleCompParts at h
  split at h
  · cases h; exact ⟨_, _, rfl⟩
  · cases h

/-- **Γ's item of a rule with competitors without its premises `¬ n` and `x`**: the axiom
`\\rewrites(l ∧ t ∧ ¬ n ∧ x, r)` read as `\\rewrites(l ∧ t, r)`, under the variable table and the
guards of the axiom itself (so the variables keep their indices, the variables only `n` binds
included). An axiom of another form is its own item. -/
noncomputable def minusComp (p : Kore.Pattern) : P :=
  match ruleCompParts p with
  | some (C, l, t, _, _, r) =>
    let tb := tableOf [] p
    conjList (((freeOf [] p).eraseDups).map (guardOf tb)) ⇒
      (tr ⟨tb, []⟩ (.rewrites C (.and C [l, t]) r) ≡ inhOf (trSort tb C))
  | none => (trAxiom [] [] (kAx p)).pat

/-- **Two conjuncts more on a rule's left side give a consequence**: in a model of definedness, the
item without the premises `¬ n` and `x` entails the rule's item. -/
theorem item_of_minusComp {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hD : DefOK I)
    {p : Kore.Pattern} (h : I ⊧ᴵ minusComp p) : I ⊧ᴵ (trAxiom [] [] (kAx p)).pat := by
  unfold minusComp at h
  cases hq : ruleCompParts p with
  | none => rw [hq] at h; exact h
  | some q =>
    obtain ⟨C, l, t, n, x, r⟩ := q
    rw [hq] at h
    dsimp only at h
    obtain ⟨C', C'', hp⟩ := ruleCompParts_eq hq
    intro e m
    have h1 := h e m
    simp only [trAxiom, kAx, List.map_nil, List.nil_append]
    rw [hp] at h1 ⊢
    rw [interpret_impl] at h1 ⊢
    intro hg
    have h2 := h1 hg
    rw [interp_equal hD] at h2 ⊢
    intro a
    have h3 := h2 a
    simp only [sortOf, tr, trAndList, sRewrites, interp_sImp, interp_sAnd] at h3 ⊢
    exact ⟨fun hf => hf.1, fun ht' => ⟨(h3.mpr ht').1, fun hl => (h3.mpr ht').2 ⟨hl.1, hl.2.1⟩⟩⟩
"""


def ens_section(start, end, drop=()):
    """The text of test/TieEns.lean from the line `start` up to the line `end`, each text of `drop`
    taken out, its sentences 61 and 166 made the placeholder @I@."""
    t = open(ENS_TIE).read()
    a = t.index("\n" + start) + 1
    b = t.index("\n" + end, a) + 1
    s = t[a:b]
    for d in drop:
        if d not in s:
            raise Refused(f"test/TieEns.lean has changed: no {d[:60]!r} in its section {start!r}")
        s = s.replace(d, "")
    return s.replace("U.ax61", "U.ax@I@").replace("U.ax166", "U.ax@I@").replace("Sentence 61", "Sentence @I@").replace(
        "sentence 166", "sentence @I@").replace("Sentence 166", "Sentence @I@")


IDEM_DROP = ("""set_option maxHeartbeats 1000000 in
theorem coreOK : c.coreOK = true := by decide_cheap
theorem coreOKH : (cH H).coreOK = true := (Semantics.coreOK_withHooks c H).trans coreOK

/-- No rule or clause has an open variable or a condition with a binder. -/
theorem readsConfined_c : c.readsConfined = false := by decide +kernel

""",)


GAMMA = r'''/-! ## The converse over Γ's content -/

theorem ruleItems_nil : ruleItems c = [] := by kernel_rfl

/-- The parts of Γ that are no sentence's translation: the families. -/
def Families (H : HookParams) : Premises KoreAML.Sym :=
  ΓSig (cH H) ∪ ΓCons (cH H) ∪ ΓDomains (cH H) ∪ ΓColls (cH H) ∪ ΓFallback (cH H)

/-- The function sentences as written, with definedness, and the families. -/
def Pre (H : HookParams) : Premises KoreAML.Sym :=
  (fun φ => (∃ ad ∈ fnText, (trS ad).pat = φ) ∨ ∃ x : EVar, φ = @definedness KoreAML.Sym _ x) ∪ Families H

/-- **The origin of each premise of Γ**: a function equation is the translation of a text
sentence; the text has no rule, so Γ has no rule item; everything else is one of the five parts
defined by predicates (`Families`), or definedness. -/
theorem gamma_origin (H : HookParams) : ∀ φ, Γ (cH H) φ →
    (∃ ad ∈ fnText, (trS ad).pat = φ) ∨ Families H φ ∨ (∃ x : EVar, φ = @definedness KoreAML.Sym _ x) := by
  intro φ h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h)
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
  · rcases h with ⟨it, hit, rfl⟩ | hx
    · rw [fnItems_withHooks] at hit
      have hmem : it.pat ∈ fnText.map (trS · |>.pat) := fn_shape ▸ List.mem_map.mpr ⟨it, hit, rfl⟩
      obtain ⟨ad, had, he⟩ := List.mem_map.mp hmem
      exact Or.inl ⟨ad, had, he⟩
    · exact Or.inr (Or.inr hx)
  · rcases h with ⟨it, hit, rfl⟩ | hx
    · rw [ruleItems_withHooks, ruleItems_nil] at hit; cases hit
    · exact Or.inr (Or.inr hx)
  · exact Or.inr (Or.inl (Or.inr h))

/-- Every premise of Γ is a consequence of `Pre`. -/
theorem gamma_from (H : HookParams) : ∀ φ, Γ (cH H) φ → Pre H ⊧ φ := by
  intro φ h M _ I hI
  rcases gamma_origin H φ h with ⟨ad, had, he⟩ | hf | hx
  · exact hI _ (Or.inl (Or.inl ⟨ad, had, he⟩))
  · exact hI _ (Or.inr hf)
  · exact hI _ (Or.inl (Or.inr hx))
'''

GAMMA_RULES = r'''/-! ## The converse over Γ's content -/

/-- The parts of Γ that are no sentence's translation: the families. -/
def Families (H : HookParams) : Premises KoreAML.Sym :=
  ΓSig (cH H) ∪ ΓCons (cH H) ∪ ΓDomains (cH H) ∪ ΓColls (cH H) ∪ ΓFallback (cH H)

/-- The function sentences as written, with definedness, Γ's rule items (each a consequence of its
text sentence, `rule_from_text`), and the families. -/
def Pre (H : HookParams) : Premises KoreAML.Sym :=
  (fun φ => (∃ ad ∈ fnText, (trS ad).pat = φ) ∨ ∃ x : EVar, φ = @definedness KoreAML.Sym _ x) ∪ ΓRules (cH H) ∪ Families H

/-- **The origin of each premise of Γ**: a function equation is the translation of a text
sentence; a rule item is a consequence of a text sentence of `ruleText`; everything else is one of
the five parts defined by predicates (`Families`), or definedness. -/
theorem gamma_origin (H : HookParams) : ∀ φ, Γ (cH H) φ →
    (∃ ad ∈ fnText, (trS ad).pat = φ) ∨ (ΓRules (cH H) φ ∧ ∃ ad ∈ ruleText, itemsPremises [trS ad] ⊧ φ) ∨
      Families H φ ∨ (∃ x : EVar, φ = @definedness KoreAML.Sym _ x) := by
  intro φ h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h)
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr h))))
  · rcases h with ⟨it, hit, rfl⟩ | hx
    · rw [fnItems_withHooks] at hit
      have hmem : it.pat ∈ fnText.map (trS · |>.pat) := fn_shape ▸ List.mem_map.mpr ⟨it, hit, rfl⟩
      obtain ⟨ad, had, he⟩ := List.mem_map.mp hmem
      exact Or.inl ⟨ad, had, he⟩
    · exact Or.inr (Or.inr (Or.inr hx))
  · rcases h with ⟨it, hit, rfl⟩ | hx
    · exact Or.inr (Or.inl ⟨Or.inl ⟨it, hit, rfl⟩, rule_from_text H it hit⟩)
    · exact Or.inr (Or.inr (Or.inr hx))
  · exact Or.inr (Or.inr (Or.inl (Or.inr h)))

/-- Every premise of Γ is a consequence of `Pre`. -/
theorem gamma_from (H : HookParams) : ∀ φ, Γ (cH H) φ → Pre H ⊧ φ := by
  intro φ h M _ I hI
  rcases gamma_origin H φ h with ⟨ad, had, he⟩ | ⟨hr, -⟩ | hf | hx
  · exact hI _ (Or.inl (Or.inl (Or.inl ⟨ad, had, he⟩)))
  · exact hI _ (Or.inl (Or.inr hr))
  · exact hI _ (Or.inr hf)
  · exact hI _ (Or.inl (Or.inl (Or.inr hx)))
'''

GAMMA_ALIGN = r'''/-! ## The converse over Γ's content -/

theorem ruleItems_nil : ruleItems c = [] := by kernel_rfl

/-- The parts of Γ that are no sentence's translation: the families. -/
def Families (H : HookParams) : Premises KoreAML.Sym :=
  ΓSig (cH H) ∪ ΓCons (cH H) ∪ ΓDomains (cH H) ∪ ΓColls (cH H) ∪ ΓFallback (cH H)

/-- The function sentences as written, with definedness, and the families. -/
def Pre (H : HookParams) : Premises KoreAML.Sym :=
  (fun φ => (∃ ad ∈ fnText, (trS ad).pat = φ) ∨ ∃ x : EVar, φ = @definedness KoreAML.Sym _ x) ∪ Families H

/-- **The origin of each premise of Γ**: a function equation is the translation of a text
sentence up to a renaming of element variables; the text has no rule, so Γ has no rule item;
everything else is one of the five parts defined by predicates (`Families`), or definedness. -/
theorem gamma_origin (H : HookParams) : ∀ φ, Γ (cH H) φ →
    (∃ ad ∈ fnText, ∃ env, alphaB env (trS ad).pat φ = true) ∨ Families H φ ∨
      (∃ x : EVar, φ = @definedness KoreAML.Sym _ x) := by
  intro φ h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h)
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
  · rcases h with ⟨it, hit, rfl⟩ | hx
    · rw [fnItems_withHooks] at hit
      exact Or.inl (align_item fn_align hit)
    · exact Or.inr (Or.inr hx)
  · rcases h with ⟨it, hit, rfl⟩ | hx
    · rw [ruleItems_withHooks, ruleItems_nil] at hit; cases hit
    · exact Or.inr (Or.inr hx)
  · exact Or.inr (Or.inl (Or.inr h))

/-- Every premise of Γ is a consequence of `Pre`. -/
theorem gamma_from (H : HookParams) : ∀ φ, Γ (cH H) φ → Pre H ⊧ φ := by
  intro φ h M _ I hI
  rcases gamma_origin H φ h with ⟨ad, had, _, hα⟩ | hf | hx
  · exact satisfies_of_alphaB hα (hI _ (Or.inl (Or.inl ⟨ad, had, rfl⟩)))
  · exact hI _ (Or.inr hf)
  · exact hI _ (Or.inl (Or.inr hx))
'''


def law_refuted(name, head, laws, raws, sents):
    """The refusal of a text with a law the probe refutes at values (the module's docstring,
    Function laws), or None. `laws`: the probe's `lawIx`, in `Definition.laws`' order."""
    for r in head["lawRef"]:
        if r["wit"]:
            i, w = laws[r["j"]][0], r["wit"]
            return (f"{name}: the law axiom {i} ({law_what([i], raws, sents)}) is false at values under every "
                    f"interpretation: at {w['sigma']} its left side's value is {w['lhs']} and its right side's "
                    f"{w['rhs']} (`Cert.evalTC`, which consults no interpretation); `FnLaws` fails at every H, so the "
                    "text is not tied and a fixture of it is a test of the check (DONE-0 C8; "
                    "test/constructs/rows-header.toml, owed-sentence rule items 3 and 4)")
    return None


# the law search's expected outcome on fixtures: the refusal's witness, or None where no law is refuted
SELF_TEST = {"e2-fn-assoc-bad": "at var 0 = 0, var 1 = 0, var 2 = 1 its left side's value is -1 and its right side's 1",
             "e2-fn-assoc": None, "e2-fn-assoc-rest": None}


def index_range(order):
    """`(a, n)` where `order` is `a, a+1, ..., a+n-1` with n > 0, else None (`--account-sorted`)."""
    return (order[0], len(order)) if order and order == list(range(order[0], order[0] + len(order))) else None


# `index_range` on lists that are a range and lists that are not
INDEX_RANGE_TEST = [([7, 8, 9], (7, 3)), ([0], (0, 1)), ([], None), ([7, 9, 10], None), ([8, 7, 9], None),
                    ([7, 7, 8], None)]
# `head_code_lit` against `KoreAML.Distinct.strCode` as the kernel computes it (decided on these heads)
HEAD_CODE_TEST = [(("kseq", []), "(6197441387, [])"),
                  (("inj", ["SortA", "SortB"]), '(23752297, [.ctor ⟨⟨"SortA"⟩⟩ [], .ctor ⟨⟨"SortB"⟩⟩ []])')]


def self_test():
    bad = rules_hand_self_test() + match_hand_self_test() + runs_hand_self_test()
    for order, want in INDEX_RANGE_TEST:
        if index_range(order) != want:
            print(f"tiegen self-test: index_range({order}) is {index_range(order)}, not {want}  FAILS")
            bad.append(f"index_range {order}")
    for h, want in HEAD_CODE_TEST:
        if head_code_lit(h) != want:
            print(f"tiegen self-test: head_code_lit({h}) is {head_code_lit(h)}, not {want}  FAILS")
            bad.append(f"head_code_lit {h}")
    for name, want in SELF_TEST.items():
        text = restored_text(name)
        with tempfile.TemporaryDirectory(prefix="tiegen-self-") as d:
            path = os.path.join(d, f"{name}.kompile.kore")
            open(path, "w").write(text)
            account_check(name, path)
            ob = obligations(name, path)
            um0, ua = user_axioms(text)
            head, sents = probe(name, path, um0, ob["order_list"])
        laws, lr = nested(head["lawIx"]), head["lawRef"]
        got = law_refuted(name, head, laws, {i: raw for i, _, _, raw in ua}, sents) if len(lr) == len(laws) else None
        ok = len(laws) == len(lr) == 1 and lr[0]["searched"] and (got is None if want is None else want in got)
        print(f"tiegen self-test: {name}: " + (f"refused: {got}" if got else
              f"{len(lr)} laws, searched {[x['searched'] for x in lr]}, {[x['tried'] for x in lr]} valuations, no witness")
              + ("" if ok else "  FAILS"))
        if not ok:
            bad.append(name)
    print(f"tiegen self-test: {len(SELF_TEST)} fixtures, {len(INDEX_RANGE_TEST)} index lists and "
          f"{len(HEAD_CODE_TEST)} head codes, {len(bad)} failing")
    return 1 if bad else 0


def main(argv):
    if argv[:1] == ["--self-test"]:
        return self_test()
    if not argv or argv[0].startswith("-"):
        raise SystemExit(__doc__)
    name = argv[0]
    opt = lambda f, d: int(argv[argv.index(f) + 1]) if f in argv else d
    chunks = (opt("--sig-chunk-first", 34), opt("--sig-chunk", 13), opt("--decl-chunk", 25))
    chunk = opt("--chunk", 0)
    at_values = ()
    if "--at-values" in argv:
        v = argv[argv.index("--at-values") + 1] if argv.index("--at-values") + 1 < len(argv) else ""
        if not re.fullmatch(r"\d+(,\d+)*", v):
            raise Refused(f"--at-values {v!r}: a comma-separated list of sentence indices is expected")
        at_values = tuple(sorted({int(x) for x in v.split(",")}))
    reads_h = ()
    if "--reads-h" in argv:
        v = argv[argv.index("--reads-h") + 1] if argv.index("--reads-h") + 1 < len(argv) else ""
        if not re.fullmatch(r"\d+(,\d+)*", v):
            raise Refused(f"--reads-h {v!r}: a comma-separated list of sentence indices is expected")
        reads_h = tuple(sorted({int(x) for x in v.split(",")}))
    hand = {}
    for j, a in enumerate(argv):
        if a == "--hand":
            sec, _, f = argv[j + 1].partition("=")
            if sec not in HAND_SECTIONS or not os.path.isfile(f):
                raise Refused(f"--hand {argv[j + 1]}: no section {sec!r} or no file {f!r} (sections: {', '.join(HAND_SECTIONS)})")
            hand[sec] = open(f).read()
    if not os.path.isdir(os.path.join(FX, name)):
        raise Refused(f"{name}: no such fixture")
    text = restored_text(name)
    text_rel = f"f2-examples/{name}.kompile.kore"
    final = os.path.join(KS, text_rel)
    tmpd = tempfile.TemporaryDirectory(prefix="tiegen-text-")
    path = os.path.join(tmpd.name, f"{name}.kompile.kore")
    open(path, "w").write(text)
    wf_ok, failing = account_check(name, path)
    ob = obligations(name, path, "consistency" in hand)
    um0, ua = user_axioms(text)
    cons_head = "--cons-head" in argv
    wf_parts = None
    if "--wf-parts" in argv:
        nsorts = len(re.findall(r"^\s*(?:hooked-)?sort ", text, re.M))
        nsyms = len(re.findall(r"^\s*(?:(?:hooked-)?symbol|alias) ", text, re.M))
        wf_parts = (nsorts.bit_length() + 1, nsyms.bit_length() + 1)
    sig_pos = "--sig-positions" in argv
    decl_pos = "--decl-positions" in argv
    fn_readings = "--fn-readings" in argv
    head, sents = probe(name, path, um0, ob["order_list"], cons_head, sig_pos, decl_pos, reads_h, readings=fn_readings)
    # the sentences whose item is narrowed by the priority premise and is the sentence without it
    for w_ in head["fnW"].values():
        if w_["idx"] in sents and not w_["same"] and w_["narrowed"] and w_["wtext"] and w_["differs"]:
            sents[w_["idx"]]["narrowW"] = True
    if "consistency" in hand and not (ob["agree"] or ob["match"] or ob["owed"] or ob["held"] or ob["total"]
                                      or ob.get("prehyp")):
        raise Refused(f"{name}: --hand consistency is for a text that owes an agreement, a match independence, a "
                      f"condition, a held-named function's fact or a totality")
    laws, open_laws = nested(head["lawIx"]), nested(head["openLawIx"])
    if any(len(l) != 1 for l in laws) or len({l[0] for l in laws}) != len(laws):
        raise Refused(f"{name}: a law of the reader (`Definition.laws`) is not, as written, exactly one sentence of the user module")
    if any(len(l) != 1 for l in open_laws) or len({l[0] for l in open_laws}) != len(open_laws):
        raise Refused(f"{name}: Γ's law items (`lawItemsK`) are not each one sentence of the user module, as written")
    if len(head["lawRef"]) != len(laws):
        raise Refused(f"{name}: the probe's law search does not list the reader's laws")
    refuted = law_refuted(name, head, laws, {i: raw for i, _, _, raw in ua}, sents)
    if refuted:
        raise Refused(refuted)
    if head.get("wf") != ("true" if wf_ok else "false"):
        raise Refused(f"{name}: the probe's wf and the account's differ")
    next_only = head.get("sigBadNext") == "true" and head.get("textNext") == "false"
    if (head.get("sigAll") != "true" and not next_only) or head.get("declAll") != "true":
        raise Refused(f"{name}: an item of the signature has no origin (items {head.get('sigBad')}) or a declaration's item is not Γ's")
    law_set, open_set = {l[0] for l in laws}, {l[0] for l in open_laws}
    names_of = lambda k: set(re.findall(r"[^\s\[\],]+", head.get(k, "")))
    um, cls, mapped, unmapped = classify(name, text, sents, law_set, open_set, {k["name"] for k in head["raw"]},
                                         at_values, names_of("totalParams"), names_of("noImplParams"), reads_h,
                                         set(head.get("fq", {})))
    for i in law_set | open_set:
        if sents[i]["fnJ"] or (i in law_set and sents[i]["consItem"]):
            raise Refused(f"{name}: law sentence {i} is a function equation's item or a constructor item of Γ")
    account_sorted = None
    if "--account-sorted" in argv:
        account_sorted = index_range([a[0] for a in ua])
        if account_sorted is None:
            raise Refused(f"{name}: --account-sorted: the indices of the user module's sentences, in text order, "
                          f"are no range a, ..., a+n-1")
    heads_literal = "--heads-literal" in argv
    if heads_literal and not chunk:
        raise Refused(f"{name}: --heads-literal decides `account_absent` by ranges: it needs --chunk N")
    if heads_literal and (not head["gHeads"] or any("?" in ss for _, ss in head["gHeads"])):
        raise Refused(f"{name}: --heads-literal: the probe gives no heads of Γ, or a head with a sort argument "
                      f"that is no sort constructor without arguments")
    heads_codes = "--heads-codes" in argv
    if heads_codes and not heads_literal:
        raise Refused(f"{name}: --heads-codes codes the literal of Γ's heads: it needs --heads-literal")
    heads_plain = "--heads-plain" in argv
    if heads_plain:
        if not chunk:
            raise Refused(f"{name}: --heads-plain decides `account_absent` by ranges: it needs --chunk N")
        if heads_literal:
            raise Refused(f"{name}: --heads-plain replaces --heads-literal and --heads-codes: give one of them")
        gs, gh = head["gSyms"], head["gHeads"]
        if any("{" in n for n in gs):
            raise Refused(f"{name}: --heads-plain: a name of Γ's symbols holds `{{` (the decoder may read it as an "
                          f"instance, which Γ applies at sort arguments): use --heads-literal")
        if (not gs or gh[:len(gs)] != [(n, []) for n in gs] or
                any(n != "inj" or len(ss) != 2 for n, ss in gh[len(gs):])):
            raise Refused(f"{name}: --heads-plain: the probe's heads of Γ are not its symbols' names at no sort "
                          f"argument followed by `inj` at the subsort pairs")
    fn_blocks = opt("--fn-blocks", 0)
    attrs_blocks = opt("--attrs-blocks", 0)
    absent_file = "--absent-file" in argv
    if absent_file and "--split" not in argv:
        raise Refused(f"{name}: --absent-file puts the absent section in a file of `--split`: it needs --split")
    builtin_decls = ()
    if "--builtin-decls" in argv:
        has = set(re.findall(r"[^\s\[\],]+", head.get("plainSymNames", "")))
        builtin_decls = [n for n in builtin_symbol_decls(text) if n in has]
        if not builtin_decls:
            raise Refused(f"{name}: --builtin-decls: the text declares no symbol of Γ with a K builtin file's "
                          f"Source, without a hook and without sort parameters")
    if sig_pos and re.findall(r"\d+", head.get("sigInst", "")):
        raise Refused(f"{name}: --sig-positions: an item of the signature is the arity item of an instance of a "
                      f"sort-parametric declaration (items {head['sigInst']}), whose origin `TieSigAt` does not name")
    if sig_pos and (len(head.get("sigPos", [])) != int(head["nSig"]) or any(k == "x" for k, _ in head["sigPos"])):
        raise Refused(f"{name}: --sig-positions: the probe gives no origin for each item of the signature")
    if decl_pos and (len(head.get("declPos", [])) != int(head["nDecl"]) or None in head["declPos"]):
        raise Refused(f"{name}: --decl-positions: the probe gives no position in Γ's signature for each declaration item")
    ns, lean, summary = generate(name, text_rel, um, cls, mapped, unmapped, sents, head, wf_ok, failing,
                                 ob, chunks, {i: raw for i, _, _, raw in ua}, hand, chunk,
                                 at_values, cons_head, wf_parts, "--split" in argv, account_sorted,
                                 heads_literal, heads_codes, "--attrs-parts" in argv or attrs_blocks > 0, "--decl-parts" in argv,
                                 fn_blocks, attrs_blocks, absent_file, builtin_decls=builtin_decls,
                                 decl_syms="--decl-syms-literal" in argv, nojunk_eq="--nojunk-eq" in argv,
                                 nojunk_blocks=opt("--nojunk-blocks", 0), lists_by_class="--lists-by-class" in argv,
                                 heads_plain=heads_plain, sig_pos=sig_pos, fnfun_chunk=opt("--fnfun-chunk", 0),
                                 decl_pos=decl_pos, reads_h=reads_h, fn_readings=fn_readings)
    outdir = argv[argv.index("--out") + 1] if "--out" in argv else None
    if outdir is None and (not os.path.exists(final) or open(final).read() != text):
        open(final, "w").write(text)
    out = os.path.join(outdir or os.path.join(KS, "test"), ns + ".lean")
    files = summary.pop("split_files", None)
    if files:
        for stem, t in files.items():
            open(os.path.join(os.path.dirname(out), stem + ".lean"), "w").write(t)
        summary["files"] = [os.path.relpath(os.path.join(os.path.dirname(out), stem + ".lean"), KS) for stem in files]
    else:
        open(out, "w").write(lean)
    summary["file"] = os.path.relpath(out, KS)
    print(json.dumps(summary, indent=1) if "--print" in argv else
          f"tiegen: {summary['file']}: {summary['sentences']} sentences ({summary['mapped']} as ens's, "
          f"{summary['unmapped']} unmapped), {len(summary['uncovered'])} uncovered"
          + (f", {len(summary['under_premise'])} under a premise" if summary.get("under_premise") else "")
          + (f"; {len(files)} files: {', '.join(summary['files'])}" if files else ""))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except Refused as e:
        print(f"tiegen: refused: {e}", file=sys.stderr)
        sys.exit(1)
