//! ```toml algorithm
//! id = "backend.matching.collections"
//! name = "associative and associative-commutative collection matching"
//! sites = ["solve_collection_pairs_in_definition", "solve_collection_pair", "solve_list_pair", "solve_map_pair", "solve_set_pair", "match_collection_remainders_all_in_definition", "cancel_common_opaque_chunks", "list_implication_expansion", "scan_list_pair"]
//! variable = "k = pattern entries or elements left after common-key cancellation; n = subject entries or elements; h = list elements outside the frames; q = collection pairs in one call"
//! counters = ["MatchingCollectionProblems"]
//! span = "per problem"
//! consumes = [
//!   { type = "k_rust_backend::matching::MatchResult", role = "match result" },
//!   { type = "k_rust_backend::unification::UnificationResult", role = "unification result" },
//! ]
//! produces = [{ type = "k_rust_backend::matching::collections::CollectionSolution", role = "collection solution" }]
//!
//! [[cost]]
//! mode = "maps and sets"
//! bound = "O((n+1)^k) solve_term_pair assignments with narrowing, O(n^k) without"
//!
//! [[cost]]
//! mode = "frame of one map or set assignment (the subject without the assigned items)"
//! bound = "O(k log n): one removal from the subject's tree per assigned item"
//!
//! [[cost]]
//! mode = "lists"
//! bound = "O(h) solve_term_pair calls per list pair"
//!
//! [[cost]]
//! mode = "list frame (the closed side without the items outside the frames)"
//! bound = "O(log n): two cuts of the closed side's tree"
//!
//! [[cost]]
//! mode = "list item positions in an implication remainder (list_implication_expansion)"
//! bound = "O(k n) item matches, each pattern item against each subject position at most once; at most C(n, k) branches, each O(k log n) nodes (one cut of the subject's trees per run of parts)"
//!
//! [[cost]]
//! mode = "list item placements in pattern matching (scan_list_pair)"
//! bound = "O(k n) item matches, each pattern item against each subject item at most once; at most MAX_LIST_PLACEMENTS block starts tried, each solution O(k log n) nodes (one cut of the subject's trees per run of parts)"
//!
//! [[cost]]
//! mode = "deferred pair sweep (solve_collection_pairs_from_solution)"
//! bound = "O(q^2) solve_collection_pair attempts per solution branch"
//! ```
//!
//! AC(U) matching over multisets with a frame variable (maps and sets) by backtracking assignment,
//! O(n^k) assignments worst case for k pattern elements against n subject elements (exponential in
//! k, the number of pattern elements left after cancellation); A(U) matching over lists by a
//! length-fixed frame split, one pair solve per element outside the frames; opaque-concatenation
//! cancellation. A frame is never copied: a map or set frame is the subject's tree with the
//! assigned items removed, a list frame a cut of the closed side, so a frame costs the logarithm
//! of the subject's size, not its size. In an implication remainder, a list pattern with an item
//! between two parts is expanded into one branch per position of its items in the subject list
//! (`list_implication_expansion`), each part a cut of the subject's trees. In pattern matching (a
//! search target, the state matcher), such a list pattern is solved by placing its items on the
//! subject's (`scan_list_pair`), each solution binding its parts to cuts of the subject's trees;
//! rule application keeps the frame split ([`ListPlacements`]);
//! `Counter::MatchingCollectionProblems`. The per-pair rules (sorts, overloads,
//! injections) stay in `solve_term_pair`, which is why no generic AC matcher replaces this.

use std::{collections::BTreeSet, sync::Arc};

use k_rust_kore::measure::{self, Algorithm, Counter};

use crate::{
    builtin::{BuiltinResult, evaluate_hook},
    condition::MatchSolution,
    definition::BackendDefinition,
    substitution::{Substitution, substitute},
    term::{
        CollectionMetadata, Items, ListDefinition, MapDefinition, Name, Sort, Sorts, Term,
        TermKind, Variable, chunked::Item,
    },
    unification::{MatchUnification, unify_from},
};

use super::{
    Bindings, Instances, MatchFailed, MatchMode, MatchResult, OverloadedDecomposition, SortGraph,
    TakenInstance, UndecidedReason, Unforced, match_terms_with_context,
    match_terms_with_context_reporting_bindings, refuted_in_every_instance,
};
/// One solution for a set of deferred collection pairs.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct CollectionSolution {
    /// Rule-variable and narrowed subject-frame bindings, with the irreducible element
    /// equalities stated under those bindings.
    pub matched: MatchSolution,
    /// Fresh collection remainders introduced while narrowing a subject frame.
    pub fresh: BTreeSet<Variable>,
    /// Whether every binding is forced by the subject, or some only suffices
    /// ([`Bindings::Sufficient`]).
    pub bindings: Bindings,
    /// The instance this solution was matched through at pairs of applications of one non-free
    /// symbol (`matching::Matcher::instance_application`): the head of the first, the symbol
    /// whose injectivity would make its bindings the only ones, and the variables of all of them
    /// another instance may bind otherwise; `None` where no pair was compared as an instance.
    /// Where it is set the bindings are [`Bindings::Sufficient`]: the pattern holds at the
    /// subject under them, so a rule or a claim applies by them, but another instance of the
    /// pattern may hold too. A caller that reads one of the open variables
    /// ([`TakenInstance::read_head`]) reads neither a condition false under them nor the solution
    /// set as every way the pattern holds, and names the head as the fact it misses; one that
    /// reads none of them gets the same conditions and result at every instance.
    pub instance: Option<TakenInstance>,
    /// The decomposition of applications of one production of a ruled overload family this
    /// solution was matched through (kk:t407-overload-uncovered,
    /// [`OverloadedDecomposition`]); `None` where it made none. Where it is set the bindings are
    /// [`Bindings::Sufficient`]: the pattern holds at the subject under them, but they are the
    /// only ones only by the production's injectivity at uncovered arguments. A caller that
    /// reads one of its open variables ([`OverloadedDecomposition::read`]) and would read the
    /// solutions as every way the pattern holds asks the row
    /// ([`CollectionSolution::read_overloaded_family`]).
    pub overloaded: Option<OverloadedDecomposition>,
}

impl CollectionSolution {
    /// Merge a later part's [`Bindings`] and what they rest on into this solution's: the weaker
    /// reading of the bindings, and the instances and overloaded decompositions of both
    /// ([`TakenInstance::merge`], [`OverloadedDecomposition::merge`]).
    fn take_reading(&mut self, bindings: Bindings, unforced: Unforced) {
        self.bindings = self.bindings.max(bindings);
        TakenInstance::merge(&mut self.instance, unforced.instance);
        OverloadedDecomposition::merge(&mut self.overloaded, unforced.overloaded);
    }

    /// Where some of `solutions` was matched through an overloaded decomposition whose open
    /// variables the sentence applied by them reads ([`OverloadedDecomposition::read`],
    /// `unread` as at [`CollectionSolution::read_instance_head`]), whether every family so
    /// decomposed is closed under meets: the closure the row's reading is asked at
    /// ([`crate::open_point::separates_overload_family`]). `None` where none was, so the
    /// solutions' bindings rest on no overload family's injectivity as far as the sentence goes.
    pub(crate) fn read_overloaded_family(
        solutions: &[Self],
        unread: &BTreeSet<Variable>,
    ) -> Option<crate::open_point::OverloadSteps> {
        solutions
            .iter()
            .filter_map(|solution| solution.overloaded.as_ref())
            .filter(|overloaded| overloaded.read(unread))
            .map(|overloaded| overloaded.steps)
            .reduce(|left, right| left & right)
    }

    /// The head of the first of `solutions` matched by an instance whose open variables the
    /// sentence applied by them reads ([`TakenInstance::read_head`], `unread` the variables whose
    /// binding no part of it reads): the head whose injectivity the attempt by them misses.
    /// `None` where every solution's bindings are forced, or each instance's open variables are
    /// read by nothing, so every instance gives that solution's conditions and result.
    pub(crate) fn read_instance_head(
        solutions: &[Self],
        unread: &BTreeSet<Variable>,
    ) -> Option<Name> {
        solutions.iter().find_map(|solution| {
            solution
                .instance
                .as_ref()
                .and_then(|instance| instance.read_head(unread))
        })
    }
}

/// Rewrite-side support for narrowing subject collection frames.
pub(crate) struct Narrowing<'a> {
    /// Mint a variable of the requested collection sort which is fresh in the current pattern.
    pub fresh_frame: &'a mut dyn FnMut(&Sort) -> Variable,
}

enum PairSolution {
    Solved(Vec<CollectionSolution>),
    NoSolution,
    Indeterminate,
}

/// The solutions the solver decided for some collection pairs, each of which solves every pair,
/// and whether they are all the solutions there are.
///
/// A pair the solver cannot decide under one alternative (one assignment of pattern entries to
/// subject entries) says nothing about the other alternatives: those it decides are solutions
/// whatever the undecided one turns out to be, and only the completeness of the whole is lost.
/// An empty complete set is a decided failure; an empty incomplete set is an undecided problem.
///
/// Only a caller that asks for them ([`DecidedSolutions::Keep`]) reads an incomplete set's
/// solutions; for every other caller the solver stops at the first undecided alternative.
struct Solved {
    found: Vec<CollectionSolution>,
    complete: bool,
    /// Whether a list scan stopped at [`MAX_LIST_PLACEMENTS`] somewhere in the problem, which
    /// leaves it incomplete for that counted reason.
    bounded: bool,
}

impl Solved {
    fn complete(found: Vec<CollectionSolution>) -> Self {
        Self {
            found,
            complete: true,
            bounded: false,
        }
    }

    fn undecided() -> Self {
        Self {
            found: Vec::new(),
            complete: false,
            bounded: false,
        }
    }

    /// `None` is an undecided problem.
    fn from_complete(found: Option<Vec<CollectionSolution>>) -> Self {
        found.map_or_else(Self::undecided, Self::complete)
    }

    /// Every solution, or `None` when the solver could not decide them all.
    fn into_complete(self) -> Option<Vec<CollectionSolution>> {
        self.complete.then_some(self.found)
    }

    /// Add the solutions of another part of the problem.
    fn extend(&mut self, other: Solved) {
        self.found.extend(other.found);
        self.complete &= other.complete;
        self.bounded |= other.bounded;
    }
}

/// What the caller does with the decided solutions of a problem the solver cannot decide whole.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum DecidedSolutions {
    /// The caller needs every solution or none: rewriting, narrowing and implication read a
    /// solution set as all the ways the pattern holds, so the solver stops at the first
    /// undecided alternative, where the result is known to be discarded.
    Discard,
    /// The caller may use one solution by itself, as an equation's instances are: the solver
    /// keeps exploring past an undecided alternative and returns the solutions it decides.
    Keep,
}

/// Which list problems the solver decides beyond those of a single frame.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ListPlacements {
    /// A list pattern with at most one part, by the frame split (`solve_list_pair`); a pattern
    /// with two or more parts is undecided. Rule application, equations, implication and
    /// narrowing solve their list pairs so.
    Framed,
    /// Also a list pattern with two or more parts and an item, by placing its items on the
    /// subject's (`scan_list_pair`). Only pattern matching (a search target, the state matcher)
    /// asks for it.
    Scanned,
}

/// The most placements one list scan tries (`scan_list_pair`): a block of a list pattern's items
/// put at one start in the subject counts one. A scan that would try more stops there and leaves
/// its problem undecided ([`CollectionWays::bounded`]), so whether it decides depends on this
/// count only, never on a clock.
pub const MAX_LIST_PLACEMENTS: usize = 1 << 16;

const MAX_NESTED_COLLECTION_DEPTH: usize = 64;

/// Solve deferred collection pairs in their original, pattern-oriented order.
///
/// `None` means at least one pair needs collection or term theory outside the supported fragment,
/// or could not be decided for some alternative;
/// an empty vector means the equation is decidably bottom. Supplying [`Narrowing`] additionally
/// permits a variable frame on the subject side to absorb pattern entries.
pub(crate) fn solve_collection_pairs_in_definition(
    mode: MatchMode,
    definition: &BackendDefinition,
    initial: Substitution,
    pairs: &[(Term, Term)],
    narrowing: Option<&mut Narrowing<'_>>,
) -> Option<Vec<CollectionSolution>> {
    solve_collection_pairs(
        mode,
        definition,
        initial,
        pairs,
        narrowing,
        DecidedSolutions::Discard,
        ListPlacements::Framed,
        CollectionMatchHint::default(),
    )
    .into_complete()
}

/// Optional caller hints for concrete equation matching over deferred AC collections.
#[derive(Clone, Copy, Default)]
pub(crate) struct CollectionMatchHint<'a> {
    /// Stop after the first decided matching entry on a rest-free concrete single-entry `Map`/`Set`
    /// (sound only for unconditional self-confluent AC equations).
    pub(crate) first_only: bool,
    /// Unread rest variables that need not be materialized or bound on `ceil_free` rest-free
    /// concrete subjects.
    pub(crate) unread_frames: Option<&'a BTreeSet<Variable>>,
}

/// Solve deferred collection pairs as [`solve_collection_pairs_in_definition`] does, keeping the
/// solutions the solver decides where it cannot decide them all ([`Solved`]).
#[allow(clippy::too_many_arguments)]
fn solve_collection_pairs(
    mode: MatchMode,
    definition: &BackendDefinition,
    initial: Substitution,
    pairs: &[(Term, Term)],
    mut narrowing: Option<&mut Narrowing<'_>>,
    decided: DecidedSolutions,
    lists: ListPlacements,
    hint: CollectionMatchHint<'_>,
) -> Solved {
    let _span = measure::algorithm_span(Algorithm::BackendMatchingCollections);
    crate::stop::in_phase(crate::stop::StopPhase::Matching, || {
        let initial = CollectionSolution {
            matched: MatchSolution::new(initial),
            fresh: BTreeSet::new(),
            bindings: Bindings::Forced,
            instance: None,
            overloaded: None,
        };
        let mut solved = solve_collection_pairs_from_solution(
            mode,
            definition,
            initial,
            pairs,
            &mut narrowing,
            decided,
            lists,
            hint,
            0,
        );
        let solutions = &mut solved.found;
        for solution in solutions.iter_mut() {
            solution.matched.sort_conditions();
        }
        solutions.sort();
        // One solution reached both ways keeps the weaker reading of its bindings, and the instance
        // and overloaded decomposition of either way that made one, with the open variables of both.
        solutions.dedup_by(|later, earlier| {
            let same = later.matched == earlier.matched && later.fresh == earlier.fresh;
            if same {
                earlier.take_reading(
                    later.bindings,
                    Unforced {
                        instance: later.instance.take(),
                        overloaded: later.overloaded.take(),
                        anywhere_related: None,
                    },
                );
            }
            same
        });
        solved
    })
}

/// Solve whichever deferred collection pair is currently decidable, then restart the remaining
/// pairs with its substitutions. A whole sweep without a decidable pair is undecided; where one of
/// its pairs was decided for some alternatives ([`Solved`]), the first such pair's decided
/// solutions are continued with the other pairs, so the solutions of the whole they reach are
/// kept beside the undecided rest.
#[allow(clippy::too_many_arguments)]
fn solve_collection_pairs_from_solution(
    mode: MatchMode,
    definition: &BackendDefinition,
    solution: CollectionSolution,
    pairs: &[(Term, Term)],
    narrowing: &mut Option<&mut Narrowing<'_>>,
    decided: DecidedSolutions,
    lists: ListPlacements,
    hint: CollectionMatchHint<'_>,
    depth: usize,
) -> Solved {
    if depth > MAX_NESTED_COLLECTION_DEPTH {
        return Solved::undecided();
    }
    if pairs.is_empty() {
        return Solved::complete(vec![solution]);
    }

    let pair_hint = CollectionMatchHint {
        first_only: hint.first_only && depth == 0 && pairs.len() == 1,
        unread_frames: (depth == 0).then_some(hint.unread_frames).flatten(),
    };
    let mut deferred = Vec::new();
    // The first pair decided only for some alternatives: its place in `deferred` and the
    // solutions decided for it.
    let mut partial = None;
    // Whether a pair of the sweep left undecided stopped at the placement bound.
    let mut bounded = false;
    for (index, (pattern, subject)) in pairs.iter().enumerate() {
        let found = solve_collection_pair(
            mode,
            definition,
            pattern,
            subject,
            solution.clone(),
            narrowing,
            decided,
            lists,
            pair_hint,
            depth,
        );
        if !found.complete {
            bounded |= found.bounded;
            if partial.is_none() && !found.found.is_empty() {
                partial = Some((deferred.len(), found.found));
            }
            deferred.push((pattern.clone(), subject.clone()));
            continue;
        }
        if found.found.is_empty() {
            return Solved::complete(Vec::new());
        }

        deferred.extend(pairs[index + 1..].iter().cloned());
        return continue_solutions(
            mode,
            definition,
            found.found,
            &deferred,
            narrowing,
            decided,
            lists,
            CollectionMatchHint {
                first_only: false,
                unread_frames: pair_hint.unread_frames,
            },
            depth,
        );
    }
    let Some((position, found)) = partial.filter(|_| decided == DecidedSolutions::Keep) else {
        return Solved {
            bounded,
            ..Solved::undecided()
        };
    };
    deferred.remove(position);
    let mut solved = continue_solutions(
        mode,
        definition,
        found,
        &deferred,
        narrowing,
        decided,
        lists,
        CollectionMatchHint {
            first_only: false,
            unread_frames: pair_hint.unread_frames,
        },
        depth,
    );
    solved.complete = false;
    solved.bounded |= bounded;
    solved
}

/// Solve `pairs` from each of the solutions `found` of the pairs solved before them.
#[allow(clippy::too_many_arguments)]
fn continue_solutions(
    mode: MatchMode,
    definition: &BackendDefinition,
    found: Vec<CollectionSolution>,
    pairs: &[(Term, Term)],
    narrowing: &mut Option<&mut Narrowing<'_>>,
    decided: DecidedSolutions,
    lists: ListPlacements,
    hint: CollectionMatchHint<'_>,
    depth: usize,
) -> Solved {
    let mut solved = Solved::complete(Vec::new());
    for found in found {
        solved.extend(solve_collection_pairs_from_solution(
            mode, definition, found, pairs, narrowing, decided, lists, hint, depth,
        ));
        if !solved.complete && decided == DecidedSolutions::Discard {
            break;
        }
    }
    solved
}

/// Solve one collection pair from `solution`. Where `solution` rests on a binding that only
/// suffices ([`Bindings::Sufficient`]), a pair without solutions refutes only those bindings,
/// not the other assignments that make the earlier pairs hold, so it is undecided.
#[allow(clippy::too_many_arguments)]
fn solve_collection_pair(
    mode: MatchMode,
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
    solution: CollectionSolution,
    narrowing: &mut Option<&mut Narrowing<'_>>,
    decided: DecidedSolutions,
    lists: ListPlacements,
    hint: CollectionMatchHint<'_>,
    depth: usize,
) -> Solved {
    let sufficient = solution.bindings == Bindings::Sufficient;
    let solved = solve_collection_pair_as_bound(
        mode, definition, pattern, subject, solution, narrowing, decided, lists, hint, depth,
    );
    if sufficient && solved.complete && solved.found.is_empty() {
        Solved::undecided()
    } else {
        solved
    }
}

/// [`solve_collection_pair`] under the bindings of `solution` as they stand.
#[allow(clippy::too_many_arguments)]
fn solve_collection_pair_as_bound(
    mode: MatchMode,
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
    solution: CollectionSolution,
    narrowing: &mut Option<&mut Narrowing<'_>>,
    decided: DecidedSolutions,
    lists: ListPlacements,
    hint: CollectionMatchHint<'_>,
    depth: usize,
) -> Solved {
    let pattern = substitute(pattern, solution.matched.substitution());
    let subject = substitute(subject, solution.matched.substitution());
    if lists == ListPlacements::Scanned && narrowing.is_none() && is_list_scan(&pattern, &subject) {
        // The frame split decides some such pairs (a refutation by an end item the matcher
        // reads), and where it decides it is exact; the scan decides the rest it can.
        if matches!(
            (pattern.kind(), subject.kind()),
            (TermKind::List { .. }, TermKind::List { .. })
        ) && let Some(found) = solve_list_pair(
            mode,
            definition,
            &pattern,
            &subject,
            solution.clone(),
            narrowing,
            depth,
        ) {
            return Solved::complete(found);
        }
        return scan_list_pair(mode, definition, &pattern, &subject, solution, depth);
    }
    match (pattern.kind(), subject.kind()) {
        (TermKind::Map { .. }, TermKind::Map { .. }) => solve_map_pair(
            mode, definition, &pattern, &subject, solution, narrowing, decided, hint, depth,
        ),
        (TermKind::Set { .. }, TermKind::Set { .. }) => solve_set_pair(
            mode, definition, &pattern, &subject, solution, narrowing, hint, depth,
        ),
        (TermKind::Application { .. }, TermKind::Set { .. }) if set_parts(&pattern).is_some() => {
            solve_set_pair(
                mode, definition, &pattern, &subject, solution, narrowing, hint, depth,
            )
        }
        (TermKind::List { .. }, TermKind::List { .. }) => Solved::from_complete(solve_list_pair(
            mode, definition, &pattern, &subject, solution, narrowing, depth,
        )),
        (
            TermKind::Map { .. } | TermKind::Set { .. } | TermKind::List { .. },
            TermKind::Variable(_),
        ) if narrowing.is_some() => {
            match solve_term_pair(
                mode, definition, solution, &pattern, &subject, narrowing, depth,
            ) {
                PairSolution::Solved(solutions) => Solved::complete(solutions),
                PairSolution::NoSolution => Solved::complete(Vec::new()),
                PairSolution::Indeterminate => Solved::undecided(),
            }
        }
        _ => Solved::undecided(),
    }
}

/// Solve one term pair from `solution`. Where `solution` rests on a binding that only suffices
/// ([`Bindings::Sufficient`]), a failure refutes only those bindings: another assignment that
/// makes the earlier pairs hold may make this one hold too, so the pair is undecided.
fn solve_term_pair(
    mode: MatchMode,
    definition: &BackendDefinition,
    solution: CollectionSolution,
    pattern: &Term,
    subject: &Term,
    narrowing: &mut Option<&mut Narrowing<'_>>,
    depth: usize,
) -> PairSolution {
    let sufficient = solution.bindings == Bindings::Sufficient;
    match solve_term_pair_as_bound(
        mode, definition, solution, pattern, subject, narrowing, depth,
    ) {
        PairSolution::NoSolution if sufficient => PairSolution::Indeterminate,
        solved => solved,
    }
}

/// [`solve_term_pair`] under the bindings of `solution` as they stand.
fn solve_term_pair_as_bound(
    mode: MatchMode,
    definition: &BackendDefinition,
    mut solution: CollectionSolution,
    pattern: &Term,
    subject: &Term,
    narrowing: &mut Option<&mut Narrowing<'_>>,
    depth: usize,
) -> PairSolution {
    let pattern = substitute(pattern, solution.matched.substitution());
    let subject = substitute(subject, solution.matched.substitution());
    let instances = instances_beside(narrowing);
    let (matched, bindings, unforced) =
        match_collection_part(mode, definition, &pattern, &subject, instances);
    match matched {
        MatchResult::Success(found) => {
            solution.matched.bind(&found);
            solution.take_reading(bindings, unforced);
            PairSolution::Solved(vec![solution])
        }
        MatchResult::Failed(_) => PairSolution::NoSolution,
        // Undecided is no refutation: the placement stays possible, so the problem is undecided,
        // unless one instance of the pattern matches.
        MatchResult::Undecided(_) if instances == Instances::Withheld => {
            solve_term_pair_by_instance(mode, definition, solution, &pattern, &subject)
        }
        MatchResult::Undecided(_) => PairSolution::Indeterminate,
        MatchResult::Indeterminate {
            substitution,
            remainder,
        } if narrowing.is_some() => {
            let unnarrowed = solution.clone();
            match narrow_term_pair(
                mode,
                definition,
                solution,
                &substitution,
                remainder,
                narrowing,
                depth,
            ) {
                PairSolution::Indeterminate => {
                    solve_term_pair_by_instance(mode, definition, unnarrowed, &pattern, &subject)
                }
                exact => exact,
            }
        }
        MatchResult::Indeterminate { .. } => PairSolution::Indeterminate,
    }
}

/// Whether the collection solver's matcher takes a match by one instance at a non-free head
/// first ([`Instances`]). With narrowing, a pair the matcher leaves open is narrowed: its
/// unresolved pairs are kept as conditions or unified, an answer equivalent to the pair, which
/// decomposes no application and so needs no injectivity. An instance only gives bindings that
/// suffice, a weaker answer, so it is withheld there and taken only where narrowing finds no
/// exact answer ([`solve_term_pair_by_instance`]). Without narrowing an open pair has no exact
/// answer, and the instance is taken at once.
fn instances_beside(narrowing: &Option<&mut Narrowing<'_>>) -> Instances {
    if narrowing.is_some() {
        Instances::Withheld
    } else {
        Instances::Taken
    }
}

/// Solve a pair that has no exact answer by one instance of the pattern at a non-free head
/// ([`Instances::Taken`]): its bindings suffice, the solution is `Sufficient` and names the
/// instance ([`CollectionSolution::instance`]). Where no instance matches, the pair
/// stays undecided. `pattern` and `subject` are under the bindings of `solution`.
fn solve_term_pair_by_instance(
    mode: MatchMode,
    definition: &BackendDefinition,
    mut solution: CollectionSolution,
    pattern: &Term,
    subject: &Term,
) -> PairSolution {
    match match_collection_part(mode, definition, pattern, subject, Instances::Taken) {
        (MatchResult::Success(found), bindings, unforced) => {
            solution.matched.bind(&found);
            solution.take_reading(bindings, unforced);
            PairSolution::Solved(vec![solution])
        }
        // The instance run repeats the run that left the pair open before it tries an instance,
        // so nothing else it returns decides the pair.
        _ => PairSolution::Indeterminate,
    }
}

/// Narrow a pair the matcher left open, from `solution` with the matcher's partial
/// `substitution`: the unresolved collection pairs are solved in turn, and the other unresolved
/// pairs unified, each solution keeping what the unifier cannot decompose as a condition.
fn narrow_term_pair(
    mode: MatchMode,
    definition: &BackendDefinition,
    mut solution: CollectionSolution,
    substitution: &Substitution,
    remainder: Vec<(Term, Term)>,
    narrowing: &mut Option<&mut Narrowing<'_>>,
    depth: usize,
) -> PairSolution {
    solution.matched.bind(substitution);
    let remainder = if mode == MatchMode::Rewrite {
        match recover_rewrite_candidate(definition, &mut solution.matched, remainder) {
            Ok(recovered) => recovered,
            Err(decided) => return decided,
        }
    } else {
        remainder
    };
    if remainder.is_empty() {
        return PairSolution::Solved(vec![solution]);
    }
    let (collection_pairs, remainder): (Vec<_>, Vec<_>) = remainder
        .into_iter()
        .partition(|(pattern, subject)| is_collection_term(pattern) && is_collection_term(subject));
    let mut solutions = if collection_pairs.is_empty() {
        vec![solution]
    } else {
        if depth >= MAX_NESTED_COLLECTION_DEPTH {
            return PairSolution::Indeterminate;
        }
        let Some(solutions) = solve_collection_pairs_from_solution(
            mode,
            definition,
            solution,
            &collection_pairs,
            narrowing,
            DecidedSolutions::Discard,
            ListPlacements::Framed,
            CollectionMatchHint::default(),
            depth + 1,
        )
        .into_complete() else {
            return PairSolution::Indeterminate;
        };
        solutions
    };
    if remainder.is_empty() {
        return if solutions.is_empty() {
            PairSolution::NoSolution
        } else {
            PairSolution::Solved(solutions)
        };
    }

    let mut unified_solutions = Vec::new();
    for solution in solutions.drain(..) {
        match unify_from(definition, solution.matched.clone(), remainder.clone()) {
            MatchUnification::Unified(matched) => {
                unified_solutions.push(CollectionSolution {
                    matched,
                    fresh: solution.fresh,
                    bindings: solution.bindings,
                    instance: solution.instance,
                    overloaded: solution.overloaded,
                });
            }
            MatchUnification::Bottom(_) => {}
            MatchUnification::Unsupported { .. } => return PairSolution::Indeterminate,
        }
    }
    if unified_solutions.is_empty() {
        PairSolution::NoSolution
    } else {
        PairSolution::Solved(unified_solutions)
    }
}

/// Match a pattern part of a collection problem against a subject part, under the bindings
/// found so far, which the caller substituted into both. Such a binding may bring a subject
/// variable into the pattern; in `Evaluate` mode, where one-way matching leaves a variable on
/// both sides undecided ([`UndecidedReason::SharedVariables`]), the pair is matched with the
/// pattern's occurrences renamed apart ([`match_sharing_subject_variables`]). The answer then
/// depends on the pair's terms, not on which names they share.
///
/// Where `instances` allows it, a pair of applications of one non-free symbol may match by one
/// instance, its bindings `Sufficient`, with the instance ([`CollectionSolution::instance`]);
/// a decomposition of an overloaded production goes with a success too
/// ([`CollectionSolution::overloaded`]).
pub(super) fn match_collection_part(
    mode: MatchMode,
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
    instances: Instances,
) -> (MatchResult, Bindings, Unforced) {
    match match_terms_with_context_reporting_bindings(
        mode,
        definition.sort_graph(),
        Some(definition),
        pattern,
        subject,
        // A collection element is never the root an equation is tried on.
        false,
        instances,
    ) {
        (MatchResult::Undecided(UndecidedReason::SharedVariables(shared)), _, _)
            if mode == MatchMode::Evaluate =>
        {
            match_sharing_subject_variables(definition, pattern, subject, &shared, instances)
        }
        outcome => outcome,
    }
}

/// Match `pattern` against `subject` in `Evaluate` mode where both mention the variables in
/// `shared`.
///
/// Such a variable is the subject's: an earlier pair of the problem bound a pattern variable to a
/// subject term that mentions it, or bound the subject variable itself, and substituting that
/// binding brought it into `pattern`. It is one variable on both sides, which matching does not
/// bind, so the pair is matched with each of its occurrences in `pattern` renamed apart, and the
/// result is read back. Where the renamed variable is bound to the shared variable itself, the
/// occurrences agree. Where it is bound to another term `t`, the pair holds exactly where the
/// shared variable equals `t`, which is kept as a binding of the subject variable, the reading
/// the match of an equation's left-hand side gives such a binding
/// (`simplify::Instance::Conditional`). A failed match refutes the pair: the renamed pattern
/// ranges over every value of the shared variables, the subject's among them.
fn match_sharing_subject_variables(
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
    shared: &BTreeSet<Variable>,
    instances: Instances,
) -> (MatchResult, Bindings, Unforced) {
    let undecided = || {
        (
            MatchResult::Indeterminate {
                substitution: Substitution::new(),
                remainder: vec![(pattern.clone(), subject.clone())],
            },
            Bindings::Forced,
            Unforced::default(),
        )
    };
    let taken = |name: &str| {
        [pattern, subject].iter().any(|side| {
            side.attributes()
                .variables
                .iter()
                .any(|variable| &*variable.name == name)
        })
    };
    let renamed = shared
        .iter()
        .map(|variable| {
            let name = (0..)
                .map(|index| format!("{}'Shared{index}", variable.name))
                .find(|name| !taken(name))
                .expect("some name is free");
            let mut apart = variable.clone();
            apart.name = name.into();
            (variable.clone(), apart)
        })
        .collect::<Vec<_>>();
    let renaming = renamed
        .iter()
        .map(|(variable, apart)| (variable.clone(), Term::variable(apart.clone())))
        .collect::<Substitution>();
    let (matched, bindings, mut unforced) = match_terms_with_context_reporting_bindings(
        MatchMode::Evaluate,
        definition.sort_graph(),
        Some(definition),
        &substitute(pattern, &renaming),
        subject,
        // A collection element is never the root an equation is tried on.
        false,
        instances,
    );
    let mut found = match matched {
        MatchResult::Success(found) => found,
        MatchResult::Failed(reason) => {
            return (
                MatchResult::Failed(reason),
                Bindings::Forced,
                Unforced::default(),
            );
        }
        MatchResult::Undecided(reason) => {
            return (
                MatchResult::Undecided(reason),
                Bindings::Forced,
                Unforced::default(),
            );
        }
        MatchResult::Indeterminate { .. } => return undecided(),
    };
    for (variable, apart) in renamed {
        let Some(value) = found.remove(&apart) else {
            return undecided();
        };
        // An open variable renamed apart is the shared one under its own name.
        if let Some(instance) = &mut unforced.instance
            && instance.open.remove(&apart)
        {
            instance.open.insert(variable.clone());
        }
        if let Some(overloaded) = &mut unforced.overloaded
            && overloaded.open.remove(&apart)
        {
            overloaded.open.insert(variable.clone());
        }
        if value.attributes().variables.contains(&variable) {
            if value != Term::variable(variable) {
                return undecided();
            }
        } else {
            found.insert(variable, value);
        }
    }
    (MatchResult::Success(found), bindings, unforced)
}

/// Re-run each residual AC-candidate pair in rewrite mode before symbolic unification.
///
/// Collection solving isolates candidate entries after the whole collection match has deferred.
/// At that point a residual pair can be decidable even though the collection pair was not.  In
/// particular, normalized rewrite-rigid heads beneath widening injections must fail as a concrete
/// candidate rather than becoming an opaque equality through symbolic unification.
///
/// The pairs still unresolved, or the candidate's decided outcome: `NoSolution` when a pair is
/// refuted, `Indeterminate` when the matcher could not decide one.
fn recover_rewrite_candidate(
    definition: &BackendDefinition,
    matched: &mut MatchSolution,
    remainder: Vec<(Term, Term)>,
) -> Result<Vec<(Term, Term)>, PairSolution> {
    let mut unresolved = Vec::new();
    for (pattern, subject) in remainder {
        let pattern = substitute(&pattern, matched.substitution());
        let subject = substitute(&subject, matched.substitution());
        match match_terms_with_context(
            MatchMode::Rewrite,
            definition.sort_graph(),
            Some(definition),
            &pattern,
            &subject,
            // A collection element is never the root an equation is tried on.
            false,
        ) {
            MatchResult::Success(found) => {
                matched.bind(&found);
            }
            MatchResult::Failed(_) => return Err(PairSolution::NoSolution),
            MatchResult::Undecided(_) => return Err(PairSolution::Indeterminate),
            MatchResult::Indeterminate {
                substitution: found,
                remainder,
            } => {
                matched.bind(&found);
                unresolved.extend(remainder);
            }
        }
    }
    Ok(unresolved)
}

fn solve_list_pair(
    mode: MatchMode,
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
    mut solution: CollectionSolution,
    narrowing: &mut Option<&mut Narrowing<'_>>,
    depth: usize,
) -> Option<Vec<CollectionSolution>> {
    measure::bump(Counter::MatchingCollectionProblems);
    // `pattern` holds the bindings found so far, which may bring the subject's variables into it.
    // As for a term pair, narrowing's exact answer comes first, and one instance of the pattern
    // only where narrowing finds none ([`instances_beside`]).
    let instances = instances_beside(narrowing);
    let (matched, bindings, unforced) =
        match_collection_part(mode, definition, pattern, subject, instances);
    let by_instance = |solution| match solve_term_pair_by_instance(
        mode, definition, solution, pattern, subject,
    ) {
        PairSolution::Solved(solutions) => Some(solutions),
        PairSolution::NoSolution | PairSolution::Indeterminate => None,
    };
    let unnarrowed = match matched {
        MatchResult::Success(found) => {
            solution.matched.bind(&found);
            solution.take_reading(bindings, unforced);
            return Some(vec![solution]);
        }
        MatchResult::Failed(_) => return Some(Vec::new()),
        MatchResult::Undecided(_) if instances == Instances::Withheld => {
            return by_instance(solution);
        }
        MatchResult::Undecided(_) => return None,
        MatchResult::Indeterminate { .. } if narrowing.is_none() => return None,
        MatchResult::Indeterminate {
            substitution,
            remainder: _,
        } => {
            let unnarrowed = solution.clone();
            solution.matched.bind(&substitution);
            unnarrowed
        }
    };
    match solve_list_pair_frames(
        mode, definition, pattern, subject, solution, narrowing, depth,
    ) {
        None => by_instance(unnarrowed),
        exact => exact,
    }
}

/// Narrow a list pair the matcher left open by its frames, from `solution`, which holds the
/// matcher's partial bindings.
fn solve_list_pair_frames(
    mode: MatchMode,
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
    solution: CollectionSolution,
    narrowing: &mut Option<&mut Narrowing<'_>>,
    depth: usize,
) -> Option<Vec<CollectionSolution>> {
    let pattern = substitute(pattern, solution.matched.substitution());
    let subject = substitute(subject, solution.matched.substitution());
    let (
        TermKind::List {
            definition: pattern_definition,
            heads: pattern_heads,
            rest: pattern_rest,
        },
        TermKind::List {
            definition: subject_definition,
            heads: subject_heads,
            rest: subject_rest,
        },
    ) = (pattern.kind(), subject.kind())
    else {
        return None;
    };
    if pattern_definition != subject_definition {
        return Some(Vec::new());
    }

    match (pattern_rest, subject_rest) {
        (None, Some((subject_middle, subject_tails))) => solve_single_list_frame(
            mode,
            definition,
            pattern_definition,
            solution,
            pattern_heads,
            subject_heads,
            subject_middle,
            subject_tails,
            true,
            narrowing,
            depth,
        ),
        (Some((pattern_middle, pattern_tails)), None) => solve_single_list_frame(
            mode,
            definition,
            pattern_definition,
            solution,
            subject_heads,
            pattern_heads,
            pattern_middle,
            pattern_tails,
            false,
            narrowing,
            depth,
        ),
        (Some((pattern_middle, pattern_tails)), Some((subject_middle, subject_tails))) => {
            solve_two_list_frames(
                mode,
                definition,
                pattern_definition,
                solution,
                pattern_heads,
                pattern_middle,
                pattern_tails,
                subject_heads,
                subject_middle,
                subject_tails,
                narrowing,
                depth,
            )
        }
        (None, None) => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn solve_single_list_frame(
    mode: MatchMode,
    backend: &BackendDefinition,
    definition: &Arc<ListDefinition>,
    solution: CollectionSolution,
    closed: &Items<Term>,
    framed_heads: &Items<Term>,
    frame: &Term,
    framed_tails: &Items<Term>,
    frame_on_subject: bool,
    narrowing: &mut Option<&mut Narrowing<'_>>,
    depth: usize,
) -> Option<Vec<CollectionSolution>> {
    if !matches!(frame.kind(), TermKind::Variable(_)) {
        return None;
    }
    let Some(frame_end) = closed.len().checked_sub(framed_tails.len()) else {
        return Some(Vec::new());
    };
    if framed_heads.len() > frame_end {
        return Some(Vec::new());
    }

    let heads_end = framed_heads.len();
    // The closed side's items between the framed side's heads and tails, cut from its tree.
    let framed = Term::list_of_items(
        definition.clone(),
        closed
            .split_at(heads_end)
            .1
            .split_at(frame_end - heads_end)
            .0,
        None,
    );
    let mut pairs = Vec::with_capacity(heads_end + framed_tails.len() + 1);
    let closed_ends = closed
        .range(..heads_end)
        .zip(framed_heads.iter())
        .chain(closed.range(frame_end..).zip(framed_tails.iter()));
    if frame_on_subject {
        pairs.extend(closed_ends.map(|(known, other)| (known.clone(), other.clone())));
        pairs.push((framed, frame.clone()));
    } else {
        pairs.extend(closed_ends.map(|(known, other)| (other.clone(), known.clone())));
        pairs.push((frame.clone(), framed));
    }
    solve_ordered_term_pairs(mode, backend, solution, pairs, narrowing, depth)
}

#[allow(clippy::too_many_arguments)]
fn solve_two_list_frames(
    mode: MatchMode,
    backend: &BackendDefinition,
    definition: &Arc<ListDefinition>,
    solution: CollectionSolution,
    pattern_heads: &Items<Term>,
    pattern_middle: &Term,
    pattern_tails: &Items<Term>,
    subject_heads: &Items<Term>,
    subject_middle: &Term,
    subject_tails: &Items<Term>,
    narrowing: &mut Option<&mut Narrowing<'_>>,
    depth: usize,
) -> Option<Vec<CollectionSolution>> {
    if !matches!(pattern_middle.kind(), TermKind::Variable(_))
        || !matches!(subject_middle.kind(), TermKind::Variable(_))
    {
        return None;
    }
    let (mut pairs, head_remainder) = pair_prefix(pattern_heads, subject_heads);
    let (tail_pairs, tail_remainder) = pair_suffix(pattern_tails, subject_tails);
    pairs.extend(tail_pairs);
    let none = Items::new;
    let (pattern_extra_heads, subject_extra_heads) = match head_remainder {
        Some(PairRemainder::Left(terms)) => (terms, none()),
        Some(PairRemainder::Right(terms)) => (none(), terms),
        None => (none(), none()),
    };
    let (pattern_extra_tails, subject_extra_tails) = match tail_remainder {
        Some(PairRemainder::Left(terms)) => (terms, none()),
        Some(PairRemainder::Right(terms)) => (none(), terms),
        None => (none(), none()),
    };
    let pattern_has_extra = !pattern_extra_heads.is_empty() || !pattern_extra_tails.is_empty();
    let subject_has_extra = !subject_extra_heads.is_empty() || !subject_extra_tails.is_empty();
    if pattern_has_extra && subject_has_extra {
        return None;
    }
    let middle_pair = if pattern_has_extra {
        (
            Term::list_of_items(
                definition.clone(),
                pattern_extra_heads,
                Some((pattern_middle.clone(), pattern_extra_tails)),
            ),
            subject_middle.clone(),
        )
    } else if subject_has_extra {
        (
            pattern_middle.clone(),
            Term::list_of_items(
                definition.clone(),
                subject_extra_heads,
                Some((subject_middle.clone(), subject_extra_tails)),
            ),
        )
    } else {
        (pattern_middle.clone(), subject_middle.clone())
    };
    pairs.push(middle_pair);
    solve_ordered_term_pairs(mode, backend, solution, pairs, narrowing, depth)
}

fn solve_ordered_term_pairs(
    mode: MatchMode,
    definition: &BackendDefinition,
    solution: CollectionSolution,
    pairs: Vec<(Term, Term)>,
    narrowing: &mut Option<&mut Narrowing<'_>>,
    depth: usize,
) -> Option<Vec<CollectionSolution>> {
    let mut solutions = vec![solution];
    for (pattern, subject) in pairs {
        let mut next = Vec::new();
        for solution in solutions {
            match solve_term_pair(
                mode, definition, solution, &pattern, &subject, narrowing, depth,
            ) {
                PairSolution::Solved(found) => next.extend(found),
                PairSolution::NoSolution => {}
                PairSolution::Indeterminate => return None,
            }
        }
        solutions = next;
    }
    Some(solutions)
}

#[allow(clippy::too_many_arguments)]
fn solve_map_pair(
    mode: MatchMode,
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
    solution: CollectionSolution,
    narrowing: &mut Option<&mut Narrowing<'_>>,
    decided: DecidedSolutions,
    hint: CollectionMatchHint<'_>,
    depth: usize,
) -> Solved {
    let (
        TermKind::Map {
            definition: pattern_definition,
            entries: pattern_entries,
            rest: pattern_rest,
        },
        TermKind::Map {
            definition: subject_definition,
            entries: subject_entries,
            rest: subject_rest,
        },
    ) = (pattern.kind(), subject.kind())
    else {
        unreachable!()
    };
    if pattern_definition != subject_definition {
        return Solved::complete(Vec::new());
    }
    if [(pattern, pattern_entries), (subject, subject_entries)]
        .into_iter()
        .any(|(map, entries)| !binds_each_key_once(map) && repeats_a_key(entries))
    {
        return Solved::undecided();
    }
    let (pattern_rest, subject_rest) = cancel_common_opaque_chunks(
        pattern_rest.clone(),
        subject_rest.clone(),
        &pattern_definition.symbols.concat,
    );

    let CommonKeys {
        values,
        pattern_only,
        subject_only,
    } = split_common_keys(pattern_entries, subject_entries);
    let mut solutions = vec![solution];
    // An undecided value of a common key leaves that solution undecided, not the others.
    let mut indeterminate = false;
    for (pattern_value, subject_value) in values {
        let mut next = Vec::new();
        for solution in solutions {
            match solve_term_pair(
                mode,
                definition,
                solution,
                &pattern_value,
                &subject_value,
                narrowing,
                depth,
            ) {
                PairSolution::Solved(found) => next.extend(found),
                PairSolution::NoSolution => {}
                PairSolution::Indeterminate if decided == DecidedSolutions::Discard => {
                    return Solved::undecided();
                }
                PairSolution::Indeterminate => indeterminate = true,
            }
        }
        solutions = next;
    }

    let first_only = hint.first_only
        && narrowing.is_none()
        && subject_rest.is_none()
        && subject.attributes().variables.is_empty()
        && subject.ceil_free()
        && pattern_only.len() == 1
        && pattern_rest.is_some();
    let unread_rest = narrowing.is_none()
        && subject_rest.is_none()
        && subject.ceil_free()
        && pattern_rest.as_ref().is_some_and(|rest| {
            matches!(rest.kind(), TermKind::Variable(v)
                if v.sort == pattern.sort()
                    && hint.unread_frames.is_some_and(|frames| frames.contains(v)))
        });
    measure::bump(Counter::MatchingCollectionProblems);
    let problem = MapCollectionProblem {
        mode,
        backend: definition,
        definition: pattern_definition.clone(),
        entries: pattern_only,
        rest: pattern_rest,
        subject_rest,
        first_only,
        unread_rest,
        depth,
    };
    let remaining = subject_only;
    let mut found = Vec::new();
    for solution in solutions {
        problem.search(
            0,
            remaining.clone(),
            Vec::new(),
            solution,
            narrowing,
            &mut found,
            &mut indeterminate,
        );
    }
    Solved {
        found,
        complete: !indeterminate,
        bounded: false,
    }
}

struct MapCollectionProblem<'a> {
    mode: MatchMode,
    backend: &'a BackendDefinition,
    definition: Arc<MapDefinition>,
    entries: Vec<(Term, Term)>,
    rest: Option<Term>,
    subject_rest: Option<Term>,
    first_only: bool,
    unread_rest: bool,
    depth: usize,
}

impl MapCollectionProblem<'_> {
    #[allow(clippy::too_many_arguments)]
    fn search(
        &self,
        index: usize,
        remaining: Items<(Term, Term)>,
        frame_entries: Vec<(Term, Term)>,
        solution: CollectionSolution,
        narrowing: &mut Option<&mut Narrowing<'_>>,
        solutions: &mut Vec<CollectionSolution>,
        indeterminate: &mut bool,
    ) {
        if crate::stop::check_cancelled() {
            *indeterminate = true;
            return;
        }
        if index == self.entries.len() {
            self.finish(
                remaining,
                frame_entries,
                solution,
                narrowing,
                solutions,
                indeterminate,
            );
            return;
        }

        let (key, value) = &self.entries[index];
        // Backtracking assignment of pattern entry `index` to each unassigned subject entry; each
        // level consumes one subject entry, so the depth is at most the number of pattern entries.
        // Invariant: `solution` matches every assigned pair; `remaining` holds the unassigned ones.
        // A candidate's unassigned entries are `remaining` without it, one removal by path copy.
        for (subject_index, (subject_key, subject_value)) in remaining.iter().enumerate() {
            if crate::stop::check_cancelled() {
                *indeterminate = true;
                return;
            }
            let key_solutions = match solve_term_pair(
                self.mode,
                self.backend,
                solution.clone(),
                key,
                subject_key,
                narrowing,
                self.depth,
            ) {
                PairSolution::Solved(solutions) => solutions,
                PairSolution::NoSolution => continue,
                PairSolution::Indeterminate => {
                    *indeterminate = true;
                    continue;
                }
            };
            for key_solution in key_solutions {
                let value_solutions = match solve_term_pair(
                    self.mode,
                    self.backend,
                    key_solution,
                    value,
                    subject_value,
                    narrowing,
                    self.depth,
                ) {
                    PairSolution::Solved(solutions) => solutions,
                    PairSolution::NoSolution => continue,
                    PairSolution::Indeterminate => {
                        *indeterminate = true;
                        continue;
                    }
                };
                for solution in value_solutions {
                    let next_remaining = if self.unread_rest && index + 1 == self.entries.len() {
                        Items::new()
                    } else {
                        remaining.remove_at(subject_index).0
                    };
                    self.search(
                        index + 1,
                        next_remaining,
                        frame_entries.clone(),
                        solution,
                        narrowing,
                        solutions,
                        indeterminate,
                    );
                    if self.first_only
                        && !*indeterminate
                        && solutions.last().is_some_and(|s| {
                            s.bindings == Bindings::Forced && s.matched.conditions().is_empty()
                        })
                    {
                        return;
                    }
                }
            }
        }

        if narrowing.is_some()
            && matches!(
                self.subject_rest.as_ref().map(Term::kind),
                Some(TermKind::Variable(_))
            )
        {
            let mut frame_entries = frame_entries;
            frame_entries.push((key.clone(), value.clone()));
            self.search(
                index + 1,
                remaining,
                frame_entries,
                solution,
                narrowing,
                solutions,
                indeterminate,
            );
        } else if self.subject_rest.is_some() {
            *indeterminate = true;
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn finish(
        &self,
        remaining: Items<(Term, Term)>,
        frame_entries: Vec<(Term, Term)>,
        solution: CollectionSolution,
        narrowing: &mut Option<&mut Narrowing<'_>>,
        solutions: &mut Vec<CollectionSolution>,
        indeterminate: &mut bool,
    ) {
        if frame_entries.is_empty() {
            if self.unread_rest {
                solutions.push(solution);
                return;
            }
            if let Some(rest) = &self.rest {
                let subject = Term::map_of_items(
                    self.definition.clone(),
                    remaining,
                    self.subject_rest.clone(),
                );
                match solve_term_pair(
                    self.mode,
                    self.backend,
                    solution,
                    rest,
                    &subject,
                    narrowing,
                    self.depth,
                ) {
                    PairSolution::Solved(found) => solutions.extend(found),
                    PairSolution::NoSolution => {}
                    PairSolution::Indeterminate => *indeterminate = true,
                }
                return;
            }
            match &self.subject_rest {
                None if remaining.is_empty() => solutions.push(solution),
                Some(subject_rest) if narrowing.is_some() => {
                    if let TermKind::Variable(variable) = subject_rest.kind() {
                        if !remaining.is_empty() {
                            return;
                        }
                        let empty = Term::map(self.definition.clone(), Vec::new(), None);
                        match solve_term_pair(
                            self.mode,
                            self.backend,
                            solution,
                            subject_rest,
                            &empty,
                            narrowing,
                            self.depth,
                        ) {
                            PairSolution::Solved(found) => solutions.extend(found),
                            PairSolution::NoSolution => {}
                            PairSolution::Indeterminate => *indeterminate = true,
                        }
                        debug_assert_eq!(variable.sort, empty.sort());
                    } else {
                        *indeterminate = true;
                    }
                }
                Some(_) => *indeterminate = true,
                None => {}
            }
            return;
        }

        let Some(subject_rest) = &self.subject_rest else {
            return;
        };
        let TermKind::Variable(frame) = subject_rest.kind() else {
            *indeterminate = true;
            return;
        };
        if self.rest.is_none() {
            if remaining.is_empty() {
                let value = Term::map(
                    self.definition.clone(),
                    frame_entries
                        .into_iter()
                        .map(|(key, value)| {
                            (
                                substitute(&key, solution.matched.substitution()),
                                substitute(&value, solution.matched.substitution()),
                            )
                        })
                        .collect(),
                    None,
                );
                match solve_term_pair(
                    self.mode,
                    self.backend,
                    solution,
                    subject_rest,
                    &value,
                    narrowing,
                    self.depth,
                ) {
                    PairSolution::Solved(found) => solutions.extend(found),
                    PairSolution::NoSolution => {}
                    PairSolution::Indeterminate => *indeterminate = true,
                }
            }
            return;
        }
        let fresh = {
            let Some(narrowing) = narrowing.as_deref_mut() else {
                *indeterminate = true;
                return;
            };
            (narrowing.fresh_frame)(&frame.sort)
        };
        let fresh_term = Term::variable(fresh.clone());
        let assigned = Term::map(
            self.definition.clone(),
            frame_entries
                .into_iter()
                .map(|(key, value)| {
                    (
                        substitute(&key, solution.matched.substitution()),
                        substitute(&value, solution.matched.substitution()),
                    )
                })
                .collect(),
            Some(fresh_term.clone()),
        );
        let assigned_solutions = match solve_term_pair(
            self.mode,
            self.backend,
            solution,
            subject_rest,
            &assigned,
            narrowing,
            self.depth,
        ) {
            PairSolution::Solved(solutions) => solutions,
            PairSolution::NoSolution => return,
            PairSolution::Indeterminate => {
                *indeterminate = true;
                return;
            }
        };
        let remainder = Term::map_of_items(self.definition.clone(), remaining, Some(fresh_term));
        for mut solution in assigned_solutions {
            solution.fresh.insert(fresh.clone());
            match solve_term_pair(
                self.mode,
                self.backend,
                solution,
                self.rest.as_ref().expect("pattern frame checked above"),
                &remainder,
                narrowing,
                self.depth,
            ) {
                PairSolution::Solved(found) => solutions.extend(found),
                PairSolution::NoSolution => {}
                PairSolution::Indeterminate => *indeterminate = true,
            }
        }
    }
}

/// A collection term: an internal collection, or an opaque concatenation of collection
/// symbols, which `Term::set` and its siblings leave as the bare application when it carries no
/// element.
pub(crate) fn is_collection_term(term: &Term) -> bool {
    match term.kind() {
        TermKind::Map { .. } | TermKind::List { .. } | TermKind::Set { .. } => true,
        TermKind::Application { symbol, .. } => {
            symbol
                .attributes
                .collection
                .as_ref()
                .is_some_and(|collection| match collection {
                    crate::term::CollectionMetadata::Map(definition) => {
                        definition.symbols.concat == symbol.name
                    }
                    crate::term::CollectionMetadata::List(definition) => {
                        definition.symbols.concat == symbol.name
                    }
                    crate::term::CollectionMetadata::Set(definition) => {
                        definition.symbols.concat == symbol.name
                    }
                })
        }
        _ => false,
    }
}

/// The parts of a Set term: an internal set, or an opaque concatenation viewed as a set with no
/// element and that concatenation as its rest. The elements are the set's tree, shared, not
/// copied.
fn set_parts(term: &Term) -> Option<(Arc<crate::term::SetDefinition>, Items<Term>, Option<Term>)> {
    match term.kind() {
        TermKind::Set {
            definition,
            elements,
            rest,
        } => Some((definition.clone(), elements.clone(), rest.clone())),
        TermKind::Application { symbol, .. } => match &symbol.attributes.collection {
            Some(crate::term::CollectionMetadata::Set(definition))
                if definition.symbols.concat == symbol.name =>
            {
                Some((
                    definition.clone(),
                    Items::from_vec(Vec::new()),
                    Some(term.clone()),
                ))
            }
            _ => None,
        },
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn solve_set_pair(
    mode: MatchMode,
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
    solution: CollectionSolution,
    narrowing: &mut Option<&mut Narrowing<'_>>,
    hint: CollectionMatchHint<'_>,
    depth: usize,
) -> Solved {
    let (
        Some((pattern_definition, pattern_elements, pattern_rest)),
        Some((subject_definition, subject_elements, subject_rest)),
    ) = (set_parts(pattern), set_parts(subject))
    else {
        unreachable!()
    };
    if pattern_definition != subject_definition {
        return Solved::complete(Vec::new());
    }
    let (original_pattern_rest, original_subject_rest) =
        (pattern_rest.clone(), subject_rest.clone());
    let (pattern_rest, subject_rest) = cancel_common_opaque_chunks(
        pattern_rest,
        subject_rest,
        &pattern_definition.symbols.concat,
    );
    // A set that holds an element twice is `\bottom` (set concatenation is nilpotent,
    // `Term::set`); as for a map with a repeated key, no solution is claimed for it. The
    // elements are in the set's order, so a repeat is a pair of neighbours, which the summary
    // of each side's tree records.
    if pattern_elements.summary().collision || subject_elements.summary().collision {
        return Solved::undecided();
    }
    // The search below reads each side's elements as distinct, none of them in its rest: the
    // common elements and opaque chunks cancel, the pattern's elements take distinct subject
    // elements, and its rest the subject's elements left. At a Set sort other than the
    // library's that is the reading `hook-carries` (`super::elements_read_distinct`), which is
    // asked only where an instance of a side, as it was given, may hold an element twice. Where
    // neither side's instances may (a subject that may hold none twice, a pattern with no rest
    // and pairwise apart elements), a pattern element held by no subject element refutes the
    // pair in every reading, and is asked first ([`element_held_by_no_subject_element`]); each
    // pair is tried under the bindings so far, without narrowing, which could bind the subject.
    let concat = &pattern_definition.symbols.concat;
    let subject_may_repeat =
        set_items_may_repeat(&subject_elements, original_subject_rest.as_ref(), concat);
    if subject_may_repeat
        || set_items_may_repeat(&pattern_elements, original_pattern_rest.as_ref(), concat)
    {
        if !subject_may_repeat
            && original_subject_rest.is_none()
            && narrowing.is_none()
            && original_pattern_rest.is_none()
            && pattern_definition.set_kind.repeat_open_point().is_some()
            && set_elements_pairwise_apart(pattern_elements.iter(), definition.sort_graph())
            && element_held_by_no_subject_element(
                pattern_elements.iter(),
                &subject_elements,
                |element, candidate| {
                    matches!(
                        solve_term_pair(
                            mode,
                            definition,
                            solution.clone(),
                            element,
                            candidate,
                            &mut None,
                            depth,
                        ),
                        PairSolution::NoSolution
                    )
                },
            )
            .is_some()
        {
            return Solved::complete(Vec::new());
        }
        if !super::elements_read_distinct(&pattern_definition) {
            return Solved::undecided();
        }
    }
    // The elements both sides hold syntactically cancel: each pattern element is sought in the
    // subject's tree, and the subject's other elements are that tree with the found ones
    // removed, `O(k log n)` nodes built for `k` pattern elements.
    let found = find_common_elements(&pattern_elements, &subject_elements);
    let subject_elements = found.subject_only(&subject_elements);
    let first_only = hint.first_only
        && narrowing.is_none()
        && subject_rest.is_none()
        && subject.attributes().variables.is_empty()
        && subject.ceil_free()
        && found.pattern_only.len() == 1
        && pattern_rest.is_some();
    let unread_rest = narrowing.is_none()
        && subject_rest.is_none()
        && subject.ceil_free()
        && pattern_rest.as_ref().is_some_and(|rest| {
            matches!(rest.kind(), TermKind::Variable(v)
                if v.sort == pattern.sort()
                    && hint.unread_frames.is_some_and(|frames| frames.contains(v)))
        });
    measure::bump(Counter::MatchingCollectionProblems);
    let problem = SetCollectionProblem {
        mode,
        backend: definition,
        definition: pattern_definition.clone(),
        elements: found.pattern_only,
        rest: pattern_rest,
        subject_rest,
        first_only,
        unread_rest,
        depth,
    };
    let mut found = Vec::new();
    let mut indeterminate = false;
    problem.search(
        0,
        subject_elements,
        Vec::new(),
        solution,
        narrowing,
        &mut found,
        &mut indeterminate,
    );
    Solved {
        found,
        complete: !indeterminate,
        bounded: false,
    }
}

struct SetCollectionProblem<'a> {
    mode: MatchMode,
    backend: &'a BackendDefinition,
    definition: Arc<crate::term::SetDefinition>,
    elements: Vec<Term>,
    rest: Option<Term>,
    subject_rest: Option<Term>,
    first_only: bool,
    unread_rest: bool,
    depth: usize,
}

impl SetCollectionProblem<'_> {
    #[allow(clippy::too_many_arguments)]
    fn search(
        &self,
        index: usize,
        remaining: Items<Term>,
        frame_elements: Vec<Term>,
        solution: CollectionSolution,
        narrowing: &mut Option<&mut Narrowing<'_>>,
        solutions: &mut Vec<CollectionSolution>,
        indeterminate: &mut bool,
    ) {
        if crate::stop::check_cancelled() {
            *indeterminate = true;
            return;
        }
        if index == self.elements.len() {
            self.finish(
                remaining,
                frame_elements,
                solution,
                narrowing,
                solutions,
                indeterminate,
            );
            return;
        }

        let element = &self.elements[index];
        // Backtracking assignment of pattern element `index` to each unassigned subject element;
        // each level consumes one subject element, so the depth is at most the pattern size.
        // Invariant: `solution` matches every assigned pair; `remaining` holds the unassigned ones.
        // A candidate's unassigned elements are `remaining` without it, one removal by path copy.
        for (subject_index, candidate) in remaining.iter().enumerate() {
            if crate::stop::check_cancelled() {
                *indeterminate = true;
                return;
            }
            match solve_term_pair(
                self.mode,
                self.backend,
                solution.clone(),
                element,
                candidate,
                narrowing,
                self.depth,
            ) {
                PairSolution::Solved(found) => {
                    for solution in found {
                        let next_remaining = if self.unread_rest && index + 1 == self.elements.len()
                        {
                            Items::new()
                        } else {
                            remaining.remove_at(subject_index).0
                        };
                        self.search(
                            index + 1,
                            next_remaining,
                            frame_elements.clone(),
                            solution,
                            narrowing,
                            solutions,
                            indeterminate,
                        );
                        if self.first_only
                            && !*indeterminate
                            && solutions.last().is_some_and(|s| {
                                s.bindings == Bindings::Forced
                                    && s.matched.conditions().is_empty()
                            })
                        {
                            return;
                        }
                    }
                }
                PairSolution::NoSolution => {}
                PairSolution::Indeterminate => *indeterminate = true,
            }
        }

        if narrowing.is_some()
            && matches!(
                self.subject_rest.as_ref().map(Term::kind),
                Some(TermKind::Variable(_))
            )
        {
            let mut frame_elements = frame_elements;
            frame_elements.push(element.clone());
            self.search(
                index + 1,
                remaining,
                frame_elements,
                solution,
                narrowing,
                solutions,
                indeterminate,
            );
        } else if self.subject_rest.is_some() {
            *indeterminate = true;
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn finish(
        &self,
        remaining: Items<Term>,
        frame_elements: Vec<Term>,
        solution: CollectionSolution,
        narrowing: &mut Option<&mut Narrowing<'_>>,
        solutions: &mut Vec<CollectionSolution>,
        indeterminate: &mut bool,
    ) {
        if frame_elements.is_empty() {
            if self.unread_rest {
                solutions.push(solution);
                return;
            }
            if let Some(rest) = &self.rest {
                let subject = Term::set_of_items(
                    self.definition.clone(),
                    remaining,
                    self.subject_rest.clone(),
                );
                match solve_term_pair(
                    self.mode,
                    self.backend,
                    solution,
                    rest,
                    &subject,
                    narrowing,
                    self.depth,
                ) {
                    PairSolution::Solved(found) => solutions.extend(found),
                    PairSolution::NoSolution => {}
                    PairSolution::Indeterminate => *indeterminate = true,
                }
                return;
            }
            match &self.subject_rest {
                None if remaining.is_empty() => solutions.push(solution),
                Some(subject_rest) if narrowing.is_some() => {
                    if matches!(subject_rest.kind(), TermKind::Variable(_)) {
                        if !remaining.is_empty() {
                            return;
                        }
                        let empty = Term::set(self.definition.clone(), Vec::new(), None);
                        match solve_term_pair(
                            self.mode,
                            self.backend,
                            solution,
                            subject_rest,
                            &empty,
                            narrowing,
                            self.depth,
                        ) {
                            PairSolution::Solved(found) => solutions.extend(found),
                            PairSolution::NoSolution => {}
                            PairSolution::Indeterminate => *indeterminate = true,
                        }
                    } else {
                        *indeterminate = true;
                    }
                }
                Some(_) => *indeterminate = true,
                None => {}
            }
            return;
        }

        let Some(subject_rest) = &self.subject_rest else {
            return;
        };
        let TermKind::Variable(frame) = subject_rest.kind() else {
            *indeterminate = true;
            return;
        };
        if self.rest.is_none() {
            if remaining.is_empty() {
                let value = Term::set(
                    self.definition.clone(),
                    frame_elements
                        .into_iter()
                        .map(|element| substitute(&element, solution.matched.substitution()))
                        .collect(),
                    None,
                );
                match solve_term_pair(
                    self.mode,
                    self.backend,
                    solution,
                    subject_rest,
                    &value,
                    narrowing,
                    self.depth,
                ) {
                    PairSolution::Solved(found) => solutions.extend(found),
                    PairSolution::NoSolution => {}
                    PairSolution::Indeterminate => *indeterminate = true,
                }
            }
            return;
        }
        let fresh = {
            let Some(narrowing) = narrowing.as_deref_mut() else {
                *indeterminate = true;
                return;
            };
            (narrowing.fresh_frame)(&frame.sort)
        };
        let fresh_term = Term::variable(fresh.clone());
        let assigned = Term::set(
            self.definition.clone(),
            frame_elements
                .into_iter()
                .map(|element| substitute(&element, solution.matched.substitution()))
                .collect(),
            Some(fresh_term.clone()),
        );
        let assigned_solutions = match solve_term_pair(
            self.mode,
            self.backend,
            solution,
            subject_rest,
            &assigned,
            narrowing,
            self.depth,
        ) {
            PairSolution::Solved(solutions) => solutions,
            PairSolution::NoSolution => return,
            PairSolution::Indeterminate => {
                *indeterminate = true;
                return;
            }
        };
        let remainder = Term::set_of_items(self.definition.clone(), remaining, Some(fresh_term));
        for mut solution in assigned_solutions {
            solution.fresh.insert(fresh.clone());
            match solve_term_pair(
                self.mode,
                self.backend,
                solution,
                self.rest.as_ref().expect("pattern frame checked above"),
                &remainder,
                narrowing,
                self.depth,
            ) {
                PairSolution::Solved(found) => solutions.extend(found),
                PairSolution::NoSolution => {}
                PairSolution::Indeterminate => *indeterminate = true,
            }
        }
    }
}

/// The complete collection matches of the deferred pairs of an ordinary match.
pub(crate) enum CollectionMatches {
    /// Every solution, in the solver's stable sorted order, with how its bindings relate to the
    /// subject; never empty.
    Solutions(Vec<(Substitution, Bindings)>),
    /// The pairs have no solution: the match failed.
    NoSolution(MatchFailed),
    /// The solver could not decide every solution of the pairs. Under [`DecidedSolutions::Keep`]
    /// it holds the solutions the solver did decide, in its stable sorted order, possibly none:
    /// each is a solution whatever the undecided alternatives turn out to be, but they need not
    /// be all. Under [`DecidedSolutions::Discard`] it holds those found before the solver
    /// stopped, which the caller does not read.
    Undecided(Vec<(Substitution, Bindings)>),
}

/// Enumerate complete collection matches for every deferred pair from an ordinary match.
///
/// A deferred Set or Map pair may have multiple AC solutions. Returning all substitutions keeps
/// that branching policy outside the one-result [`MatchResult`] API and lets each consumer decide
/// whether the solutions are execution branches or instances of one equation.
/// An empty solution set is a failed match of the pattern, so it carries the [`MatchFailed`]
/// token instead of an empty list. Where the solver cannot decide every solution, the ones it
/// decided are kept ([`CollectionMatches::Undecided`]) when the consumer asks for them
/// ([`DecidedSolutions::Keep`]), for a consumer that may use one solution by itself.
#[cfg(test)]
pub(crate) fn match_collection_remainders_all_in_definition(
    mode: MatchMode,
    definition: &BackendDefinition,
    initial: Substitution,
    remainder: &[(Term, Term)],
    decided: DecidedSolutions,
) -> CollectionMatches {
    match_collection_remainders_with_hint(
        mode,
        definition,
        initial,
        remainder,
        decided,
        CollectionMatchHint::default(),
    )
}

/// [`match_collection_remainders_all_in_definition`] with concrete-matching hints
/// ([`CollectionMatchHint`]).
pub(crate) fn match_collection_remainders_with_hint(
    mode: MatchMode,
    definition: &BackendDefinition,
    initial: Substitution,
    remainder: &[(Term, Term)],
    decided: DecidedSolutions,
    hint: CollectionMatchHint<'_>,
) -> CollectionMatches {
    let solved = solve_collection_pairs(
        mode,
        definition,
        initial,
        remainder,
        None,
        decided,
        ListPlacements::Framed,
        hint,
    );
    let solutions = solved
        .found
        .into_iter()
        .map(|solution| {
            let (substitution, conditions) = solution.matched.into_parts();
            debug_assert!(
                conditions.is_empty(),
                "without narrowing the solver keeps no equation"
            );
            (substitution, solution.bindings)
        })
        .collect::<Vec<_>>();
    if !solved.complete {
        CollectionMatches::Undecided(solutions)
    } else if solutions.is_empty() {
        CollectionMatches::NoSolution(MatchFailed(()))
    } else {
        CollectionMatches::Solutions(solutions)
    }
}

#[derive(Clone)]
struct OpaqueConcatHead {
    symbol: Arc<crate::term::Symbol>,
    sort_arguments: Sorts,
}

/// Cancel opaque chunks which occur on both sides of an AC equation.
///
/// The parts of a defined set or map concatenation are disjoint, so wherever both sides are
/// defined, a chunk occurring on both sides accounts for the same elements of each, and removing
/// every occurrence of it from both sides leaves an equivalent residual equation. A side that
/// repeats a nonempty chunk is undefined; that definedness is collection simplification's to
/// decide, so rewriting needs only the residual equation.
pub(crate) fn cancel_common_opaque_chunks(
    left: Option<Term>,
    right: Option<Term>,
    concat: &Name,
) -> (Option<Term>, Option<Term>) {
    let (mut left, left_head) = flatten_opaque_chunks(left, concat);
    let (mut right, right_head) = flatten_opaque_chunks(right, concat);
    let common = left
        .iter()
        .filter(|term| right.contains(*term))
        .cloned()
        .collect::<BTreeSet<_>>();
    left.retain(|term| !common.contains(term));
    right.retain(|term| !common.contains(term));
    left.sort();
    right.sort();
    (
        rebuild_opaque_chunks(left, left_head),
        rebuild_opaque_chunks(right, right_head),
    )
}

fn flatten_opaque_chunks(
    rest: Option<Term>,
    concat: &Name,
) -> (Vec<Term>, Option<OpaqueConcatHead>) {
    fn visit(
        term: Term,
        concat: &Name,
        chunks: &mut Vec<Term>,
        head: &mut Option<OpaqueConcatHead>,
    ) {
        if let TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } = term.kind()
            && &symbol.name == concat
            && let [left, right] = arguments.as_slice()
        {
            head.get_or_insert_with(|| OpaqueConcatHead {
                symbol: symbol.clone(),
                sort_arguments: *sort_arguments,
            });
            visit(left.clone(), concat, chunks, head);
            visit(right.clone(), concat, chunks, head);
        } else {
            chunks.push(term);
        }
    }

    let mut chunks = Vec::new();
    let mut head = None;
    if let Some(rest) = rest {
        visit(rest, concat, &mut chunks, &mut head);
    }
    (chunks, head)
}

fn rebuild_opaque_chunks(chunks: Vec<Term>, head: Option<OpaqueConcatHead>) -> Option<Term> {
    let mut chunks = chunks.into_iter();
    let first = chunks.next()?;
    Some(chunks.fold(first, |left, right| {
        let head = head
            .as_ref()
            .expect("multiple opaque chunks came from a concatenation");
        Term::application(head.symbol.clone(), head.sort_arguments, vec![left, right])
    }))
}

pub(super) fn is_opaque_concat(term: &Term, concat: &Name) -> bool {
    matches!(term.kind(), TermKind::Application { symbol, .. } if &symbol.name == concat)
}

/// Whether some instance of a set term that fixes `elements`, `symbolic` of them not
/// constructor-like, and has the rest `rest` (an opaque part, `concat` the set's
/// concatenation) may hold an element twice, the syntactic repeats excluded (the caller found
/// none).
///
/// A rest may hold any fixed element, and an opaque concatenation two sets with one in common.
/// Without a rest, a symbolic element among two or more may denote another's value, and two
/// syntactically different constructor-like terms denote different values only where some
/// position separates them in every reading of kk:t396-ctor-attribute-alone
/// (`Term::members_apart_reading_nothing`): a constructor against a domain value is apart under
/// none (t396 (13)), and a difference that rests on `constructor{}()` alone only under a
/// reading, which this test, asking nothing, does not take. One element, or a bare rest, holds
/// no element twice. Where neither side of a set match may hold an element twice, the sets are
/// ones every reading of hook-at-declared-sort gives the same value, so the matcher answers
/// there without reading the point ([`super::elements_read_distinct`]).
pub(super) fn set_side_may_repeat<'e>(
    elements: impl ExactSizeIterator<Item = &'e Term>,
    symbolic: usize,
    rest: Option<&Term>,
    concat: &Name,
) -> bool {
    let count = elements.len();
    match rest {
        Some(rest) => count > 0 || is_opaque_concat(rest, concat),
        None => {
            count >= 2 && (symbolic > 0 || !crate::term::members_apart_reading_nothing(elements))
        }
    }
}

/// [`set_side_may_repeat`] of a set side whose fixed elements are the tree `elements`, read
/// from its root summary where that decides it: without a rest, elements that are all
/// reading-free literals ([`Items::keys_are_reading_free_literals`]) are constructor-like (no
/// symbolic one) and pairwise apart reading nothing (`term::reading_free_literal`), so no
/// instance holds one twice, which is what the pairwise comparison would find. The answer is
/// that of [`set_side_may_repeat`] on the elements, in constant time instead of a comparison of
/// every pair.
pub(super) fn set_items_may_repeat(
    elements: &Items<Term>,
    rest: Option<&Term>,
    concat: &Name,
) -> bool {
    if rest.is_none() && elements.keys_are_reading_free_literals() {
        return false;
    }
    set_side_may_repeat(elements.iter(), elements.symbolic_keys(), rest, concat)
}

/// Whether no instance of a set term that fixes `elements` and has no rest holds an element
/// twice: each two of them denote different values ([`crate::builtin::values_differ`]: two
/// syntactically different constructor-like terms that [`Term::constructor_like_terms_separate`]
/// separates, or two terms apart on the ground the work reads,
/// [`crate::definedness::terms_apart_read`]). A rest may hold any fixed element, so the caller
/// asks only of a term with none.
///
/// Two different constructor-like terms are not different values by their spelling alone: a
/// difference that rests on `constructor{}()` alone separates them only under
/// kk:t396-ctor-attribute-alone's `constructors-unless-equated`, which is asked there, and one
/// the default states nothing of (a constructor with `unit{}()`, or one heading an equation's
/// left side, t396 (11)) separates them under no reading the work takes.
pub(super) fn set_elements_pairwise_apart<'e>(
    elements: impl IntoIterator<Item = &'e Term>,
    sorts: &SortGraph,
) -> bool {
    let elements = elements.into_iter().collect::<Vec<_>>();
    elements.iter().enumerate().all(|(index, left)| {
        elements[index + 1..]
            .iter()
            .all(|right| crate::builtin::values_differ(Some(sorts), left, right))
    })
}

/// A fixed element of a set pattern that is the value of no element of the subject, where no
/// instance of either side holds an element twice: the subject has no rest and
/// [`set_side_may_repeat`] says none of its instances does, and the pattern has no rest and its
/// elements are pairwise apart ([`set_elements_pairwise_apart`]), both of which the caller
/// checks. The element is held syntactically by no subject element, and each subject element is
/// a different value where both are constructor-like and
/// [`Term::constructor_like_terms_separate`] separates them (asking
/// kk:t396-ctor-attribute-alone where the difference rests on `constructor{}()` alone, as
/// [`set_elements_pairwise_apart`] does), or one that `refutes` the element against (no
/// instance of the element is an instance of it).
///
/// Such an element refutes the set match whatever hook-at-declared-sort reads, so the matcher
/// refutes it there without reading the point. The readings differ only on a concatenation of
/// two sets with an element in common, and an instance of neither side is built from one: each
/// is, in every reading, the set of its elements' values. A match then makes each pattern
/// element's value some subject element's, which this element's is not. A pattern with a rest,
/// or with two elements that may denote one value, has instances that concatenate sets sharing
/// an element, whose value the reading `rest` leaves to the interpretation, a value that may be
/// the subject's; there the point is read.
pub(super) fn element_held_by_no_subject_element<'p>(
    pattern_elements: impl IntoIterator<Item = &'p Term>,
    subject_elements: &Items<Term>,
    mut refutes: impl FnMut(&Term, &Term) -> bool,
) -> Option<&'p Term> {
    pattern_elements.into_iter().find(|element| {
        subject_elements.search(element).is_err()
            && subject_elements.iter().all(|candidate| {
                // A pair holding a value whose separation rests on a reading (a hookless
                // literal, a Float zero token or above-range literal) is left to `refutes`,
                // which reads it where no other pair separates the two.
                (element.attributes().constructor_like
                    && candidate.attributes().constructor_like
                    && !element.holds_reading_pair_value()
                    && !candidate.holds_reading_pair_value()
                    && element.constructor_like_terms_separate(candidate))
                    || refutes(element, candidate)
            })
    })
}

/// The items of a set or map pattern whose parts [`merge_free_parts`] reads.
enum AcItems {
    Set(Arc<crate::term::SetDefinition>, Items<Term>),
    Map(Arc<MapDefinition>, Items<(Term, Term)>),
}

/// A set or map `pattern` with its free parts merged into one, and the bindings of the merged
/// parts to the empty collection; `None` when fewer than two of its parts are free.
///
/// A part is free when it is a variable that `free` accepts, occurs in no other part and in no
/// item of `pattern`. Set and map concatenation is associative and commutative with the empty
/// collection as unit, so the free parts `V1 … Vk` stand together for their union, which is
/// any collection disjoint from the rest of `pattern` exactly as one part `V1` alone is:
/// `V1 ∪ … ∪ Vk` takes every value `V1` takes (the others empty), and `V1` every value of the
/// union (`V1` the union). So when the caller's `free` accepts only variables that may be
/// chosen (existentials) and occur nowhere else in what it decides, the pattern with `V1` alone
/// and `V2 … Vk` bound to the empty collection has a solution exactly when `pattern` has one.
pub(crate) fn merge_free_parts(
    pattern: &Term,
    free: impl Fn(&Variable) -> bool,
) -> Option<(Term, Vec<(Variable, Term)>)> {
    let (items, rest, concat) = match pattern.kind() {
        TermKind::Set {
            definition,
            elements,
            rest: Some(rest),
        } => (
            AcItems::Set(definition.clone(), elements.clone()),
            rest,
            &definition.symbols.concat,
        ),
        TermKind::Map {
            definition,
            entries,
            rest: Some(rest),
        } => (
            AcItems::Map(definition.clone(), entries.clone()),
            rest,
            &definition.symbols.concat,
        ),
        TermKind::Application { symbol, .. } => match &symbol.attributes.collection {
            Some(CollectionMetadata::Set(definition))
                if definition.symbols.concat == symbol.name =>
            {
                (
                    AcItems::Set(definition.clone(), Items::new()),
                    pattern,
                    &definition.symbols.concat,
                )
            }
            Some(CollectionMetadata::Map(definition))
                if definition.symbols.concat == symbol.name =>
            {
                (
                    AcItems::Map(definition.clone(), Items::new()),
                    pattern,
                    &definition.symbols.concat,
                )
            }
            _ => return None,
        },
        _ => return None,
    };
    let (parts, head) = flatten_opaque_chunks(Some(rest.clone()), concat);
    let in_items = |variable: &Variable| match &items {
        AcItems::Set(_, elements) => elements
            .iter()
            .any(|element| element.attributes().variables.contains(variable)),
        AcItems::Map(_, entries) => entries.iter().any(|(key, value)| {
            key.attributes().variables.contains(variable)
                || value.attributes().variables.contains(variable)
        }),
    };
    let merged = parts
        .iter()
        .enumerate()
        .filter_map(|(index, part)| match part.kind() {
            TermKind::Variable(variable)
                if free(variable)
                    && !in_items(variable)
                    && parts.iter().enumerate().all(|(other, part)| {
                        other == index || !part.attributes().variables.contains(variable)
                    }) =>
            {
                Some((index, variable.clone()))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let [_, dropped @ ..] = merged.as_slice() else {
        return None;
    };
    if dropped.is_empty() {
        return None;
    }
    let empty = match &items {
        AcItems::Set(definition, _) => Term::set(definition.clone(), Vec::new(), None),
        AcItems::Map(definition, _) => Term::map(definition.clone(), Vec::new(), None),
    };
    let bindings = dropped
        .iter()
        .map(|(_, variable)| (variable.clone(), empty.clone()))
        .collect();
    let kept = parts
        .into_iter()
        .enumerate()
        .filter(|(index, _)| !dropped.iter().any(|(dropped, _)| dropped == index))
        .map(|(_, part)| part)
        .collect();
    let rest = rebuild_opaque_chunks(kept, head);
    let pattern = match items {
        AcItems::Set(definition, elements) => Term::set_of_items(definition, elements, rest),
        AcItems::Map(definition, entries) => Term::map_of_items(definition, entries, rest),
    };
    Some((pattern, bindings))
}

/// Expand the collection pairs of an implication remainder into a disjunction of ordinary term
/// equations: a closed destination map against an open current map has one branch per entry
/// assignment, a destination list with two or more parts and an item against a current
/// list one branch per position of its items (`list_implication_expansion`), and a destination
/// set or map with items against a current set or map of items alone one branch per placement
/// of the destination's items on the current items (`item_subject_expansion`). The pairs of a
/// remainder hold together, so the branches of two expanded pairs multiply. The implication
/// layer simplifies and existentially quantifies each branch uniformly with its other
/// obligations. `None` when no pair is expanded; an empty disjunction (`Some` of no branch)
/// when a pair has no branch, which refutes the remainder.
pub(crate) fn expand_implication_remainders(
    definition: &BackendDefinition,
    initial: &Substitution,
    remainder: &[(Term, Term)],
) -> Option<Vec<Vec<(Term, Term)>>> {
    let mut expanded = false;
    let mut branches = vec![Vec::new()];
    for (pattern, subject) in remainder {
        let pattern = substitute(pattern, initial);
        let subject = substitute(subject, initial);
        let expansion = closed_map_expansion(&pattern, &subject)
            .or_else(|| list_implication_expansion(definition, &pattern, &subject))
            .or_else(|| item_subject_expansion(definition, &pattern, &subject));
        let Some(expansion) = expansion else {
            for branch in &mut branches {
                branch.push((pattern.clone(), subject.clone()));
            }
            continue;
        };
        expanded = true;
        let mut next = Vec::new();
        for branch in branches {
            for equations in &expansion {
                let mut combined = branch.clone();
                combined.extend(equations.iter().cloned());
                next.push(combined);
            }
        }
        branches = next;
    }
    if !expanded {
        return None;
    }
    branches.sort();
    branches.dedup();
    Some(branches)
}

/// The entry assignments of a closed destination map against an open current map: each is one
/// AC entry permutation expressed as ordinary term equalities.
fn closed_map_expansion(pattern: &Term, subject: &Term) -> Option<Vec<Vec<(Term, Term)>>> {
    match (pattern.kind(), subject.kind()) {
        (
            TermKind::Map {
                definition: pattern_definition,
                entries: pattern_entries,
                rest: None,
            },
            TermKind::Map {
                definition: subject_definition,
                entries: subject_entries,
                rest: Some(subject_rest),
            },
        ) if pattern_definition == subject_definition
            && subject_entries.len() <= pattern_entries.len() =>
        {
            let mut solutions = Vec::new();
            ClosedMapImplicationProblem {
                pattern_definition,
                pattern_entries,
                subject_entries,
                subject_rest,
            }
            .enumerate(0, Vec::new(), &mut solutions);
            Some(solutions)
        }
        _ => None,
    }
}

/// The placements of a destination set's or map's items on the items of a current set or map
/// that has no opaque part, each as ordinary term equations.
///
/// The current collection is a subterm of the antecedent, which is defined on each of its
/// instances (I7), so its items (a map's keys) are pairwise distinct there. The destination
/// equals it on an instance exactly when each destination item equals a distinct current item
/// (for a map, key and value) and the destination's part, if any, is the current items no
/// destination item took, or, without a part, no current item is left: such a placement makes
/// the destination's items pairwise distinct and disjoint from its part, so the destination is
/// defined and equal to the current collection; conversely each item of an equal defined
/// destination is one of the current items, distinct items are distinct ones, and its part
/// holds the rest. The branches are therefore every placement, as a disjunction. A placement on
/// a current item whose match fails is dropped, since no instance makes the two equal, and a
/// destination item (a map key) syntactically identical to a current one is placed on that one
/// alone, since it differs from every other current item. `None` for any other pair, and for
/// a side that holds an item (a key) twice, which is undefined.
fn item_subject_expansion(
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
) -> Option<Vec<Vec<(Term, Term)>>> {
    // Only a refutation drops a placement, so nothing that parts the other outcomes is asked
    // ([`refuted_in_every_instance`]). A collection element is never the root an equation is
    // tried on.
    let may_equal =
        |pattern: &Term, subject: &Term| !refuted_in_every_instance(definition, pattern, subject);
    let mut branches = Vec::new();
    match (pattern.kind(), subject.kind()) {
        (
            TermKind::Map {
                definition: pattern_definition,
                entries: pattern_entries,
                rest: pattern_rest,
            },
            TermKind::Map {
                definition: subject_definition,
                entries: subject_entries,
                rest: None,
            },
        ) if pattern_definition == subject_definition && !pattern_entries.is_empty() => {
            if [(pattern, pattern_entries), (subject, subject_entries)]
                .into_iter()
                .any(|(map, entries)| !binds_each_key_once(map) && repeats_a_key(entries))
            {
                return None;
            }
            let rest = pattern_rest.as_ref().map(|rest| {
                |remaining| {
                    (
                        rest.clone(),
                        Term::map_of_items(subject_definition.clone(), remaining, None),
                    )
                }
            });
            let identical = |(pattern_key, _): &(Term, Term), (subject_key, _): &(Term, Term)| {
                pattern_key == subject_key
            };
            let equations =
                |(pattern_key, pattern_value): &(Term, Term),
                 (subject_key, subject_value): &(Term, Term)| {
                    if !may_equal(pattern_key, subject_key)
                        || !may_equal(pattern_value, subject_value)
                    {
                        return None;
                    }
                    let mut equations = Vec::new();
                    if pattern_key != subject_key {
                        equations.push((pattern_key.clone(), subject_key.clone()));
                    }
                    equations.push((pattern_value.clone(), subject_value.clone()));
                    Some(equations)
                };
            ItemPlacement {
                items: &pattern_entries.to_vec(),
                identical: &identical,
                equations: &equations,
                rest: rest.as_ref().map(|rest| rest as &dyn Fn(_) -> _),
            }
            .place(0, subject_entries.clone(), Vec::new(), &mut branches);
        }
        (
            TermKind::Set { .. },
            TermKind::Set {
                definition: subject_definition,
                elements: subject_elements,
                rest: None,
            },
        ) => {
            let (pattern_definition, pattern_elements, pattern_rest) = set_parts(pattern)?;
            if pattern_definition != *subject_definition || pattern_elements.is_empty() {
                return None;
            }
            if pattern_elements.summary().collision || subject_elements.summary().collision {
                return None;
            }
            let rest = pattern_rest.as_ref().map(|rest| {
                |remaining| {
                    (
                        rest.clone(),
                        Term::set_of_items(subject_definition.clone(), remaining, None),
                    )
                }
            });
            ItemPlacement {
                items: &pattern_elements.to_vec(),
                identical: &|pattern: &Term, subject: &Term| pattern == subject,
                equations: &|pattern: &Term, subject: &Term| {
                    may_equal(pattern, subject).then(|| {
                        if pattern == subject {
                            Vec::new()
                        } else {
                            vec![(pattern.clone(), subject.clone())]
                        }
                    })
                },
                rest: rest.as_ref().map(|rest| rest as &dyn Fn(_) -> _),
            }
            .place(0, subject_elements.clone(), Vec::new(), &mut branches);
        }
        _ => return None,
    }
    Some(branches)
}

/// The equations that make a destination item a current item, `None` when no instance does.
type ItemEquations<'a, T> = dyn Fn(&T, &T) -> Option<Vec<(Term, Term)>> + 'a;

/// The placement search of [`item_subject_expansion`] over the destination's `items`.
struct ItemPlacement<'a, T: Item> {
    items: &'a [T],
    /// Whether a destination item is syntactically the current item (for a map, its key).
    identical: &'a dyn Fn(&T, &T) -> bool,
    /// The equations that make a destination item the current item, `None` when no instance
    /// does.
    equations: &'a ItemEquations<'a, T>,
    /// The equation of the destination's part with the current items left, if it has a part.
    rest: Option<&'a dyn Fn(Items<T>) -> (Term, Term)>,
}

impl<T: Item> ItemPlacement<'_, T> {
    /// Place destination item `index` on each current item of `remaining` in turn. Each level
    /// places one item, so the depth is the number of destination items. Invariant:
    /// `equations` makes every earlier destination item the current item it was placed on, and
    /// `remaining` holds the current items none was placed on.
    fn place(
        &self,
        index: usize,
        remaining: Items<T>,
        equations: Vec<(Term, Term)>,
        branches: &mut Vec<Vec<(Term, Term)>>,
    ) {
        let Some(item) = self.items.get(index) else {
            let mut equations = equations;
            match self.rest {
                Some(rest) => equations.push(rest(remaining)),
                None if remaining.is_empty() => {}
                None => return,
            }
            branches.push(equations);
            return;
        };
        let identical = remaining
            .iter()
            .position(|candidate| (self.identical)(item, candidate));
        for (position, candidate) in remaining.iter().enumerate() {
            if identical.is_some_and(|identical| identical != position) {
                continue;
            }
            let Some(found) = (self.equations)(item, candidate) else {
                continue;
            };
            let mut next = equations.clone();
            next.extend(found);
            self.place(index + 1, remaining.remove_at(position).0, next, branches);
        }
    }
}

/// One run of a list read as the sequence of its parts: items in order (a tree, shared with the
/// list it was read from), or an opaque term that stands for any list.
#[derive(Clone)]
enum ListRun {
    Items(Items<Term>),
    Part(Term),
}

/// The list of `definition` that `term` is, as a list term or as an application of its
/// concatenation.
fn list_definition_of(term: &Term) -> Option<&Arc<ListDefinition>> {
    match term.kind() {
        TermKind::List { definition, .. } => Some(definition),
        TermKind::Application { symbol, .. } => match &symbol.attributes.collection {
            Some(CollectionMetadata::List(definition))
                if symbol.name == definition.symbols.concat =>
            {
                Some(definition)
            }
            _ => None,
        },
        _ => None,
    }
}

/// Read `term` as a list of `definition`, appending its runs to `runs` in order: the heads, the
/// middle read the same way, and the tails of a list term; the operands of a concatenation in
/// order (recording its head); any other term as one part. Neighbouring item runs are joined.
fn flatten_list_runs(
    definition: &Arc<ListDefinition>,
    term: &Term,
    runs: &mut Vec<ListRun>,
    head: &mut Option<OpaqueConcatHead>,
) {
    fn push_items(runs: &mut Vec<ListRun>, items: &Items<Term>) {
        if items.is_empty() {
            return;
        }
        if let Some(ListRun::Items(last)) = runs.last_mut() {
            *last = last.join(items);
        } else {
            runs.push(ListRun::Items(items.clone()));
        }
    }

    match term.kind() {
        TermKind::List {
            definition: found,
            heads,
            rest,
        } if found == definition => {
            push_items(runs, heads);
            if let Some((middle, tails)) = rest {
                flatten_list_runs(definition, middle, runs, head);
                push_items(runs, tails);
            }
        }
        TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } if symbol.name == definition.symbols.concat && arguments.len() == 2 => {
            let (left, right) = (&arguments[0], &arguments[1]);
            head.get_or_insert_with(|| OpaqueConcatHead {
                symbol: symbol.clone(),
                sort_arguments: *sort_arguments,
            });
            flatten_list_runs(definition, left, runs, head);
            flatten_list_runs(definition, right, runs, head);
        }
        _ => runs.push(ListRun::Part(term.clone())),
    }
}

/// The list of `definition` that is the concatenation of `runs` in order. With at most one part
/// it is a list term; with more, `head` (the concatenation that held them) joins them.
fn concat_list_runs(
    definition: &Arc<ListDefinition>,
    head: Option<&OpaqueConcatHead>,
    runs: Vec<ListRun>,
) -> Term {
    let parts = runs
        .iter()
        .filter(|run| matches!(run, ListRun::Part(_)))
        .count();
    if parts <= 1 {
        let mut heads = Items::new();
        let mut middle = None;
        let mut tails = Items::new();
        for run in runs {
            match run {
                ListRun::Items(items) if middle.is_none() => heads = heads.join(&items),
                ListRun::Items(items) => tails = tails.join(&items),
                ListRun::Part(part) => middle = Some(part),
            }
        }
        return Term::list_of_items(definition.clone(), heads, middle.map(|part| (part, tails)));
    }
    let head = head.expect("two parts of a list came from a concatenation");
    runs.into_iter()
        .map(|run| match run {
            ListRun::Items(items) => Term::list_of_items(definition.clone(), items, None),
            ListRun::Part(part) => part,
        })
        .reduce(|left, right| {
            Term::application(head.symbol.clone(), head.sort_arguments, vec![left, right])
        })
        .expect("a list with two parts has runs")
}

/// The branches of a destination list `pattern` with two or more parts and at least one item
/// against a current list `subject` of the same definition, or `None` for any other pair.
///
/// A list value is a finite sequence and concatenation is associative with unit `.List`, so
/// `pattern = subject` holds exactly when the elements line up: each item of the pattern is one
/// element of the subject, in order, and each run of the pattern's parts between two items (or an
/// end) is the subject between them. Each branch places the pattern's items at increasing
/// positions of the subject's items, and states that each item equals the subject's item there
/// and that each run of parts equals the subject's cut between its neighbouring items, the
/// subject's parts that lie there included. Items with no part between them take neighbouring
/// positions with no subject part between them; items before the pattern's first part start at
/// the subject's first item and items after its last part end at its last, with no subject part
/// beyond them. Each branch implies the equation by associativity.
///
/// When the subject has no part, every element of its value is at a known position, so the
/// branches are equivalent to the equation, and an empty set of them refutes it. A subject part
/// may hold a pattern item, or be empty under an adjacency across it, which no known-position
/// branch states, so a subject with a part adds the equation itself as one more branch: the
/// disjunction stays equivalent to the equation, and an item found at a known position decides
/// it.
///
/// A position where the pattern's item fails to match the subject's item is a false branch and
/// is dropped; a match that succeeds or is left open keeps the item's equation for the
/// implication to decide.
fn list_implication_expansion(
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
) -> Option<Vec<Vec<(Term, Term)>>> {
    let list = list_definition_of(pattern)?;
    if list_definition_of(subject) != Some(list) {
        return None;
    }
    let mut head = None;
    let mut pattern_runs = Vec::new();
    flatten_list_runs(list, pattern, &mut pattern_runs, &mut head);
    let ListBlocks {
        blocks,
        parts,
        part_count,
    } = ListBlocks::of(pattern_runs);
    if part_count < 2 || blocks.iter().all(Vec::is_empty) {
        return None;
    }
    measure::bump(Counter::MatchingCollectionProblems);

    let mut subject_runs = Vec::new();
    flatten_list_runs(list, subject, &mut subject_runs, &mut head);
    let current = ListSubject::new(subject_runs);
    let mut problem = ListImplicationProblem {
        definition,
        list,
        head: head.as_ref(),
        blocks: &blocks,
        parts: &parts,
        subject: &current,
        matched: std::collections::HashMap::new(),
    };
    let mut branches = Vec::new();
    problem.enumerate(&mut Vec::new(), &mut branches);
    if current.has_part() {
        branches.push(vec![(pattern.clone(), subject.clone())]);
    }
    Some(branches)
}

/// A list pattern as blocks of items between runs of parts: `blocks[0]` before the first run
/// and `blocks[j]` after `parts[j - 1]`; the inner blocks are not empty, and there is one more
/// block than runs of parts.
struct ListBlocks {
    blocks: Vec<Vec<Term>>,
    parts: Vec<Vec<ListRun>>,
    /// The number of parts in all runs.
    part_count: usize,
}

impl ListBlocks {
    fn of(runs: Vec<ListRun>) -> Self {
        let mut blocks = vec![Vec::new()];
        let mut parts: Vec<Vec<ListRun>> = Vec::new();
        let mut part_count = 0;
        for run in runs {
            match run {
                ListRun::Items(items) => blocks
                    .last_mut()
                    .expect("the pattern's blocks start with one")
                    .extend(items.iter().cloned()),
                ListRun::Part(part) => {
                    part_count += 1;
                    if blocks.last().is_some_and(Vec::is_empty) && !parts.is_empty() {
                        parts
                            .last_mut()
                            .expect("a run of parts precedes an empty block")
                            .push(ListRun::Part(part));
                    } else {
                        parts.push(vec![ListRun::Part(part)]);
                        blocks.push(Vec::new());
                    }
                }
            }
        }
        Self {
            blocks,
            parts,
            part_count,
        }
    }
}

/// A current list as runs, indexed by item position: `n` items at positions `0 … n-1`, and each
/// part at the cut point (`0 … n`) between the items around it.
struct ListSubject {
    runs: Vec<ListRun>,
    /// The position of the first item of each item run, with the run's index, in order.
    item_runs: Vec<(usize, usize)>,
    /// The cut point of each part, in order.
    part_points: Vec<usize>,
    len: usize,
}

impl ListSubject {
    fn new(runs: Vec<ListRun>) -> Self {
        let mut item_runs = Vec::new();
        let mut part_points = Vec::new();
        let mut len = 0;
        for (index, run) in runs.iter().enumerate() {
            match run {
                ListRun::Items(items) => {
                    item_runs.push((len, index));
                    len += items.len();
                }
                ListRun::Part(_) => part_points.push(len),
            }
        }
        Self {
            runs,
            item_runs,
            part_points,
            len,
        }
    }

    fn has_part(&self) -> bool {
        !self.part_points.is_empty()
    }

    /// Whether a part lies at a cut point in `first ..= last`.
    fn part_within(&self, first: usize, last: usize) -> bool {
        let from = self.part_points.partition_point(|point| *point < first);
        self.part_points
            .get(from)
            .is_some_and(|point| *point <= last)
    }

    fn item(&self, position: usize) -> &Term {
        let run = self
            .item_runs
            .partition_point(|(start, _)| *start <= position)
            - 1;
        let (start, index) = self.item_runs[run];
        let ListRun::Items(items) = &self.runs[index] else {
            unreachable!("an item run holds items")
        };
        items
            .get(position - start)
            .expect("a position below the subject's length")
    }

    /// The subject between cut points `from` and `to`: its items at `from … to-1` and its parts
    /// at cut points `from ..= to`, as cuts of its trees.
    fn cut(&self, from: usize, to: usize) -> Vec<ListRun> {
        let mut cut = Vec::new();
        let mut start = 0;
        for run in &self.runs {
            match run {
                ListRun::Items(items) => {
                    let end = start + items.len();
                    let (low, high) = (from.max(start), to.min(end));
                    if low < high {
                        // Only an end inside the run cuts its tree.
                        let mut items = items.clone();
                        if high < end {
                            items = items.split_at(high - start).0;
                        }
                        if low > start {
                            items = items.split_at(low - start).1;
                        }
                        cut.push(ListRun::Items(items));
                    }
                    start = end;
                }
                ListRun::Part(part) => {
                    if from <= start && start <= to {
                        cut.push(ListRun::Part(part.clone()));
                    }
                }
            }
        }
        cut
    }
}

struct ListImplicationProblem<'a> {
    definition: &'a BackendDefinition,
    list: &'a Arc<ListDefinition>,
    head: Option<&'a OpaqueConcatHead>,
    blocks: &'a [Vec<Term>],
    parts: &'a [Vec<ListRun>],
    subject: &'a ListSubject,
    /// Whether the item `(block, offset)` can be the subject's item at a position: no `false`
    /// entry without a failed match.
    matched: std::collections::HashMap<(usize, usize, usize), bool>,
}

impl ListImplicationProblem<'_> {
    /// Whether the pattern's item `offset` of block `block` may be the subject's item at
    /// `position`: false only when their match fails, so no instance makes them equal.
    fn item_matches(&mut self, block: usize, offset: usize, position: usize) -> bool {
        if let Some(found) = self.matched.get(&(block, offset, position)) {
            return *found;
        }
        // Only a refutation answers no, so nothing that parts the other outcomes is asked
        // ([`refuted_in_every_instance`]). A collection element is never the root an equation is
        // tried on.
        let found = !refuted_in_every_instance(
            self.definition,
            &self.blocks[block][offset],
            self.subject.item(position),
        );
        self.matched.insert((block, offset, position), found);
        found
    }

    /// Whether block `block` may start at `start`: it fits, no subject part lies between its
    /// items (`start + 1 … start + len - 1`), and each of its items matches.
    fn block_fits(&mut self, block: usize, start: usize) -> bool {
        let len = self.blocks[block].len();
        if start + len > self.subject.len {
            return false;
        }
        if len > 1 && self.subject.part_within(start + 1, start + len - 1) {
            return false;
        }
        (0..len).all(|offset| self.item_matches(block, offset, start + offset))
    }

    /// Place each block from `starts.len()` on, after those placed (`starts[j]` is block `j`'s
    /// first position), and push a branch for each placement of all of them.
    ///
    /// Each level places one block and recurses on the next, so the depth is the number of
    /// blocks. Invariant: the blocks in `starts` are placed at increasing, non-overlapping
    /// positions, and each fits.
    fn enumerate(&mut self, starts: &mut Vec<usize>, branches: &mut Vec<Vec<(Term, Term)>>) {
        let block = starts.len();
        let last = self.blocks.len() - 1;
        if block > last {
            branches.push(self.branch(starts));
            return;
        }
        let len = self.blocks[block].len();
        let n = self.subject.len;
        // The first position after the previous block.
        let earliest = starts
            .last()
            .map_or(0, |start| start + self.blocks[block - 1].len());
        let candidates = if block == 0 {
            // Before the pattern's first part: at the subject's first item, with no part ahead.
            if len > 0 && self.subject.part_within(0, 0) {
                return;
            }
            0..1
        } else if block == last {
            // After the pattern's last part: at the subject's last item, with no part beyond.
            let Some(start) = n.checked_sub(len) else {
                return;
            };
            if start < earliest || (len > 0 && self.subject.part_within(start + 1, n)) {
                return;
            }
            start..start + 1
        } else {
            // An inner block (not empty): anywhere before the room the later blocks need.
            let later = self.blocks[block + 1..].iter().map(Vec::len).sum::<usize>();
            let Some(latest) = n.checked_sub(later + len) else {
                return;
            };
            if earliest > latest {
                return;
            }
            earliest..latest + 1
        };
        for start in candidates {
            if self.block_fits(block, start) {
                starts.push(start);
                self.enumerate(starts, branches);
                starts.pop();
            }
        }
    }

    /// The equations of one placement: each item with the subject's item at its position, and
    /// each run of parts with the subject's cut between its neighbouring items.
    fn branch(&self, starts: &[usize]) -> Vec<(Term, Term)> {
        let mut equations = Vec::new();
        for (block, (items, start)) in self.blocks.iter().zip(starts).enumerate() {
            for (offset, item) in items.iter().enumerate() {
                equations.push((item.clone(), self.subject.item(start + offset).clone()));
            }
            if let Some(parts) = self.parts.get(block) {
                let from = start + items.len();
                let to = starts[block + 1];
                equations.push((
                    concat_list_runs(self.list, self.head, parts.clone()),
                    concat_list_runs(self.list, self.head, self.subject.cut(from, to)),
                ));
            }
        }
        equations
    }
}

/// Whether `pattern` against `subject` is a problem for [`scan_list_pair`]: a list pattern with
/// two or more parts and an item, against a list of its definition, the two sharing no variable
/// (so that a binding of the pattern never mentions a variable it binds).
fn is_list_scan(pattern: &Term, subject: &Term) -> bool {
    let Some(list) = list_definition_of(pattern) else {
        return false;
    };
    if list_definition_of(subject) != Some(list)
        || !pattern
            .attributes()
            .variables
            .is_disjoint(&subject.attributes().variables)
    {
        return false;
    }
    let mut runs = Vec::new();
    flatten_list_runs(list, pattern, &mut runs, &mut None);
    let parts = runs
        .iter()
        .filter(|run| matches!(run, ListRun::Part(_)))
        .count();
    parts >= 2 && runs.iter().any(|run| matches!(run, ListRun::Items(_)))
}

/// The ways a list `pattern` with two or more parts and an item is the list `subject`
/// ([`is_list_scan`]).
///
/// A list value is a finite sequence and concatenation is associative with unit `.List`, so the
/// pattern is the subject exactly when its items are elements of the subject at increasing
/// positions and each run of parts between two items, or an end, is the subject between them.
/// The pattern is read as blocks of consecutive items between runs of parts ([`ListBlocks`]); a
/// block before the first part starts at the subject's first item and one after the last part
/// ends at its last item. Each item pattern is matched against each subject item at most once
/// (`ListScan::item_ways`), and the blocks are placed in order at the starts where every item
/// matches, without overlap, merging the item bindings (`Way::merge`): a variable bound to two
/// terms is a conflict where both are constructor-like (they denote different values) and
/// undecided otherwise. Each placement whose merge holds binds each run of parts to the
/// subject's cut between its neighbouring blocks, and is one solution: under it, the pattern is
/// the subject by associativity, whatever else the subject's instances are, so each solution
/// is exact.
///
/// On a subject without parts (closed), every element is at a known position, so the
/// placements are every way the pattern can be the subject: the solutions are complete, and
/// none refutes the pair. A subject part may hold a pattern item, or be empty and let a block
/// straddle it, which no known placement states, so on a subject with a part the solutions are
/// incomplete; the pair is still refuted where an end block's items fail at the subject's
/// known end items, which every placement must use. An item or a run of parts whose match is
/// undecided at a placement leaves that placement, and the result's completeness, undecided.
///
/// Placements are tried in order of their starts, and at most [`MAX_LIST_PLACEMENTS`] block
/// starts are tried: a scan that would try more keeps the solutions it found and is incomplete
/// and `bounded`.
fn scan_list_pair(
    mode: MatchMode,
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
    solution: CollectionSolution,
    depth: usize,
) -> Solved {
    measure::bump(Counter::MatchingCollectionProblems);
    let list = list_definition_of(pattern).expect("a list scan's pattern is a list");
    let mut head = None;
    let mut pattern_runs = Vec::new();
    flatten_list_runs(list, pattern, &mut pattern_runs, &mut head);
    let ListBlocks { blocks, parts, .. } = ListBlocks::of(pattern_runs);
    let mut subject_runs = Vec::new();
    flatten_list_runs(list, subject, &mut subject_runs, &mut head);
    let subject = ListSubject::new(subject_runs);
    let mut scan = ListScan {
        mode,
        definition,
        depth,
        list,
        head: head.as_ref(),
        blocks: &blocks,
        parts: &parts,
        subject: &subject,
        base: &solution,
        items: std::collections::HashMap::new(),
        fits: vec![None; blocks.len()],
        tried: 0,
        stopped: false,
        cancelled: false,
        open: false,
        nested_bounded: false,
        found: Vec::new(),
    };
    if scan.refuted_at_an_end() {
        return Solved::complete(Vec::new());
    }
    scan.place(0, &mut Vec::new(), Way::default());
    let complete = !scan.open && !scan.stopped && !scan.cancelled && !subject.has_part();
    let bounded = scan.stopped || (scan.nested_bounded && !complete);
    Solved {
        found: scan.found,
        complete,
        bounded,
    }
}

/// The decided matches of one pattern part against one subject part, each with how its
/// bindings relate to the subject, and whether they are every match.
struct Ways {
    found: Vec<(Substitution, Bindings)>,
    complete: bool,
    bounded: bool,
}

impl Ways {
    /// Whether the part is decided not to match.
    fn refuted(&self) -> bool {
        self.complete && self.found.is_empty()
    }
}

/// Every decided match of `pattern` against `subject`: the matcher's, with the collection pairs
/// it defers solved by placements too.
fn match_ways(
    mode: MatchMode,
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
    depth: usize,
) -> Ways {
    let undecided = Ways {
        found: Vec::new(),
        complete: false,
        bounded: false,
    };
    // A list scan is pattern matching's (`ListPlacements::Scanned`, in `Implies` mode), which
    // compares no pair as one instance, so no way has an instance head to carry. Nor does a way
    // carry an overloaded decomposition: its `Sufficient` bindings are all that pattern
    // matching reads, and no rule or claim applies by a scanned list (rule application keeps
    // the frame split, `ListPlacements::Framed`).
    let (matched, bindings, unforced) =
        match_collection_part(mode, definition, pattern, subject, Instances::Taken);
    debug_assert!(unforced.instance.is_none(), "a list scan takes no instance");
    match matched {
        MatchResult::Success(found) => Ways {
            found: vec![(found, bindings)],
            complete: true,
            bounded: false,
        },
        MatchResult::Failed(_) => Ways {
            found: Vec::new(),
            complete: true,
            bounded: false,
        },
        MatchResult::Undecided(_) => undecided,
        MatchResult::Indeterminate { .. } if depth >= MAX_NESTED_COLLECTION_DEPTH => undecided,
        MatchResult::Indeterminate {
            substitution,
            remainder,
        } => {
            let start = CollectionSolution {
                matched: MatchSolution::new(substitution),
                fresh: BTreeSet::new(),
                bindings,
                instance: None,
                overloaded: None,
            };
            let solved = solve_collection_pairs_from_solution(
                mode,
                definition,
                start,
                &remainder,
                &mut None,
                DecidedSolutions::Keep,
                ListPlacements::Scanned,
                CollectionMatchHint::default(),
                depth + 1,
            );
            let mut complete = solved.complete;
            let mut found = Vec::with_capacity(solved.found.len());
            for solution in solved.found {
                let (substitution, conditions) = solution.matched.into_parts();
                // Without narrowing the solver keeps no equation; one would be a condition the
                // way rests on, which this reading has no place for.
                if conditions.is_empty() {
                    found.push((substitution, solution.bindings));
                } else {
                    complete = false;
                }
            }
            Ways {
                found,
                complete,
                bounded: solved.bounded,
            }
        }
    }
}

/// The bindings of a partial placement: those of the items placed so far, how they relate to
/// the subject, and whether some binding was left undecided (`open`), in which case the
/// placement decides nothing.
#[derive(Clone, Default)]
struct Way {
    bindings: Substitution,
    reading: Option<Bindings>,
    open: bool,
}

impl Way {
    /// This way with the bindings `found` of one more part, or `None` where a variable is bound
    /// to two constructor-like terms that differ on a ground the work takes, which then denote
    /// different values. A variable bound to two other different terms, or to two whose
    /// difference no reading taken separates, may still be bound to one value, which the way
    /// leaves `open`.
    fn merge(&self, found: &Substitution, reading: Bindings) -> Option<Self> {
        let mut next = self.clone();
        // The constructors whose `one-value` a term bound twice owes, asked once no later
        // binding refutes the way (ruling a8, which sites ask t400 (3)).
        let mut owed: Vec<&std::sync::Arc<crate::term::Symbol>> = Vec::new();
        for (variable, value) in found {
            match next.bindings.get(variable) {
                // One term bound twice names one element at both only where its hookless
                // literals denote at most one, and two that differ only at hookless literals
                // are different values only under sentence (a) (kk:t440-hookless-token-dv). A
                // default-mode run reads the point and the arms below decide as for any value;
                // elsewhere the way is left open, which decides nothing and holds in every
                // reading ([`crate::hookless::decides_symbolically`]).
                Some(old)
                    if (old.holds_hookless_literal() || value.holds_hookless_literal())
                        && (old == value
                            || crate::definedness::terms_apart_reading_free(None, old, value)
                                .is_none())
                        && !crate::hookless::decides_symbolically() =>
                {
                    next.open = true;
                }
                // So does one holding a constructor no written sentence states one value of,
                // only under kk:t400-ctor-functional's `one-value`
                // (`Term::constructor_resting_on_one_value`): owed here and asked once every
                // binding is merged, as the matcher's finish asks it; not read, the way is left
                // open.
                Some(old) if old == value => {
                    if let Some(symbol) = value.constructor_resting_on_one_value() {
                        owed.push(symbol);
                    }
                }
                // Two constructor-like terms that differ only at the two zero tokens of a Float
                // format are different values only under `written-sign`, the reading of
                // float-zero-literal-sign that names two zeros: the refutation below rests on
                // it, so it is asked here (`ReadingPair::separates`). A default-mode run takes
                // and records it, and the way is refuted; a strict run stops there, and work
                // outside a run withholds it, leaving the way open. The refutation rests also on
                // every free constructor decomposition above the two zeros (`c(0.0)` against
                // `c(-0.0)` on `c`'s injectivity), whose ground is asked as well
                // (`definedness::reading_pair_apart_read`): where it does not separate, the
                // way is left open.
                Some(old)
                    if old.attributes().constructor_like
                        && value.attributes().constructor_like
                        && (old.holds_reading_float() || value.holds_reading_float())
                        && matches!(
                            crate::definedness::terms_apart_reading_free_or_pair(None, old, value),
                            Err(Some(pair @ crate::term::head::ReadingPair::FloatZeroSigns))
                                if !crate::definedness::reading_pair_apart_read(
                                    None, old, value, pair,
                                )
                        ) =>
                {
                    next.open = true;
                }
                // Two other constructor-like terms that differ are different values on the ground
                // their difference rests on (`Term::constructor_like_terms_separate`): in every
                // reading of kk:t396-ctor-attribute-alone where some position is apart reading
                // nothing, under `constructors-unless-equated` where one rests on
                // `constructor{}()` alone (asked here, as the Float arm asks its reading), and
                // in no reading the default takes where every position rests on a no confusion
                // it states nothing of (asked too) or on none of kk:t396's readings (a
                // constructor against a domain value, t396 (13)). Not separated, the way is
                // left open.
                // That walk passes over a position apart only by a reading (`0.0` against
                // `-0.0`, two hookless literals). Where no other position separates them and
                // the search meets no pair apart reading nothing, two that hold such a value
                // are apart where the work takes that pair's reading the arms above did not
                // leave open, on it and on the decompositions above it
                // (`definedness::reading_pair_apart_read`).
                Some(old)
                    if old.attributes().constructor_like && value.attributes().constructor_like =>
                {
                    let separate = old.constructor_like_terms_separate(value)
                        || ((old.holds_reading_pair_value() || value.holds_reading_pair_value())
                            && matches!(
                                crate::definedness::terms_apart_reading_free_or_pair(
                                    None, old, value
                                ),
                                Err(Some(pair))
                                    if crate::definedness::reading_pair_apart_read(
                                        None, old, value, pair,
                                    )
                            ));
                    if separate {
                        return None;
                    }
                    next.open = true;
                }
                Some(_) => next.open = true,
                None => {
                    next.bindings.insert(variable.clone(), value.clone());
                }
            }
        }
        if !next.open
            && owed
                .iter()
                .any(|symbol| !symbol.attributes.constructor_one_value_read())
        {
            next.open = true;
        }
        next.reading = Some(next.reading.map_or(reading, |old| old.max(reading)));
        Some(next)
    }

    /// This way, left undecided by a part whose match is.
    fn opened(&self) -> Self {
        Self {
            open: true,
            ..self.clone()
        }
    }
}

/// One [`scan_list_pair`] problem: the pattern's blocks and runs of parts, the subject, and the
/// state of the placement search.
struct ListScan<'a> {
    mode: MatchMode,
    definition: &'a BackendDefinition,
    depth: usize,
    list: &'a Arc<ListDefinition>,
    head: Option<&'a OpaqueConcatHead>,
    blocks: &'a [Vec<Term>],
    parts: &'a [Vec<ListRun>],
    subject: &'a ListSubject,
    /// The solution the pair is solved from; each placement extends it.
    base: &'a CollectionSolution,
    /// The matches of item `offset` of block `block` against the subject's item at a position,
    /// by `(block, offset, position)`: each pair is matched at most once.
    items: std::collections::HashMap<(usize, usize, usize), std::rc::Rc<Ways>>,
    /// The starts at which each inner block fits, in increasing order, once asked.
    fits: Vec<Option<Vec<usize>>>,
    /// The block starts tried so far.
    tried: usize,
    /// Whether the scan stopped at [`MAX_LIST_PLACEMENTS`].
    stopped: bool,
    /// Whether the active request token cancelled during the scan (kept distinct from `stopped`
    /// so cancellation is never misreported as `MAX_LIST_PLACEMENTS`).
    cancelled: bool,
    /// Whether some placement was left undecided.
    open: bool,
    /// Whether an item's own collection problem stopped at its placement bound.
    nested_bounded: bool,
    found: Vec<CollectionSolution>,
}

impl ListScan<'_> {
    fn item_ways(&mut self, block: usize, offset: usize, position: usize) -> std::rc::Rc<Ways> {
        if let Some(found) = self.items.get(&(block, offset, position)) {
            return found.clone();
        }
        let found = std::rc::Rc::new(match_ways(
            self.mode,
            self.definition,
            &self.blocks[block][offset],
            self.subject.item(position),
            self.depth,
        ));
        self.nested_bounded |= found.bounded;
        self.items.insert((block, offset, position), found.clone());
        found
    }

    /// Whether some item of block `block` started at `start` is decided not to match.
    fn items_refuted(&mut self, block: usize, start: usize) -> bool {
        (0..self.blocks[block].len())
            .any(|offset| self.item_ways(block, offset, start + offset).refuted())
    }

    /// Whether block `block` may start at `start`: it fits, no subject part lies between its
    /// items, and no item is refuted there.
    fn fits_at(&mut self, block: usize, start: usize) -> bool {
        let len = self.blocks[block].len();
        if start + len > self.subject.len {
            return false;
        }
        if len > 1 && self.subject.part_within(start + 1, start + len - 1) {
            return false;
        }
        !self.items_refuted(block, start)
    }

    /// Whether an end block's items fail at the subject's end items, which are known (no subject
    /// part before or among them), so that no placement exists whatever the subject's parts
    /// hold.
    fn refuted_at_an_end(&mut self) -> bool {
        let n = self.subject.len;
        let first = self.blocks[0].len();
        if first > 0
            && first <= n
            && !self.subject.part_within(0, first - 1)
            && self.items_refuted(0, 0)
        {
            return true;
        }
        let last_block = self.blocks.len() - 1;
        let last = self.blocks[last_block].len();
        last > 0
            && last <= n
            && !self.subject.part_within(n - last + 1, n)
            && self.items_refuted(last_block, n - last)
    }

    /// The starts at which block `block` may be placed after the blocks in `starts`.
    fn candidates(&mut self, block: usize, starts: &[usize]) -> Vec<usize> {
        let last = self.blocks.len() - 1;
        let len = self.blocks[block].len();
        let n = self.subject.len;
        let earliest = starts
            .last()
            .map_or(0, |start| start + self.blocks[block - 1].len());
        if block == 0 {
            // Before the pattern's first part: at the subject's first item, with no part ahead.
            return if len > 0 && self.subject.part_within(0, 0) {
                Vec::new()
            } else {
                vec![0]
            };
        }
        if block == last {
            // After the pattern's last part: at the subject's last item, with no part beyond.
            return match n.checked_sub(len) {
                Some(start)
                    if start >= earliest
                        && !(len > 0 && self.subject.part_within(start + 1, n)) =>
                {
                    vec![start]
                }
                _ => Vec::new(),
            };
        }
        // An inner block (not empty): anywhere before the room the later blocks need.
        let later = self.blocks[block + 1..].iter().map(Vec::len).sum::<usize>();
        let Some(latest) = n.checked_sub(later + len) else {
            return Vec::new();
        };
        if earliest > latest {
            return Vec::new();
        }
        if self.fits[block].is_none() {
            let fits = (0..=n - len)
                .filter(|start| self.fits_at(block, *start))
                .collect::<Vec<_>>();
            self.fits[block] = Some(fits);
        }
        let fits = self.fits[block].as_ref().expect("computed above");
        let from = fits.partition_point(|start| *start < earliest);
        fits[from..]
            .iter()
            .copied()
            .take_while(|start| *start <= latest)
            .collect()
    }

    /// Place block `block` and the later ones after the blocks in `starts`, extending `way`.
    ///
    /// Each level places one block and recurses on the next, so the depth is the number of
    /// blocks. Invariant: the blocks in `starts` are placed at increasing, non-overlapping
    /// positions, each fits, and `way` merges their items' bindings.
    fn place(&mut self, block: usize, starts: &mut Vec<usize>, way: Way) {
        if block == self.blocks.len() {
            self.bind_parts(0, starts, way);
            return;
        }
        for start in self.candidates(block, starts) {
            if crate::stop::check_cancelled() {
                self.cancelled = true;
                return;
            }
            if self.stopped || self.cancelled {
                return;
            }
            // An inner block's candidates are the starts where it fits; an end block's one start
            // is checked here.
            if (block != 0 && block != self.blocks.len() - 1) || self.fits_at(block, start) {
                if self.tried == MAX_LIST_PLACEMENTS {
                    self.stopped = true;
                    return;
                }
                self.tried += 1;
                starts.push(start);
                self.place_items(block, 0, starts, way.clone());
                starts.pop();
            }
        }
    }

    /// Merge the items of block `block` (the last of `starts`) from `offset` on into `way`, one
    /// decided match each, then place the next block.
    fn place_items(&mut self, block: usize, offset: usize, starts: &mut Vec<usize>, way: Way) {
        if crate::stop::check_cancelled() {
            self.cancelled = true;
            return;
        }
        // A placement that is undecided already can only leave the result undecided, which it
        // is once one such placement is complete.
        if self.stopped || self.cancelled || (way.open && self.open) {
            return;
        }
        if offset == self.blocks[block].len() {
            self.place(block + 1, starts, way);
            return;
        }
        let start = *starts.last().expect("the block's start is pushed");
        let ways = self.item_ways(block, offset, start + offset);
        for (found, reading) in &ways.found {
            if let Some(next) = way.merge(found, *reading) {
                self.place_items(block, offset + 1, starts, next);
            }
        }
        if !ways.complete {
            self.place_items(block, offset + 1, starts, way.opened());
        }
    }

    /// Bind run of parts `run` and the later ones to the subject's cuts between the blocks
    /// placed at `starts`, extending `way`, and keep each complete placement.
    fn bind_parts(&mut self, run: usize, starts: &[usize], way: Way) {
        if crate::stop::check_cancelled() {
            self.cancelled = true;
            return;
        }
        if self.stopped || self.cancelled || (way.open && self.open) {
            return;
        }
        let Some(parts) = self.parts.get(run) else {
            if way.open {
                self.open = true;
            } else {
                let mut solution = self.base.clone();
                solution.matched.bind(&way.bindings);
                if let Some(reading) = way.reading {
                    solution.bindings = solution.bindings.max(reading);
                }
                self.found.push(solution);
            }
            return;
        };
        let from = starts[run] + self.blocks[run].len();
        let to = starts[run + 1];
        let cut = concat_list_runs(self.list, self.head, self.subject.cut(from, to));
        if let [ListRun::Part(part)] = parts.as_slice()
            && let TermKind::Variable(variable) = part.kind()
            && variable.sort == cut.sort()
        {
            if let Some(next) = way.merge(
                &Substitution::from([(variable.clone(), cut)]),
                Bindings::Forced,
            ) {
                self.bind_parts(run + 1, starts, next);
            }
            return;
        }
        let pattern = concat_list_runs(self.list, self.head, parts.clone());
        let ways = match_ways(self.mode, self.definition, &pattern, &cut, self.depth);
        self.nested_bounded |= ways.bounded;
        for (found, reading) in &ways.found {
            if let Some(next) = way.merge(found, *reading) {
                self.bind_parts(run + 1, starts, next);
            }
        }
        if !ways.complete {
            self.bind_parts(run + 1, starts, way.opened());
        }
    }
}

/// Every way the deferred pairs of a target pattern's match hold, as pattern matching reads
/// them: decided solutions, each a way the subject is an instance of the target by itself.
pub(crate) struct CollectionWays {
    /// The decided solutions, in the solver's stable sorted order.
    pub solutions: Vec<Substitution>,
    /// Whether they are every solution: a problem the solver could not decide whole, for some
    /// alternative, leaves this false and keeps the solutions it decided.
    pub complete: bool,
    /// Whether a list scan of the problem stopped at [`MAX_LIST_PLACEMENTS`]: the problem is
    /// incomplete for that counted reason (possibly beside others).
    pub bounded: bool,
}

/// The ways the deferred pairs `remainder` of a target pattern's `Implies` match hold from
/// `initial`, with the collection solver's decided solutions kept past an undecided alternative
/// ([`DecidedSolutions::Keep`]) and a list pattern with two or more parts placed on the subject
/// ([`ListPlacements::Scanned`]); without narrowing, the solver places no pattern entry in an
/// opaque part of the subject. Pattern matching (a search target, the state matcher) is the one
/// caller: rule application keeps the frame split ([`ListPlacements::Framed`]).
pub(crate) fn match_collection_ways_in_definition(
    definition: &BackendDefinition,
    initial: Substitution,
    remainder: &[(Term, Term)],
) -> CollectionWays {
    let solved = solve_collection_pairs(
        MatchMode::Implies,
        definition,
        initial,
        remainder,
        None,
        DecidedSolutions::Keep,
        ListPlacements::Scanned,
        CollectionMatchHint::default(),
    );
    CollectionWays {
        solutions: solved
            .found
            .into_iter()
            .map(|solution| {
                let (substitution, conditions) = solution.matched.into_parts();
                debug_assert!(
                    conditions.is_empty(),
                    "without narrowing the solver keeps no equation"
                );
                substitution
            })
            .collect(),
        complete: solved.complete,
        bounded: solved.bounded,
    }
}

struct ClosedMapImplicationProblem<'a> {
    pattern_definition: &'a Arc<MapDefinition>,
    pattern_entries: &'a Items<(Term, Term)>,
    subject_entries: &'a Items<(Term, Term)>,
    subject_rest: &'a Term,
}

impl ClosedMapImplicationProblem<'_> {
    fn enumerate(
        &self,
        subject_index: usize,
        selected: Vec<(usize, Vec<(Term, Term)>)>,
        solutions: &mut Vec<Vec<(Term, Term)>>,
    ) {
        if subject_index == self.subject_entries.len() {
            // The pattern's entries no subject entry selected: its tree with the selected ones
            // removed, last first so that the positions still to remove do not move.
            let selected_indices = selected
                .iter()
                .map(|(index, _)| *index)
                .collect::<BTreeSet<_>>();
            let remaining = selected_indices
                .iter()
                .rev()
                .fold(self.pattern_entries.clone(), |entries, &index| {
                    entries.remove_at(index).0
                });
            let mut equations = selected
                .into_iter()
                .flat_map(|(_, equations)| equations)
                .collect::<Vec<_>>();
            equations.push((
                self.subject_rest.clone(),
                Term::map_of_items(self.pattern_definition.clone(), remaining, None),
            ));
            solutions.push(equations);
            return;
        }

        let (subject_key, subject_value) = self
            .subject_entries
            .get(subject_index)
            .expect("below the number of subject entries");
        let used = selected
            .iter()
            .map(|(index, _)| *index)
            .collect::<BTreeSet<_>>();
        // Each level assigns subject entry `subject_index` to an unused pattern entry and recurses
        // on the next subject entry, so the depth is bounded by the number of subject entries.
        // Invariant: `selected` pairs each earlier subject entry with a distinct pattern entry.
        for (pattern_index, (pattern_key, pattern_value)) in self.pattern_entries.iter().enumerate()
        {
            if used.contains(&pattern_index) {
                continue;
            }
            let mut next = selected.clone();
            next.push((
                pattern_index,
                vec![
                    (subject_key.clone(), pattern_key.clone()),
                    (subject_value.clone(), pattern_value.clone()),
                ],
            ));
            self.enumerate(subject_index + 1, next, solutions);
        }
    }
}

/// Every result of `LIST.update(L, I, V)` at an index of `L` is a fixed point of updating at `I`
/// with `V`. Reuse the hook to refute a concrete result with a conflicting element or an
/// out-of-range index. This necessary condition is independent of `L`; satisfying it does not
/// solve for the base list.
///
/// It holds only where every `L` the pattern ranges over is updated at one of its indices:
/// outside them the update is the open point list-off-range (kk:t356-list-off-range: K's text
/// states neither a value nor its absence there), so under a reading that gives the update of a
/// shorter `L` a value, the pattern may match the subject, whatever the element at `I`. So the
/// refutation is made only under the reading `no-value`, which a default-mode run takes and
/// records (`open_point::answer_readings`). A strict run stops there, the `open(<parameter>)`
/// halt: unlike a definedness decider, a match has no opaque atom to carry the split, so the
/// step depends on the parameter. Work that holds in every reading leaves the match undecided.
pub(super) fn list_update_cannot_match(pattern: &Term, subject: &Term) -> bool {
    let TermKind::Application {
        symbol, arguments, ..
    } = pattern.kind()
    else {
        return false;
    };
    if symbol.attributes.hook.as_deref() != Some("LIST.update")
        || !symbol.attributes.is_computed()
        || !subject.attributes().constructor_like
        || !matches!(subject.kind(), TermKind::List { rest: None, .. })
    {
        return false;
    }
    let [_, index, value] = arguments.as_slice() else {
        return false;
    };
    // At a `total` symbol the update outside the indices of `L` is some list, which no
    // evaluation takes, so the pattern may match any list.
    if symbol.attributes.is_computed()
        && symbol
            .attributes
            .has_one_value(crate::term::OneValue::Exactly)
    {
        symbol.note_definedness_trusted();
        return false;
    }
    // false only declines to refute the match (an open point a strict run stops at included,
    // which the scope records); a stop is minted again by the caller's next poll.
    let conflicts = match evaluate_hook(
        "LIST.update",
        &[subject.clone(), index.clone(), value.clone()],
    ) {
        Ok(Ok(BuiltinResult::Bottom(_))) => true,
        Ok(Ok(BuiltinResult::Value(updated))) => {
            updated.attributes().constructor_like && updated != *subject
        }
        Ok(_) => false,
        Err(stop) => {
            stop.forgo_refinement();
            false
        }
    };
    // Every refutation rests on the update of a shorter `L` having no value: the reading
    // `no-value`, which only a default-mode run takes, recording it. The open region, a base
    // list shorter than the index, is always feasible: `L` is the pattern's own variable, which
    // no path condition constrains, so no solver check can exclude it. A subject that is its own
    // update is matched by value and takes none. The point is answered only where the update
    // conflicts, the one place the match depends on it: a strict scope's stop is minted by the
    // caller's poll (`rewrite::apply`, `open_point::stopped_since`).
    let point = crate::open_point::OpenPoint::LIST_OFF_RANGE;
    let reading = crate::open_point::chosen_reading(point, false);
    if conflicts && reading != Some(crate::open_point::NO_VALUE) {
        // A choice of another reading: the refutation, `no-value`'s, is not that reading's, and
        // the match refutes nothing there.
        return false;
    }
    conflicts
        && crate::open_point::answer_readings(point, &[reading]) == crate::open_point::Answer::Read
}

pub(super) enum PairRemainder {
    Left(Items<Term>),
    Right(Items<Term>),
}

/// The pairs of the first items of `left` and `right`, as many as the shorter has, and the
/// longer one's other items, cut from its tree: `O(k + log n)` for `k` pairs of sequences of up
/// to `n` items, so a pattern `ListItem(X) L` takes its frame from the subject's nodes.
pub(super) fn pair_prefix(
    left: &Items<Term>,
    right: &Items<Term>,
) -> (Vec<(Term, Term)>, Option<PairRemainder>) {
    let common = left.len().min(right.len());
    let pairs = left
        .range(..common)
        .cloned()
        .zip(right.range(..common).cloned())
        .collect();
    let remainder = if left.len() > common {
        Some(PairRemainder::Left(left.split_at(common).1))
    } else if right.len() > common {
        Some(PairRemainder::Right(right.split_at(common).1))
    } else {
        None
    };
    (pairs, remainder)
}

/// The pairs of the last items of `left` and `right`, as many as the shorter has, and the
/// longer one's other items, cut from its tree, as [`pair_prefix`] from the other end.
pub(super) fn pair_suffix(
    left: &Items<Term>,
    right: &Items<Term>,
) -> (Vec<(Term, Term)>, Option<PairRemainder>) {
    let common = left.len().min(right.len());
    let (left_extra, right_extra) = (left.len() - common, right.len() - common);
    let pairs = left
        .range(left_extra..)
        .cloned()
        .zip(right.range(right_extra..).cloned())
        .collect();
    let remainder = if left_extra > 0 {
        Some(PairRemainder::Left(left.split_at(left_extra).0))
    } else if right_extra > 0 {
        Some(PairRemainder::Right(right.split_at(right_extra).0))
    } else {
        None
    };
    (pairs, remainder)
}

pub(super) fn prepend(pair: (Term, Term), mut pairs: Vec<(Term, Term)>) -> Vec<(Term, Term)> {
    pairs.insert(0, pair);
    pairs
}

/// Whether `map`'s attributes show that it binds each of its keys once: a map term that binds a
/// key twice is neither constructor-like nor `ceil_free` (`Term::map`, `term::ceil_free`).
///
/// Two keys that differ only at domain values whose separation rests on a reading
/// (`head::ReadingPair`: hookless literals under kk:t440-hookless-token-dv's sentence (a), the
/// two zero tokens of a Float format under `written-sign`) are distinct values only under it,
/// so a constructor-like map with two keys or more holding one is not read so (it is not
/// `ceil_free` either).
pub(super) fn binds_each_key_once(map: &Term) -> bool {
    let reading_keys = matches!(map.kind(), TermKind::Map { entries, .. }
        if entries.len() > 1 && entries.summary().extra.holds_reading_pair_key());
    (map.attributes().constructor_like && !reading_keys) || map.ceil_free()
}

/// Whether `entries`, a map term's entries in their stored `(key, value)` order, bind some key
/// twice: the bindings of one key are adjacent there, so the summary's adjacent-key flag
/// (`collision`) says it without reading the entries.
fn repeats_a_key(entries: &Items<(Term, Term)>) -> bool {
    entries.summary().collision
}

/// The entries of a pattern map and of a subject map, split by their keys.
pub(super) struct CommonKeys<K, V>
where
    (K, V): Item,
{
    /// The pattern's and the subject's values of each key both bind, in key order.
    pub(super) values: Vec<(V, V)>,
    /// The pattern's entries whose key the subject does not bind, in key order.
    pub(super) pattern_only: Vec<(K, V)>,
    /// The subject's entries whose key the pattern does not bind, in key order: the subject's
    /// tree without the common keys' entries.
    pub(super) subject_only: Items<(K, V)>,
}

/// The keys `pattern` and `subject` bind both, syntactically, and the entries of each outside
/// them.
///
/// Both are entries in the stored order of a map term, `(key, value)` (`Term::map`), and neither
/// binds a key twice, so the keys of each are strictly increasing: each pattern key is found in
/// the subject by binary search, and the subject's other entries are the subject's tree with the
/// found entries removed, each removal a path copy that shares every node off its path. A step
/// that reads one binding of an `n`-entry map makes `O(log n)` key comparisons here and builds
/// `O(log n)` nodes.
pub(super) fn split_common_keys<'p, K: Ord + Clone + 'p, V: Clone + 'p>(
    pattern: impl IntoIterator<Item = &'p (K, V)>,
    subject: &Items<(K, V)>,
) -> CommonKeys<K, V>
where
    (K, V): Item,
{
    find_common_keys(pattern, subject).split(subject)
}

/// The keys `pattern` and `subject` bind both, as [`split_common_keys`] finds them, before the
/// subject's other entries are taken apart from them.
pub(super) struct FoundKeys<K, V> {
    /// As [`CommonKeys::values`].
    pub(super) values: Vec<(V, V)>,
    /// As [`CommonKeys::pattern_only`].
    pub(super) pattern_only: Vec<(K, V)>,
    /// The subject's indices of the common keys, increasing.
    found: Vec<usize>,
}

impl<K: Clone, V: Clone> FoundKeys<K, V>
where
    (K, V): Item,
{
    /// The split: the subject's other entries are its tree with the found entries removed,
    /// last first so that the positions of the ones still to remove do not move.
    pub(super) fn split(self, subject: &Items<(K, V)>) -> CommonKeys<K, V> {
        let Self {
            values,
            pattern_only,
            found,
        } = self;
        let subject_only = found.iter().rev().fold(subject.clone(), |entries, &index| {
            entries.remove_at(index).0
        });
        CommonKeys {
            values,
            pattern_only,
            subject_only,
        }
    }
}

impl FoundKeys<Term, Term> {
    /// Whether every key of `subject` outside the common ones is constructor-like: the subject's
    /// count of other keys (its summary's `symbolic_keys`) is all among the found entries, which
    /// are read by position, so the other entries are not read.
    pub(super) fn others_constructor_like(&self, subject: &Items<(Term, Term)>) -> bool {
        let found_symbolic = self
            .found
            .iter()
            .filter(|&&index| {
                subject
                    .get(index)
                    .is_some_and(|(key, _)| !key.attributes().constructor_like)
            })
            .count();
        subject.symbolic_keys() == found_symbolic
    }
}

/// The search half of [`split_common_keys`]: `O(log n)` key comparisons per pattern key and no
/// node of the subject built.
pub(super) fn find_common_keys<'p, K: Ord + Clone + 'p, V: Clone + 'p>(
    pattern: impl IntoIterator<Item = &'p (K, V)>,
    subject: &Items<(K, V)>,
) -> FoundKeys<K, V>
where
    (K, V): Item,
{
    let mut values = Vec::new();
    let mut pattern_only = Vec::new();
    let mut found = Vec::new();
    for (key, value) in pattern {
        match subject.search_by(|(subject_key, _)| subject_key.cmp(key)) {
            Ok(index) => {
                let (_, subject_value) = subject.get(index).expect("a found entry");
                values.push((value.clone(), subject_value.clone()));
                found.push(index);
            }
            Err(_) => pattern_only.push((key.clone(), value.clone())),
        }
    }
    FoundKeys {
        values,
        pattern_only,
        found,
    }
}

/// The elements a pattern set and a subject set hold both, syntactically, found by
/// [`find_common_elements`] before the subject's other elements are taken apart from them.
pub(super) struct FoundElements {
    /// The pattern's elements the subject does not hold, in the set's order.
    pub(super) pattern_only: Vec<Term>,
    /// The subject's indices of the common elements, increasing.
    found: Vec<usize>,
}

impl FoundElements {
    /// The subject's other elements: its tree with the found elements removed, last first so
    /// that the positions of the ones still to remove do not move. Each removal is a path copy
    /// that shares every node off its path, so `k` common elements of an `n`-element subject
    /// build `O(k log n)` nodes.
    pub(super) fn subject_only(&self, subject: &Items<Term>) -> Items<Term> {
        self.found
            .iter()
            .rev()
            .fold(subject.clone(), |elements, &index| {
                elements.remove_at(index).0
            })
    }

    /// Whether every element of `subject` outside the common ones is constructor-like: the
    /// subject's count of other elements (its summary's `symbolic_keys`) is all among the found
    /// elements, which are read by position, so the other elements are not read.
    pub(super) fn others_constructor_like(&self, subject: &Items<Term>) -> bool {
        let found_symbolic = self
            .found
            .iter()
            .filter(|&&index| {
                subject
                    .get(index)
                    .is_some_and(|element| !element.attributes().constructor_like)
            })
            .count();
        subject.symbolic_keys() == found_symbolic
    }
}

/// The elements of `pattern` that `subject` holds too, syntactically, each found by binary search
/// in the subject's tree: `O(log n)` comparisons per pattern element and no node of the subject
/// built. Both are a set's elements in its stored order with no element twice (`Term::set`), so
/// the found positions increase with the pattern's elements.
pub(super) fn find_common_elements<'p>(
    pattern: impl IntoIterator<Item = &'p Term>,
    subject: &Items<Term>,
) -> FoundElements {
    let mut pattern_only = Vec::new();
    let mut found = Vec::new();
    for element in pattern {
        match subject.search(element) {
            Ok(index) => found.push(index),
            Err(_) => pattern_only.push(element.clone()),
        }
    }
    FoundElements {
        pattern_only,
        found,
    }
}

/// The entries of one side of a map match that the other side's keys did not bind
/// syntactically, and that side's rest. The entries are a map's tree, so whether they hold a key
/// that is not constructor-like, and which, is read from its summary (`symbolic_keys`) and by
/// seeking the subtrees that count one, without reading the constructor-like keys.
pub(super) struct MapRemainder {
    pub(super) entries: Items<(Term, Term)>,
    pub(super) rest: Option<Term>,
}

impl MapRemainder {
    pub(super) fn new(entries: Items<(Term, Term)>, rest: Option<Term>) -> Self {
        Self { entries, rest }
    }

    /// The number of entries whose key is not constructor-like.
    pub(super) fn symbolic(&self) -> usize {
        self.entries.symbolic_keys()
    }

    pub(super) fn is_empty(&self) -> bool {
        self.entries.is_empty() && self.rest.is_none()
    }

    /// The map of these entries and this rest: the tree is kept as it is.
    pub(super) fn to_term(&self, definition: Arc<MapDefinition>) -> Term {
        Term::map_of_items(definition, self.entries.clone(), self.rest.clone())
    }
}

/// The pattern's side of [`MapRemainder`]: the pattern entries whose key the subject does not
/// bind syntactically, in the map's order, and the pattern's rest. They are the few entries a
/// pattern names, read one by one, so they stay a vector: most matches only pair them with the
/// subject's entries, and a map tree, whose summary clones every variable of the entries, is
/// built only when they are handed on as a term ([`Self::to_term`]).
pub(super) struct PatternMapRemainder {
    pub(super) entries: Vec<(Term, Term)>,
    pub(super) rest: Option<Term>,
    symbolic: usize,
}

impl PatternMapRemainder {
    /// `entries` must be in the map's order with pairwise different keys.
    pub(super) fn new(entries: Vec<(Term, Term)>, rest: Option<Term>) -> Self {
        let symbolic = entries
            .iter()
            .filter(|(key, _)| !key.attributes().constructor_like)
            .count();
        Self {
            entries,
            rest,
            symbolic,
        }
    }

    /// The number of entries whose key is not constructor-like.
    pub(super) fn symbolic(&self) -> usize {
        self.symbolic
    }

    /// The number of entries whose key is constructor-like.
    pub(super) fn concrete(&self) -> usize {
        self.entries.len() - self.symbolic
    }

    /// The first entry, in the map's order, whose key is not constructor-like.
    pub(super) fn first_symbolic(&self) -> Option<&(Term, Term)> {
        self.entries
            .iter()
            .find(|(key, _)| !key.attributes().constructor_like)
    }

    /// The map of these entries and this rest. The entries are in the map's order with distinct
    /// keys already, so `Term::map` keeps their order and builds the tree of
    /// [`MapRemainder::to_term`].
    pub(super) fn to_term(&self, definition: Arc<MapDefinition>) -> Term {
        Term::map(definition, self.entries.clone(), self.rest.clone())
    }
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;

    use super::*;
    use crate::counted::Counted;

    /// A pattern that binds one key of an `n`-entry subject finds it with at most the
    /// comparisons of one binary search per node on a path of the subject's tree
    /// (`Items::search_comparison_bound`, logarithmic in `n`), and the subject's other
    /// entries are its tree without the found one, a removal that compares only the adjacent
    /// keys of the nodes it rebuilds on one path (`Items::path_copy_comparison_bound`): one
    /// comparison per entry would mean the subject was scanned, reordered or rebuilt. A key the
    /// subject does not bind costs no more, and leaves the subject whole, sharing its tree.
    #[test]
    fn one_pattern_key_is_found_in_the_subject_by_binary_search() {
        const ENTRIES: u32 = 4096;
        let comparisons = Cell::new(0);
        let counted = |value| Counted {
            value,
            comparisons: &comparisons,
        };
        let subject = (1..=ENTRIES)
            .map(|index| (counted(2 * index), index))
            .collect::<Items<_>>();
        let bound = subject.search_comparison_bound();
        let values_of = |entries: &[(Counted<'_>, u32)]| -> Vec<u32> {
            entries.iter().map(|(key, _)| key.value).collect()
        };
        for (probe, bound_in_subject) in [
            (2, true),
            (ENTRIES, true),
            (2 * ENTRIES, true),
            (1, false),
            (ENTRIES + 1, false),
            (2 * ENTRIES + 1, false),
        ] {
            let pattern = [(counted(probe), 0)];
            comparisons.set(0);
            let found = find_common_keys(&pattern, &subject);
            let made = comparisons.get();
            assert!(
                made <= bound,
                "key {probe}: {made} comparisons, bound {bound}"
            );
            comparisons.set(0);
            let CommonKeys {
                values,
                pattern_only,
                subject_only,
            } = found.split(&subject);
            let made = comparisons.get();
            let path_bound = subject.path_copy_comparison_bound();
            assert!(
                made <= path_bound,
                "key {probe}: the split made {made} comparisons, bound {path_bound}"
            );
            if !bound_in_subject {
                assert!(subject_only.shares_root(&subject), "key {probe}");
            }
            let subject_only = subject_only.to_vec();
            let expected_rest: Vec<u32> = (1..=ENTRIES)
                .map(|index| 2 * index)
                .filter(|&key| key != probe)
                .collect();
            assert_eq!(values_of(&subject_only), expected_rest, "key {probe}");
            if bound_in_subject {
                assert_eq!(values, [(0, probe / 2)], "key {probe}");
                assert!(pattern_only.is_empty(), "key {probe}");
            } else {
                assert!(values.is_empty(), "key {probe}");
                assert_eq!(values_of(&pattern_only), [probe], "key {probe}");
            }
        }
    }

    /// The pattern's remainder held as a vector reads as the tree it replaced: the same counts
    /// of constructor-like and other keys, the same first symbolic entry, and the same map term,
    /// with and without a rest, so the pairs and deferrals built from it are the same.
    #[test]
    fn a_pattern_remainder_vector_reads_as_its_map_tree() {
        use crate::term::{CollectionSymbols, Sort, Variable};
        let definition = Arc::new(MapDefinition {
            symbols: CollectionSymbols {
                unit: "mapUnit".into(),
                element: "mapElement".into(),
                concat: "mapConcat".into(),
            },
            key_sort: Sort::simple("MapKey"),
            value_sort: Sort::simple("MapValue"),
            map_sort: "MapSort".into(),
            map_kind: crate::term::CollectionSortKind::Library,
        });
        let key = |name: &str| Term::raw_domain_value(Sort::simple("MapKey"), name);
        let key_variable = |name: &str| Term::variable(Variable::new(name, Sort::simple("MapKey")));
        let value = |name: &str| Term::variable(Variable::new(name, Sort::simple("MapValue")));
        let rest = Term::variable(Variable::new("REST", Sort::simple("MapSort")));
        let mut entries = [
            (key("a"), value("V1")),
            (key_variable("K1"), value("V2")),
            (key("b"), value("V3")),
            (key_variable("K2"), value("V4")),
        ];
        entries.sort_by(|left, right| left.0.cmp(&right.0));
        for length in 0..=entries.len() {
            for rest in [None, Some(rest.clone())] {
                let entries = entries[..length].to_vec();
                let vector = PatternMapRemainder::new(entries.clone(), rest.clone());
                let tree = MapRemainder::new(Items::from_vec(entries), rest);
                assert_eq!(vector.symbolic(), tree.symbolic(), "{length}");
                assert_eq!(
                    vector.concrete(),
                    tree.entries.len() - tree.symbolic(),
                    "{length}"
                );
                assert_eq!(
                    vector.first_symbolic(),
                    tree.entries.symbolic_keyed().next(),
                    "{length}"
                );
                assert_eq!(
                    vector.to_term(definition.clone()),
                    tree.to_term(definition.clone()),
                    "{length}"
                );
            }
        }
    }

    /// float-zero-literal-sign at the collection solver's two bindings of one variable: a
    /// placement that binds `X` to `0.0` in one part and to `-0.0` in another is refuted only
    /// where the work takes `written-sign`, which names two zeros. A default-mode run takes and
    /// records it and refutes the way; a strict run stops there, and work outside a run
    /// withholds, each leaving the way open. Bindings that differ elsewhere too (`pair(1.0,
    /// 0.0)` and `pair(2.0, -0.0)`), at a nonzero value, or at a zero of another format, are
    /// refuted with no reading, and one zero bound twice is one binding.
    #[test]
    fn two_bindings_of_one_variable_at_the_two_zeros_read_written_sign() {
        use crate::open_point::{
            OpenPoint, ParameterReading, ReadingMode, ReadingScope, WRITTEN_SIGN,
        };
        use crate::term::DomainKind;
        use k_rust_kore::names::BuiltinSort;
        let point = OpenPoint::FLOAT_ZERO_LITERAL_SIGN;
        let float_sort = Sort::builtin(BuiltinSort::Float);
        let float = |text: &str| Term::domain_value_of(DomainKind::Float, float_sort, text);
        let pair = Arc::new(crate::term::Symbol::constructor(
            "pair",
            vec![float_sort, float_sort],
            Sort::simple("Pair"),
        ));
        let pair_of = |left: &str, right: &str| {
            Term::application(
                Arc::clone(&pair),
                Vec::new(),
                vec![float(left), float(right)],
            )
        };
        let merged = |old: &Term, value: &Term| {
            let x = Variable::new("X", old.sort());
            let first = Substitution::from([(x.clone(), old.clone())]);
            let second = Substitution::from([(x, value.clone())]);
            Way::default()
                .merge(&first, Bindings::Forced)
                .expect("one binding")
                .merge(&second, Bindings::Forced)
                .map(|way| way.open)
        };
        let reading_free = [
            (float("0.0"), float("0.0"), Some(false)),
            (float("0.0"), float("1.0"), None),
            (float("0.0"), float("-0.0f"), None),
            (pair_of("1.0", "0.0"), pair_of("2.0", "-0.0"), None),
        ];
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let scope = ReadingScope::enter(mode);
            for (old, value, expected) in &reading_free {
                assert_eq!(merged(old, value), *expected, "{mode:?} {old:?} {value:?}");
            }
            assert_eq!(scope.opened(), None);
            assert_eq!(scope.readings(), Vec::new());
        }
        for (old, value) in [
            (float("0.0"), float("-0.0")),
            (pair_of("1.0", "-0.0"), pair_of("1.0", "0.0")),
        ] {
            {
                let scope = ReadingScope::enter(ReadingMode::Default);
                assert_eq!(merged(&old, &value), None, "{old:?} {value:?}");
                assert_eq!(scope.opened(), None);
                assert_eq!(
                    scope.readings(),
                    vec![ParameterReading::of(point, WRITTEN_SIGN)]
                );
            }
            {
                let scope = ReadingScope::enter(ReadingMode::Strict);
                assert_eq!(merged(&old, &value), Some(true), "{old:?} {value:?}");
                assert_eq!(scope.opened(), Some(point.into()));
                assert_eq!(scope.readings(), Vec::new());
            }
            let withholding = ReadingScope::withholding();
            assert_eq!(merged(&old, &value), Some(true), "{old:?} {value:?}");
            assert_eq!(withholding.opened(), None);
            assert!(withholding.readings().is_empty());
        }
    }

    /// Two bindings of one variable apart only at the two zeros below a free constructor's
    /// decomposition, `c(0.0)` and `c(-0.0)`, are different values only where the work takes
    /// `written-sign` and `c`'s injectivity holds: the refutation rests on the decomposition's
    /// ground as well as on the reading. A `c` no sentence equates is injective in every reading
    /// of kk:t396-ctor-attribute-alone (t396 (4)), so the way is refuted reading `written-sign`
    /// alone; one a written equation equates with a variable is injective only under the
    /// default `constructors-unless-equated` (t396 (4)), which a default run also records,
    /// refuting the way; one carrying `unit{}()` is injective under no reading the default
    /// takes (t396 (11)), so the way is left open after the default records that reading.
    #[test]
    fn two_bindings_at_the_two_zeros_below_a_decomposition_rest_on_its_ground() {
        use crate::open_point::{
            CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, ParameterReading, ReadingMode, ReadingScope,
            WRITTEN_SIGN,
        };
        use crate::term::DomainKind;
        use k_rust_kore::names::BuiltinSort;
        let sign = ParameterReading::of(OpenPoint::FLOAT_ZERO_LITERAL_SIGN, WRITTEN_SIGN);
        let float_sort = Sort::builtin(BuiltinSort::Float);
        let float = |text: &str| Term::domain_value_of(DomainKind::Float, float_sort, text);
        let free = crate::term::Symbol::constructor("c", vec![float_sort], Sort::simple("C"));
        let mut equated = free.clone();
        equated.attributes.equated_with_variable = true;
        let mut unit = free.clone();
        unit.attributes.unit_law = true;
        for (symbol, refuted, readings) in [
            (free, true, vec![sign]),
            (equated, true, vec![sign, CONSTRUCTORS_UNLESS_EQUATED]),
            (unit, false, vec![sign, CONSTRUCTORS_UNLESS_EQUATED]),
        ] {
            let symbol = Arc::new(symbol);
            let of =
                |text: &str| Term::application(Arc::clone(&symbol), Vec::new(), vec![float(text)]);
            let (old, value) = (of("0.0"), of("-0.0"));
            let x = Variable::new("X", old.sort());
            let scope = ReadingScope::enter(ReadingMode::Default);
            let way = Way::default()
                .merge(&Substitution::from([(x.clone(), old)]), Bindings::Forced)
                .expect("one binding")
                .merge(&Substitution::from([(x, value)]), Bindings::Forced);
            assert_eq!(way.is_none(), refuted, "{symbol:?}");
            let mut recorded = scope.readings().to_vec();
            recorded.sort_by_key(|reading| (reading.parameter, reading.reading));
            let mut expected = readings;
            expected.sort_by_key(|reading| (reading.parameter, reading.reading));
            assert_eq!(recorded, expected, "{symbol:?}");
        }
    }

    /// Two different constructor-like set elements are apart only where the ground of their
    /// difference separates them in the work's scope, not by their spelling alone
    /// (kk:t396-ctor-attribute-alone, krs/semantics/kore/texts/t396-ctor-attribute-alone/
    /// entry.toml reasons (4) and (11)). `a` and `b`, free constructors no sentence equates,
    /// are apart under every reading: both helpers separate them in either mode, reading
    /// nothing. `v`, which a sentence equates with a variable of its sort, heads no left side,
    /// so only the default `constructors-unless-equated` separates it from `a`: a default run
    /// records the reading, a strict run stops there and separates nothing. `u`, which carries
    /// `unit{}()`, is one the default states no no confusion of: the pair is separated in no
    /// scope, after the same ask. Where the helpers do not separate a pair, an element of the
    /// pattern is not held by no subject element (the matcher's `refutes` refutes nothing
    /// here), so no set match is refuted silently.
    #[test]
    fn constructor_like_set_elements_are_apart_only_where_their_ground_separates() {
        use crate::open_point::{
            CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, ReadingMode, ReadingScope,
        };
        use crate::term::Symbol;
        let sort = Sort::simple("SortS");
        let constant = |name: &str, build: fn(&mut Symbol)| {
            let mut symbol = Symbol::constructor(name, Vec::new(), sort);
            build(&mut symbol);
            Term::application(Arc::new(symbol), Vec::new(), Vec::new())
        };
        let a = constant("a", |_| {});
        let b = constant("b", |_| {});
        let v = constant("v", |symbol| symbol.attributes.equated_with_variable = true);
        let u = constant("u", |symbol| symbol.attributes.unit_law = true);
        let sorts = SortGraph::default();
        let decide = |other: &Term, mode| {
            let scope = ReadingScope::enter(mode);
            let pairwise = set_elements_pairwise_apart([&a, other], &sorts);
            let subject = [a.clone()].into_iter().collect::<Items<Term>>();
            let held_by_none =
                element_held_by_no_subject_element([other], &subject, |_, _| false).is_some();
            (pairwise, held_by_none, scope.readings(), scope.opened())
        };
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(decide(&b, mode), (true, true, vec![], None), "{mode:?}");
        }
        assert_eq!(
            decide(&v, ReadingMode::Default),
            (true, true, vec![CONSTRUCTORS_UNLESS_EQUATED], None)
        );
        assert_eq!(
            decide(&u, ReadingMode::Default),
            (false, false, vec![CONSTRUCTORS_UNLESS_EQUATED], None)
        );
        for other in [&v, &u] {
            assert_eq!(
                decide(other, ReadingMode::Strict),
                (
                    false,
                    false,
                    vec![],
                    Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into())
                ),
                "{other:?}"
            );
        }
    }

    /// A set of constructor-like elements and no rest holds no element twice only where each
    /// two of them are apart in every reading of kk:t396-ctor-attribute-alone, which this test
    /// asks nothing of: `{a, b}`, two free constructors no sentence equates, may not repeat, and
    /// neither may `{1, 2}`; `{1, c(1)}` may, as nothing makes a constructor apart from a
    /// domain value (t396 (13)), and so may `{a, v}`, apart only under a reading (`v` equated
    /// with a variable). A rest, or a symbolic element, may repeat as before. Nothing is read.
    #[test]
    fn a_set_side_may_repeat_unless_its_elements_are_apart_in_every_reading() {
        use crate::open_point::{ReadingMode, ReadingScope};
        use crate::term::Symbol;
        let sort = Sort::simple("SortS");
        let symbol = |name: &str, arity: usize| Symbol::constructor(name, vec![sort; arity], sort);
        let apply = |symbol: Symbol, arguments: Vec<Term>| {
            Term::application(Arc::new(symbol), Vec::new(), arguments)
        };
        let a = apply(symbol("a", 0), vec![]);
        let b = apply(symbol("b", 0), vec![]);
        let mut v = symbol("v", 0);
        v.attributes.equated_with_variable = true;
        let v = apply(v, vec![]);
        let one = Term::raw_domain_value(sort, "1");
        let two = Term::raw_domain_value(sort, "2");
        let c_one = apply(symbol("c", 1), vec![one.clone()]);
        let concat = Name::from("concat");
        let may_repeat = |elements: &[&Term], symbolic: usize, rest: Option<&Term>| {
            set_side_may_repeat(elements.iter().copied(), symbolic, rest, &concat)
        };
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let scope = ReadingScope::enter(mode);
            assert!(!may_repeat(&[&a, &b], 0, None), "{mode:?}");
            assert!(!may_repeat(&[&one, &two], 0, None), "{mode:?}");
            assert!(!may_repeat(&[&a], 0, None), "{mode:?}");
            assert!(may_repeat(&[&one, &c_one], 0, None), "{mode:?}");
            assert!(may_repeat(&[&a, &v], 0, None), "{mode:?}");
            assert!(may_repeat(&[&a, &b], 1, None), "{mode:?}");
            assert!(may_repeat(&[&a], 0, Some(&b)), "{mode:?}");
            assert_eq!(scope.readings(), Vec::new(), "{mode:?}");
            assert_eq!(scope.opened(), None, "{mode:?}");
        }
    }

    /// A set side's tree answers from its summary as its elements do: on every selection of up
    /// to four members of a mix of reading-free literals and other terms
    /// (`term::tests::apartness_members`), with and without a rest.
    #[test]
    fn a_set_side_tree_may_repeat_as_its_elements_do() {
        let members = crate::term::tests::apartness_members();
        let concat = Name::from("concat");
        let rest = Term::int(7);
        let count = members.len();
        for mask in 1_u32..(1 << count) {
            if mask.count_ones() > 4 {
                continue;
            }
            let mut selection: Vec<Term> = (0..count)
                .filter(|index| mask & (1 << index) != 0)
                .map(|index| members[index].clone())
                .collect();
            selection.sort();
            let symbolic = selection
                .iter()
                .filter(|element| !element.attributes().constructor_like)
                .count();
            let items = Items::from_vec(selection.clone());
            for rest in [None, Some(&rest)] {
                assert_eq!(
                    set_items_may_repeat(&items, rest, &concat),
                    set_side_may_repeat(selection.iter(), symbolic, rest, &concat),
                    "{selection:?} {rest:?}"
                );
            }
            assert_eq!(
                items.keys_are_reading_free_literals(),
                selection.iter().all(crate::term::reading_free_literal),
                "{selection:?}"
            );
        }
    }

    /// Exponential AC set backtracking aborts promptly when the active `CancellationToken` is
    /// cancelled, returning `None` (indeterminate) and recording `StopPhase::Matching`.
    #[test]
    fn cancellation_preempts_exponential_set_backtracking_promptly() {
        use crate::term::{CollectionSymbols, SetDefinition, SetSortKind};
        use k_rust_kore::kore::parser::parse_definition;
        use std::time::{Duration, Instant};

        let source = r#"[]
            module MAIN
                sort SortS{} [hasDomainValues{}()]
                sort SortSet{} []
            endmodule []"#;
        let syntax = parse_definition(source).expect("definition should parse");
        let backend =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let sort = Sort::simple("SortS");
        let def = Arc::new(SetDefinition {
            symbols: CollectionSymbols {
                concat: Name::from("LblSetConcat"),
                element: Name::from("LblSetItem"),
                unit: Name::from("LblSetUnit"),
            },
            element_sort: sort,
            list_sort: Name::from("SortSet"),
            set_kind: SetSortKind::Library,
        });
        // 12 distinct pattern variables plus one failing `Injection` element (`TermKind::Variable`
        // sorts before `TermKind::Injection` in `Term::set`'s canonical element order, so the
        // variables occupy indices 0..12 and the failing element sits at index 12) against 13
        // distinct subject elements forces 13! (> 6 billion) backtracking states without
        // cancellation.
        let subject_elements: Vec<Term> = (0..13)
            .map(|i| Term::injection(sort, sort, Term::raw_domain_value(sort, format!("{i}"))))
            .collect();
        let mut pattern_elements: Vec<Term> = (0..12)
            .map(|i| Term::variable(Variable::new(format!("V{i}"), sort)))
            .collect();
        pattern_elements.push(Term::injection(
            sort,
            sort,
            Term::raw_domain_value(sort, "impossible"),
        ));
        let pattern = Term::set(Arc::clone(&def), pattern_elements, None);
        let subject = Term::set(def, subject_elements, None);

        let token = crate::stop::CancellationToken::new();
        let cancel_token = token.clone();
        let started = Instant::now();
        let stopper = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(50));
            cancel_token.cancel();
        });
        let result = token.scope(|| {
            solve_collection_pairs_in_definition(
                MatchMode::Rewrite,
                &backend,
                Substitution::new(),
                &[(pattern, subject)],
                None,
            )
        });
        stopper.join().unwrap();
        let elapsed = started.elapsed();
        assert!(result.is_none(), "cancelled matching must return indeterminate");
        assert_eq!(token.stop_phase(), Some(crate::stop::StopPhase::Matching));
        assert!(
            elapsed < Duration::from_secs(2),
            "expected prompt preemption of AC backtracking, took {elapsed:?}"
        );
    }
}
