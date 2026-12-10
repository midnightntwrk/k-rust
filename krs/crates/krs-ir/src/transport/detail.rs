//! Closed details for transport validation errors.

use crate::detail_macros::details;

details! {
    /// A transport field identified by local validation.
    TransportField {
        RustFieldIdentity => "Rust field identity",
        AssociativityGroups => "associativity groups",
        AssociativitySentences => "associativity sentences",
        CellColor => "cell color",
        CellContentSort => "cell content sort",
        CellDeclaration => "cell declaration",
        CellIdentityOwner => "cell identity owner",
        CellSortArgumentDiagnosticPath => "cell sort argument diagnostic path",
        ConfigurationDescriptor => "configuration descriptor",
        ConfigurationRootName => "configuration root name",
        ConfigurationRuleDescriptor => "configuration rule descriptor",
        ConfigurationRuleType => "configuration rule type",
        ConfigurationVariableBindings => "configuration variable bindings",
        ContextAliasDescriptor => "context alias descriptor",
        ContextAliasNameHere => "context alias name/here",
        ContextAliasBindings => "context-alias bindings",
        EmittedCellName => "emitted cell name",
        EmittedSiblingCellNames => "emitted sibling cell names",
        ExternalConfigurationVariableName => "external configuration variable name",
        ExternalConfigurationVariableNames => "external configuration variable names",
        FixedCellFields => "fixed cell fields",
        FormatFragments => "format fragments",
        HeadAnchoredRuleDescriptor => "head-anchored rule descriptor",
        HeadRuleBindings => "head-rule bindings",
        HeadRuleConfiguration => "head-rule configuration",
        HeadRuleExtraCells => "head-rule extra cells",
        HeadRuleSelectedCells => "head-rule selected cells",
        InitializerCellFields => "initializer cell fields",
        NestedCellDeclaration => "nested cell declaration",
        NestedCellDiagnosticPath => "nested cell diagnostic path",
        NestedInitializerChildren => "nested initializer children",
        PrecedenceChains => "precedence chains",
        PrecedenceGroups => "precedence groups",
        ProductionAttributeFamilies => "production attribute families",
        ProductionItems => "production items",
        ProductionRegex => "production regex",
        RuleApplicationRecordFields => "rule application record fields",
        RuleBindingSort => "rule binding sort",
        RuleBindings => "rule bindings",
        RuleLabel => "rule label",
        SelectedRuleCells => "selected rule cells",
        StrictnessFields => "strictness fields",
        Terminal => "terminal",
        FixedConfigurationDescriptor => "fixed configuration descriptor",
        NestedCellDescriptor => "nested cell descriptor",
        Color => "production color",
        Colors => "production colors",
        LexicalEntries => "lexical entries",
        LexicalName => "lexical name",
        LayoutRegexes => "layout regexes",
        RawSentenceText => "raw K sentence text",
        SpecModuleName => "spec module name",
        SpecModuleImport => "spec module import",
        RuleSubjectGroup => "rule subject group",
    }
}

details! {
    /// An expected stable namespace for a transport reference.
    TransportItemKind {
        Cell => "Cell",
        Claim => "Claim",
        Configuration => "Configuration",
        ConfigurationOrCell => "Configuration or Cell",
        ContextAlias => "ContextAlias",
        Context => "Context",
        Equation => "Equation",
        Rule => "Rule",
        Sort => "Sort",
        SortOrBuiltin => "Sort or builtin",
        SentenceMatchingRelationalItem => "sentence-matching relational item",
    }
}

details! {
    /// A state cell content validation failure.
    StateCellContentReason {
        DotKMissingProvenance => ".K is missing exact provenance",
        KCellSortMismatch => "KCell content sort must be builtin KSequence",
        InvalidKSequenceShell => "invalid K-sequence shell",
        InvalidExactKSequenceShell => "invalid exact K-sequence shell",
        InvalidVariableSort => "invalid variable sort",
        EmptyMapItemPayload => "map item form requires a nonempty payload",
        MapItemsWithoutContent => "map items require content or a frame",
        MapUpdateOnLeftSide => "map updates are result-only",
        RuleSubjectAndResultConfigurationsDiffer => "rule subject and result configurations differ",
        RuleWrapperAndStateFamilyDisagree => "rule wrapper and state family disagree",
        InvalidStandaloneDotKShell => "standalone .K has an invalid shell",
        InvalidStandaloneDotKPayload => "standalone .K must be empty",
        WrapperAndInitializerStateFamilyDisagree => "wrapper and initializer state family disagree",
        NeutralLeafNotTerm => "a kind-neutral initializer leaf holds one term",
        UndecidedInitializerLeaf => "a kind-neutral initializer leaf reached a stable descriptor undecided",
        UndecidedMainCandidate => "a main-variable candidate reached a stable descriptor undecided, or marks no main",
        MissingConfigurationHostOwner => "fixed configuration lacks a nominal host owner",
        MissingNestedCellHostOwner => "nested cell declaration lacks a nominal host owner",
        InvalidGroupCellEntry => "a nested cell entry is a binder, `_`, or fragment!",
        InvalidOptionalCellEntry => "an optional cell entry is `Some(..)` around a leaf or group entry, or `None`",
        InvalidInstanceEntry => "a collection instance is a cell record whose children are named once and whose rest is valid on its side",
    }
}

details! {
    /// A state term validation failure.
    ///
    /// The position reasons (a wildcard, an alias, alternatives, a `k::matches!`, a `let`, a
    /// closure, a `k::rewrite!`, or a claim-only, fragment, sort-test or turbofish term where it
    /// cannot stand) restate rows of the expander's position table (`krs_syntax::positions`),
    /// whose term walker refuses those constructs first, with the author's code. They are
    /// contracts between the expander and this transport: a descriptor that fails one was built
    /// by a KRS bug, which the collector reports under the internal
    /// `krs::collect::provenance-mismatch`.
    StateTermReason {
        EmptyMapRead => "a map read requires at least one entry",
        OneSidedAliasReusesResultFrame => "a one-sided context alias cannot reuse a result frame",
        UnexpectedAnonymousOccurrence => "anonymous occurrences are claim-subject-only",
        InvalidApplicationPathOrHeadClass => "application path keys or head class are invalid",
        BindingCatalogOrder => "binding catalog is not subject first-occurrence preorder",
        CellTypeRequiresRepeatedMultiplicity => "cell type requires repeated multiplicity",
        CircularityRequiresAnAllPathClaim => "circularity requires an all-path claim",
        UnexpectedClaimMetadata => "claim metadata is valid only on claims",
        InitializerClaimTerm => "claim-only terms are not allowed in initializers",
        MissingClaimMetadataOrLabel => "claims require typed metadata and an explicit label",
        ConfigurationRuleOrderedFallbackPriority => "configuration-rule ordered fallback priority",
        RuleTermKeyMismatch => "configuration-rule term path and semantic keys disagree",
        AliasHereContentOccurrence => "context alias HERE binding must occur exactly once in cell content",
        AliasHereBindingCount => "context alias must select exactly one ordinary HERE binding",
        AliasFrameBindingMismatch => "context-alias frame binding has the wrong structural kind or occurrence",
        AliasBindingCatalogMismatch => "context-alias structural binding catalog does not match its frames",
        DuplicateAliasBinding => "duplicate context-alias binding",
        DuplicateFragmentChildField => "fragment! child field occurs more than once",
        EmptyOrNonNominalFragment => "fragment! requires a nonempty nominal cell declaration",
        EmptyFragment => "fragment! requires at least one child field",
        InitializerFragment => "fragment! terms are not allowed in initializers",
        FrameFormIsInvalidOnThisRuleSide => "frame form is invalid on this rule side",
        UndeclaredHeadRuleExtraBinding => "head-rule extra references an undeclared binding",
        HeadRuleHeaderOwnership => "head-rule header ownership",
        HeadRuleComputationItems => "head-rule computation-cell items: a term table's head is one rewritten item",
        HeadRuleOrderedFallbackPriority => "head-rule ordered fallback priority",
        InvalidNondetGroup => "nondet group outside a transition or with an invalid identifier",
        InvalidSkippedOperand => "skipped_operand reason outside a transition or an equation, or empty",
        HeadRuleRequiresProvenanceKey => "head-rule requires provenance key",
        HeadRuleStructuralProvenanceKey => "head-rule structural provenance key",
        NonCanonicalIntegerLiteral => "integer literal is not a canonical signed decimal",
        InvalidAnonymousSort => "invalid anonymous sort",
        InvalidLexemeSort => "invalid lexeme sort",
        EmptyLexemeText => "lexeme text must not be empty",
        InvalidSortTestSort => "invalid is! or project! sort",
        InvalidApplicationTarget => "invalid application target",
        InvalidCellSortArgument => "invalid cell sort argument",
        InvalidClaimBinderSort => "invalid claim binder sort",
        InvalidCompilerOwnedBuiltinToken => "invalid compiler-owned builtin token",
        InvalidClaimBinderCatalog => "invalid, duplicate, or uncatalogued claim binder",
        InvalidRuleExistential => "existential binders and ensures conditions are allowed only on transitions and claims, with distinct names that do not shadow a subject binding",
        InvalidRuleFresh => "fresh binders are allowed only on transitions, with distinct names that do not shadow a subject binding or an existential",
        MapReadCellProvenanceKey => "map read cell provenance key",
        MapUpdateCellProvenanceKey => "map update cell provenance key",
        OrdinaryCellRewriteProvenanceKey => "ordinary cell rewrite provenance key",
        InvalidListCell => "a cons-list cell's provenance keys disagree, or its rests do not pair: the anonymous `..` is on both sides or neither",
        InvalidRuleApplicationKeysOrHeadClass => "rule application keys or head class are invalid",
        RuleVariableBindingIsNotATerm => "rule variable binding is not a term",
        ConfigurationSimplification => "simplifications cannot have configuration rewrite bodies",
        ConfigurationStaticAlias => "static alias and desugar clauses cannot have configuration rewrite bodies",
        SubjectFrameBindingKind => "subject frame binding has the wrong structural kind",
        UnsupportedCellMultiplicity => "unsupported cell multiplicity",
        UnsupportedRepeatedCellCollection => "unsupported repeated-cell collection type",
        VariableKeyOrBindingMismatch => "variable keys disagree or the binding is undeclared",
        WildcardsAreAllowedOnlyInRuleSubjects => "wildcards are allowed only in rule subjects",
        KeptRestOutsideListCellRoot => "an unnamed list rest stands only as the rest of a `cells!` list cell's root brackets, in a rule's or claim's subject or result",
        WildcardsAreNotAllowedInInitializers => "a wildcard stands in an initializer only in a `let` or `k::matches!` pattern",
        AliasPrimaryProvenanceMismatch => "wrong context-alias primary provenance",
        TrustedClaimWithCircularity => "a trusted claim cannot also be a circularity",
        PatternAsOutsideLeftHandSide => "`name @ pattern` (#as) is allowed only in left-hand sides",
        InitializerPatternAs => "`name @ pattern` (#as) is not allowed in initializers",
        PatternOrOutsideLeftHandSide => "`A | B` or-patterns (#Or) are allowed only in left-hand sides",
        MapPatternOutsidePattern => "a map pattern `map![k -> v, ..]` (K's `(K |-> V) REST`) stands only in a left-hand side or a local pattern",
        MalformedMapPattern => "a map pattern holds at least one entry, and its rest is a variable or `_`",
        InitializerPatternOr => "`A | B` or-patterns (#Or) stand in an initializer only in a `k::matches!` pattern",
        RecordUpdateBase => "the base of a record update is a rule's binder, or an initializer's value, outside a pattern",
        InvalidReadableClaim => "a readable claim is a cell-record clause with claim metadata of the claim roles, and a transition has none",
        PatternPartWrites => "a pattern's part is a set of states, a claim subject with no result: it writes no cell",
        MatchesInPattern => "`k::matches!` (:=K) is a Bool test, allowed only in results and conditions",
        LetInPattern => "a `let` block (#let) is a term, allowed only in results and conditions",
        ClosureInPattern => "an `ml::exists` closure (#Exists) is a predicate, allowed only in conditions and predicate simplifications",
        InitializerClosure => "an `ml::exists` closure (#Exists) is not allowed in initializers",
        RewriteOutsideSingleBodyRule => "`k::rewrite!` (K's local =>) is allowed only in the subject of a single-body rule",
        NestedRewrite => "`k::rewrite!` cannot occur inside another rewrite",
        SingleBodyRuleWithoutRewrite => "a single-body rule has no result and must contain a `k::rewrite!`",
        InvalidEvaluationStep => "a heat or cool key is allowed only on a transition without priority, nondet group, anywhere marker, or fresh binders, with the heat, cool, hole, and result-sort roles",
        InitialRequiresMultiplicity => "`initial` requires an optional or collection multiplicity",
        InvalidReadableStateExtra => "a readable optional or collection extra names its cell once, with a subject state and an optional result",
        GroupSubjectClaim => "a claim is about its definition's whole configuration, so its subject is never a cell group",
        CellOutsideGroupSubject => "a sentence about a cell group names only cells of a group, never a cell the configuration declares",
    }
}

details! {
    /// A grammar production validation failure.
    GrammarProductionReason {
        AliasFunctionMetadata => "alias and desugar metadata cannot be combined with function metadata",
        InternalProgramMetadata => "`internal` cannot be combined with `program`",
        PreferAvoidMetadata => "`prefer` cannot be combined with `avoid`",
        MemoWithoutFunction => "`memo` requires function metadata",
        FreshGeneratorWithoutFunction => "`fresh_generator` requires function metadata",
        SmtWithoutFunction => "`smtlib` and `smt_hook` require function metadata",
        UnderspecifiedWithoutTotal => "`underspecified` requires total function metadata",
        EmptyUnderspecifiedReason => "`underspecified` requires a nonempty reason",
        SkippedOperandWithoutFunction => "`skipped_operand` requires function metadata",
        EmptySkippedOperandReason => "`skipped_operand` requires a nonempty reason",
        AssumedWithoutTotal => "`assumed` requires total function metadata",
        EmptyAssumedReason => "`assumed` requires a nonempty reason",
        EndWithoutFunction => "a declared end's metadata requires function metadata",
        EndWithoutItem => "a declared end's metadata names its declaring item",
        InvalidSmtlibSymbol => "an `smtlib` symbol is an SMT-LIB simple symbol",
        InvalidSmtTemplate => "an `smt_hook` template is nonempty text and placeholders that name nonterminal fields",
        ListMetadata => "syntactic-list metadata belongs on a constructor production without function, token, bracket, alias, or desugar metadata",
        BracketConstructorField => "bracket nonterminal cannot claim a constructor field",
        BracketFieldName => "bracket nonterminal field must be `value`",
        BracketOwnerResultSortMismatch => "bracket owner and result sorts must be identical",
        BracketOwnerShape => "bracket owner requires bracket metadata and one nonterminal",
        BracketSortMismatch => "bracket owner, result, and value sorts must be identical",
        BracketRegexItem => "bracket production cannot contain regex items",
        BracketConstructorTemplate => "bracket production cannot have a constructor-template key",
        BracketMetadataShape => "bracket production must contain only bracket metadata",
        ConstructorHasTokenOrBracketMetadata => "constructor has token or bracket metadata",
        MissingConstructorFieldKey => "constructor nonterminal lacks its field declaration key",
        ConstructorOwnerMetadata => "constructor owner cannot carry token or bracket metadata",
        ConstructorRegexItem => "constructor production cannot contain a regex item",
        FormatWithoutConstructorSyntax => "format metadata requires explicit constructor syntax",
        HookWithoutTotalFunction => "hook metadata requires a total function production",
        ProjectHookWithoutFunction => "project hook metadata requires a function production",
        NominalTokenRegexGuards => "nominal token regex cannot carry precede/follow guards",
        ShortPrecedenceChain => "precedence chain requires at least two groups",
        TokenOrBracketOwnerKind => "token and bracket owners must be authored sorts",
        TokenOwnerShape => "token owner requires one regex or terminal item and token metadata",
        TokenSyntaxTemplate => "token production cannot have a syntax-template key",
        TokenRegexItemCount => "token production must contain exactly one regex or terminal item",
        TokenMetadataShape => "token production must contain only token metadata",
        TokenOutsideCarrier => "token productions travel only in a token carrier",
        TokenCarrierOwner => "every production of a token carrier must be a token production of one sort",
        TerminalTokenPrecedence => "`prec` applies only to regex token productions",
        TotalWithoutFunction => "total metadata requires function metadata",
        AliasDesugarMetadata => "a production is an alias or a desugar, not both",
    }
}

details! {
    /// A grammar application validation failure.
    GrammarApplicationReason {
        ListOperationHasInvalidArity => "List operation has invalid arity",
        ListOperationsAcceptPositionalArgumentsOnly => "List operations accept positional arguments only",
        MapOperationHasInvalidArity => "Map operation has invalid arity",
        MapOperationsAcceptPositionalArgumentsOnly => "Map operations accept positional arguments only",
        SetOperationHasInvalidArity => "Set operation has invalid arity",
        SetOperationsAcceptPositionalArgumentsOnly => "Set operations accept positional arguments only",
        TokenOperationHasInvalidArity => "token conversion has invalid arity",
        TokenOperationsAcceptPositionalArgumentsOnly => "token conversions accept positional arguments only",
        UnappliedListOperation => "a List operation must be an applied term head",
        UnappliedMapOperation => "a Map operation must be an applied term head",
        UnappliedSetOperation => "a Set operation must be an applied term head",
        UnappliedTokenOperation => "a token conversion must be an applied term head",
        BareConstructorArguments => "a bare-reference constructor must have no arguments",
        DuplicateNamedField => "named field occurs more than once",
        StructuralMapApplication => "structural-only Map operation used as an application head",
    }
}

details! {
    /// A grammar term validation failure.
    ///
    /// The position reasons (a wildcard, an alias, alternatives, a `k::matches!`, a `let`, a
    /// closure, a `k::rewrite!`, or a claim-only, fragment, sort-test or turbofish term where it
    /// cannot stand) restate rows of the expander's position table (`krs_syntax::positions`),
    /// whose term walker refuses those constructs first, with the author's code. They are
    /// contracts between the expander and this transport: a descriptor that fails one was built
    /// by a KRS bug, which the collector reports under the internal
    /// `krs::collect::provenance-mismatch`.
    GrammarTermReason {
        UnexpectedClaimTerm => "claim-only term used outside a whole-configuration claim",
        InvalidCompilerOwnedBuiltinToken => "invalid compiler-owned builtin token",
        EmptyOrNonNominalFragment => "fragment! requires a nonempty nominal cell declaration",
        CellTermInConstant => "a constant's value is a ground constructor term, which holds no cell term",
        InvalidExplicitRuleLabel => "invalid explicit rule label",
        InvalidPriorityKind => "priority must be an equation priority or transition ordered fallback",
        InvalidNondetGroup => "nondet group outside a transition or with an invalid identifier",
        InvalidSkippedOperand => "skipped_operand reason outside a transition or an equation, or empty",
        InvalidAnywhereRule => "anywhere marker outside a transition, or beside a priority or nondet group",
        InvalidRuleExistential => "existential binders and ensures conditions are allowed only on transitions and claims, with distinct non-empty binder names",
        InvalidRuleFresh => "fresh binders are allowed only on transitions that are not anywhere rules, with distinct non-empty binder names",
        UnexpectedSimplificationMetadata => "simplification metadata is supported only on simplifications",
        MissingSimplificationMetadata => "simplification sentence lacks simplification metadata",
        StaticAliasRequires => "static alias and desugar clauses cannot carry requires conditions",
        WildcardsAreAllowedOnlyInRuleSubjects => "wildcards are allowed only in rule subjects",
        KeptRestOutsideListCellRoot => "an unnamed list rest stands only as the rest of a `cells!` list cell's root brackets, in a rule's or claim's subject or result",
        EmptyLexemeText => "lexeme text must not be empty",
        InvalidMatchRestriction => "concrete, symbolic, and smt_lemma keys are allowed only on equations and simplifications, once each, with distinct non-empty binder names",
        InvalidUnboundVariables => "unbound_variables is allowed only on desugar clauses, listing distinct names the subject does not bind and the result uses, or `_` for the result's wildcards",
        PatternAsOutsideLeftHandSide => "`name @ pattern` (#as) is allowed only in left-hand sides",
        PatternOrOutsideLeftHandSide => "`A | B` or-patterns (#Or) are allowed only in left-hand sides",
        MapPatternOutsidePattern => "a map pattern `map![k -> v, ..]` (K's `(K |-> V) REST`) stands only in a left-hand side or a local pattern",
        MalformedMapPattern => "a map pattern holds at least one entry, and its rest is a variable or `_`",
        RecordUpdateBase => "the base of a record update is a rule's binder, or an initializer's value, outside a pattern",
        MatchesInPattern => "`k::matches!` (:=K) is a Bool test, allowed only in results and conditions",
        LetInPattern => "a `let` block (#let) is a term, allowed only in results and conditions",
        InvalidFunctionContext => "a function context is allowed only on an equation that declares every binder, framed by an anonymous configuration remainder, with distinct context binders",
        ClosureInPattern => "an `ml::exists` closure (#Exists) is a predicate, allowed only in conditions and predicate simplifications",
        InvalidPredicateRule => "a predicate rule (`ml::Predicate` subject and result) is allowed only on a simplification",
        RewriteOutsideSingleBodyRule => "`k::rewrite!` (K's local =>) is allowed only in the subject of a single-body rule",
        NestedRewrite => "`k::rewrite!` cannot occur inside another rewrite",
        SingleBodyRuleWithoutRewrite => "a single-body rule has no result and must contain a `k::rewrite!`",
        InvalidEvaluationStep => "a heat or cool key is allowed only on a transition without priority, nondet group, anywhere marker, or fresh binders, with the heat, cool, hole, and result-sort roles",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{GrammarTransportError, ItemKind, StateTransportError};

    #[test]
    fn field_and_expected_namespace_displays_are_stable() {
        assert_eq!(
            StateTransportError::ItemKind {
                field: TransportField::CellIdentityOwner,
                expected: TransportItemKind::ConfigurationOrCell,
                actual: ItemKind::Sort,
            }
            .to_string(),
            "cell identity owner item kind mismatch: expected Configuration or Cell, found sort"
        );
        assert_eq!(
            GrammarTransportError::DuplicateValue(TransportField::RuleBindings).to_string(),
            "rule bindings contains a duplicate"
        );
    }

    #[test]
    fn state_reason_displays_are_stable() {
        assert_eq!(
            StateTransportError::InvalidCellContent(StateCellContentReason::KCellSortMismatch)
                .to_string(),
            "invalid cell content: KCell content sort must be builtin KSequence"
        );
        assert_eq!(
            StateTransportError::InvalidTerm(StateTermReason::InvalidAnonymousSort).to_string(),
            "invalid term: invalid anonymous sort"
        );
        // Where the sentence is known, the term's refusal names it.
        let refused = StateTransportError::InvalidTerm(StateTermReason::InvalidAnonymousSort);
        assert_eq!(
            [
                crate::ItemKind::Configuration,
                crate::ItemKind::Rule,
                crate::ItemKind::Claim,
                crate::ItemKind::Context,
                crate::ItemKind::ContextAlias,
            ]
            .map(|item| refused
                .in_sentence(item)
                .split(':')
                .next()
                .unwrap()
                .to_owned()),
            [
                "invalid initializer term",
                "invalid rule term",
                "invalid claim term",
                "invalid context term",
                "invalid context alias term",
            ]
        );
        assert_eq!(
            StateTransportError::CellOwnerMismatch.in_sentence(crate::ItemKind::Rule),
            "cell identity owner mismatch"
        );
    }

    #[test]
    fn grammar_reason_displays_are_stable() {
        assert_eq!(
            GrammarTransportError::InvalidProduction(
                GrammarProductionReason::MissingConstructorFieldKey
            )
            .to_string(),
            "invalid production: constructor nonterminal lacks its field declaration key"
        );
        assert_eq!(
            GrammarTransportError::InvalidApplication(
                GrammarApplicationReason::DuplicateNamedField
            )
            .to_string(),
            "invalid application: named field occurs more than once"
        );
        assert_eq!(
            GrammarTransportError::InvalidTerm(GrammarTermReason::UnexpectedClaimTerm).to_string(),
            "invalid term: claim-only term used outside a whole-configuration claim"
        );
    }
}
