//! The Semantic IR and Definition IR: the two target-neutral IR levels between a
//! collected descriptor bundle and emitted K.
//!
//! [`SemanticTheory`] records KRS meaning after descriptor collection and name
//! resolution. [`DefinitionIr`] is the source-level K definition with generated
//! symbol and label names. Both share the level-generic shapes in [`ir_level`]
//! and one set of whole-program validators. [`k_surface`] holds the K-surface
//! facts that the `.k` printer and the k-rust adapter share.
//!
//! Identities, provenance, grammar and state shapes, and the one
//! [`krs_ir::SchemaVersion`] of every serialized contract come from `krs-ir`.
//! The author-facing facade and the front-end crates do not depend on this crate.

pub mod collection_operands;
pub mod definedness;
pub mod definition;
mod display;
pub mod failure_site;
pub mod ir_level;
mod ir_validation;
pub mod k_surface;
pub mod place;
pub mod semantic;
mod stable_text;

pub use collection_operands::{
    CollectionArityError, ListOperands, MapEntry, MapOperands, SetOperands,
};

pub use definition::{
    ConfigurationSentence, ContextAliasSentence, DeclarationPath, DefinitionApplicationRef,
    DefinitionClaim, DefinitionCondition, DefinitionEvaluationStep, DefinitionFailure,
    DefinitionFunctionContext, DefinitionIr, DefinitionMlPredicate, DefinitionModule,
    DefinitionProductionAttribute, DefinitionRuleBody, DefinitionRuleCondition,
    DefinitionRulePriority, DefinitionScopedBinder, DefinitionSentence, DefinitionSimplification,
    DefinitionSimplificationPriority, DefinitionSortRef, DefinitionTerm, DefinitionTermKind,
    DefinitionValidationError, DefinitionVariable, LabelId, LabelIdentity, ModuleRole,
    ProductionGroupIdentity, ProductionItem, ProductionSentence, RuleSentence, SubsortSentence,
    SymbolId, SymbolIdentity, SymbolKind, SyntaxSortSentence,
};
pub use ir_level::{
    DefinitionLevel, IrClaim, IrCondition, IrContextAlias, IrEvaluationResult, IrEvaluationStep,
    IrFunctionContext, IrLevel, IrMatchRestriction, IrMlKind, IrMlPredicate, IrPredicateRewrite,
    IrRestriction, IrRestrictionVariable, IrRewrite, IrRuleBody, IrRuleCondition, IrRulePriority,
    IrScopedBinder, IrSimplification, IrSimplificationPriority, IrSortRef, IrSubsort, IrTerm,
    IrTermKind, IrUnboundVariable, IrUnboundVariables, IrVariable, RuleBodyRef, SemanticLevel,
    SortParameterId,
};
pub use ir_validation::ValidationFailure;
pub use semantic::{
    SemanticApplicationRef, SemanticClaim, SemanticCondition, SemanticConfiguration,
    SemanticContextAlias, SemanticEvaluationStep, SemanticFailure, SemanticFunctionContext,
    SemanticMlPredicate, SemanticModule, SemanticNondetGroup, SemanticProduction,
    SemanticProductionAttribute, SemanticProductionItem, SemanticRule, SemanticRuleBody,
    SemanticRuleCondition, SemanticRuleLabel, SemanticRulePriority, SemanticScopedBinder,
    SemanticSimplification, SemanticSimplificationPriority, SemanticSort, SemanticSortRef,
    SemanticSubsort, SemanticTerm, SemanticTermKind, SemanticTheory, SemanticValidationError,
    SemanticVariable,
};
