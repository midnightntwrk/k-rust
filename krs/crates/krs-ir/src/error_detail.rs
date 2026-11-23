//! Closed fields and reasons for target-neutral IR validation errors.

use crate::detail_macros::details;

details! {
    /// A required stable-identity component.
    IdentityComponent {
        CargoName => "cargo_name",
        CargoSource => "cargo_source",
        CargoVersion => "cargo_version",
        ItemName => "item_name",
        KNamespace => "k_namespace",
        ModulePath => "module_path",
    }
}

details! {
    /// A path-free IR identity namespace.
    IrIdentityKind {
        LabelId => "label_id",
        ModuleId => "module_id",
        ProductionFieldId => "production_field_id",
        ProductionGroupId => "production_group_id",
        SemanticId => "semantic_id",
        SourceMapKey => "source_map_key",
        SymbolId => "symbol_id",
    }
}

details! {
    /// A target-neutral IR field or collection named by local validation.
    IrField {
        CellColor => "cell color",
        CellName => "cell name",
        ConfigurationPatternCells => "configuration pattern cells",
        ConfigurationRewriteClauses => "configuration rewrite clauses",
        ConfigurationRoot => "configuration root",
        ConfigurationVariableName => "configuration variable name",
        ContextAliasIdentity => "context alias identity",
        ContextAliasNameHere => "context alias name/HERE",
        DuplicateExternalConfigurationVariable => "duplicate external configuration variable",
        FollowRegex => "follow regex",
        InitializerChildren => "initializer children",
        LabelName => "label name",
        LexicalName => "lexical name",
        MultipleMainConfigurationVariables => "multiple main configuration variables",
        NestedCellChildren => "nested cell children",
        PrecedeRegex => "precede regex",
        ProductionGroupName => "production group name",
        ProductionRegex => "production regex",
        ProductionTerminal => "production terminal",
        StrictnessContextAliasReference => "strictness context alias reference",
        SymbolName => "symbol name",
        TokenValue => "token value",
        TopLevelCells => "top-level cells",
        RawSentenceText => "raw K sentence text",
    }
}

details! {
    /// A semantic identity namespace that must not contain duplicates.
    SemanticIdentityKind {
        Cell => "cell",
        Configuration => "configuration",
        Declaration => "declaration",
        Initializer => "initializer",
        Module => "module",
    }
}

details! {
    /// A production attribute family that must not occur twice.
    ProductionAttributeFamily {
        Alias => "alias",
        Avoid => "avoid",
        Bracket => "bracket",
        Format => "format",
        Function => "function",
        Group => "group",
        Hook => "hook",
        Strictness => "strictness",
        Token => "token",
        Total => "total",
        Internal => "internal",
        Program => "program",
        Color => "color",
        Prefer => "prefer",
        Overload => "overload",
        Private => "private",
        Memo => "memo",
        ListCons => "list cons",
        ListTerminator => "list terminator",
        FreshGenerator => "fresh generator",
        Smt => "smt",
        Desugar => "desugar",
        Underspecified => "underspecified",
        SkippedOperand => "skipped operand",
        Assumed => "assumed",
        End => "end",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{GrammarShapeError, IdentityError, IrIdentityError, StateShapeError};

    #[test]
    fn identity_detail_displays_are_stable() {
        assert_eq!(
            IdentityError::EmptyComponent(IdentityComponent::CargoName).to_string(),
            "identity component `cargo_name` is empty",
        );
        assert_eq!(
            IrIdentityError::Empty(IrIdentityKind::SourceMapKey).to_string(),
            "source_map_key must not be empty",
        );
    }

    #[test]
    fn field_and_namespace_displays_are_stable() {
        assert_eq!(
            StateShapeError::EmptyCollection(IrField::ConfigurationRewriteClauses).to_string(),
            "configuration rewrite clauses must not be empty",
        );
        assert_eq!(
            GrammarShapeError::EmptyText(IrField::ProductionRegex).to_string(),
            "production regex must not be empty",
        );
    }
}
