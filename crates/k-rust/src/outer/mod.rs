//! Outer syntax owns the AST, recursive-descent parser, Markdown fence machine, source loader, checks, and lowering.
//! Each algorithm is measured by whole load time; no dedicated counter.
//!
//! The unlowered AST and parser for user-authored `.k` files.

mod ast;
mod checks;
mod loader;
mod lower;
mod markdown;
mod parser;
mod sections;
mod virtual_path;

pub use ast::*;
pub use checks::{check_brackets, check_list_declarations};
pub use loader::{
    InputAddressing, LoadError, LoadOptions, LoadedDefinition, LoadedParts,
    PreparedModuleDeclaration, ResolvedSource, SourceResolver, SyntaxModule, load,
    load_for_compilation, load_for_compilation_timed, load_import_closure_timed, load_structured,
    load_with_options, load_with_options_timed, load_with_prepared_base,
    load_with_prepared_base_timed, prepared_module_declarations, resolve_syntax_module,
};
pub use lower::lower;
pub use markdown::{
    ExtractedKCode, MarkdownError, MarkdownWarning, extract_fenced_k_code,
    extract_fenced_k_code_with_map,
};
pub use parser::{ParseError, parse, parse_with_comments};
pub use sections::{
    MIN_RULE_DASHES, SectionHeader, SourceSections, git_blob_id, section_headers, source_sections,
};
pub use virtual_path::normalize_virtual_path;
