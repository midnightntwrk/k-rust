use crate::kore::ast::{Definition, Module};
use crate::kore::lexer::TokenKind;

use super::{ModuleAttributeSpans, ParseError, Parser};

impl Parser<'_> {
    pub(super) fn module(&mut self) -> Result<Module, ParseError> {
        self.expect(TokenKind::Module)?;
        let name = self.expect(TokenKind::Id)?.text.to_owned();
        let mut sentences = Vec::new();
        let mut spans = Vec::new();
        let track_attributes = self.attribute_spans.is_some();
        let mut sentence_attributes = Vec::new();
        while !self.at(TokenKind::EndModule) {
            let Some(first) = self.peek() else {
                return Err(self.expected(TokenKind::EndModule));
            };
            sentences.push(self.sentence()?);
            spans.push(first.offset..self.consumed_end());
            // Every sentence form ends with its attribute list, so the list just read is this
            // sentence's own.
            if track_attributes {
                sentence_attributes.push(self.last_attributes.clone());
            }
        }
        if let Some(modules) = &mut self.spans {
            modules.push(spans);
        }
        self.expect(TokenKind::EndModule)?;
        let attributes = self.attributes()?;
        if let Some(spans) = &mut self.attribute_spans {
            spans.modules.push(ModuleAttributeSpans {
                sentences: sentence_attributes,
                module: self.last_attributes.clone(),
            });
        }
        Ok(Module {
            name,
            sentences,
            attributes,
        })
    }

    pub(super) fn definition(&mut self) -> Result<Definition, ParseError> {
        let attributes = self.attributes()?;
        if let Some(spans) = &mut self.attribute_spans {
            spans.definition = self.last_attributes.clone();
        }
        let mut modules = vec![self.module()?];
        while self.peek().is_some() {
            modules.push(self.module()?);
        }
        Ok(Definition {
            attributes,
            modules,
        })
    }
}

#[cfg(test)]
mod tests {
    use indoc::indoc;

    macro_rules! assert_module_snapshot {
        ($code:expr) => {{
            let source = indoc! { $code };
            let module = $crate::kore::parser::parse_module(source).expect("module should parse");

            insta::with_settings!({
                description => format!("KORE module:\n\n{source}"),
                omit_expression => true,
                prepend_module_to_snapshot => true,
            }, {
                insta::assert_debug_snapshot!(module);
            });
        }};
    }

    macro_rules! assert_definition_snapshot {
        ($code:expr) => {{
            let source = indoc! { $code };
            let definition =
                $crate::kore::parser::parse_definition(source).expect("definition should parse");

            insta::with_settings!({
                description => format!("KORE definition:\n\n{source}"),
                omit_expression => true,
                prepend_module_to_snapshot => true,
            }, {
                insta::assert_debug_snapshot!(definition);
            });
        }};
    }

    #[test]
    fn module_with_sentences() {
        assert_module_snapshot!(
            r#"
            module NAT
                import BOOL []
                sort SortNat{} [hook{}("NAT.Nat")]
                symbol zero{}() : SortNat{} [constructor{}()]
                symbol succ{}(SortNat{}) : SortNat{} [constructor{}()]
                axiom{}
                    \equals{SortNat{}, SortBool{}}(succ{}(zero{}()), succ{}(zero{}()))
                    []
            endmodule [main{}()]
            "#
        );
    }

    #[test]
    fn definition_with_multiple_modules() {
        assert_definition_snapshot!(
            r#"
            [source{}("snapshot-test")]

            module BOOL
                sort SortBool{} []
            endmodule []

            module MAIN
                import BOOL []
                claim{}
                    \implies{SortBool{}}(\top{SortBool{}}(), \top{SortBool{}}())
                    [trusted{}()]
            endmodule []
            "#
        );
    }

    #[test]
    fn rejects_definitions_without_modules() {
        let error = crate::kore::parser::parse_definition("[]").unwrap_err();
        assert_eq!(error.offset, 2);
        assert_eq!(error.message, "expected 'module', found end of input");
    }

    #[test]
    fn accepts_backslash_prefixed_module_names() {
        let definition = crate::kore::parser::parse_definition(
            "[] module \\M import \\N [] sort \\S{} [] endmodule []",
        )
        .unwrap();
        assert_eq!(definition.modules[0].name, "\\M");
    }
}
