//! The start of a run of a kompiled text at a `pgm.kore` (`kompile::program_start`), a thin
//! conversion: the start crosses the binding as KORE text, its readings and its refusal as JSON.

use k_rust::json_tree::{self, Node};
use napi_derive::napi;

use crate::{NativeKoreDefinition, kore_printer};

#[napi]
impl NativeKoreDefinition {
    /// The start of a run of this definition, loaded at `module`, at the program `pgm_kore`, a
    /// KORE pattern text (`kompile::program_start`), as JSON: `{start, readings}` with `start`
    /// the start's KORE text printed as `printKoreNative` prints at its default width and
    /// `readings` each `{parameter, reading}` as the registry names them, or `{error}` with
    /// `error` the refusal (`kompile::ProgramStartError::node`): its `cause`, `message` and the
    /// cause's fields.
    #[napi(js_name = "kompiledStart")]
    pub fn kompiled_start(&self, module: String, pgm_kore: String) -> String {
        let node = match k_rust::kompile::program_start(&self.definition, &module, &pgm_kore) {
            Ok(start) => Node::Object(vec![
                (
                    "start".to_owned(),
                    Node::String(kore_printer(None).print_pattern(&start.pattern)),
                ),
                (
                    "readings".to_owned(),
                    Node::Array(
                        start
                            .content_readings
                            .iter()
                            .map(|reading| {
                                Node::Object(vec![
                                    (
                                        "parameter".to_owned(),
                                        Node::String(reading.parameter.to_owned()),
                                    ),
                                    (
                                        "reading".to_owned(),
                                        Node::String(reading.reading.to_owned()),
                                    ),
                                ])
                            })
                            .collect(),
                    ),
                ),
            ]),
            Err(error) => Node::Object(vec![("error".to_owned(), error.node())]),
        };
        json_tree::to_string(&node, false)
    }
}
