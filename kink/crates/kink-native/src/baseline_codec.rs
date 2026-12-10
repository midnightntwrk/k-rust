//! Pure, filesystem-free codec for [`k_rust::kompile::CompiledKoreArtifacts`].
//!
//! Encodes all 8 fields of `CompiledKoreArtifacts` as a length-prefixed JSON header (covering
//! small metadata and byte lengths) followed by the four raw UTF-8 text sections
//! (`definition_kore`, `syntax_definition_kore`, `macros_kore`, and the lossless
//! `KRUST-PROVENANCE` JSON of `execution_definition`), avoiding JSON escaping overhead and
//! JSON nesting depth limits on multi-megabyte definitions.
//!
//! [`encode_compiled_artifacts`] verifies exact round-trip equality (`decoded == *artifacts`)
//! before returning bytes, so callers never persist an unfaithful artifact.

use std::collections::BTreeMap;

use k_rust::definition::{Location, json as def_json};
use k_rust::diagnostic::{Diagnostic, DiagnosticCode, Severity};
use k_rust::kast::Sort;
use k_rust::kompile::{CompiledKoreArtifacts, EmittedSentenceProvenance};
use k_rust::provenance::{
    GeneratingPass, InputAddress, InputSentenceKind, InputSpace, SourceTable,
};
use serde_json::{Map, Value, json};

const CODEC_SCHEMA: u64 = 1;

/// Encode `artifacts` losslessly into bytes using `source_table` for `execution_definition`'s
/// `KRUST-PROVENANCE` encoding; returns `None` if serialization fails or does not round-trip to
/// an equal [`CompiledKoreArtifacts`].
#[must_use]
pub fn encode_compiled_artifacts(
    artifacts: &CompiledKoreArtifacts,
    source_table: &SourceTable,
) -> Option<Vec<u8>> {
    let execution_json =
        def_json::to_provenance_string(&artifacts.execution_definition, source_table).ok()?;
    let config_vars = artifacts
        .configuration_variables
        .iter()
        .map(|(name, sort)| (name.clone(), encode_sort(sort)))
        .collect::<Map<String, Value>>();
    let diagnostics = artifacts
        .diagnostics
        .iter()
        .map(encode_diagnostic)
        .collect::<Vec<_>>();
    let provenance = artifacts
        .sentence_provenance
        .iter()
        .map(|(id, entry)| (id.clone(), encode_provenance(entry)))
        .collect::<Map<String, Value>>();
    let header = json!({
        "schema": CODEC_SCHEMA,
        "definition_kore_len": artifacts.definition_kore.len(),
        "syntax_definition_kore_len": artifacts.syntax_definition_kore.len(),
        "macros_kore_len": artifacts.macros_kore.len(),
        "execution_definition_len": execution_json.len(),
        "configuration_variables": config_vars,
        "execution_rewrite_order": artifacts.execution_rewrite_order,
        "diagnostics": diagnostics,
        "sentence_provenance": provenance,
    });
    let header_bytes = serde_json::to_vec(&header).ok()?;
    let total = 8usize
        .checked_add(header_bytes.len())?
        .checked_add(artifacts.definition_kore.len())?
        .checked_add(artifacts.syntax_definition_kore.len())?
        .checked_add(artifacts.macros_kore.len())?
        .checked_add(execution_json.len())?;
    let mut out = Vec::with_capacity(total);
    out.extend_from_slice(&(header_bytes.len() as u64).to_le_bytes());
    out.extend_from_slice(&header_bytes);
    out.extend_from_slice(artifacts.definition_kore.as_bytes());
    out.extend_from_slice(artifacts.syntax_definition_kore.as_bytes());
    out.extend_from_slice(artifacts.macros_kore.as_bytes());
    out.extend_from_slice(execution_json.as_bytes());
    // Faithfulness gate: never publish bytes that do not decode to an identical artifact.
    if decode_compiled_artifacts(&out).as_ref() != Some(artifacts) {
        return None;
    }
    Some(out)
}

/// Decode bytes produced by [`encode_compiled_artifacts`] back into [`CompiledKoreArtifacts`].
/// Returns `None` on any framing, schema, UTF-8, or value mismatch.
#[must_use]
pub fn decode_compiled_artifacts(bytes: &[u8]) -> Option<CompiledKoreArtifacts> {
    let header_len = usize::try_from(u64::from_le_bytes(bytes.get(..8)?.try_into().ok()?)).ok()?;
    let body_start = 8usize.checked_add(header_len)?;
    let header: Value = serde_json::from_slice(bytes.get(8..body_start)?).ok()?;
    if header.get("schema")?.as_u64()? != CODEC_SCHEMA {
        return None;
    }
    let def_len = usize::try_from(header.get("definition_kore_len")?.as_u64()?).ok()?;
    let syn_len = usize::try_from(header.get("syntax_definition_kore_len")?.as_u64()?).ok()?;
    let mac_len = usize::try_from(header.get("macros_kore_len")?.as_u64()?).ok()?;
    let exec_len = usize::try_from(header.get("execution_definition_len")?.as_u64()?).ok()?;

    let syn_start = body_start.checked_add(def_len)?;
    let mac_start = syn_start.checked_add(syn_len)?;
    let exec_start = mac_start.checked_add(mac_len)?;
    let end = exec_start.checked_add(exec_len)?;
    if bytes.len() != end {
        return None;
    }

    let definition_kore = std::str::from_utf8(&bytes[body_start..syn_start])
        .ok()?
        .to_owned();
    let syntax_definition_kore = std::str::from_utf8(&bytes[syn_start..mac_start])
        .ok()?
        .to_owned();
    let macros_kore = std::str::from_utf8(&bytes[mac_start..exec_start])
        .ok()?
        .to_owned();
    let execution_json = std::str::from_utf8(&bytes[exec_start..end]).ok()?;
    let execution_definition = def_json::from_provenance_str(execution_json)
        .ok()?
        .definition;

    let mut configuration_variables = BTreeMap::new();
    for (name, value) in header.get("configuration_variables")?.as_object()? {
        configuration_variables.insert(name.clone(), decode_sort(value)?);
    }

    let execution_rewrite_order = header
        .get("execution_rewrite_order")?
        .as_array()?
        .iter()
        .map(|v| v.as_str().map(str::to_owned))
        .collect::<Option<Vec<_>>>()?;

    let diagnostics = header
        .get("diagnostics")?
        .as_array()?
        .iter()
        .map(decode_diagnostic)
        .collect::<Option<Vec<_>>>()?;

    let mut sentence_provenance = BTreeMap::new();
    for (id, value) in header.get("sentence_provenance")?.as_object()? {
        sentence_provenance.insert(id.clone(), decode_provenance(value)?);
    }

    Some(CompiledKoreArtifacts {
        definition_kore,
        syntax_definition_kore,
        macros_kore,
        diagnostics,
        configuration_variables,
        execution_definition,
        execution_rewrite_order,
        sentence_provenance,
    })
}

fn encode_sort(sort: &Sort) -> Value {
    json!({
        "name": sort.name,
        "parameters": sort.parameters.iter().map(encode_sort).collect::<Vec<_>>(),
    })
}

fn decode_sort(value: &Value) -> Option<Sort> {
    let name = value.get("name")?.as_str()?.to_owned();
    let parameters = value
        .get("parameters")?
        .as_array()?
        .iter()
        .map(decode_sort)
        .collect::<Option<Vec<_>>>()?;
    Some(Sort { name, parameters })
}

fn encode_address(address: &InputAddress) -> Value {
    json!([address.input.as_str(), address.module, address.index])
}

fn decode_address(value: &Value) -> Option<InputAddress> {
    let arr = value.as_array()?;
    if arr.len() != 3 {
        return None;
    }
    Some(InputAddress {
        input: InputSpace::from_name(arr[0].as_str()?)?,
        module: arr[1].as_str()?.to_owned(),
        index: u32::try_from(arr[2].as_u64()?).ok()?,
    })
}

fn encode_diagnostic(diagnostic: &Diagnostic) -> Value {
    json!({
        "severity": diagnostic.severity.as_str(),
        "code": diagnostic.code.as_str(),
        "message": diagnostic.message,
        "source": diagnostic.source,
        "location": diagnostic.location.as_ref().map(|loc| json!([
            loc.start_line,
            loc.start_column,
            loc.end_line,
            loc.end_column,
        ])),
        "input_addresses": diagnostic.input_addresses.iter().map(encode_address).collect::<Vec<_>>(),
    })
}

fn decode_diagnostic(value: &Value) -> Option<Diagnostic> {
    let severity = Severity::from_name(value.get("severity")?.as_str()?)?;
    let code = DiagnosticCode::from_name(value.get("code")?.as_str()?)?;
    let message = value.get("message")?.as_str()?.to_owned();
    let source = match value.get("source")? {
        Value::Null => None,
        Value::String(s) => Some(s.clone()),
        _ => return None,
    };
    let location = match value.get("location")? {
        Value::Null => None,
        Value::Array(arr) if arr.len() == 4 => Some(Location {
            start_line: u32::try_from(arr[0].as_u64()?).ok()?,
            start_column: u32::try_from(arr[1].as_u64()?).ok()?,
            end_line: u32::try_from(arr[2].as_u64()?).ok()?,
            end_column: u32::try_from(arr[3].as_u64()?).ok()?,
        }),
        _ => return None,
    };
    let input_addresses = value
        .get("input_addresses")?
        .as_array()?
        .iter()
        .map(decode_address)
        .collect::<Option<Vec<_>>>()?;
    Some(Diagnostic {
        severity,
        code,
        message,
        source,
        location,
        input_addresses,
    })
}

fn encode_provenance(entry: &EmittedSentenceProvenance) -> Value {
    json!({
        "input_addresses": entry.input_addresses.iter().map(encode_address).collect::<Vec<_>>(),
        "input_sentence_kinds": entry
            .input_sentence_kinds
            .iter()
            .map(|(addr, kind)| json!([encode_address(addr), kind.as_str()]))
            .collect::<Vec<_>>(),
        "generated_by": entry.generated_by.map(GeneratingPass::as_str),
    })
}

fn decode_provenance(value: &Value) -> Option<EmittedSentenceProvenance> {
    let input_addresses = value
        .get("input_addresses")?
        .as_array()?
        .iter()
        .map(decode_address)
        .collect::<Option<Vec<_>>>()?;
    let mut input_sentence_kinds = BTreeMap::new();
    for pair in value.get("input_sentence_kinds")?.as_array()? {
        let arr = pair.as_array()?;
        if arr.len() != 2 {
            return None;
        }
        let addr = decode_address(&arr[0])?;
        let kind = InputSentenceKind::from_name(arr[1].as_str()?)?;
        input_sentence_kinds.insert(addr, kind);
    }
    let generated_by = match value.get("generated_by")? {
        Value::Null => None,
        Value::String(name) => Some(GeneratingPass::from_name(name)?),
        _ => return None,
    };
    Some(EmittedSentenceProvenance {
        input_addresses,
        input_sentence_kinds,
        generated_by,
    })
}

#[cfg(test)]
mod tests {
    use super::{decode_compiled_artifacts, encode_compiled_artifacts};
    use crate::NativeValidator;

    #[test]
    fn compiled_baseline_artifacts_round_trip_losslessly() {
        let baseline = crate::support::load("counter.k");
        let validator = NativeValidator::bind(baseline.clone(), Default::default());
        let compiled = validator.compile_baseline().unwrap();
        let bytes = encode_compiled_artifacts(
            compiled.artifacts(),
            baseline.loaded().source_table(),
        )
        .expect("compiled baseline artifacts must encode losslessly");
        let decoded = decode_compiled_artifacts(&bytes).expect("encoded artifacts must decode");
        assert_eq!(decoded, *compiled.artifacts());
        // Truncated or corrupted bytes fail closed to None.
        assert!(decode_compiled_artifacts(&bytes[..bytes.len() - 1]).is_none());
        let mut flipped = bytes;
        let last = flipped.len() - 1;
        flipped[last] ^= 0xff;
        assert!(decode_compiled_artifacts(&flipped).is_none());
    }
}
