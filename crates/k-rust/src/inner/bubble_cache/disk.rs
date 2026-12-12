//! Persistent storage for fresh CLI loads. A file is a SHA-256 of its key and payload
//! followed by the payload. This detects damage and files copied under the wrong name.
//! As with other build products the directory must be trusted.

use std::fs;
use std::io::{Read, Write};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use k_rust_backend::open_point::{Parameter, ParameterReading};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use super::BubbleKey;
use crate::definition::Attributes;
use crate::kast::{
    ProductionIdentity, Term, TermMetadata, TermSpan,
    json::{self, JsonSort},
};
use crate::provenance::SourceId;

pub(super) struct Store {
    directory: PathBuf,
    context: [u8; 32],
}

#[cfg(feature = "cli")]
impl super::BubbleParseCache {
    /// Open a disk-only cache for one fresh kcompile load. The executable digest covers
    /// features, dependency versions and build flags absent from the source identity.
    /// Read the running image directly, since the executable's pathname can be replaced.
    /// When either image cannot be identified, leave caching off.
    pub fn for_kcompile(directory: PathBuf, load_settings: &str) -> Option<Self> {
        let build = crate::build_identity();
        if !crate::is_verified_build(&build) || !cfg!(target_os = "linux") {
            return None;
        }
        let executable = crate::backend::file_sha256(std::path::Path::new("/proc/self/exe"))?;
        let solver = crate::backend::z3_build()?;
        let mode = std::env::var_os("KRUST_TYPE_INFERENCE_MODE");
        let context = serde_json::to_vec(&(
            "k-rust/rule-bubble/v1",
            build,
            executable,
            solver.version,
            solver.library_sha256.as_ref()?,
            load_settings,
            "#RuleContent",
            format!("{:?}", crate::inner::DiagnosticWork::from_environment()),
            mode.as_ref().map(|value| value.as_encoded_bytes()),
        ))
        .ok()?;
        fs::create_dir_all(&directory).ok()?;
        Some(Self {
            disk: Some(Store {
                directory,
                context: Sha256::digest(context).into(),
            }),
            ..Self::new()
        })
    }
}

impl Store {
    pub(super) fn file(
        &self,
        key: &BubbleKey,
        source: SourceId,
        base: usize,
        attributes: &Attributes,
    ) -> CacheFile {
        // Include the entire attribute map, including source path, location, offsets and carriers.
        let mut hash = Sha256::new();
        hash.update(self.context);
        hash.update(
            serde_json::to_vec(&(key, source.0, base, attributes.wire_map()))
                .expect("bubble keys contain only JSON values and strings or integers"),
        );
        let digest = hash.finalize();
        let name: String = digest.iter().map(|byte| format!("{byte:02x}")).collect();
        CacheFile {
            path: self.directory.join(format!("{name}.bubble")),
            key: digest.into(),
        }
    }
}

pub(super) struct CacheFile {
    path: PathBuf,
    key: [u8; 32],
}

// A large or damaged file must not make a load allocate its declared length.
const MAX_PAYLOAD: u64 = 16 << 20;

impl CacheFile {
    fn checksum(&self, bytes: &[u8]) -> [u8; 32] {
        Sha256::new()
            .chain_update(self.key)
            .chain_update(bytes)
            .finalize()
            .into()
    }

    pub(super) fn read(&self, length: usize) -> Option<(Term, Vec<ParameterReading>)> {
        let mut file = fs::File::open(&self.path).ok()?;
        let mut checksum = [0; 32];
        file.read_exact(&mut checksum).ok()?;
        let mut bytes = Vec::new();
        let size = file.take(MAX_PAYLOAD + 1).read_to_end(&mut bytes).ok()?;
        if size as u64 > MAX_PAYLOAD || checksum != self.checksum(&bytes) {
            return None;
        }
        decode(&bytes, length)
    }

    pub(super) fn write(&self, term: &Term, readings: &[ParameterReading], length: usize) {
        let Some(bytes) = encode(term, readings) else {
            return;
        };
        if bytes.len() as u64 > MAX_PAYLOAD {
            return;
        }
        // KAST JSON alone omits metadata. Only publish a representation proven lossless
        // for this exact term, including its production identities and ordered readings.
        let Some((decoded, restored)) = decode(&bytes, length) else {
            return;
        };
        if !term.identical(&decoded) || readings != restored {
            return;
        }
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let temporary = self.path.with_extension(format!(
            "tmp-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let Ok(mut file) = fs::File::create_new(&temporary) else {
            return;
        };
        let result = file
            .write_all(&self.checksum(&bytes))
            .and_then(|()| file.write_all(&bytes));
        drop(file);
        if result.is_err() || fs::rename(&temporary, &self.path).is_err() {
            let _ = fs::remove_file(temporary);
        }
    }
}

#[derive(Serialize, Deserialize)]
struct Payload {
    term: String,
    // One slot per node in preorder, even for nodes without annotations.
    metadata: Vec<Option<Metadata>>,
    readings: Vec<(String, String)>,
}

#[derive(Serialize, Deserialize)]
struct Metadata {
    span: Option<(usize, usize)>,
    production: Option<String>,
    sort: Option<JsonSort>,
}

fn encode(term: &Term, readings: &[ParameterReading]) -> Option<Vec<u8>> {
    let mut metadata = Vec::new();
    let mut pending = vec![term];
    while let Some(node) = pending.pop() {
        metadata.push(node.metadata().map(|data| Metadata {
            span: data.span.map(|span| (span.start, span.end)),
            production: data.production.map(ProductionIdentity::to_hex),
            sort: data.sort.as_ref().map(Into::into),
        }));
        pending.extend(node.children().into_iter().rev());
    }
    serde_json::to_vec(&Payload {
        term: json::to_string(term).ok()?,
        metadata,
        readings: readings
            .iter()
            .map(|r| (r.parameter.to_owned(), r.reading.to_owned()))
            .collect(),
    })
    .ok()
}

fn decode(bytes: &[u8], length: usize) -> Option<(Term, Vec<ParameterReading>)> {
    let payload: Payload = serde_json::from_slice(bytes).ok()?;
    let mut term = json::from_str(&payload.term).ok()?;
    let mut metadata = payload.metadata.into_iter();
    let mut pending = vec![&mut term];
    while let Some(node) = pending.pop() {
        if let Some(data) = metadata.next()? {
            let span = match data.span {
                Some((start, end)) if start <= end && end <= length => Some(TermSpan {
                    source: SourceId(0),
                    start,
                    end,
                }),
                Some(_) => return None,
                None => None,
            };
            let production = match data.production {
                Some(id) => Some(ProductionIdentity::from_hex(&id)?),
                None => None,
            };
            let bare = std::mem::replace(node, Term::Sequence(Vec::new()));
            *node = bare.with_metadata(TermMetadata {
                span,
                production,
                sort: data.sort.map(Into::into),
                origin: None,
            });
        }
        pending.extend(node.children_mut().into_iter().rev());
    }
    if metadata.next().is_some() {
        return None;
    }
    let readings = payload
        .readings
        .into_iter()
        .map(|(name, value)| {
            let row = Parameter::listed(&name)?;
            let reading = row.readings.iter().copied().find(|known| *known == value)?;
            Some(ParameterReading {
                parameter: row.name,
                reading,
            })
        })
        .collect::<Option<Vec<_>>>()?;
    Some((term, readings))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::inner::bubble_cache::GrammarDigest;

    #[test]
    fn positions_settings_grammar_and_text_are_part_of_the_file_identity() {
        let mut store = Store {
            directory: PathBuf::new(),
            context: [1; 32],
        };
        let mut key = BubbleKey {
            grammar: GrammarDigest([0; 32]),
            module: "M".into(),
            sentence_type: "rule".into(),
            contents: "a".into(),
            is_anywhere: false,
            halts: true,
            provenance: true,
        };
        let mut attributes = Attributes::default();
        let original = store.file(&key, SourceId(0), 1, &attributes).key;
        assert_ne!(original, store.file(&key, SourceId(1), 1, &attributes).key);
        assert_ne!(original, store.file(&key, SourceId(0), 2, &attributes).key);
        let at = |store: &Store, key: &BubbleKey, attributes: &Attributes| {
            store.file(key, SourceId(0), 1, attributes).key
        };
        store.context = [2; 32];
        assert_ne!(original, at(&store, &key, &attributes));
        store.context = [1; 32];
        key.grammar = GrammarDigest([1; 32]);
        assert_ne!(original, at(&store, &key, &attributes));
        key.grammar = GrammarDigest([0; 32]);
        key.contents = "b".into();
        assert_ne!(original, at(&store, &key, &attributes));
        key.contents = "a".into();
        attributes.insert(
            crate::definition::AttributeKey::ContentStartLine.as_str(),
            3.into(),
        );
        assert_ne!(original, at(&store, &key, &attributes));
    }

    #[test]
    fn ordered_readings_and_nested_annotations_round_trip() {
        use k_rust_backend::registry_rows::{
            LITERAL_EQUAL_PREC_REGEX, LITERAL_OWN_PREC_IN_RULE_VIEW,
        };
        let readings = [LITERAL_OWN_PREC_IN_RULE_VIEW, LITERAL_EQUAL_PREC_REGEX].map(|parameter| {
            ParameterReading {
                parameter,
                reading: crate::inner::LITERAL_FIRST,
            }
        });
        let term = Term::apply(
            "f",
            vec![Term::variable("X").with_metadata(TermMetadata {
                span: Some(TermSpan {
                    source: SourceId(0),
                    start: 2,
                    end: 3,
                }),
                production: Some(ProductionIdentity::from_digest([7; 16])),
                sort: Some(crate::kast::Sort::new("S")),
                origin: None,
            })],
        );
        let bytes = encode(&term, &readings).unwrap();
        let (decoded, restored) = decode(&bytes, 4).unwrap();
        assert!(term.identical(&decoded));
        assert_eq!(readings.as_slice(), restored);
        assert!(decode(&bytes, 2).is_none());
    }
}
