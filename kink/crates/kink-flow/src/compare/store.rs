//! The keys of the cached implementation answers and definition traces.

use super::*;

/// Where a cached answer of an implementation is, and what it is the answer to: its protocol,
/// the digest of the implementation's `identity` file, its command and the request's digest
/// (module documentation). A run with the same four reads the answer instead of starting the
/// implementation.
pub(crate) struct AnswerKey {
    /// `{version, protocol, identity_sha256, command, request_sha256}`.
    pub(crate) record: Value,
    /// The digest of `record`'s canonical JSON: the stored answer's file name.
    pub(crate) name: String,
}

impl AnswerKey {
    pub(super) fn new(
        implementation: &ImplementationSection,
        identity: &str,
        request_sha256: &str,
    ) -> Self {
        let record = json!({
            "version": IMPLEMENTATION_ANSWER_VERSION,
            "protocol": implementation.protocol,
            "identity_sha256": identity,
            "command": implementation.command,
            "request_sha256": request_sha256,
        });
        let name = digest(canonical_json(&record).as_bytes());
        Self { record, name }
    }

    fn path(&self, store: &Store) -> PathBuf {
        store
            .root()
            .join(ANSWERS_DIRECTORY)
            .join(format!("{}.json", self.name))
    }

    /// The cached stdout, where a record of this key is stored and names the same four; `None`
    /// otherwise, so a record that does not read is answered by a run.
    pub(super) fn read(&self, store: &Store) -> Option<Vec<u8>> {
        let mut record = store.read_json(&self.path(store)).ok()?;
        let answer = record.as_object_mut()?.remove("answer")?;
        (record == self.record).then(|| answer.as_str().map(|text| text.as_bytes().to_vec()))?
    }

    /// Store `stdout`, an answer the protocol reads (so UTF-8 text), under this key; a write that
    /// fails is left unreported, since it only costs the next run a start.
    pub(super) fn write(&self, store: &Store, stdout: &[u8]) {
        let Ok(answer) = std::str::from_utf8(stdout) else {
            return;
        };
        let mut record = self.record.clone();
        record["answer"] = json!(answer);
        let path = self.path(store);
        if let Some(parent) = path.parent() {
            let _ = std::fs::create_dir_all(parent);
        }
        let _ = store.write_json(&path, &record);
    }
}

/// Where the definition trace cache keeps the values of a program's channels, and what they are
/// the values of: the program's result key (kink's build and identity, the execution digest,
/// the program, the budget, the program's stop, the syntax selection and the `[observe]`
/// declaration: what its baseline run is a function of) and the names of the channels asked, in
/// the order asked. A value run is that baseline run with a probe that also keeps the values of
/// those channels' elements, so its values are a function of the two.
pub(super) struct TraceKey {
    pub(super) key: Value,
    pub(super) path: PathBuf,
}

impl TraceKey {
    /// The key of the channels `channels` of the run `result` (a result key) names, in the
    /// cache directory `cache`. The key decides what an entry may be used for; the path only
    /// finds it.
    pub(super) fn new(cache: &Path, result: &Value, channels: &[String]) -> Self {
        let key = json!({
            "version": DEFINITION_TRACE_VERSION,
            "result": result,
            "channels": channels,
        });
        let path = cache
            .join(DEFINITION_TRACES_DIRECTORY)
            .join(format!("{}.json", digest(canonical_json(&key).as_bytes())));
        Self { key, path }
    }

    /// The values stored under this key for the run whose observation record is `recorded`;
    /// `None` where there is no entry, where the entry does not read (it is no record of this
    /// key, or does not carry its own digest: `crate::memo`'s record), and where it is not of
    /// `recorded` ([`stored_values`]). Such an entry is answered by a value run, whose values
    /// replace it.
    pub(super) fn read(&self, recorded: &Value) -> Option<Vec<ChannelValues>> {
        let entry = crate::memo::read(&self.path, DEFINITION_TRACE_VERSION, &self.key)?;
        let channels = self.key["channels"].as_array()?;
        stored_values(&entry, recorded, channels)
    }

    /// Store `values`, the values of a value run whose record is `recorded`, under this key,
    /// where every element has a text form ([`values_entry`]); a write that fails is left
    /// unreported, since it only costs the next command a value run.
    pub(super) fn write(&self, store: &Store, recorded: &Value, values: &[ChannelValues]) {
        if let Some(entry) = values_entry(recorded, values) {
            crate::memo::write(
                store,
                &self.path,
                DEFINITION_TRACE_VERSION,
                &self.key,
                &entry,
            );
        }
    }
}

/// The key of the definition trace cache for the channels `channels` of `program`'s baseline
/// run, whose row is `row`: `None` where the result cache is off (`build` is none,
/// `results::result_store`), where the program has no digest, and where its result is not kept
/// (its row's `not_cached`: the result is then not a function of its key, so neither is a value
/// run of it). The values are then read by a value run on every command.
pub(super) fn trace_key(
    manifest: &FlowManifest,
    build: Option<kink_patch::Sha256Digest>,
    execution: crate::digest::ExecutionDigest,
    program: &Program,
    row: &ProgramRow,
    cache: &Path,
    channels: &[String],
) -> Option<TraceKey> {
    let kept = |name| row.row.get(name).is_none_or(Value::is_null);
    if !(kept("not_cached") && kept("cache_error")) {
        return None;
    }
    let result = result_key(
        execution,
        row.digest?,
        manifest.budget,
        Some(build?),
        manifest.program_stop(program),
        manifest
            .syntax
            .as_ref()
            .map(crate::manifest::SyntaxSelection::key_value),
        manifest.observe_value(),
    );
    Some(TraceKey::new(cache, &result, channels))
}

/// The digest of an observation record, as a definition trace entry names the run it is of.
fn recorded_digest(recorded: &Value) -> String {
    digest(canonical_json(recorded).as_bytes())
}

/// The entry of the definition trace cache for `values`, the values of a value run whose
/// observation record is `recorded`: `{recorded_sha256, channels: [{name, elements, closed,
/// open}]}`, `recorded_sha256` the digest of `recorded`, `closed` and `open` the channel's end as
/// the record writes it (kink-campaign `BaselineRecord::value`), and each element `{depth,
/// point, value}`: `point` `{rule, side}` or null, and `value` the front end's document of the
/// element, absent for an undecided element.
///
/// `None` where some element is of kink's own contents (`Element::Content`): KORE patterns,
/// which have no text form this record and its reader agree on, so such a run is not stored.
pub(super) fn values_entry(recorded: &Value, values: &[ChannelValues]) -> Option<Value> {
    let channels = values
        .iter()
        .map(|channel| {
            let elements = channel
                .elements
                .iter()
                .map(|element| {
                    let mut out = Map::new();
                    out.insert("depth".into(), json!(element.depth));
                    out.insert(
                        "point".into(),
                        element.point.as_ref().map_or(
                            Value::Null,
                            |(rule, side)| json!({"rule": &**rule, "side": side_name(*side)}),
                        ),
                    );
                    match &element.element {
                        Element::Evaluated(value) => {
                            out.insert("value".into(), value.clone());
                        }
                        Element::Undecided => {}
                        // A closure is no element of a value run; a content has no text form.
                        Element::Content(_)
                        | Element::End
                        | Element::Undefined
                        | Element::Cycle => {
                            return None;
                        }
                    }
                    Some(Value::Object(out))
                })
                .collect::<Option<Vec<_>>>()?;
            let (closed, open) = match &channel.end {
                ChannelEnd::Closed(closure) => (json!(closure.name()), Value::Null),
                ChannelEnd::Open(Opened { opening, reason }) => (
                    Value::Null,
                    json!({
                        "index": elements.len(),
                        "opening": opening.name(),
                        "reason": reason,
                    }),
                ),
            };
            Some(json!({
                "name": channel.name,
                "elements": elements,
                "closed": closed,
                "open": open,
            }))
        })
        .collect::<Option<Vec<_>>>()?;
    Some(json!({"recorded_sha256": recorded_digest(recorded), "channels": channels}))
}

/// The record name of a point's side.
const fn side_name(side: StopSide) -> &'static str {
    match side {
        StopSide::Before => "before",
        StopSide::After => "after",
    }
}

/// The values `entry` ([`values_entry`]) holds of the channels named `names`, in their order,
/// where it is an entry of the run whose observation record is `recorded`: it names that
/// record's digest, and holds exactly the channels asked, each with the end the record gives it
/// (`closed` and `open`, as the record writes them), one element per element of the record, and
/// a value exactly where the record holds a digest. `None` otherwise: the entry is of another
/// run or is not what this build writes, and nothing of it is used.
pub(super) fn stored_values(
    entry: &Value,
    recorded: &Value,
    names: &[Value],
) -> Option<Vec<ChannelValues>> {
    if entry["recorded_sha256"].as_str()? != recorded_digest(recorded) {
        return None;
    }
    let stored = entry["channels"].as_array()?;
    if stored.len() != names.len() {
        return None;
    }
    stored
        .iter()
        .zip(names)
        .map(|(channel, name)| {
            let name = name.as_str()?;
            let record = recorded["channels"]
                .as_array()?
                .iter()
                .find(|record| record["name"] == name)?;
            if channel["name"] != name
                || channel["closed"] != record["closed"]
                || channel["open"] != record["open"]
            {
                return None;
            }
            let end = match (channel["closed"].as_str(), &channel["open"]) {
                (Some(closed), Value::Null) => ChannelEnd::Closed(
                    [Closure::End, Closure::Undefined, Closure::Cycle]
                        .into_iter()
                        .find(|closure| closure.name() == closed)?,
                ),
                (None, open) => ChannelEnd::Open(Opened {
                    opening: [
                        Opening::Bound,
                        Opening::UndecidedElement,
                        Opening::Branch,
                        Opening::UndecidedPath,
                        Opening::NotAppended,
                        Opening::Cycle,
                    ]
                    .into_iter()
                    .find(|opening| open["opening"] == opening.name())?,
                    reason: open["reason"].as_str()?.to_owned(),
                }),
                _ => return None,
            };
            let digests = record["elements"].as_array()?;
            let elements = channel["elements"].as_array()?;
            if elements.len() != digests.len() {
                return None;
            }
            let elements = elements
                .iter()
                .zip(digests)
                .map(|(element, digest)| {
                    let members = element.as_object()?;
                    let value = members.get("value");
                    // A value is the value of the element whose digest the record holds.
                    if value.is_some() == digest.is_null() {
                        return None;
                    }
                    let point = match members.get("point")? {
                        Value::Null => None,
                        point => Some((
                            Arc::from(point["rule"].as_str()?),
                            match point["side"].as_str()? {
                                "before" => StopSide::Before,
                                "after" => StopSide::After,
                                _ => return None,
                            },
                        )),
                    };
                    Some(ValueElement {
                        element: value.map_or(Element::Undecided, |value| {
                            Element::Evaluated(value.clone())
                        }),
                        depth: members.get("depth")?.as_u64()?,
                        point,
                    })
                })
                .collect::<Option<Vec<_>>>()?;
            Some(ChannelValues {
                name: name.to_owned(),
                elements,
                end,
            })
        })
        .collect()
}
