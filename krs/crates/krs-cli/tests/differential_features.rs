//! End-to-end integration tests for multi-stage differential testing primitives in `krs kink compare`:
//! 1. `[auxiliary]` case inputs with opt-in `auxiliary = [...]` and `$text-file` resolution.
//! 2. `relation = "peers"` pure peer-to-peer comparison skipping spec baselines and spec-vs-impl rows.
//! 3. `answer_space = "projected"` codomain answering on projected views (both vs specification and
//!    in mixed raw-cell + projected-space `[[check]]`s, without fabricating internal cells or `omits`),
//!    plus conflicting-view refusal on the same cell.

#![cfg(feature = "kink")]

use std::fs;
use std::path::Path;
use std::process::Output;

use krs_test_support::{
    SharedFixtureTarget, TempDir, fixture_build_env, krs_command, shared_fixture_target, temp_dir,
};
use serde_json::Value;

const APP: &str = r#"use k::KResult;
use k::Term;
use k::builtin::{Int, KSequence};

k::sorts! {
    Prog: k::KItem;
    OutputVal: KResult;
    Summary: KResult;
}

#[k::constructors(sort = Prog, result = KResult)]
pub enum ProgSyntax {
    #[k::syntax("eval ( {n} , {tag} )")]
    Eval { n: Int, tag: Int },
    #[k::syntax("done")]
    Done(),
}

#[k::constructors(sort = OutputVal, result = KResult)]
pub enum OutputValSyntax {
    #[k::syntax("val ( {n} , {tag} )")]
    Val { n: Int, tag: Int },
}

#[k::constructors(sort = Summary, result = KResult)]
pub enum SummarySyntax {
    #[k::syntax("sum ( {total} )")]
    Sum { total: Int },
}

#[k::configuration]
pub struct Machine {
    #[k::cell(name = "k")]
    pub k: KSequence,
    #[k::cell(name = "scratch")]
    pub scratch: Int,
    #[k::cell(name = "out")]
    pub out: OutputVal,
}

impl Machine {
    #[k::init]
    pub fn init(#[k::config_var(name = "PGM", main)] program: Prog) -> Self {
        Self {
            k: k::k![program],
            scratch: 0,
            out: OutputValSyntax::Val(0, 0),
        }
    }
}

/// View function projecting raw `OutputVal` onto a different codomain sort `Summary`.
#[k::function(total, internal)]
pub fn Summarize(v: Term<OutputVal>) -> Term<Summary> {
    match v {
        OutputValSyntax::Val { n, tag } => SummarySyntax::Sum(n + tag),
    }
}

/// Second distinct view function on the same cell, used to test conflict refusal.
#[k::function(total, internal)]
pub fn DoubleTag(v: Term<OutputVal>) -> Term<Int> {
    match v {
        OutputValSyntax::Val { n: _, tag } => tag + tag,
    }
}

k::rules! {
    for Machine;
    use ProgSyntax::*;

    step: { k: [Eval { n, tag }, ..], scratch: _, out: _ } => {
        k: [Done(), ..],
        scratch: 777,
        out: OutputValSyntax::Val { n, tag },
    };
}
"#;

const OBS: &str = r#"use k::KResult;
use k::Term;
use k::builtin::Int;

k::sorts! {
    ObsSummary: KResult;
}

#[k::constructors(sort = ObsSummary, result = KResult)]
pub enum ObsSummarySyntax {
    #[k::syntax("obs-sum ( {total} )")]
    ObsSum { total: Int },
}

/// External observer view function returning an observer-only codomain sort `ObsSummary`.
#[k::function(total, internal)]
pub fn ObsSummarize(v: Term<app::OutputVal>) -> Term<ObsSummary> {
    match v {
        app::OutputValSyntax::Val { n, tag } => ObsSummarySyntax::ObsSum(n + tag + 100),
    }
}
"#;

struct Workspace {
    dir: TempDir,
    target: SharedFixtureTarget,
}

impl Workspace {
    fn new() -> Self {
        let dir = temp_dir();
        let root = dir.path();
        let krs = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../krs")
            .canonicalize()
            .unwrap();
        let krs = serde_json::to_string(krs.to_str().unwrap()).unwrap();

        fs::write(
            root.join("Cargo.toml"),
            "[workspace]\nmembers = [\"app\", \"obs\"]\nresolver = \"3\"\n",
        )
        .unwrap();
        fs::create_dir_all(root.join("app/src")).unwrap();
        fs::create_dir_all(root.join("obs/src")).unwrap();
        fs::create_dir_all(root.join("app/kink/cases")).unwrap();
        fs::write(
            root.join("app/Cargo.toml"),
            format!(
                r#"[package]
name = "app"
version = "0.0.0"
edition = "2024"
publish = false

[dependencies]
k = {{ package = "krs", path = {krs} }}

[package.metadata.krs]
k-namespace = "ORG-KRS-DIFF-TEST"

[package.metadata.krs.definitions.main]
"#
            ),
        )
        .unwrap();
        fs::write(
            root.join("obs/Cargo.toml"),
            format!(
                r#"[package]
name = "obs"
version = "0.0.0"
edition = "2024"
publish = false

[dependencies]
k = {{ package = "krs", path = {krs} }}
app = {{ path = "../app" }}

[package.metadata.krs]
k-namespace = "ORG-KRS-DIFF-OBS"

[package.metadata.krs.definitions.views]
dependencies = ["app:main"]
"#
            ),
        )
        .unwrap();
        fs::write(root.join("app/src/lib.rs"), APP).unwrap();
        fs::write(root.join("obs/src/lib.rs"), OBS).unwrap();
        fs::write(root.join("app/kink/cases/prog.src"), "eval(10, 5)").unwrap();
        fs::write(
            root.join("app/kink/cases/c1.toml"),
            r#"
[inputs]
PGM = { Eval = { n = 10, tag = 5 } }

[auxiliary]
source = { "$text-file" = "prog.src" }
"#,
        )
        .unwrap();

        Self {
            dir,
            target: shared_fixture_target(),
        }
    }

    fn write_script(&self, name: &str, body: &str) {
        let path = self.dir.path().join("app/kink").join(name);
        fs::write(&path, format!("#!/bin/sh\n{body}\n")).unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
        }
    }

    fn write_flow(&self, flow: &str) {
        fs::write(self.dir.path().join("app/kink/FLOW.toml"), flow).unwrap();
    }

    fn run(&self, args: &[&str]) -> Output {
        let mut command = krs_command(env!("CARGO_BIN_EXE_krs"));
        command.current_dir(self.dir.path()).args(args);
        fixture_build_env(&mut command, self.target.path());
        command.output().expect("krs executes")
    }
}

fn json_output(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid JSON ({e}):\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

/// End-to-end verification of `answer_space = "projected"` + `[auxiliary]` + `relation = "peers"`
/// in `krs kink compare`.
#[test]
fn projected_answer_space_auxiliary_and_peers_end_to_end() {
    let ws = Workspace::new();

    // Projected-space external implementation: checks it receives `answer_space == "projected"` and
    // `auxiliary.source == "eval(10, 5)"`, then answers ONLY `out` at codomain sort `Summary`
    // (`Sum { total = 15 }`) without fabricating `k` or `scratch` and with NO `omits`!
    ws.write_script(
        "ext_proj.sh",
        r#"
req=$(cat)
echo "$req" | grep -q '"answer_space":"projected"' || { echo "missing answer_space" >&2; exit 9; }
echo "$req" | grep -q '"source":"eval(10, 5)"' || { echo "missing auxiliary.source" >&2; exit 9; }
printf '{"end":"final","cells":{"out":{"Sum":{"total":15}}},"readings":[]}\n'
"#,
    );

    // Raw-cell implementation: answers in raw cells (`Val { n = 7, tag = 8 }` — different raw
    // values from spec's `n = 10, tag = 5`, same projected `Summarize` total = 15!).
    ws.write_script(
        "raw_peer.sh",
        r#"
cat >/dev/null
printf '{"end":"final","cells":{"k":{"$seq":[{"Done":[]}]},"scratch":0,"out":{"Val":{"n":7,"tag":8}}},"readings":[]}\n'
"#,
    );

    ws.write_flow(
        r#"
[spec]
krs = { package = "app", definition = "main" }

[budget]
time_ms = 600000

[[program]]
cases = "cases/c1.toml"

[[projection]]
name = "summary"
compare = ["out"]
views = { out = "Summarize" }

[[projection]]
name = "peer_summary"
compare = ["out"]
views = { out = "Summarize" }
relation = "peers"

[[implementation]]
name = "ext_proj"
command = ["./ext_proj.sh"]
given = "inputs"
auxiliary = ["source"]
answer_space = "projected"
views = [
  { projection = "summary", required = true },
  { projection = "peer_summary" },
]

[[implementation]]
name = "raw_peer"
command = ["./raw_peer.sh"]
given = "inputs"
views = [
  { projection = "summary", required = true },
  { projection = "peer_summary" },
]

[[check]]
name = "three_way"
projection = "summary"
subjects = ["specification", "raw_peer", "ext_proj"]

[[check]]
name = "peers_only"
projection = "peer_summary"
subjects = "all"
"#,
    );

    // 1. Full compare: spec vs ext_proj (projected) vs raw_peer (raw cells), all agree on total=15.
    let out = ws.run(&[
        "kink",
        "compare",
        "--package",
        "app",
        "--definition",
        "main",
        "--corpus",
        "app/kink",
        "--output",
        "json",
    ]);
    let doc = json_output(&out);
    assert!(
        out.status.success(),
        "expected exit 0, got {:?}:\n{doc:#}\nstderr:\n{}",
        out.status.code(),
        String::from_utf8_lossy(&out.stderr)
    );
    // Each implementation has ONLY its `summary` view in `row["views"]` (zero rows for `peer_summary`!).
    for row in doc["rows"].as_array().unwrap() {
        let views = row["views"].as_array().unwrap();
        assert_eq!(
            views.len(),
            1,
            "peer_summary must not emit spec-vs-impl row: {row:#}"
        );
        assert_eq!(views[0]["view"], "summary");
        assert_eq!(views[0]["verdict"], "equal", "{row:#}");
    }
    // Both checks (`three_way` and `peers_only`) hold!
    let checks = doc["checks"].as_array().unwrap();
    assert_eq!(checks.len(), 2, "{checks:#?}");
    assert_eq!(checks[0]["check"], "three_way");
    assert_eq!(checks[0]["verdict"], "holds", "{checks:#?}");
    assert_eq!(
        checks[0]["classes"][0]["subjects"],
        serde_json::json!(["specification", "raw_peer", "ext_proj"])
    );
    assert_eq!(checks[1]["check"], "peers_only");
    assert_eq!(checks[1]["verdict"], "holds", "{checks:#?}");
    assert_eq!(
        checks[1]["classes"][0]["subjects"],
        serde_json::json!(["ext_proj", "raw_peer"])
    );

    // 2. Projected answer mismatch -> clean codomain diff (`Sum { total: 15 }` vs `Sum { total: 99 }`).
    ws.write_script(
        "ext_proj.sh",
        r#"
cat >/dev/null
printf '{"end":"final","cells":{"out":{"Sum":{"total":99}}},"readings":[]}\n'
"#,
    );
    let out = ws.run(&[
        "kink",
        "compare",
        "--package",
        "app",
        "--definition",
        "main",
        "--corpus",
        "app/kink",
        "--output",
        "json",
    ]);
    let doc = json_output(&out);
    assert_eq!(out.status.code(), Some(1), "{doc:#}");
    let ext_row = doc["rows"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["implementation"] == "ext_proj")
        .unwrap();
    assert_eq!(ext_row["views"][0]["verdict"], "different", "{ext_row:#}");
    assert_eq!(
        ext_row["views"][0]["difference"]["path"], "out.Sum.total",
        "{ext_row:#}"
    );
    assert_eq!(
        ext_row["views"][0]["difference"]["left"]["value"]["document"],
        15
    );
    assert_eq!(
        ext_row["views"][0]["difference"]["right"]["value"]["document"],
        99
    );

    // 3. Pure peer-to-peer flow (only `relation = "peers"`): skips spec baselines (`class == "not-run"`)
    //    and evaluates `Summarize` on raw_peer only while decoding ext_proj in codomain directly!
    ws.write_script(
        "ext_proj.sh",
        r#"
cat >/dev/null
printf '{"end":"final","cells":{"out":{"Sum":{"total":15}}},"readings":[]}\n'
"#,
    );
    ws.write_flow(
        r#"
[spec]
krs = { package = "app", definition = "main" }

[budget]
time_ms = 600000

[[program]]
cases = "cases/c1.toml"

[[projection]]
name = "peer_summary"
compare = ["out"]
views = { out = "Summarize" }
relation = "peers"

[[implementation]]
name = "ext_proj"
command = ["./ext_proj.sh"]
given = "inputs"
auxiliary = ["source"]
answer_space = "projected"
views = [{ projection = "peer_summary" }]

[[implementation]]
name = "raw_peer"
command = ["./raw_peer.sh"]
given = "inputs"
views = [{ projection = "peer_summary" }]

[[check]]
name = "peers_only"
projection = "peer_summary"
subjects = "all"
"#,
    );
    let out = ws.run(&[
        "kink",
        "compare",
        "--package",
        "app",
        "--definition",
        "main",
        "--corpus",
        "app/kink",
        "--output",
        "json",
    ]);
    let doc = json_output(&out);
    assert!(out.status.success(), "{doc:#}");
    assert_eq!(doc["programs"][0]["class"], "not-run", "{doc:#}");
    for row in doc["rows"].as_array().unwrap() {
        assert_eq!(row["views"], serde_json::json!([]), "{row:#}");
    }
    assert_eq!(doc["checks"][0]["verdict"], "holds", "{doc:#}");

    // 4. Conflicting view functions on the same cell for `answer_space = "projected"` are refused.
    ws.write_flow(
        r#"
[spec]
krs = { package = "app", definition = "main" }

[budget]
time_ms = 600000

[[program]]
cases = "cases/c1.toml"

[[projection]]
name = "s1"
compare = ["out"]
views = { out = "Summarize" }

[[projection]]
name = "s2"
compare = ["out"]
views = { out = "DoubleTag" }

[[implementation]]
name = "ext_proj"
command = ["./ext_proj.sh"]
given = "inputs"
answer_space = "projected"
views = [
  { projection = "s1", required = true },
  { projection = "s2", required = true },
]
"#,
    );
    let out = ws.run(&[
        "kink",
        "compare",
        "--package",
        "app",
        "--definition",
        "main",
        "--corpus",
        "app/kink",
        "--output",
        "json",
    ]);
    let doc = json_output(&out);
    assert_eq!(out.status.code(), Some(2), "{doc:#}");
    assert_eq!(doc["refusal"]["reason"], "declaration", "{doc:#}");
    assert!(
        doc["refusal"]["detail"]
            .as_str()
            .unwrap_or_default()
            .contains("conflicting views"),
        "{doc:#}"
    );

    // 5. Viewed-vs-unviewed conflict on the same cell is refused for `answer_space = "projected"`.
    ws.write_flow(
        r#"
[spec]
krs = { package = "app", definition = "main" }

[budget]
time_ms = 600000

[[program]]
cases = "cases/c1.toml"

[[projection]]
name = "viewed"
compare = ["out"]
views = { out = "Summarize" }

[[projection]]
name = "raw"
compare = ["out"]

[[implementation]]
name = "ext_proj"
command = ["./ext_proj.sh"]
given = "inputs"
answer_space = "projected"
views = [
  { projection = "viewed", required = true },
  { projection = "raw", required = true },
]
"#,
    );
    let out = ws.run(&[
        "kink",
        "compare",
        "--package",
        "app",
        "--definition",
        "main",
        "--corpus",
        "app/kink",
        "--output",
        "json",
    ]);
    let doc = json_output(&out);
    assert_eq!(out.status.code(), Some(2), "{doc:#}");
    assert_eq!(doc["refusal"]["reason"], "declaration", "{doc:#}");
    assert!(
        doc["refusal"]["detail"]
            .as_str()
            .unwrap_or_default()
            .contains("unviewed (raw)"),
        "{doc:#}"
    );

    // 6. Explicit `observer = "app:main"` (the subject itself) and omitted `observer` on the same
    //    view function do NOT conflict; `$call` in a projected cell is rejected as malformed.
    ws.write_script(
        "ext_call.sh",
        r#"
cat >/dev/null
printf '{"end":"final","cells":{"out":{"$call":{"Summarize":[{"Val":{"n":10,"tag":5}}]}}},"readings":[]}\n'
"#,
    );
    ws.write_flow(
        r#"
[spec]
krs = { package = "app", definition = "main" }

[budget]
time_ms = 600000

[[program]]
cases = "cases/c1.toml"

[[projection]]
name = "s_default"
compare = ["out"]
views = { out = "Summarize" }

[[projection]]
name = "s_explicit"
compare = ["out"]
views = { out = "Summarize" }
observer = "app:main"

[[implementation]]
name = "ext_call"
command = ["./ext_call.sh"]
given = "inputs"
answer_space = "projected"
views = [
  { projection = "s_default", required = true },
  { projection = "s_explicit", required = true },
]
"#,
    );
    let out = ws.run(&[
        "kink",
        "compare",
        "--package",
        "app",
        "--definition",
        "main",
        "--corpus",
        "app/kink",
        "--output",
        "json",
    ]);
    let doc = json_output(&out);
    assert_eq!(out.status.code(), Some(2), "{doc:#}");
    assert!(
        doc["refusal"].is_null(),
        "explicit self-observer must not conflict: {doc:#}"
    );
    assert_eq!(doc["rows"][0]["failure"]["kind"], "malformed", "{doc:#}");
    assert!(
        doc["rows"][0]["failure"]["detail"]
            .as_str()
            .unwrap_or_default()
            .contains("$call"),
        "{doc:#}"
    );

    // 7. External observer crate (`obs:views`) returning an observer-only codomain sort `ObsSummary`
    //    with `answer_space = "projected"` + omitted view skipping (`omits = ["scratch"]`).
    ws.write_script(
        "ext_obs.sh",
        r#"
cat >/dev/null
printf '{"end":"final","cells":{"out":{"ObsSum":{"total":115}}},"readings":[]}\n'
"#,
    );
    ws.write_flow(
        r#"
[spec]
krs = { package = "app", definition = "main" }

[budget]
time_ms = 600000

[[program]]
cases = "cases/c1.toml"

[[projection]]
name = "obs_summary"
compare = ["out"]
views = { out = "ObsSummarize" }
observer = "obs:views"

[[projection]]
name = "internal_omitted"
compare = ["scratch", "k"]

[[implementation]]
name = "ext_obs"
command = ["./ext_obs.sh"]
given = "inputs"
omits = ["scratch"]
answer_space = "projected"
views = [
  { projection = "obs_summary", required = true },
  { projection = "internal_omitted" },
]
"#,
    );
    let out = ws.run(&[
        "kink",
        "compare",
        "--package",
        "app",
        "--definition",
        "main",
        "--corpus",
        "app/kink",
        "--output",
        "json",
    ]);
    let doc = json_output(&out);
    assert!(out.status.success(), "{doc:#}");
    assert_eq!(doc["rows"][0]["views"][0]["verdict"], "equal", "{doc:#}");
    assert_eq!(
        doc["rows"][0]["views"][1]["verdict"], "not-compared",
        "{doc:#}"
    );
    assert_eq!(doc["rows"][0]["views"][1]["reason"], "omitted", "{doc:#}");
}
