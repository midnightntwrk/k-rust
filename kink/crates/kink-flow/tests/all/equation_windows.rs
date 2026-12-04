//! `kink-flow coverage`'s equation windows family at depth 2: the universe is the edges of the
//! may-call graph of the authored function equations, a window `(A, B)` is covered where a
//! comparable program's run applied `B` while it evaluated `A`'s condition or right-hand side
//! (k-rust's equation edges), and an open window whose first equation fired is a frontier target.
//! The universe is counted, the listing bounded by `max_obligations`, never the measure.
//!
//! The fixture is written here: every program ends by itself within a few steps, and the
//! manifest's `[budget] time_ms` is far above what such a run takes (R4-WALLCLOCK), so no result
//! depends on a clock.

use kink_flow::{
    cli::{EXIT_YES, coverage},
    coverage::CoverageOptions,
};
use serde_json::{Value, json};
use std::{fs, path::Path};

/// `go(N)` puts `f(N)` in `<out>`. `f-pos` applies `g` and `k` in its right-hand side, `f-zero`
/// applies `h`; `k-big` applies to no argument at most 5, so a run of `go(1)` applies `f-pos`,
/// `g-one` and `k-small` under it, and not `k-big` or `f-zero`. The may-call graph has four
/// edges: `f-pos` to `g-one`, `k-big` and `k-small`, and `f-zero` to `h-one`.
const EQW_K: &str = r#"module EQW-SYNTAX
  imports INT-SYNTAX
  syntax Pgm ::= go(Int) [symbol(go)]
endmodule

module EQW
  imports EQW-SYNTAX
  imports INT
  syntax Int ::= f(Int) [function, symbol(f)] | g(Int) [function, symbol(g)]
               | h(Int) [function, symbol(h)] | k(Int) [function, symbol(k)]
  configuration <k> $PGM:Pgm </k> <out> 0 </out>
  rule [run]: <k> go(N) => .K ... </k> <out> _ => f(N) </out>
  rule [f-pos]: f(N) => g(N) +Int k(N) requires N >Int 0
  rule [f-zero]: f(N) => h(N) requires N <=Int 0
  rule [g-one]: g(N) => N
  rule [h-one]: h(N) => 0 -Int N
  rule [k-big]: k(N) => N requires N >Int 5
  rule [k-small]: k(_) => 0 [owise]
endmodule
"#;

fn scratch(name: &str) -> std::path::PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-equation-windows-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// A corpus of the fixture with `programs` (`(id, text)`) and the manifest's `coverage` section
/// text; its manifest's path.
fn corpus(name: &str, coverage: &str, programs: &[(&str, &str)]) -> std::path::PathBuf {
    let dir = scratch(name);
    fs::write(dir.join("eqw.k"), EQW_K).unwrap();
    // R4-WALLCLOCK: every run ends by itself within a few steps, far below this bound.
    let mut manifest = format!(
        "[spec]\nentry = \"eqw.k\"\nmain_module = \"EQW\"\nsyntax_module = \
         \"EQW-SYNTAX\"\n\n[budget]\ntime_ms = 600000\n\n{coverage}\n"
    );
    for (id, text) in programs {
        manifest.push_str(&format!(
            "\n[[program]]\nid = \"{id}\"\ntext = \"{text}\"\n"
        ));
    }
    let path = dir.join("FLOW.toml");
    fs::write(&path, manifest).unwrap();
    path
}

/// The derived coverage document of `manifest`, whose command must succeed.
fn document(manifest: &Path) -> Value {
    let (mut document, status) = coverage(manifest, &CoverageOptions::default());
    kink_flow::coverage::derive(&mut document, &kink_flow::cli::KinkFlowSpelling);
    assert_eq!(status, EXIT_YES, "{document:#}");
    document
}

/// The window of two equations (labels without the module).
fn window_id(first: &str, second: &str) -> String {
    format!("equation-window:EQW.{first},EQW.{second}")
}

/// The ids and statuses of the family's listed items.
fn listed(document: &Value) -> Vec<(String, String)> {
    document["families"]["equation_windows"]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("no equation windows: {document:#}"))
        .iter()
        .map(|item| {
            (
                item["id"].as_str().unwrap().to_owned(),
                item["status"].as_str().unwrap().to_owned(),
            )
        })
        .collect()
}

mod kink_tier {
    use super::*;

    /// The nested applications of `go(1)` cover the windows `f-pos, g-one` and `f-pos, k-small`;
    /// `f-pos, k-big` is open with `f-pos` fired, so a frontier target placed at `f-pos`;
    /// `f-zero, h-one` is open and off the frontier, counted and not listed. The universe is the
    /// four edges the fixture's comment counts.
    #[test]
    #[ignore = "kink"]
    fn nested_equations_cover_their_windows_and_the_frontier_is_targeted() {
        let manifest = corpus("nested", "[coverage]\ndepth = 2\n", &[("one", "go(1)")]);
        let document = document(&manifest);
        let family = &document["families"]["equation_windows"];
        assert_eq!(family["depth"], 2, "{family:#}");
        assert_eq!(family["obligations_by_length"], json!({"2": 4}), "{family:#}");
        assert_eq!(family["obligations"], 4, "{family:#}");
        assert_eq!(family["outside_universe"], json!([]), "{family:#}");
        assert_eq!(
            listed(&document),
            [
                (window_id("f-pos", "g-one"), "covered".to_owned()),
                (window_id("f-pos", "k-big"), "open".to_owned()),
                (window_id("f-pos", "k-small"), "covered".to_owned()),
            ],
            "{family:#}"
        );
        assert_eq!(family["covered"], 2, "{family:#}");
        assert_eq!(family["counts"]["open"], 2, "{family:#}");
        assert_eq!(family["counts"]["frontier"], 1, "{family:#}");
        let targets = document["targets"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|target| target["family"] == "equation_windows")
            .collect::<Vec<_>>();
        assert_eq!(targets.len(), 1, "{targets:#?}");
        assert_eq!(targets[0]["item"], window_id("f-pos", "k-big"));
        assert_eq!(targets[0]["programs"], json!(["one"]));
        assert_eq!(targets[0]["fuzz"], Value::Null);
        assert_eq!(
            document["summary"]["per_family"]["equation_windows"],
            json!({"obligations": 4, "covered": 2, "waived": 0, "open": 2})
        );
        let text = kink_flow::coverage::text(&document).unwrap();
        assert!(
            text.contains("equation_windows: 2 of 4 covered"),
            "{text}"
        );
        let verdicts = kink_flow::verdicts::verdicts(&document).unwrap();
        assert!(verdicts.contains("[coverage.equation_windows]"), "{verdicts}");
    }

    /// A `label:` scope restricts the windows to those whose first equation it selects, the
    /// universe and the covered set alike; the shorthand computes the family as its own section
    /// does, and at depth 1 there is none.
    #[test]
    #[ignore = "kink"]
    fn scope_shorthand_and_depth_one() {
        let programs = [("one", "go(1)")];
        let scoped = document(&corpus(
            "scoped",
            "[coverage.equation_windows]\ndepth = 2\nscope = [\"label:f-zero\"]\n",
            &programs,
        ));
        let family = &scoped["families"]["equation_windows"];
        assert_eq!(family["roots"], 1, "{family:#}");
        assert_eq!(family["obligations"], 1, "{family:#}");
        assert_eq!(family["covered"], 0, "{family:#}");
        assert_eq!(listed(&scoped), Vec::<(String, String)>::new());

        let shorthand = document(&corpus("shorthand", "[coverage]\ndepth = 2\n", &programs));
        let spelled = document(&corpus(
            "spelled",
            "[coverage.equation_windows]\ndepth = 2\n",
            &programs,
        ));
        assert_eq!(
            shorthand["families"]["equation_windows"],
            spelled["families"]["equation_windows"]
        );

        let shallow = document(&corpus("shallow", "", &programs));
        assert_eq!(shallow["families"]["equation_windows"], Value::Null);
        let text = kink_flow::coverage::text(&shallow).unwrap();
        assert!(
            text.contains("equation_windows: computed above depth 1 only"),
            "{text}"
        );
    }

    /// `max_obligations` bounds the listing alone: the frontier window that comes last leaves
    /// it, counted, still an open target of the summary, with a warning.
    #[test]
    #[ignore = "kink"]
    fn the_bound_cuts_only_the_listing() {
        let document = document(&corpus(
            "bounded",
            "[coverage]\ndepth = 2\nmax_obligations = 2\n",
            &[("one", "go(1)")],
        ));
        let family = &document["families"]["equation_windows"];
        assert_eq!(family["items"].as_array().unwrap().len(), 2, "{family:#}");
        assert_eq!(family["listing"]["unlisted_frontier"], 1, "{family:#}");
        assert_eq!(family["obligations"], 4, "{family:#}");
        assert_eq!(family["covered"], 2, "{family:#}");
        assert_eq!(family["counts"]["frontier"], 1, "{family:#}");
        assert!(family["warning"].is_string(), "{family:#}");
        assert_eq!(
            document["summary"]["per_family"]["equation_windows"]["open"],
            2
        );
    }
}
