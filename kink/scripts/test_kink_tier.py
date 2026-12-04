"""Unit tests of kink-tier.py's `affected` selection, over a fake `cargo metadata` and fake crate
sources: no cargo, no build. Run them with

    python3 -m unittest discover -s kink/scripts -t kink/scripts -p 'test_*.py'

(scripts/script-unit-tests.sh discovers only under the root scripts/; `kink-tier.py affected`
selects this run for a change under kink/scripts/.)
"""

import contextlib
import importlib.util
import io
import os
import subprocess
import tempfile
import unittest
from pathlib import Path, PurePosixPath

SPEC = importlib.util.spec_from_file_location(
    "kink_tier", Path(__file__).resolve().parent / "kink-tier.py")
tier = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(tier)

ROOT = "/w"


def package(name, directory, deps=(), dev=()):
    return {"name": name, "manifest_path": f"{ROOT}/{directory}/Cargo.toml",
            "dependencies": [{"name": d, "kind": None} for d in deps]
            + [{"name": d, "kind": "dev"} for d in dev]}


# The real graph's shape: kink-pattern and kink-patch are leaves, kink-native builds both, and so
# on up to kink-flow; here kink-flow reaches kink-corpus only through a dev-dependency, and a
# package outside kink/ (`outside`) depends on kink-flow.
METADATA = {
    "workspace_root": ROOT,
    "packages": [
        package("kink-pattern", "kink/crates/kink-pattern"),
        package("kink-patch", "kink/crates/kink-patch", ["serde"]),
        package("kink-native", "kink/crates/kink-native", ["kink-patch", "kink-pattern"]),
        package("kink-campaign", "kink/crates/kink-campaign",
                ["kink-native", "kink-patch", "kink-pattern"]),
        package("kink-corpus", "kink/crates/kink-corpus", ["kink-campaign", "kink-native"]),
        package("kink-flow", "kink/crates/kink-flow", ["kink-campaign"], dev=["kink-corpus"]),
        package("k-rust", "crates/k-rust"),
        package("outside", "krs/crates/outside", ["kink-flow", "k-rust"]),
    ],
}
CRATES = tier.kink_crates(METADATA)
ALL = sorted(CRATES)


def sources(**files):
    """Fake crate sources: every crate empty but those given ({crate: {relative path: text}})."""
    out = {name: {"src/lib.rs": "", "Cargo.toml": ""} for name in CRATES}
    for name, given in files.items():
        out[name.replace("_", "-")].update(given)
    return out


def select(paths, src=None):
    return tier.affected_selection(paths, CRATES, src or sources())


class Metadata(unittest.TestCase):
    def test_kink_crates_are_the_packages_under_kink_with_their_kink_edges(self):
        self.assertEqual(ALL, ["kink-campaign", "kink-corpus", "kink-flow", "kink-native",
                               "kink-patch", "kink-pattern"])
        self.assertEqual(CRATES["kink-patch"]["deps"], set())
        self.assertEqual(CRATES["kink-flow"]["deps"], {"kink-campaign", "kink-corpus"})
        self.assertEqual(CRATES["kink-native"]["dir"], PurePosixPath("kink/crates/kink-native"))

    def test_reverse_dependencies_close_through_every_edge_kind(self):
        self.assertEqual(tier.dependents(CRATES, {"kink-corpus"}), {"kink-corpus", "kink-flow"})
        self.assertEqual(tier.dependents(CRATES, {"kink-pattern"}),
                         {"kink-pattern", "kink-native", "kink-campaign", "kink-corpus",
                          "kink-flow"})
        self.assertEqual(tier.dependents(CRATES, {"kink-flow"}), {"kink-flow"})

    def test_dependents_outside_kink_are_named(self):
        self.assertEqual(tier.outside_dependents(METADATA, CRATES, {"kink-flow"}), ["outside"])
        self.assertEqual(tier.outside_dependents(METADATA, CRATES, {"kink-patch"}), [])


class Selection(unittest.TestCase):
    def test_a_library_change_selects_the_crate_and_its_dependents(self):
        chosen = select(["kink/crates/kink-campaign/src/runner.rs"])
        self.assertEqual(chosen["packages"], ["kink-campaign", "kink-corpus", "kink-flow"])
        self.assertEqual(chosen["added"], ["kink-corpus", "kink-flow"])
        self.assertEqual(chosen["checks"], [])

    def test_a_manifest_or_build_script_change_closes_too(self):
        for path in ["kink/crates/kink-patch/Cargo.toml", "kink/crates/kink-patch/build.rs"]:
            self.assertEqual(select([path])["packages"],
                             ["kink-campaign", "kink-corpus", "kink-flow", "kink-native",
                              "kink-patch"])

    def test_a_test_change_selects_its_crate_alone(self):
        chosen = select(["kink/crates/kink-native/tests/all/data.rs"])
        self.assertEqual(chosen["packages"], ["kink-native"])
        self.assertEqual(chosen["added"], [])

    def test_a_deleted_or_renamed_path_maps_by_prefix(self):
        # Neither path exists anywhere: the mapping reads only the paths.
        chosen = select(["kink/crates/kink-patch/src/gone.rs",
                         "kink/crates/kink-flow/src/moved.rs"])
        self.assertIn("kink-patch", chosen["packages"])
        self.assertIn("kink-flow", chosen["packages"])

    def test_a_path_under_crates_in_no_package_selects_every_crate(self):
        self.assertEqual(select(["kink/crates/kink-new/src/lib.rs"])["packages"], ALL)

    def test_testdata_selects_the_crates_naming_it_and_a_library_readers_dependents(self):
        src = sources(
            kink_campaign={"tests/plan.rs": 'let d = root.join("../../testdata/corpus");'},
            kink_patch={"src/lib.rs": 'const DATA: &str = "testdata";'},
            kink_pattern={"src/lib.rs": "fn prose() { /* see the testdata directory */ }"},
        )
        chosen = select(["kink/testdata/corpus/program.k"], src)
        # kink-patch's library names it, so its dependents follow; kink-campaign's tests do,
        # alone; kink-pattern names the word only as prose.
        self.assertEqual(chosen["packages"], ["kink-campaign", "kink-corpus", "kink-flow",
                                              "kink-native", "kink-patch"])
        self.assertEqual(select(["kink/testdata/x.json"], sources(
            kink_flow={"tests/a.rs": '"../../testdata/x.json"'}))["packages"], ["kink-flow"])

    def test_comment_lines_name_no_path(self):
        files = {"kink/crates/kink-patch/src/lib.rs":
                 '/// reads "../../testdata/x"\n// "testdata"\nfn f() {}\n',
                 "kink/crates/kink-patch/Cargo.toml": '# "testdata/"\n[package]\n',
                 "kink/crates/kink-native/tests/t.rs": 'read("../../testdata/x"); // ok\n',
                 "kink/crates/kink-native/tests/data/expected/a.k": '"testdata/"\n'}
        src = tier.crate_sources(CRATES, list(files), files.__getitem__)
        self.assertNotIn("tests/data/expected/a.k", src["kink-native"])
        self.assertEqual(tier.readers(src, "testdata"), {"kink-native": False})

    def test_names_wants_a_path_boundary(self):
        self.assertTrue(tier.names('join("testdata")', "testdata"))
        self.assertTrue(tier.names('"../../testdata/a"', "testdata"))
        self.assertTrue(tier.names('include_str!("../README.md")', "README.md"))
        self.assertFalse(tier.names('expect("for build scripts")', "scripts"))
        self.assertFalse(tier.names('"mytestdata/"', "testdata"))

    def test_scripts_and_config_select_the_lint_only(self):
        chosen = select(["kink/scripts/kink-tier.py", "kink/.config/kink-tiers.toml"])
        self.assertEqual(chosen["packages"], [])
        self.assertEqual(chosen["checks"], ["lint", "script-tests"])
        self.assertEqual(select(["kink/.config/kink-tiers.toml"])["checks"], ["lint"])

    def test_scripts_select_a_crate_whose_build_names_them(self):
        src = sources(kink_flow={"build.rs": 'rerun("../../scripts/kink-measure")'},
                      kink_corpus={"tests/a.rs": '"../../scripts/kink-tier.py"'})
        chosen = select(["kink/scripts/kink-measure"], src)
        self.assertEqual(chosen["packages"], ["kink-flow"])
        self.assertEqual(chosen["checks"], ["lint", "script-tests"])

    def test_a_crate_readme_selects_the_crate_only_if_a_source_reads_it(self):
        path = "kink/crates/kink-flow/README.md"
        self.assertEqual(select([path])["packages"], [])
        read = sources(kink_flow={"tests/query.rs": 'include_str!("../README.md")'})
        self.assertEqual(select([path], read)["packages"], ["kink-flow"])
        # Another crate reads it only by naming its path from kink/crates/.
        other = sources(kink_corpus={"tests/a.rs": '"../kink-flow/README.md"'},
                        kink_native={"tests/b.rs": '"README.md"'})
        self.assertEqual(select([path], other)["packages"], ["kink-corpus"])

    def test_kink_files_select_the_crates_naming_them(self):
        src = sources(kink_flow={"tests/terminology.rs": 'join("../../terminology.toml")'})
        self.assertEqual(select(["kink/terminology.toml"], src)["packages"], ["kink-flow"])
        chosen = select(["kink/decisions.md"], src)
        self.assertEqual((chosen["packages"], chosen["checks"]), ([], []))
        self.assertEqual(len(chosen["reasons"]), 1)

    def test_clippy_configuration_selects_clippy(self):
        chosen = select(["kink/clippy.toml"])
        self.assertEqual((chosen["packages"], chosen["checks"]), ([], ["clippy"]))

    def test_paths_outside_kink_are_left_to_inputs(self):
        chosen = select(["crates/k-rust/src/lib.rs", "kinkish/a", "kink/crates/kink-flow/src/a.rs"])
        self.assertEqual(chosen["outside"], ["crates/k-rust/src/lib.rs", "kinkish/a"])
        self.assertEqual(chosen["packages"], ["kink-flow"])
        self.assertEqual(len(chosen["reasons"]), 1)

    def test_a_crate_markdown_file_other_than_the_readme_is_the_crates(self):
        self.assertEqual(select(["kink/crates/kink-native/reference/krypto.md"])["packages"],
                         ["kink-campaign", "kink-corpus", "kink-flow", "kink-native"])

    def test_a_crate_naming_another_crates_directory_is_selected(self):
        src = sources(kink_pattern={"tests/a.rs": 'include_str!("../../kink-flow/src/x.rs")'},
                      kink_patch={"src/lib.rs": 'include!("../../kink-flow/tests/t.rs")'})
        chosen = select(["kink/crates/kink-flow/src/x.rs"], src)
        self.assertEqual(chosen["packages"], ["kink-flow", "kink-pattern"])
        # kink-patch's library names kink-flow's tests/, so its dependents follow.
        self.assertEqual(select(["kink/crates/kink-flow/tests/t.rs"], src)["packages"],
                         ["kink-campaign", "kink-corpus", "kink-flow", "kink-native",
                          "kink-patch"])

    def test_affected_sets_add_their_terms_where_a_trigger_matches(self):
        sets = {"identity": {"paths": ["kink/crates/*/src/**", "kink/crates/*/Cargo.toml"],
                             "light": ["binary_id(kink-campaign::all) & test(/^identity::/)"]}}
        chosen = tier.affected_selection(["kink/crates/kink-flow/src/a/b.rs"], CRATES,
                                         sources(), sets)
        self.assertEqual((chosen["packages"], chosen["sets"]), (["kink-flow"], ["identity"]))
        self.assertIn("[affected.identity]", chosen["reasons"][0][1])
        chosen = tier.affected_selection(["kink/crates/kink-flow/tests/a.rs"], CRATES,
                                         sources(), sets)
        self.assertEqual(chosen["sets"], [])
        expr = tier.affected_expr(["kink-flow"], [sets["identity"]])
        self.assertTrue(expr.startswith("package(kink-flow) | ("), expr)
        self.assertIn("binary_id(kink-campaign::all) & test(/^identity::/)", expr)
        self.assertEqual(tier.affected_expr(["kink-a", "kink-b"], []),
                         "package(kink-a) | package(kink-b)")

    def test_the_lint_holds_affected_sets_as_input_sets(self):
        cfg = {"inputs": {"pins": {"paths": ["kink/scripts/kink-tier.py"], "light": ["binary(a)"]}},
               "affected": {"walk": {"paths": ["kink/no-such-file/**"], "light": ["binary(b)"]}}}
        seen = []

        def matches(packages, expr):
            seen.append(expr)
            return ["x t"] if "binary(a)" in expr else []
        saved, tier.nextest_matches = tier.nextest_matches, matches
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                problems = tier.lint_inputs(cfg, [])
        finally:
            tier.nextest_matches = saved
        self.assertEqual(problems, [
            "[affected.walk] trigger matches no tracked file: kink/no-such-file/**",
            "[affected.walk] light term matches no test: binary(b)"])
        self.assertTrue(seen[0].endswith("& (package(kink-native) | package(kink-patch) | "
                                         "package(kink-flow) | package(kink-campaign))"))
        self.assertTrue(seen[1].endswith(f"& ({tier.KINK})"), seen[1])

    def test_the_check_commands(self):
        self.assertEqual(tier.check_command("lint", True), [tier.SCRIPT, "lint", "--portable"])
        self.assertEqual(tier.check_command("lint", False), [tier.SCRIPT, "lint"])


class SeparateTests(unittest.TestCase):
    def test_the_binaries_are_top_level_files_and_main_rs_directories(self):
        self.assertEqual(tier.test_targets([
            "tests/a.rs", "tests/all/main.rs", "tests/all/a.rs", "tests/b/main.rs",
            "tests/support/mod.rs", "tests/data/x.k", "tests/all/deep/main.rs"]),
            {"a", "all", "b"})

    def test_a_crate_with_all_keeps_only_listed_binaries_beside_it(self):
        targets = {"kink-a": {"all", "alloc", "stray"}}
        self.assertEqual(tier.separate_problems(targets, {"kink-a": {"alloc": "an allocator"}}), [
            "kink-a tests/stray.rs: a test binary beside `all` that [separate-tests.kink-a] does "
            "not keep; make it a module of tests/all/, or add the row with the reason it needs a "
            "process of its own"])
        self.assertEqual(tier.separate_problems(
            targets, {"kink-a": {"alloc": "an allocator", "stray": "set_var"}}), [])

    def test_a_crate_without_all_is_not_held(self):
        self.assertEqual(tier.separate_problems({"kink-a": {"x", "y"}}, {}), [])

    def test_a_row_names_an_existing_binary_with_a_reason_of_a_kink_crate(self):
        problems = tier.separate_problems(
            {"kink-a": {"all", "kept"}},
            {"kink-a": {"kept": " ", "gone": "moved"}, "kink-z": {}})
        self.assertEqual(problems, [
            "[separate-tests.kink-z] names no kink crate",
            "[separate-tests.kink-a] gone: no such test binary (tests/gone.rs)",
            "[separate-tests.kink-a] kept: the row gives no reason"])

    def test_the_configuration_names_kink_crates(self):
        separate = tier.config()[tier.SEPARATE]
        self.assertLessEqual(set(separate), set(tier.kink_packages()))


class Command(unittest.TestCase):
    def test_no_change_under_kink_runs_nothing(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            status = tier.affected(["crates/k-rust/src/lib.rs", "--dry-run"])
        self.assertEqual(status, 0)
        self.assertIn("nothing under kink/ changed", out.getvalue())

    def test_changed_paths_list_both_sides_of_a_rename(self):
        with tempfile.TemporaryDirectory() as directory:
            env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t",
                       GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@t",
                       GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1")
            git = lambda *a: subprocess.run(["git", *a], cwd=directory, env=env, check=True,
                                            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            git("init", "-q", "-b", "base")
            source = Path(directory, "kink/crates/kink-native/src")
            source.mkdir(parents=True)
            (source / "moved.rs").write_text("fn f() {}\n" * 20)
            git("add", ".")
            git("commit", "-q", "-m", "a")
            git("checkout", "-q", "-b", "change")
            Path(directory, "kink/crates/kink-patch/src").mkdir(parents=True)
            git("mv", "kink/crates/kink-native/src/moved.rs", "kink/crates/kink-patch/src/moved.rs")
            git("commit", "-q", "-m", "b")
            saved, tier.WORKSPACE = tier.WORKSPACE, Path(directory)
            try:
                paths = tier.changed_paths("base")
            finally:
                tier.WORKSPACE = saved
        self.assertEqual(sorted(paths), ["kink/crates/kink-native/src/moved.rs",
                                         "kink/crates/kink-patch/src/moved.rs"])


if __name__ == "__main__":
    unittest.main()
