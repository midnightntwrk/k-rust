#!/usr/bin/env python3
"""Run a test tier of the kink crates, check it against its budget, lint tier membership, and
run Clippy over the portable profile's route.

    kink/scripts/kink-tier.py run TIER [--portable] [--no-budget] [--measure] [--and EXPR] [-- NEXTEST_ARGS...]
    kink/scripts/kink-tier.py budget TIER JUNIT [COUNTERS]
    kink/scripts/kink-tier.py lint [--portable]
    kink/scripts/kink-tier.py clippy
    kink/scripts/kink-tier.py inputs (--changed-from REV | PATH...) [--dry-run] [-- NEXTEST_ARGS...]
    kink/scripts/kink-tier.py inputs --list

TIER is light, kink, heavy, gate (light and kink in one run) or all (every tier).
`--and EXPR` narrows the tier to the tests that also match the nextest filterset EXPR
(for example `--and 'package(kink-flow)'`); the budget is not judged on a narrowed run.
Every run selects the kink packages (`-p`, each package of kink/crates) and runs cargo at the
root of k-rust's workspace. The default is the Z3 profile, the kink packages' default features
(less the binaries of `[z3] skip_binaries` in kink/.config/kink-tiers.toml). Z3 is acquired as
k-rust's gates acquire it (docs/testing.md): by default k-rust's `z3-inference-gh-release`
downloads the Z3 release at build time; with `KRUST_GATE_Z3=system` the build links the Z3 the
build environment provides, for example under `with-z3-static-5.3.3`.
`--portable` runs the portable (no-Z3) profile, the kink packages with `--no-default-features`.
`clippy` lints that profile's route with Clippy, warnings denied: the kink packages, and k-rust-backend
and k-rust-fuzz, whose code compiled only without the backend's `z3` feature no Z3 build lints, all
with `--no-default-features` and `--all-targets`, which takes in each library's own build, where
code that no caller reaches is dead, also of a package whose library no integration test or binary
links (`--bins --tests` builds such a library with `cfg(test)` only).
`--measure` runs each test under `perf stat` (kink/scripts/kink-measure, set as cargo's target
runner for the host), keeps each test's user-mode instructions, CPU time and wall time beside the
JUnit report (`counters-TIER[-portable].json`), and judges every light test of a light or gate run
against its instruction budget (kink/.config/kink-tiers.toml), whatever the host's load. Where perf
cannot count (an agent sandbox's seccomp filter drops perf_event_open), the run says `instruction
budgets NOT judged` and goes on unmeasured, with the wall-time budgets judged as without `--measure`.
`budget TIER JUNIT COUNTERS` judges a kept report and its counters file again.
The JUnit report is read from nextest's store directory (`target/nextest` under the workspace root,
which nextest keeps there even when `CARGO_TARGET_DIR` moves cargo's build output).
`inputs` runs the kink tests that read the files a change outside kink touches: the paths of
`git diff --name-only REV...HEAD` (or the PATHs given) select the input sets of `[inputs]` in
kink/.config/kink-tiers.toml whose triggers match them, and one cargo-nextest run (profile `ci`,
Z3 as above) runs the union of their terms over the fixed packages kink-native, kink-patch,
kink-flow and kink-campaign, with `--run-ignored all` when a set has kink-tier terms. `inputs
--list` prints the sets; `lint` also fails on a set's trigger that matches no tracked file and on
a term that matches no test.
The tiers, the module convention, the budgets and the input sets are documented in
kink/.config/kink-tiers.toml.
"""

import json
import os
import shlex
import shutil
import subprocess
import sys
import threading
import time
import tomllib
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path, PurePosixPath

# kink's directory inside k-rust, and the root of k-rust's workspace, where cargo runs.
ROOT = Path(__file__).resolve().parent.parent
WORKSPACE = ROOT.parent
CONFIG = ROOT / ".config" / "kink-tiers.toml"
NEXTEST = WORKSPACE / ".config" / "nextest.toml"
# The nextest profile of the tier runs (WORKSPACE/.config/nextest.toml), which writes the report.
PROFILE = "kink"
KINK = "package(/^kink-/)"
TIER_MODULES = {"kink": "kink_tier", "heavy": "heavy", "external": "external"}


def module_filter(module):
    return f"test(/(^|::){module}::/)"


def tier_of(name):
    """The tier of a test from its path: the first tier module it is inside, else light."""
    parts = name.split("::")[:-1]
    for tier, module in TIER_MODULES.items():
        if module in parts:
            return tier
    return "light"


def junit():
    """The JUnit report of a tier run, in nextest's store directory: `[store] dir` of the root
    nextest configuration, by default `target/nextest` under the workspace root. nextest keeps it
    there whatever CARGO_TARGET_DIR says (cargo-nextest 0.9.143), so a run with another cargo
    target directory still writes its report under the workspace's own `target/`."""
    with NEXTEST.open("rb") as f:
        store = tomllib.load(f).get("store", {}).get("dir", "target/nextest")
    return WORKSPACE / store / PROFILE / "junit.xml"


def config():
    with CONFIG.open("rb") as f:
        return tomllib.load(f)


def kink_packages():
    """The kink packages: the package of each directory of kink/crates."""
    names = []
    for manifest in sorted((ROOT / "crates").glob("*/Cargo.toml")):
        with manifest.open("rb") as f:
            names.append(tomllib.load(f)["package"]["name"])
    return names


def selection(tier, portable, cfg, narrow=None):
    """The nextest arguments that select TIER, narrowed to NARROW if given."""
    packages = [arg for p in kink_packages() for arg in ("-p", p)]
    z3 = not portable
    if portable:
        packages += ["--no-default-features"]
    elif os.environ.get("KRUST_GATE_Z3") != "system":
        packages += ["--features", "k-rust/z3-inference-gh-release"]
    expr = KINK
    heavy, kink, external = (module_filter(TIER_MODULES[t]) for t in ("heavy", "kink", "external"))
    if tier == "light":
        ignored = []
    elif tier == "kink":
        ignored, expr = ["--run-ignored", "only"], f"{expr} & {kink}"
    elif tier == "heavy":
        ignored, expr = ["--run-ignored", "only"], f"{expr} & {heavy}"
    elif tier == "gate":
        ignored, expr = ["--run-ignored", "all"], f"{expr} & not {heavy} & not {external}"
    elif tier == "all":
        ignored, expr = ["--run-ignored", "all"], f"{expr} & not {external}"
    else:
        sys.exit(f"unknown tier {tier!r}: light, kink, heavy, gate or all")
    if z3 and tier != "heavy" and cfg["z3"]["skip_binaries"]:
        skipped = " | ".join(f"binary_id({b})" for b in cfg["z3"]["skip_binaries"])
        expr = f"{expr} & not ({skipped})"
    if narrow:
        expr = f"({expr}) & ({narrow})"
    return packages + ignored + ["-E", expr]


# The seconds between two samples of the other jobs' load during a tier run ([`LoadSampler`]).
LOAD_INTERVAL_S = 5.0


def half_cpus():
    """The load above which the host is busy: half its CPUs."""
    return (os.cpu_count() or 1) / 2


def _stat(path):
    """The fields of a /proc stat file after the command name: state, ppid, ...; None if gone."""
    try:
        text = Path(path).read_text()
    except OSError:
        return None
    return text[text.rindex(")") + 2:].split()


def _running_in_tree(root):
    """The tasks (threads) in state R of `root` and every process descended from it."""
    children = {}
    for entry in os.scandir("/proc"):
        if entry.name.isdigit():
            fields = _stat(f"/proc/{entry.name}/stat")
            if fields:
                children.setdefault(int(fields[1]), []).append(int(entry.name))
    running, stack = 0, [root]
    while stack:
        pid = stack.pop()
        stack.extend(children.get(pid, []))
        try:
            tasks = os.listdir(f"/proc/{pid}/task")
        except OSError:
            continue
        for task in tasks:
            fields = _stat(f"/proc/{pid}/task/{task}/stat")
            if fields and fields[0] == "R":
                running += 1
    return running


def _running_on_host():
    """The tasks in state R on the host (/proc/loadavg's fourth field), less the reader."""
    return int(Path("/proc/loadavg").read_text().split()[3].split("/")[0]) - 1


class LoadSampler:
    """The other jobs' load during a tier run: every LOAD_INTERVAL_S seconds, the host's running
    tasks less those of this script's own process tree (cargo, nextest and the tests).

    A budget is wall time, which another job's load stretches, so it is judged only on a run the
    other jobs left unloaded. The load average cannot say that: during a run it counts the run's
    own test threads, about one per CPU, and sampled only at the start and the end it misses the
    builds other sessions start mid-run (a light run read 7 at its start and 55 at its end)."""

    def __init__(self):
        self.samples = []
        self._done = threading.Event()
        self._thread = threading.Thread(target=self._sample, daemon=True)

    def _sample(self):
        while True:
            host, own = _running_on_host(), _running_in_tree(os.getpid())
            self.samples.append(max(host - own, 0))
            if self._done.wait(LOAD_INTERVAL_S):
                break

    def start(self):
        self._thread.start()
        return self

    def stop(self):
        self._done.set()
        self._thread.join()
        return self.samples


# The target runner of a measured run ([`counters`]).
MEASURE = ROOT / "scripts" / "kink-measure"


def perf_counts():
    """Whether `perf stat` can count this user's processes' user-mode instructions."""
    try:
        return subprocess.run(["perf", "stat", "-x,", "-e", "instructions:u", "--", "true"],
                              stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
    except OSError:
        return False


def runner_variable():
    """Cargo's target-runner variable for the host triple, CARGO_TARGET_<TRIPLE>_RUNNER."""
    out = subprocess.run(["rustc", "-vV"], check=True, stdout=subprocess.PIPE, text=True).stdout
    host = next(l.split(":", 1)[1].strip() for l in out.splitlines() if l.startswith("host:"))
    return "CARGO_TARGET_" + host.upper().replace("-", "_").replace(".", "_") + "_RUNNER"


def counters(directory):
    """Each measured test's counters from kink-measure's `perf stat` files, keyed as the JUnit
    report names a test (`BINARY_ID TEST`): user-mode instructions, task-clock, user and system
    CPU seconds, and wall seconds."""
    out = {}
    for path in sorted(directory.glob("*.perf")):
        binary, _, test = path.stem.partition("$")
        binary = binary.replace("+", "/")
        row = {}
        for line in path.read_text().splitlines():
            words = line.split()
            if len(words) >= 2 and words[1] == "instructions:u":
                row["instructions_u"] = int(words[0])
            elif len(words) >= 3 and words[2] == "task-clock":
                row["task_clock_s"] = float(words[0]) / 1e3
            elif line.endswith("seconds time elapsed"):
                row["wall_s"] = float(words[0])
            elif line.endswith("seconds user"):
                row["user_s"] = float(words[0])
            elif line.endswith("seconds sys"):
                row["sys_s"] = float(words[0])
        if "instructions_u" in row:
            out[f"{binary} {test}"] = row
    return out


def counter_report(tier, measured):
    """Print the measured run's instruction summary: tier sums and the 20 largest tests."""
    light = {n: r for n, r in measured.items() if tier_of(n.split(" ", 1)[1]) == "light"}
    g = lambda rows: sum(r["instructions_u"] for r in rows.values()) / 1e9
    cpu = lambda rows: sum(r.get("task_clock_s", 0) for r in rows.values())
    print(f"kink-tier {tier} counters: {len(measured)} tests, {g(measured):.0f} G instructions:u, "
          f"{cpu(measured):.0f} CPU s; light {len(light)} tests, {g(light):.0f} G instructions:u, "
          f"{cpu(light):.0f} CPU s")
    print("most instructions:u:")
    for name, row in sorted(measured.items(), key=lambda kv: -kv[1]["instructions_u"])[:20]:
        print(f"  {row['instructions_u'] / 1e9:8.1f} G  {row.get('task_clock_s', 0):7.1f} CPU s  "
              f"{row.get('wall_s', 0):7.1f} s  {tier_of(name.split(' ', 1)[1]):5s}  {name}")


def instruction_budget(tier, names, measured, cfg):
    """Judge the light tests among `names` (the tests a TIER run ran, keyed `BINARY_ID TEST` as
    the JUnit report and the counters name them) against their instruction budgets, from the run's
    counters (`measured`, [`counters`]); return the summary words and the over-budget lines.

    Each light test retires at most `[tier.light] instructions_g` G user-mode instructions, the
    rows of `[tier.light] protected` at most `protected_instructions_g`; and the light tests
    together at most `instructions_total_g` where that is set. A light test without counters
    escaped the measurement and is over budget: a measured run never passes a test it did not
    count. Instructions are work, which another job's load does not stretch, so these budgets are
    judged on every measured run."""
    if tier not in ("light", "gate"):
        return "instruction budgets not applicable", []
    limits = cfg["tier"]["light"]
    bound, protected_bound = limits["instructions_g"], limits["protected_instructions_g"]
    protected = set(limits["protected"])
    total_bound = limits.get("instructions_total_g")
    light = [n for n in names if tier_of(n.split(" ", 1)[1]) == "light"]
    over, total, largest = [], 0, (0, None)
    for name in light:
        row = measured.get(name)
        if row is None:
            over.append(f"light test without counters (not measured): {name}")
            continue
        g = row["instructions_u"] / 1e9
        total += g
        largest = max(largest, (g, name))
        limit = protected_bound if name in protected else bound
        if g > limit:
            over.append(f"light test over {limit} G instructions:u: {name} ({g:.1f} G)")
    if total_bound is None:
        total_words = "total not judged (no instructions_total_g)"
    else:
        total_words = f"budget {total_bound} G"
        if total > total_bound:
            over.append(f"light tests' instructions:u {total:.0f} G over the total of "
                        f"{total_bound} G")
    words = (f"light instructions:u {total:.0f} G over {len(light)} tests ({total_words}), "
             f"largest {largest[0]:.1f} G (bound {bound} G, {protected_bound} G for the "
             f"{len(protected)} protected rows), instruction budgets judged")
    return words, over


def budget(tier, junit, cfg, loads, measured=None, unmeasured="instruction budgets not measured"):
    """Check a JUnit report against TIER's budget, given the other jobs' load sampled during the
    run (`loads`, [`LoadSampler`]) and the run's counters (`measured`, None for a run without
    them, whose summary then says `unmeasured`); return the exit status. The time budgets are
    judged only when the other jobs' mean load is at most half the CPUs; otherwise the run says
    so on a line of its own, and its summary says `NOT judged`, so that a gate whose budgets are
    rarely judged is seen. The instruction budgets ([`instruction_budget`]) are judged on every
    measured run, whatever the load."""
    try:
        root = ET.parse(junit).getroot()
    except (OSError, ET.ParseError) as e:
        print(f"kink-tier budget: no readable JUnit report at {junit}: {e}", file=sys.stderr)
        return 1
    cases = [
        (float(c.get("time", "0")), f"{c.get('classname')} {c.get('name')}")
        for c in root.iter("testcase")
        if c.find("skipped") is None
    ]
    if not cases:
        print("kink-tier budget: the report holds no test that ran", file=sys.stderr)
        return 1
    wall = float(root.get("time", "0"))
    limits = cfg["tier"][tier]
    over = []
    if wall > limits["wall_s"]:
        over.append(f"wall {wall:.1f} s over the {tier} budget of {limits['wall_s']} s")
    bound = cfg["tier"]["light"]["per_test_s"]
    for seconds, name in cases:
        light = tier_of(name.split(" ", 1)[1]) == "light"
        if (tier in ("light", "gate", "all") and light) and seconds > bound:
            over.append(f"light test over {bound} s: {name} ({seconds:.1f} s)")
    if measured is None:
        instruction_words, instruction_over = unmeasured, []
    else:
        instruction_words, instruction_over = instruction_budget(
            tier, [name for _, name in cases], measured, cfg)
    cases.sort(reverse=True)
    mean, peak, bound_load = sum(loads) / len(loads), max(loads), half_cpus()
    judged = mean <= bound_load
    print(f"kink-tier {tier}: {len(cases)} tests, wall {wall:.1f} s (budget {limits['wall_s']} s), "
          f"summed {sum(s for s, _ in cases):.0f} s, other jobs' running tasks mean {mean:.1f} "
          f"max {peak} over {len(loads)} samples, {os.cpu_count()} CPUs, time budgets "
          f"{'judged' if judged else 'NOT judged'}; {instruction_words}")
    print("slowest:")
    for seconds, name in cases[:20]:
        print(f"  {seconds:8.1f} s  {name}")
    for line in over + instruction_over:
        print(f"OVER BUDGET: {line}", file=sys.stderr)
    if not judged:
        line = (f"kink-tier {tier}: time budgets NOT judged: other jobs' mean load {mean:.1f} > "
                f"{bound_load:.0f} (half the CPUs)")
        print(line)
        print(line, file=sys.stderr)
        over = []
    return 1 if over or instruction_over else 0


def run(argv):
    portable = "--portable" in argv
    check = "--no-budget" not in argv
    extra = argv[argv.index("--") + 1:] if "--" in argv else []
    own = argv[:argv.index("--")] if "--" in argv else argv
    narrow = None
    if "--and" in own:
        at = own.index("--and")
        if at + 1 >= len(own):
            sys.exit(__doc__)
        narrow = own[at + 1]
        own = own[:at] + own[at + 2:]
        check = False
    positional = [a for a in own if not a.startswith("--")]
    if len(positional) != 1:
        sys.exit(__doc__)
    tier, cfg = positional[0], config()
    measure = "--measure" in own
    env = dict(os.environ)
    suffix = f"{tier}{'-portable' if portable else ''}"
    measured_dir = junit().parent / f"counters-{suffix}"
    unmeasured = "instruction budgets not measured"
    if measure and not perf_counts():
        unmeasured = ("instruction budgets NOT judged: `perf stat -e instructions:u` cannot count "
                      "here (perf missing, kernel.perf_event_paranoid > 1, or a seccomp filter)")
        print(f"kink-tier {tier}: {unmeasured}")
        print(f"kink-tier {tier}: {unmeasured}", file=sys.stderr)
        measure = False
    measured = None
    if measure:
        shutil.rmtree(measured_dir, ignore_errors=True)
        measured_dir.mkdir(parents=True)
        env[runner_variable()] = str(MEASURE)
        env["KINK_MEASURE_DIR"] = str(measured_dir)
    if narrow is None:
        # A whole-tier run lints tier membership first: an ignored test outside every tier module
        # is in no tier's filter, so no run would ever show it (the kink gate runs `run`, not
        # `lint`). The listing uses the run's own packages and build.
        problems, _ = membership(selection("light", portable, cfg)[:-2])
        for line in problems:
            print(f"LINT: {line}", file=sys.stderr)
        if problems:
            print(f"kink-tier {tier}: {len(problems)} tests outside their tier; "
                  "`kink-tier.py lint` names them", file=sys.stderr)
            return 1
    command = ["cargo", "nextest", "run", "--profile", PROFILE, "--no-fail-fast"]
    command += selection(tier, portable, cfg, narrow) + extra
    print("+", " ".join(command), flush=True)
    sampler = LoadSampler().start()
    began = time.monotonic()
    report = junit()
    if report.exists():
        report.unlink()
    status = subprocess.call(command, cwd=WORKSPACE, env=env)
    loads = sampler.stop()
    print(f"kink-tier {tier}{' (portable)' if portable else ''}: exit {status}, "
          f"{time.monotonic() - began:.1f} s including the build", flush=True)
    if measure:
        measured = counters(measured_dir)
        kept = junit().with_name(f"counters-{suffix}.json")
        kept.write_text(json.dumps(measured, indent=1, sort_keys=True))
        print(f"kink-tier: counters of {len(measured)} tests kept at {kept}")
        counter_report(tier, measured)
    if not check or tier == "all":
        return status
    if report.exists():
        kept = report.with_name(f"junit-{tier}{'-portable' if portable else ''}.xml")
        shutil.copyfile(report, kept)
        print(f"kink-tier: JUnit report kept at {kept}")
    return status or budget(tier, report, cfg, loads, measured, unmeasured)


def membership(packages):
    """The tier-membership problems of the kink tests of `packages`, and each tier's count: an
    ignored test outside every tier module runs in no tier, and a test inside one that is not
    ignored runs in the light tier."""
    listed = subprocess.run(
        ["cargo", "nextest", "list", *packages, "--run-ignored", "all",
         "--message-format", "json", "-E", KINK],
        cwd=WORKSPACE, check=True, stdout=subprocess.PIPE, text=True,
    ).stdout
    problems, counts = [], {}
    for binary, suite in json.loads(listed)["rust-suites"].items():
        for name, case in suite["testcases"].items():
            if case["filter-match"]["status"] != "matches":
                continue
            tier = tier_of(name)
            counts[tier] = counts.get(tier, 0) + 1
            if case["ignored"] and tier == "light":
                problems.append(f"{binary} {name}: ignored outside a kink_tier, heavy or external "
                                "module, so no tier runs it")
            if not case["ignored"] and tier != "light":
                problems.append(f"{binary} {name}: inside a {TIER_MODULES[tier]} module but not "
                                "ignored, so the light tier runs it")
    return problems, counts


def lint(argv):
    portable = "--portable" in argv
    cfg = config()
    packages = selection("light", portable, cfg)[:-2]
    problems, counts = membership(packages)
    # An override whose filter matches no test (a test renamed or moved into a tier module) would
    # silently stop applying its group or timeout. Checked in either profile, each of which lists
    # every kink package; k-rust's own overrides name no kink package and are left out.
    with NEXTEST.open("rb") as f:
        overrides = tomllib.load(f).get("profile", {}).get("default", {}).get("overrides", [])
    for override in overrides:
        if "kink-" not in override["filter"]:
            continue
        matched = subprocess.run(
            ["cargo", "nextest", "list", *packages, "--run-ignored", "all",
             "--message-format", "json", "-E", override["filter"]],
            cwd=WORKSPACE, check=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True,
        ).stdout
        if not any(case["filter-match"]["status"] == "matches"
                   for suite in json.loads(matched)["rust-suites"].values()
                   for case in suite["testcases"].values()):
            problems.append(f"{NEXTEST.relative_to(WORKSPACE)} override matches no test: "
                            f"{override['filter']}")
    print("kink-tier lint:", ", ".join(f"{t} {n}" for t, n in sorted(counts.items())))
    # The input sets run in the Z3 profile only (`inputs`), so only its lint checks them.
    if not portable:
        problems += lint_inputs(cfg, packages)
    for line in problems:
        print(f"LINT: {line}", file=sys.stderr)
    return 1 if problems else 0


# The packages of every `inputs` run, whichever sets it selects: always the same four, so that
# every such run unifies the same features and reuses one build (dropping one of them changes
# feature unification and rebuilds the others).
INPUT_PACKAGES = ["kink-native", "kink-patch", "kink-flow", "kink-campaign"]
# The nextest profile of an `inputs` run: `ci` (no fail-fast, failures printed at the end), not
# `kink`, whose JUnit report belongs to the tier runs.
INPUT_PROFILE = "ci"
INPUT_KEYS = {"about", "paths", "light", "kink"}


def input_sets(cfg):
    """The input sets of `[inputs]` (kink/.config/kink-tiers.toml), by name."""
    sets = cfg.get("inputs", {})
    for name, entry in sets.items():
        unknown = set(entry) - INPUT_KEYS
        if unknown or not entry.get("paths") or not (entry.get("light") or entry.get("kink")):
            sys.exit(f"kink-tiers.toml [inputs.{name}]: needs `paths` and `light` or `kink` "
                     f"terms, and holds only {sorted(INPUT_KEYS)} (unknown: {sorted(unknown)})")
    return sets


# The tier modules as one filterset: a test inside any of them.
IN_TIER_MODULE = f"test(/(^|::)({'|'.join(TIER_MODULES.values())})::/)"


def tier_held(terms, tier):
    """The union of `terms` held to `tier`: `light` terms match no test of a tier module, `kink`
    terms only tests of a `kink_tier` module. So a union of sets runs under `--run-ignored all`
    without taking in a heavy or external test."""
    union = " | ".join(f"({term})" for term in terms)
    if tier == "light":
        return f"({union}) & not {IN_TIER_MODULE}"
    return f"({union}) & {module_filter(TIER_MODULES['kink'])}"


def input_terms(entry):
    """Every term of an input set with its tier, as (tier, term, filterset)."""
    return [(tier, term, tier_held([term], tier))
            for tier in ("light", "kink") for term in entry.get(tier, [])]


def input_expr(entries):
    """The union of the sets' terms, one nextest filterset, each term once."""
    parts = []
    for tier in ("light", "kink"):
        terms = list(dict.fromkeys(t for entry in entries for t in entry.get(tier, [])))
        if terms:
            parts.append(tier_held(terms, tier))
    return " | ".join(f"({part})" for part in parts)


def input_packages():
    """The fixed packages of an `inputs` run, and Z3 as `selection` acquires it."""
    packages = [arg for p in INPUT_PACKAGES for arg in ("-p", p)]
    if os.environ.get("KRUST_GATE_Z3") != "system":
        packages += ["--features", "k-rust/z3-inference-gh-release"]
    return packages


def triggered(entry, paths):
    """The paths among `paths` (relative to the workspace root) that a trigger of the set matches
    (`PurePosixPath.full_match`: `*` within a segment, `**` across segments)."""
    return [p for p in paths
            if any(PurePosixPath(p).full_match(pattern) for pattern in entry["paths"])]


def inputs(argv):
    cfg = config()
    sets = input_sets(cfg)
    extra = argv[argv.index("--") + 1:] if "--" in argv else []
    own = argv[:argv.index("--")] if "--" in argv else argv
    if own == ["--list"]:
        for name, entry in sets.items():
            print(f"[{name}] {entry.get('about', '')}".rstrip())
            for pattern in entry["paths"]:
                print(f"  trigger  {pattern}")
            for tier, term, _ in input_terms(entry):
                print(f"  {tier:5s}    {term}")
            print(f"  -E       {input_expr([entry])}")
        return 0
    dry = "--dry-run" in own
    own = [a for a in own if a != "--dry-run"]
    paths = []
    if "--changed-from" in own:
        at = own.index("--changed-from")
        if at + 1 >= len(own):
            sys.exit(__doc__)
        rev = own[at + 1]
        own = own[:at] + own[at + 2:]
        paths += subprocess.run(["git", "diff", "--name-only", f"{rev}...HEAD"], cwd=WORKSPACE,
                                check=True, stdout=subprocess.PIPE, text=True).stdout.split()
    elif not own:
        sys.exit(__doc__)
    if any(a.startswith("-") for a in own):
        sys.exit(__doc__)
    paths += own
    chosen = []
    for name, entry in sets.items():
        hits = triggered(entry, paths)
        if hits:
            chosen.append(entry)
            shown = ", ".join(hits[:5]) + (f" and {len(hits) - 5} more" if len(hits) > 5 else "")
            print(f"kink-tier inputs: [{name}] read by {shown}")
    if not chosen:
        print(f"kink-tier inputs: no input set reads any of the {len(paths)} paths; nothing to run")
        return 0
    kink = any(entry.get("kink") for entry in chosen)
    command = ["cargo", "nextest", "run", "--profile", INPUT_PROFILE, "--no-fail-fast",
               *input_packages(), *(["--run-ignored", "all"] if kink else []),
               "-E", input_expr(chosen), *extra]
    print("+", shlex.join(command), flush=True)
    if dry:
        return 0
    began = time.monotonic()
    status = subprocess.call(command, cwd=WORKSPACE)
    print(f"kink-tier inputs: exit {status}, {time.monotonic() - began:.1f} s including the build")
    return status


def nextest_matches(packages, expr):
    """The tests of `packages` (any tier) that the nextest filterset `expr` matches, by name."""
    listed = subprocess.run(
        ["cargo", "nextest", "list", *packages, "--run-ignored", "all",
         "--message-format", "json", "-E", expr],
        cwd=WORKSPACE, check=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True,
    ).stdout
    return [f"{binary} {name}"
            for binary, suite in json.loads(listed)["rust-suites"].items()
            for name, case in suite["testcases"].items()
            if case["filter-match"]["status"] == "matches"]


def lint_inputs(cfg, packages):
    """The input sets' problems: a trigger that matches no tracked file, and a term that matches
    no test of the `inputs` packages in its tier (a test renamed, moved or deleted under a set
    would otherwise leave its set silently smaller). The tests are listed with the lint's own
    `packages` (every kink package, one build) and each term held to [`INPUT_PACKAGES`]: listing
    with those four alone would unify other features and build again."""
    only = " | ".join(f"package({p})" for p in INPUT_PACKAGES)
    problems = []
    sets = input_sets(cfg)
    tracked = subprocess.run(["git", "ls-files"], cwd=WORKSPACE, check=True,
                             stdout=subprocess.PIPE, text=True).stdout.split()
    for name, entry in sets.items():
        for pattern in entry["paths"]:
            if not any(PurePosixPath(p).full_match(pattern) for p in tracked):
                problems.append(f"[inputs.{name}] trigger matches no tracked file: {pattern}")
    terms = [(name, tier, term, expr)
             for name, entry in sets.items() for tier, term, expr in input_terms(entry)]
    # Each list only runs the built test binaries' `--list`; a few at a time.
    with ThreadPoolExecutor(max_workers=4) as pool:
        found = list(pool.map(lambda t: nextest_matches(packages, f"({t[3]}) & ({only})"),
                              terms))
    for (name, tier, term, _), tests in zip(terms, found):
        if not tests:
            problems.append(f"[inputs.{name}] {tier} term matches no test: {term}")
    print("kink-tier lint: inputs", ", ".join(
        f"{name} {len({t for (n, *_), tests in zip(terms, found) if n == name for t in tests})}"
        for name in sets))
    return problems


# The packages outside kink/crates whose no-Z3 route the portable profile builds and `clippy` lints.
NO_Z3_ROUTE = ["k-rust-backend", "k-rust-fuzz"]


def clippy(argv):
    if argv:
        sys.exit(__doc__)
    packages = [arg for p in NO_Z3_ROUTE + kink_packages() for arg in ("-p", p)]
    command = ["cargo", "clippy", "--locked", "--no-deps", "--keep-going", "--all-targets",
               "--no-default-features", *packages, "--", "-D", "warnings"]
    print("+", " ".join(command), flush=True)
    return subprocess.call(command, cwd=WORKSPACE)


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    command, argv = sys.argv[1], sys.argv[2:]
    if command == "run":
        return run(argv)
    if command == "budget" and len(argv) in (2, 3):
        cfg = config()
        measured = json.loads(Path(argv[2]).read_text()) if len(argv) == 3 else None
        # No run to sample: the load average now stands for the other jobs' load.
        return budget(argv[0], Path(argv[1]), cfg, [os.getloadavg()[0]], measured)
    if command == "lint":
        return lint(argv)
    if command == "clippy":
        return clippy(argv)
    if command == "inputs":
        return inputs(argv)
    sys.exit(__doc__)


if __name__ == "__main__":
    sys.exit(main())
