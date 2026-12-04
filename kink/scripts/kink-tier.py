#!/usr/bin/env python3
"""Run a test tier of the kink crates, check it against its budget, lint tier membership, and
run Clippy over the portable profile's route.

    kink/scripts/kink-tier.py run TIER [--portable] [--no-budget] [--measure] [--and EXPR] [-- NEXTEST_ARGS...]
    kink/scripts/kink-tier.py budget TIER JUNIT [COUNTERS]
    kink/scripts/kink-tier.py lint [--portable]
    kink/scripts/kink-tier.py clippy
    kink/scripts/kink-tier.py inputs (--changed-from REV | PATH...) [--dry-run] [-- NEXTEST_ARGS...]
    kink/scripts/kink-tier.py inputs --list
    kink/scripts/kink-tier.py affected (--changed-from REV | PATH...) [--portable] [--dry-run] [-- NEXTEST_ARGS...]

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
--list` prints the sets; `lint` also fails on a set's trigger (of `[inputs]` or `[affected]`)
that matches no tracked file and on a term that matches no test.
`inputs` is for a change outside kink/; `affected` is for a change inside it.
`affected` runs the checks a change inside kink/ can fail, so that nobody picks them by hand: the
paths of `git diff --name-only --no-renames REV...HEAD` (or the PATHs given) under kink/ select
kink crates and checks (`affected_selection` states the rule for each kind of path: a crate's
code selects the crate and, through the reverse dependencies of `cargo metadata`, every kink crate
that builds it; kink/testdata, kink/examples and kink's other files select the crates whose
sources name them; kink/scripts and kink/.config select `lint` and, for a script, the scripts'
unit tests, kink/scripts/test_*.py; a path matching a trigger of an `[affected]` set adds the
set's terms, for a test that reads other crates' files without naming them), then it runs those
checks and the gate tier narrowed to the selected packages and terms
(`run gate --and 'package(a) | ...'`, in the profile `--portable` picks; the
`lint` it selects is that profile's). `--dry-run` prints each path's reason, the packages and the
commands. A change owes both profiles, as the kink gate does:
`kink-tier.py affected --changed-from main && kink-tier.py affected --changed-from main --portable`.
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


def tier_command(tier, portable, cfg, narrow=None, extra=()):
    """The cargo-nextest command of a TIER run, narrowed to NARROW if given."""
    return (["cargo", "nextest", "run", "--profile", PROFILE, "--no-fail-fast"]
            + selection(tier, portable, cfg, narrow) + list(extra))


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
    command = tier_command(tier, portable, cfg, narrow, extra)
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


# A kink crate's one integration-test binary (kink/README.md, "One test binary per crate"), and the
# table of kink/.config/kink-tiers.toml naming the test binaries each crate keeps beside it.
ALL_TESTS = "all"
SEPARATE = "separate-tests"


def test_targets(paths):
    """The integration-test binaries cargo discovers from `paths`, the files under a crate's
    `tests` directory relative to the crate: `NAME` of `tests/NAME.rs` and of
    `tests/NAME/main.rs`. Every other file under `tests` (a module of a binary, test data) is no
    binary."""
    targets = set()
    for path in paths:
        parts = PurePosixPath(path).parts
        if len(parts) == 2 and parts[0] == "tests" and parts[1].endswith(".rs"):
            targets.add(parts[1].removesuffix(".rs"))
        elif len(parts) == 3 and parts[0] == "tests" and parts[2] == "main.rs":
            targets.add(parts[1])
    return targets


def crate_test_targets():
    """The integration-test binaries of each kink package, by package name, from the files on
    disk as cargo discovers them (a file not yet added to git is a binary too)."""
    targets = {}
    for manifest in sorted((ROOT / "crates").glob("*/Cargo.toml")):
        with manifest.open("rb") as f:
            name = tomllib.load(f)["package"]["name"]
        directory = manifest.parent
        targets[name] = test_targets(
            p.relative_to(directory).as_posix()
            for pattern in ("tests/*.rs", "tests/*/main.rs") for p in directory.glob(pattern))
    return targets


def separate_problems(targets, separate):
    """The problems of the crates' test binaries (`targets`, by crate) against `[separate-tests]`
    (`separate`, by crate: {binary: reason}). In a crate that has an `all` binary every other
    binary must be a row of the crate's table; in every crate a row must name a binary that exists
    and give a reason, and a table must name a kink crate."""
    problems = []
    for crate in sorted(set(separate) - set(targets)):
        problems.append(f"[{SEPARATE}.{crate}] names no kink crate")
    for crate, names in sorted(targets.items()):
        rows = separate.get(crate, {})
        for name in sorted(set(rows) - names):
            problems.append(f"[{SEPARATE}.{crate}] {name}: no such test binary (tests/{name}.rs)")
        for name, reason in sorted(rows.items()):
            if not isinstance(reason, str) or not reason.strip():
                problems.append(f"[{SEPARATE}.{crate}] {name}: the row gives no reason")
        if ALL_TESTS not in names:
            continue
        for name in sorted(names - set(rows) - {ALL_TESTS}):
            problems.append(f"{crate} tests/{name}.rs: a test binary beside `{ALL_TESTS}` that "
                            f"[{SEPARATE}.{crate}] does not keep; make it a module of "
                            f"tests/{ALL_TESTS}/, or add the row with the reason it needs a "
                            "process of its own")
    return problems


def lint(argv):
    portable = "--portable" in argv
    cfg = config()
    packages = selection("light", portable, cfg)[:-2]
    problems, counts = membership(packages)
    problems += separate_problems(crate_test_targets(), cfg.get(SEPARATE, {}))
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


def input_sets(cfg, table="inputs"):
    """The input sets of `[inputs]` (kink/.config/kink-tiers.toml), or of `[affected]`, whose
    sets have the same shape, by name."""
    sets = cfg.get(table, {})
    for name, entry in sets.items():
        unknown = set(entry) - INPUT_KEYS
        if unknown or not entry.get("paths") or not (entry.get("light") or entry.get("kink")):
            sys.exit(f"kink-tiers.toml [{table}.{name}]: needs `paths` and `light` or `kink` "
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
    """The problems of the input sets and of `affected`'s sets: a trigger that matches no tracked
    file, and a term that matches no test of the packages its command runs, in its tier (a test
    renamed, moved or deleted under a set would otherwise leave its set silently smaller). The
    tests are listed with the lint's own `packages` (every kink package, one build); an input
    set's terms are held to [`INPUT_PACKAGES`] (listing with those four alone would unify other
    features and build again), an `affected` set's to the kink packages its gate run takes."""
    only = " | ".join(f"package({p})" for p in INPUT_PACKAGES)
    problems = []
    sets = {f"inputs.{name}": (entry, only) for name, entry in input_sets(cfg).items()}
    sets |= {f"affected.{name}": (entry, KINK)
             for name, entry in input_sets(cfg, "affected").items()}
    tracked = subprocess.run(["git", "ls-files"], cwd=WORKSPACE, check=True,
                             stdout=subprocess.PIPE, text=True).stdout.split()
    for name, (entry, _) in sets.items():
        for pattern in entry["paths"]:
            if not any(PurePosixPath(p).full_match(pattern) for p in tracked):
                problems.append(f"[{name}] trigger matches no tracked file: {pattern}")
    terms = [(name, tier, term, f"({expr}) & ({held})")
             for name, (entry, held) in sets.items() for tier, term, expr in input_terms(entry)]
    # Each list only runs the built test binaries' `--list`; a few at a time.
    with ThreadPoolExecutor(max_workers=4) as pool:
        found = list(pool.map(lambda t: nextest_matches(packages, t[3]), terms))
    for (name, tier, term, _), tests in zip(terms, found):
        if not tests:
            problems.append(f"[{name}] {tier} term matches no test: {term}")
    print("kink-tier lint: sets", ", ".join(
        f"{name} {len({t for (n, *_), tests in zip(terms, found) if n == name for t in tests})}"
        for name in sets))
    return problems


# `affected`: the tests and checks a change inside kink/ can affect.

# The script, as the commands `affected` prints and runs name it (cwd: the workspace root).
SCRIPT = "kink/scripts/kink-tier.py"
# The suffixes of a kink crate's tracked files that `affected` searches for the name of a path a
# test may read, each with its line comment: the Rust sources and the TOML files (the manifest,
# and reference tables a test reads). Whole-line comments are left out: a comment reads no file,
# and the tiers run under nextest, which runs no doctest.
AFFECTED_SCANNED = {".rs": "//", ".toml": "#"}
# The directories of kink/ that only this script reads: a change there owes the lint (and, for the
# scripts, their unit tests), and a crate only where its build (build.rs, Cargo.toml) names them.
SCRIPT_ONLY = ("scripts", ".config")
# A crate's directories whose files only that crate's own tests build or read.
TEST_ONLY = ("tests", "benches")
# The checks other than the narrowed gate run that a path can select, by name.
AFFECTED_CHECKS = ("lint", "script-tests", "clippy")


def kink_crates(metadata):
    """The kink crates of `cargo metadata --no-deps --format-version 1` output: each package whose
    manifest directory is under kink/, by name, with that directory relative to the workspace root
    (`dir`) and the kink crates it depends on through a dependency of any kind (`deps`)."""
    root = PurePosixPath(metadata["workspace_root"])
    crates = {}
    for package in metadata["packages"]:
        directory = PurePosixPath(package["manifest_path"]).parent
        if directory.is_relative_to(root / "kink"):
            crates[package["name"]] = {"dir": directory.relative_to(root),
                                       "deps": {d["name"] for d in package["dependencies"]}}
    for crate in crates.values():
        crate["deps"] &= set(crates)
    return crates


def outside_dependents(metadata, crates, chosen):
    """The workspace packages outside kink/ that depend on a crate of `chosen`."""
    return sorted(p["name"] for p in metadata["packages"] if p["name"] not in crates
                  and any(d["name"] in chosen for d in p["dependencies"]))


def dependents(crates, chosen):
    """`chosen` closed under reverse dependencies among `crates`: a crate's tests run its
    dependencies' library code, so a change to that code can fail them."""
    closed = set(chosen)
    grew = True
    while grew:
        grew = False
        for name, crate in crates.items():
            if name not in closed and crate["deps"] & closed:
                closed.add(name)
                grew = True
    return closed


def owner(crates, path):
    """The crate whose directory holds `path` (a PurePosixPath), the deepest one; else None."""
    holders = [n for n, c in crates.items() if path.is_relative_to(c["dir"])]
    return max(holders, key=lambda n: len(crates[n]["dir"].parts), default=None)


def crate_sources(crates, tracked, read):
    """Each crate's searched files ([`AFFECTED_SCANNED`]) among the `tracked` paths, as
    {crate: {path relative to the crate's directory: text}}, `read(path)` giving a file's text."""
    sources = {name: {} for name in crates}
    for path in tracked:
        p = PurePosixPath(path)
        name = owner(crates, p)
        if name is None or p.suffix not in AFFECTED_SCANNED:
            continue
        text = read(path)
        comment = AFFECTED_SCANNED[p.suffix]
        text = "\n".join(l for l in text.splitlines() if not l.lstrip().startswith(comment))
        sources[name][str(p.relative_to(crates[name]["dir"]))] = text
    return sources


def is_library(relative):
    """Whether a crate's file (relative to its directory) is part of what its dependents build:
    a source under src/, the build script or the manifest."""
    return relative in ("build.rs", "Cargo.toml") or PurePosixPath(relative).parts[0] == "src"


def names(text, needle):
    """Whether `text` names the path `needle` as a path is written in a string: bounded on each
    side by a `/` or a `"` (`"testdata"`, `"../../testdata/x"`, `include_str!("../README.md")`),
    so that a word of prose (`build scripts`) is not a path."""
    at = text.find(needle)
    while at >= 0:
        end = at + len(needle)
        if text[at - 1:at] in ('"', "/") and text[end:end + 1] in ('"', "/"):
            return True
        at = text.find(needle, at + 1)
    return False


def readers(sources, needle, only=lambda relative: True):
    """The crates among `sources` one of whose files (those `only` keeps) names the path `needle`
    ([`names`]), each mapped to whether a library file ([`is_library`]) names it, so its
    dependents' tests may read it too."""
    found = {}
    for name, files in sources.items():
        hits = [r for r, text in files.items() if only(r) and names(text, needle)]
        if hits:
            found[name] = any(is_library(r) for r in hits)
    return found


def affected_selection(paths, crates, sources, sets=None):
    """What a change to `paths` (relative to the workspace root) can affect inside kink/.

    Each path under kink/ selects crates, each with whether its dependents follow (a change to
    code or data a crate's library reads reaches its dependents' tests), and checks:
    - a path in a crate's directory: that crate and its dependents; under its tests/ or benches/,
      the crate alone; a README.md, the crate only if its own sources name it; and in each case
      also another crate whose sources name the path's first directory from kink/crates/
      (`kink-native/src`, `kink-flow/README.md`);
    - a path under kink/crates/ in no kink package: every kink crate;
    - under kink/scripts/ or kink/.config/: the lint (with the scripts' unit tests for a script)
      and a crate only where its build.rs or Cargo.toml names the directory;
    - kink/clippy.toml: `clippy`;
    - any other path under kink/ (testdata/, examples/, the README, terminology.toml, ...): the
      crates whose searched files name its first component under kink/ (`testdata`, `examples`,
      `README.md`, ...), which over-approximates the crates whose tests read it.
    A test that reads other crates' files without naming them (a walk over every kink member's
    sources) is declared as a set of `[affected]` (kink/.config/kink-tiers.toml, `sets` here),
    whose terms a path matching its triggers adds to the run.
    Returns {packages, sets: [names], checks, reasons: [(path, words)], outside: [paths], added:
    the crates the reverse dependencies add}."""
    sets = sets or {}
    closing, alone, checks, reasons, outside, triggered = set(), set(), [], [], [], []
    every = {name: True for name in crates}
    for path in dict.fromkeys(paths):
        p = PurePosixPath(path)
        if p.parts[:1] != ("kink",) or len(p.parts) < 2:
            outside.append(path)
            continue
        name, wants = owner(crates, p), []
        if name is not None:
            directory = crates[name]["dir"]
            relative = p.relative_to(directory)
            if relative == PurePosixPath("README.md"):
                hit = readers({name: sources[name]}, "README.md")
                why = f"{name}'s README, read where a source of {name} names it"
            elif relative.parts[0] in TEST_ONLY:
                hit = {name: False}
                why = f"in {name}'s {relative.parts[0]}/, which no dependent builds"
            else:
                hit, why = {name: True}, f"in {name}, which its dependents build"
            others = {c: s for c, s in sources.items() if c != name}
            for crate, lib in readers(others, f"{directory.name}/{relative.parts[0]}").items():
                hit[crate] = hit.get(crate, False) or lib
        elif p.parts[1] == "crates":
            hit, why = every, "under kink/crates/ but in no kink package"
        elif p.parts[1] in SCRIPT_ONLY:
            wants = ["lint"] + (["script-tests"] if p.parts[1] == "scripts" else [])
            hit = readers(sources, p.parts[1], lambda r: r in ("build.rs", "Cargo.toml"))
            why = f"read by this script, and by a crate only where its build names {p.parts[1]}"
        elif p == PurePosixPath("kink/clippy.toml"):
            hit, wants, why = {}, ["clippy"], "Clippy's configuration of the kink crates"
        else:
            hit = readers(sources, p.parts[1])
            why = f"read where a crate's sources name {p.parts[1]!r}"
        for crate, closes in hit.items():
            (closing if closes else alone).add(crate)
        checks += [c for c in wants if c not in checks]
        selected = [f"{c}{' and its dependents' if hit[c] else ''}" for c in sorted(hit)]
        named = [n for n, entry in sets.items() if triggered_by(entry, path)]
        triggered += [n for n in named if n not in triggered]
        reasons.append((path, f"{why}: " + (", ".join(selected + [f"[affected.{n}]" for n in named]
                                                       + wants) or "nothing")))
    closed = dependents(crates, closing)
    packages = sorted(closed | alone)
    return {"packages": packages, "sets": triggered, "checks": checks, "reasons": reasons,
            "outside": outside, "added": sorted(closed - closing - alone)}


def triggered_by(entry, path):
    """Whether a trigger of the set `entry` matches `path` ([`triggered`])."""
    return bool(triggered(entry, [path]))


def affected_expr(packages, entries):
    """The nextest filterset of an `affected` run: the tests of `packages`, and the terms of the
    `[affected]` sets `entries` ([`input_expr`])."""
    parts = [f"package({p})" for p in packages]
    if entries:
        parts.append(f"({input_expr(entries)})")
    return " | ".join(parts)


def check_command(check, portable):
    """The command of a check `affected` selects (cwd: the workspace root)."""
    if check == "lint":
        return [SCRIPT, "lint", *(["--portable"] if portable else [])]
    if check == "script-tests":
        return ["python3", "-m", "unittest", "discover", "-s", "kink/scripts", "-t",
                "kink/scripts", "-p", "test_*.py"]
    return [SCRIPT, "clippy"]


def changed_paths(rev):
    """The paths `git diff REV...HEAD` changes, both sides of a rename (so a file moved out of a
    crate still selects it), deleted paths included."""
    out = subprocess.run(["git", "diff", "--name-only", "--no-renames", "-z", f"{rev}...HEAD"],
                         cwd=WORKSPACE, check=True, stdout=subprocess.PIPE, text=True).stdout
    return [p for p in out.split("\0") if p]


def affected(argv):
    extra = argv[argv.index("--") + 1:] if "--" in argv else []
    own = argv[:argv.index("--")] if "--" in argv else argv
    dry, portable = "--dry-run" in own, "--portable" in own
    own = [a for a in own if a not in ("--dry-run", "--portable")]
    paths = []
    if "--changed-from" in own:
        at = own.index("--changed-from")
        if at + 1 >= len(own):
            sys.exit(__doc__)
        paths += changed_paths(own[at + 1])
        own = own[:at] + own[at + 2:]
    elif not own:
        sys.exit(__doc__)
    if any(a.startswith("-") for a in own):
        sys.exit(__doc__)
    paths += own
    inside = [p for p in paths if PurePosixPath(p).parts[:1] == ("kink",)]
    if len(inside) < len(paths):
        print(f"kink-tier affected: {len(paths) - len(inside)} changed path(s) outside kink/, "
              "left to `kink-tier.py inputs`")
    if not inside:
        print("kink-tier affected: nothing under kink/ changed; nothing to run")
        return 0
    metadata = json.loads(subprocess.run(
        ["cargo", "metadata", "--no-deps", "--format-version", "1"], cwd=WORKSPACE, check=True,
        stdout=subprocess.PIPE, text=True).stdout)
    crates = kink_crates(metadata)
    tracked = subprocess.run(["git", "ls-files", "-z", "--", "kink/crates"], cwd=WORKSPACE,
                             check=True, stdout=subprocess.PIPE, text=True).stdout.split("\0")
    sources = crate_sources(crates, [t for t in tracked if t],
                            lambda p: (WORKSPACE / p).read_text(errors="replace"))
    cfg = config()
    sets = input_sets(cfg, "affected")
    chosen = affected_selection(paths, crates, sources, sets)
    profile = " (portable)" if portable else ""
    for path, words in chosen["reasons"]:
        print(f"kink-tier affected: {path}: {words}")
    if chosen["added"]:
        print(f"kink-tier affected: reverse dependencies add {', '.join(chosen['added'])}")
    commands = [check_command(c, portable) for c in chosen["checks"]]
    if chosen["packages"] or chosen["sets"]:
        print(f"kink-tier affected{profile}: packages {', '.join(chosen['packages']) or 'none'}"
              + "".join(f", [affected.{n}]" for n in chosen["sets"]))
        beyond = outside_dependents(metadata, crates, set(chosen["packages"]))
        if beyond:
            print(f"kink-tier affected: not run here, dependents outside kink/: {', '.join(beyond)}")
        expr = affected_expr(chosen["packages"], [sets[n] for n in chosen["sets"]])
        commands.append([SCRIPT, "run", "gate", *(["--portable"] if portable else []), "--and",
                         expr, *(["--", *extra] if extra else [])])
    if not commands:
        print("kink-tier affected: the kink paths changed are read by no test or check; "
              "nothing to run")
        return 0
    status = 0
    for command in commands:
        print("+", shlex.join(command), flush=True)
        if dry and command[1:3] == ["run", "gate"]:
            print("  which runs:", shlex.join(tier_command("gate", portable, cfg, expr, extra)))
        if not dry:
            status = subprocess.call(command, cwd=WORKSPACE) or status
    if not dry:
        print(f"kink-tier affected{profile}: exit {status}")
    return status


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
    if command == "affected":
        return affected(argv)
    sys.exit(__doc__)


if __name__ == "__main__":
    sys.exit(main())
