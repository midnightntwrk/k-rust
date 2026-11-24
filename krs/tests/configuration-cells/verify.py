#!/usr/bin/env python3
"""Configuration-cells feature gate: rules that leave `k` out (KF-015),
whole nested-cell variables (KF-016), optional cells and cell collections
(KF-023), and rules typed by a cell group that a library declares.

Each fixture package runs natively through k-rust and through Java K, and
the outcomes must agree:

- `framing`: `burn: { fuel: f, acc: a } => { .. }` names no computation
  cell, so it frames `k` like any omitted cell. Its emitted K rule has no
  `<k>` cell, and its `krs expand` reference form has no `KCell` entry and no
  `tail`. Starting from `-cFUEL=3 -cACC=0`, the program `done` (erased by a
  `for Stmt` rule) ends with an empty computation cell on both routes, and
  natively with fuel 0 and acc 6; `report` waits for the fuel to run out and
  writes acc to the computation cell, so both routes end with `6` there.
  `krs check` accepts the package: `done` and `burn` share no cell, so the
  overlap check does not report them (F2 amendment, clause 5);
- `groups`: `push: { .., frame: f } => { stack: list::concat(list::item(f), s) }`
  binds the whole nested cell `<frame>` to one variable of K's generated
  sort `FrameCell`, and `pop` restores it with `frame: f` on the result
  side. The emitted rules name `F:FrameCell` and write the group clause
  bare; `krs expand` writes the entry without a `Cell(..)` wrapper and types
  the binder by the nested `#[k::cell]` struct. `save`/`restore` name the
  leaves and rebuild the frame with `k::fragment!`, and `call`/`ret` are the
  reference spelling of `push`/`pop`, and `wrap`/`unwrap` save the frame
  inside `held(..)`, a user production with a `KItem` field, which the
  frame fills because K makes `FrameCell` a subsort of `KItem`. Starting
  from an empty stack, pc 0 and gas 13, each of the four programs ends with
  pc 3 and gas 10 natively, and `report` writes 310 (`100 * pc + gas`) to
  the computation cell on both routes. `jump` matches and rebuilds the
  frame with the readable record `Frame { pc: p, gas: g }`, which is the
  group term `k::fragment!` spells: `krs expand` writes it as a fragment,
  and `bump jump report` ends with pc 11 and gas 12 and writes 1112 on both
  routes;
- `optional`: an `Option<Int>` cell and an `Option<Mark>` nested cell,
  both `multiplicity = "?"` and absent at start. `enable` creates the
  counter (`None => Some(0)`), `inc`/`dec` update it, `read` reads it,
  `disable` removes it, and a second `enable` is stuck on both routes;
  `peek` matches the mark with the readable record `Some(Mark { seen: s })`
  and `stamp` builds it with `k::fragment!`, the same group term;
- `threads`: K's lesson 1.17-B with a `cell_type = "Map"` collection of
  threads, `initial` so the first thread exists at start. `spawn` creates a
  thread, `join` (written with `k::cells!`) removes one, and a search of the
  race reaches both `return 2;` and `return 3;` on both routes;
- `objects`: a `cell_type = "Set"` collection whose instances are created
  with template defaults, updated in place, removed, and matched exactly;
- `set-instances`: two `cell_type = "Set"` collections whose rules select an
  instance by values computed from their other bindings (`oid: n + 1`, an id
  read from an `env` entry, a whole set or map cell built from `n`), beside
  two equal instances, which a set never holds, and guards; each program ends
  with the same computation cell and the same `<objects>` and `<sacks>`
  contents on both routes (NT-10);
- `shared-memory`: cores in a Map collection keyed by `cid`, beside one
  memory outside every instance. `load` and `peek` are clauses for an
  instruction, steps of one core, that read the memory: each emitted rule
  writes the memory's clause at the top, after the core's `<core> .. ...
  </core>`, and `peek` passes the core's key to `cidPlus`, whose function
  context reads the core's id. `store` and `mark` write the memory from
  rules for the configuration over the cores' instance list. A stored value
  is loaded back, a spawned core 1 peeks 5 + 1 and core 0 joins it, and a
  search of two cores marking one address reaches every order of the marks,
  on both routes, each compiling the same `definition.kore`;
- `queue`: a `cell_type = "List"` collection where `enqueue` appends at
  the back and `dequeue` removes the front, so jobs leave first in first
  out; the emitted back rewrite names the leading instances `_Instances1:Bag`.
  A bracketed value whose front record names every child reads by the
  cell's declared type: `enqueue` matches `k: [Enqueue { value: v }, ..]`
  at the computation cell's head, and `retire`, which leaves the
  computation cell out, removes the front instance `[Job { payload: 0 }, ..]`
  of the List collection; a search of `enqueue 4 enqueue 0 drop front`
  reaches `front` (retired first) and `0` (read first) on both routes;
- `group-core`, `group-small` and `group-board`: rules for a cell group.
  `group-core` declares the group `Core { k, pc, acc }`, the program syntax
  and the rules typed by the group (`for Core`), and no configuration; its
  `load` and `store` leave the open items `busRead(addr)` and
  `busWrite(addr, value)` on the group's computation cell. `group-small`
  holds the group in `Small { core, mem }` and resolves both items from
  `mem`; `group-board` holds it in `Board { core, timer, mem }`, resolves
  them alike and advances `timer` in the same step. Each definition emits the
  library's modules with the same text apart from the configuration module
  the main one imports, and its configuration holds the group's cells
  beside its own: only `board`'s holds a `<timer>`. Both programs that
  store and load end with an empty computation cell and the same `pc`, `acc`
  and `mem` in both definitions on both routes, and `board`'s timer counts
  the bus accesses; a load of an address `mem` does not map is stuck at
  `busRead` in both;
- `group-boot`: what the initializer of a definition that holds a group may
  call. `group-boot/board` holds `Core` in `Booted { core, timer, mode, mem,
  shadow }` and starts from productions no program can contain: `Shadow()`,
  `internal` and `Map`-valued, and `Tick(..)`, which its bus rules apply
  too, of its own package; `rom::RomImage()` and `rom::Cost(..)`, the second
  over the group's sort `Instr`, of `group-boot/rom`, which depends on the
  group's package; and `Mode::Cold()`, which is not `pub`. The group's rules
  need the configuration, so it is emitted below the group's module, in
  `KRS-GROUP-BOOT-BOARD-CONFIGURATION`, which declares those five
  productions, none `private`; their equations stay in the modules of their
  packages, with `romWord`, which only an equation names. `done` ends with
  the state the functions compute, and a program that loads and stores ends
  with the same cells on both routes;
- `group-slot`: the subsort sentences a definition that holds a group starts
  from. `Slotted { core, mem, store, trail, journal }` starts `store`, of
  sort `Store`, from the `Map` that `Image()` computes, `trail`, of sort
  `Trail`, from a one-item `List`, and `journal` from `was ( image ( ) )`,
  whose field is a `Store`. `syntax Store ::= Map` and `syntax Trail ::= List`
  are not program syntax, since K has no `MAP-SYNTAX` or `LIST-SYNTAX`
  module, and a K module reads only its own subsort sentences and those of
  the modules it imports: `KRS-GROUP-SLOT-CONFIGURATION`, below the group's
  module, holds both with the declaration of `image`, and `KRS-GROUP-SLOT`,
  which imports it, holds neither. `done` ends with the state the
  initializer states, and a program that loads and stores ends with the same
  cells on both routes, its `write` rule placing a `Map` and a `List` in the
  same cells;
- `group-harts`: rules for a cell group held in instances. The library
  `group-harts/hart` declares `Hart { id, k, pc, regs, reservation?, jobs }`,
  whose `jobs` holds a Map collection of jobs, and rules for it (`for Hart`)
  over leaf cells, the whole group `regs`, the optional `reservation` and
  the job instances, a context alias `hart_eval` and a `#[k::context]`.
  `smp` holds harts as a Map collection keyed by `id`, starts a hart with its
  `spawn` rule, removes a finished one with `join`, and answers the bus from
  one shared memory; `nested` holds a Map collection of harts inside each
  instance of a Map collection of clusters, with those rules for `Cluster`;
  `opt` holds one hart in an optional cell. Each definition emits the
  library's modules with the same text apart from the configuration module
  the main one imports: every clause of a rule for `Hart`, and every cell of
  the alias and the contexts, inside one `<hart> .. ... </hart>`; the
  context `guard_operand`'s condition reads the hart's register `a`. A
  program that uses every form ends with the same cells on both routes in
  each definition, and `opt` is stuck at `guard` once `a` is no longer 1.
  Both routes compile the same `definition.kore`, a context's freezer paired
  by the labels of its heating and cooling rules (`krs-gate kore-compare`).
  A search of two harts that each run every form reaches one final state on
  both routes, and a search of two harts storing at one address reaches both
  orders of the stores, a load reading `0` and `1`. `nested` declares
  `pcPlus`, whose function context typed by `Hart` reads the program counter
  of the hart it is evaluated in, and a rule `leap` for `Hart` that applies
  it: the function receives the hart's key and its cluster's, so two harts
  that leap each read their own counter, and every order of their steps
  reaches one final state on both routes. `krs expand` prints its rules for
  `Cluster` and for `Hart` as `cells!` rules typed by the group, as it prints
  every rule for a group, and the print emits the readable K;
- `end-core`, `end-small` and `end-board`: declared ends. `end-core` declares the group
  `Core` and four ends of every definition that holds it: `#[k::end(finished)]` on the
  constructor `halt` and `#[k::end(refused)]` on `trap ( code )`, each the states whose main
  computation cell starts with the constructor, and the fns `drained` (`finished`: the
  computation is empty) and `overflow` (`refused`, with the accumulator: `inc` applies only
  below 3), typed by the group. `end-small` holds the group beside a memory and adds
  `unmapped_read`, a fn typed by its configuration with a condition and the address as its
  reason, and `#[k::end(refused)]` on the enum variant `guarded ( addr )`; `end-board` holds
  it beside a timer and adds `refused_rom`, a fn over the struct constructor
  `boot ( rom , pgm )`, the item its computation starts with, which the rule `accept` consumes
  only when the ROM number is not negative: the fn's condition is the negation of the rule's,
  since the item alone is also where the rule applies, so an input the board does not accept
  is at a `refused` end after no step and an accepted one is at none. Each end is emitted as a total function of the whole
  configuration, `syntax Bool ::= "endHalt" "(" GeneratedTopCell ")" [.., function, total]`,
  with one equation per clause whose result is `true`, the function applied to
  `<generatedTop> .. ... </generatedTop>` with the cells the clause reads, and an `owise`
  equation whose result is `false`; a `refused` end also as a partial function of its reason's
  sort with the clause's left side. Both definitions emit the library's modules with the same
  text, apart from the configuration module the main one imports, and write `ends.json`, in
  which the group's ends have the same items (`end_core::halt`, ..) and the same functions in
  both; a definition that declares no end writes none. `krs expand` prints each
  `#[k::end(..)]` on a constructor of the printed package as the `#[k::end(..)]` fn typed by
  the configuration, and the printed package emits the same K. Each program ends with the same
  cells on both routes, each end function has the same value at that state on both routes
  (true at the states of its clauses and false at the others, the reason where it is true),
  and both routes compile the same `definition.kore`. A `load` of an address the board cannot
  answer is stuck where every end function is false;
- negative fixtures: a rule without the computation cell whose only pattern
  is an unguarded variable (`krs::analysis::always-enabled-rule`), one
  that writes its cell back unchanged (`krs::analysis::rule-changes-no-cell`),
  a rule that selects a nested cell and a cell inside it
  (`krs::analysis::group-and-descendant`), a cell declaration that is the
  content of two cell fields (`krs::analysis::ambiguous-cell-sort`), and
  `frame: 3` in a `cells!` entry each fail `krs check` with a pinned
  diagnostic, as do a cell bag, a collection without `cell_type`, a
  collection with sibling cells, a `?` cell on a plain field, an `Option`
  field without `multiplicity = "?"`, a `None` template, `..ghost` naming no
  labelled instance, braces on a List collection, one List rule changing
  both ends, a created Map instance without its key, a stream cell inside
  a `?` group, a `?` template that reads a configuration variable
  written `k::absent!(..)`, a rule that names the function a declared end is
  emitted as, an end whose pattern reads a cell of a Map collection's instance
  (each `krs::analysis::invalid-end`), and `#[k::end(..)]` on a function
  (`krs::syntax::invalid-end`);
- `optional-config-var-initial`: the same `?` cell written `Some(start)` is
  accepted without a warning and starts present on both routes, holding
  `$START`: from `-cSTART=3`, `go 2` writes 5 to the computation cell
  (`initial=""` in K: an optional cell its initializer starts present).

Run it from the repository root; `--record` rewrites the measured pins after
every step passes, and `--refresh-reference` reruns Java K instead of
replaying the per-user reference cache.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from support import ROOT, GateError, entry, krs_gate  # noqa: E402
from support.fixture_gate import Fixture, FixtureGate, Program, diagnostic_lines  # noqa: E402
from support.krs import build  # noqa: E402
from support.packages import check_packages  # noqa: E402
from support.pins import Ledger  # noqa: E402
from support.reference import add_refresh_argument  # noqa: E402
from support.tools import target_environment, z3_environment  # noqa: E402


HERE = Path(__file__).resolve().parent
MANIFEST = HERE / "Cargo.toml"
PINS = HERE / "pins.json"
FIXTURES = HERE / "fixtures"

FRAMING = Fixture(MANIFEST, "krs-configuration-cells-framing")
START = (("FUEL", "3"), ("ACC", "0"))
FRAMING_PROGRAMS = (
    Program("done", "done", "accepted", ".K", variables=START),
    Program("report", "report", "accepted", "6", variables=START),
)

BURN_K = (
    "  rule [burn]:\n"
    "    <fuel> F:Int => F:Int -Int 1 </fuel>\n"
    "    <acc> A:Int => A:Int +Int F:Int </acc>\n"
    "    requires F:Int >Int 0\n"
)
BURN_REFERENCE = (
    '#[k::rule(label = "burn")]\n'
    "#[k::requires(k::builtin::int::gt(f, 0))]\n"
    "pub fn burn(\n"
    "    f: k::Term<k::builtin::Int>,\n"
    "    a: k::Term<k::builtin::Int>,\n"
    "    k::cells! {\n"
    "        fuel : k::configuration::Cell(f), acc : k::configuration::Cell(a), state @ ..\n"
    "    }: crate::Machine,\n"
    ") -> crate::Machine {\n"
)

GROUPS = Fixture(MANIFEST, "krs-configuration-cells-groups")
GROUPS_START = (("STACK", ".List"), ("PC", "0"), ("GAS", "13"))
GROUPS_PROGRAMS = tuple(
    Program(name, f"bump bump {save} bump {restore} bump report", "accepted", "310", variables=GROUPS_START)
    for name, save, restore in (
        ("push-pop", "push", "pop"),
        ("save-restore", "save", "restore"),
        ("call-ret", "call", "ret"),
        ("wrap-unwrap", "wrap", "unwrap"),
    )
)

GROUPS_JUMP = Program("jump", "bump jump report", "accepted", "1112", variables=GROUPS_START)
JUMP_K = (
    "  rule [jump]:\n"
    "    <k> jump => .K ... </k>\n"
    "    (<frame> <pc> P:Int </pc> <gas> G:Int </gas> </frame> => "
    "<frame> <pc> P:Int +Int 10 </pc> <gas> G:Int </gas> </frame>)\n"
)
JUMP_REFERENCE = (
    "frame : k::fragment![crate ::Frame { pc : p, gas : g }]",
    "frame : k::fragment![crate ::Frame { pc : k::builtin::int::add(p, 10), gas : g }]",
)

PUSH_K = (
    "  rule [push]:\n"
    "    <k> push => .K ... </k>\n"
    "    <stack> S:List => ListItem(F:FrameCell) S:List </stack>\n"
    "    F:FrameCell\n"
)
POP_K = (
    "  rule [pop]:\n"
    "    <k> pop => .K ... </k>\n"
    "    <stack> ListItem(F:FrameCell) S:List => S:List </stack>\n"
    "    (_:FrameCell => F:FrameCell)\n"
)
WRAP_K = (
    "  rule [wrap]:\n"
    "    <k> wrap => .K ... </k>\n"
    "    <stack> S:List => ListItem(held ( F:FrameCell )) S:List </stack>\n"
    "    F:FrameCell\n"
)
PUSH_REFERENCE = (
    '#[k::rule(label = "push")]\n'
    "pub fn push(\n"
    "    s: k::Term<k::builtin::List>,\n"
    "    f: crate::Frame,\n"
    "    k::cells! {\n"
    "        k : k::configuration::KCell(crate ::Cmd::Push(), ..), stack :\n"
    "        k::configuration::Cell(s), frame : f, state @ ..\n"
    "    }: crate::Machine,\n"
    ") -> crate::Machine {\n"
)

OPTIONAL = Fixture(MANIFEST, "krs-configuration-cells-optional")
OPTIONAL_PROGRAMS = (
    Program("count", "enable inc inc dec read", "accepted", "1"),
    Program("stuck", "enable enable", "accepted", "enable"),
    Program("toggle", "enable inc disable enable read", "accepted", "0"),
    Program("mark", "enable inc inc stamp peek", "accepted", "2"),
)

OPTIONAL_K = (
    "    <counter multiplicity=\"?\"> 0 </counter>\n"
    "    <mark multiplicity=\"?\">\n",
    "  rule [enable]:\n"
    "    <k> enable => .K ... </k>\n"
    "    (.Bag => <counter> 0 </counter>)\n",
    "  rule [inc]:\n"
    "    <k> inc => .K ... </k>\n"
    "    <counter> N:Int => N:Int +Int 1 </counter>\n",
    "  rule [read]:\n"
    "    <k> read => N:Int ... </k>\n"
    "    <counter> N:Int </counter>\n",
    "  rule [disable]:\n"
    "    <k> disable => .K ... </k>\n"
    "    (<counter> _:Int </counter> => .Bag)\n",
    "    (.Bag => <mark> <seen> N:Int </seen> </mark>)\n",
)
OPTIONAL_REFERENCE = (
    "    pub counter: Option<k::configuration::Cell<Int>>,\n",
    "            counter: k::absent!(k::configuration::Cell::new(0)),\n",
    "        k : k::configuration::KCell(crate ::Cmd::Enable(), ..), counter : None, state @\n",
    "        k : k::configuration::KCell(..), counter : Some(k::configuration::Cell(0)),\n",
    "        k : k::configuration::KCell(..), mark : Some(k::fragment![crate ::Mark { seen : n\n",
)

THREADS = Fixture(MANIFEST, "krs-configuration-cells-threads")
# The sort rules `add` (`for Exp`) and `seq` (`for Stmt`) run at the main cell, a thread's `k`, so
# each is a step of one thread: `krs expand` prints them as `cells!` rules typed `crate::Thread`.
THREADS_PROGRAMS = (
    Program("spawn-join", "a = spawn {return 1 + 2;}; b = join a; return b;", "accepted", "return 3;"),
    Program(
        "race",
        "x = 1; a = spawn {x = 2; return 0;}; x = 3; c = join a; return x;",
        "accepted",
        None,
        search=("return 2;", "return 3;"),
    ),
)
THREADS_K = (
    "      <thread multiplicity=\"*\" type=\"Map\" initial=\"\">\n",
    "  rule [spawn]:\n"
    "    <thread>\n"
    "        <k> spawn { Body:Stmt } ~> Tail0:K => N:Int ~> Tail0:K </k>\n"
    "        ...\n"
    "    </thread>\n"
    "    (.Bag => <thread>\n"
    "        <id> N:Int </id>\n"
    "        <k> Body:Stmt </k>\n"
    "        ...\n"
    "    </thread>)\n",
    "    (<thread>\n"
    "        <id> T:Int </id>\n"
    "        <k> return I:Int ; ... </k>\n"
    "        ...\n"
    "    </thread> => .Bag)\n",
)
THREADS_REFERENCE = (
    "crate ::Threads::thread : { me @ k::fragment![crate ::Thread { k : k::k![crate "
    "::ExpSyntax::Spawn(body), tail0 @ ..], .. }], instances0 @ .. }",
    "crate ::Threads::thread : { k::fragment![crate ::Thread { k : k::k![n, ..tail0], "
    "..me }], k::fragment![crate ::Thread { id : n, k : k::k![body], .. }], ..instances0 }",
)

OBJECTS = Fixture(MANIFEST, "krs-configuration-cells-objects")
OBJECTS_PROGRAMS = (
    Program("count", "mk 1 mk 2 touch 2 touch 2 rm 1 count 2", "accepted", "2"),
    Program("default", "mk 3 count 3", "accepted", "0"),
    Program("single", "mk 5 single", "accepted", "5"),
    Program("single-stuck", "mk 5 mk 6 single", "accepted", "single"),
)
OBJECTS_K = (
    "      <obj multiplicity=\"*\" type=\"Set\">\n",
    "    (.Bag => <obj>\n"
    "        <oid> N:Int </oid>\n"
    "        ...\n"
    "    </obj>)\n",
    "    <obj>\n"
    "        <oid> N:Int </oid>\n"
    "        <hits> H:Int => H:Int +Int 1 </hits>\n"
    "    </obj>\n",
    "    <objects>\n"
    "        <obj>\n"
    "            <oid> N:Int </oid>\n"
    "            ...\n"
    "        </obj>\n"
    "    </objects>\n",
)

SET_INSTANCES = Fixture(MANIFEST, "krs-configuration-cells-set-instances")
# Each program's final computation cell and `<objects>` and `<sacks>` contents.
SET_INSTANCES_PROGRAMS = (
    Program(
        "probe-found", "mk 3 probe 2", "accepted", ".K",
        cells=(("objects", "<obj> <oid> 3 </oid> <hits> 0 </hits> </obj>"), ("sacks", ".BagCellSet")),
    ),
    Program(
        "probe-touched", "mk 3 touch 3 probe 2", "accepted", "probe 2",
        cells=(("objects", "<obj> <oid> 3 </oid> <hits> 1 </hits> </obj>"), ("sacks", ".BagCellSet")),
    ),
    Program(
        "probe-empty", "probe 5", "accepted", "probe 5",
        cells=(("objects", ".ObjCellSet"), ("sacks", ".BagCellSet")),
    ),
    Program(
        "probe-other-touched", "mk 4 mk 3 touch 4 probe 3", "accepted", "probe 3",
        cells=(("objects", "<obj> <oid> 3 </oid> <hits> 0 </hits> </obj> <obj> <oid> 4 </oid> <hits> 1 </hits> </obj>"), ("sacks", ".BagCellSet")),
    ),
    Program(
        "drop", "mk 3 drop 2 probe 2", "accepted", "probe 2",
        cells=(("objects", ".ObjCellSet"), ("sacks", ".BagCellSet")),
    ),
    Program(
        "bump", "mk 3 bump 2 probe 2", "accepted", "probe 2",
        cells=(("objects", "<obj> <oid> 3 </oid> <hits> 1 </hits> </obj>"), ("sacks", ".BagCellSet")),
    ),
    Program(
        "next-equal-hits", "mk 3 mk 4 touch 3 touch 4 next 3", "accepted", ".K",
        cells=(("objects", "<obj> <oid> 3 </oid> <hits> 1 </hits> </obj> <obj> <oid> 4 </oid> <hits> 1 </hits> </obj>"), ("sacks", ".BagCellSet")),
    ),
    Program(
        "next-other-hits", "mk 3 mk 4 touch 3 next 3", "accepted", "next 3",
        cells=(("objects", "<obj> <oid> 3 </oid> <hits> 1 </hits> </obj> <obj> <oid> 4 </oid> <hits> 0 </hits> </obj>"), ("sacks", ".BagCellSet")),
    ),
    Program(
        "via", "mk 5 via 1", "accepted", ".K",
        cells=(("objects", ".ObjCellSet"), ("sacks", ".BagCellSet")),
    ),
    Program(
        "check-touched", "mk 4 touch 4 check 2", "accepted", ".K",
        cells=(("objects", "<obj> <oid> 4 </oid> <hits> 1 </hits> </obj>"), ("sacks", ".BagCellSet")),
    ),
    Program(
        "check-untouched", "mk 4 check 2", "accepted", "check 2",
        cells=(("objects", "<obj> <oid> 4 </oid> <hits> 0 </hits> </obj>"), ("sacks", ".BagCellSet")),
    ),
    Program(
        "check-zero", "mk 0 check 0", "accepted", "check 0",
        cells=(("objects", "<obj> <oid> 0 </oid> <hits> 0 </hits> </obj>"), ("sacks", ".BagCellSet")),
    ),
    Program(
        "find", "mk 3 find 2", "accepted", ".K",
        cells=(("objects", "<obj> <oid> 3 </oid> <hits> 0 </hits> </obj>"), ("sacks", ".BagCellSet")),
    ),
    Program(
        "probe-among-four", "mk 1 mk 2 mk 3 mk 40 probe 39", "accepted", ".K",
        cells=(("objects", "<obj> <oid> 1 </oid> <hits> 0 </hits> </obj> <obj> <oid> 2 </oid> <hits> 0 </hits> </obj> <obj> <oid> 3 </oid> <hits> 0 </hits> </obj> <obj> <oid> 40 </oid> <hits> 0 </hits> </obj>"), ("sacks", ".BagCellSet")),
    ),
    Program(
        "probe-among-four-reversed", "mk 40 mk 3 mk 2 mk 1 probe 39", "accepted", ".K",
        cells=(("objects", "<obj> <oid> 1 </oid> <hits> 0 </hits> </obj> <obj> <oid> 2 </oid> <hits> 0 </hits> </obj> <obj> <oid> 3 </oid> <hits> 0 </hits> </obj> <obj> <oid> 40 </oid> <hits> 0 </hits> </obj>"), ("sacks", ".BagCellSet")),
    ),
    Program(
        "dup", "mk 1 mk 2 mk 3 dup 1", "accepted", "dup 1",
        cells=(("objects", "<obj> <oid> 1 </oid> <hits> 0 </hits> </obj> <obj> <oid> 2 </oid> <hits> 0 </hits> </obj> <obj> <oid> 3 </oid> <hits> 0 </hits> </obj>"), ("sacks", ".BagCellSet")),
    ),
    Program(
        "dz-zero", "mk 1 dz 0", "accepted", "dz 0",
        cells=(("objects", "<obj> <oid> 1 </oid> <hits> 0 </hits> </obj>"), ("sacks", ".BagCellSet")),
    ),
    Program(
        "dz-five", "mk 105 dz 5", "accepted", ".K",
        cells=(("objects", "<obj> <oid> 105 </oid> <hits> 0 </hits> </obj>"), ("sacks", ".BagCellSet")),
    ),
    Program(
        "bags", "mkb 5 bags 5", "accepted", ".K",
        cells=(("objects", ".ObjCellSet"), ("sacks", "<bag> <key> 5 </key> <s> SetItem ( 5 ) SetItem ( 6 ) </s> <m> 5 |-> 6 </m> </bag>")),
    ),
    Program(
        "bags-other-key", "mkb 5 bags 4", "accepted", "bags 4",
        cells=(("objects", ".ObjCellSet"), ("sacks", "<bag> <key> 5 </key> <s> SetItem ( 5 ) SetItem ( 6 ) </s> <m> 5 |-> 6 </m> </bag>")),
    ),
    Program(
        "bagm", "mkb 5 bagm 6", "accepted", ".K",
        cells=(("objects", ".ObjCellSet"), ("sacks", "<bag> <key> 5 </key> <s> SetItem ( 5 ) SetItem ( 6 ) </s> <m> 5 |-> 6 </m> </bag>")),
    ),
    Program(
        "bagc", "mkb 5 bagc 4", "accepted", ".K",
        cells=(("objects", ".ObjCellSet"), ("sacks", ".BagCellSet")),
    ),
    Program(
        "bagc-other-key", "mkb 5 bagc 5", "accepted", "bagc 5",
        cells=(("objects", ".ObjCellSet"), ("sacks", "<bag> <key> 5 </key> <s> SetItem ( 5 ) SetItem ( 6 ) </s> <m> 5 |-> 6 </m> </bag>")),
    ),
)

SHARED_MEMORY = Fixture(MANIFEST, "krs-configuration-cells-shared-memory")
SHARED_MEMORY_PROGRAMS = (
    Program("store-load", "store ( 0 , 5 ) ; load ( 0 )", "accepted", "5", cells=(("mem", "0 |-> 5"),)),
    # Core 1 reads 5 and adds its own id; core 0 takes the 6 it ends with.
    Program(
        "peek", "store ( 0 , 5 ) ; spawn { peek ( 0 ) } ; join ( 1 )", "accepted", "6",
        search=("6",), cells=(("mem", "0 |-> 5"),),
    ),
    # Core 1 marks 1 and loads; core 0 marks 0 before core 1's mark, between it and the load,
    # or after the load: core 1 reads 1, 0 and 1.
    Program(
        "race", "spawn { mark ( 0 ) ; load ( 0 ) } ; mark ( 0 ) ; join ( 1 )", "accepted", None,
        search=("0", "1", "1"),
    ),
)
# A clause for an instruction that reads the memory: the computation's clause inside the core,
# the memory's at the top after the core's cell, and the core's key passed where `cidPlus` reads
# the core.
SHARED_MEMORY_K = (
    "  rule [load]:\n"
    "    <core>\n"
    "        <k> load ( Addr:Int ) => V:Int ... </k>\n"
    "        ...\n"
    "    </core>\n"
    "    <mem> Addr:Int |-> V:Int ... </mem>\n",
    "  rule [peek]:\n"
    "    <core>\n"
    "        <k> peek ( Addr:Int ) => cidPlus ( V:Int ) #instance ( Krs_KeyCore:Int ) ... </k>\n"
    "        <cid> Krs_KeyCore:Int </cid>\n"
    "        ...\n"
    "    </core>\n"
    "    <mem> Addr:Int |-> V:Int ... </mem>\n",
)

QUEUE = Fixture(MANIFEST, "krs-configuration-cells-queue")
QUEUE_PROGRAMS = (
    Program("dequeue", "enqueue 1 enqueue 2 enqueue 3 dequeue", "accepted", "1"),
    Program("fifo", "enqueue 1 enqueue 2 enqueue 3 drop drop dequeue", "accepted", "3"),
    Program("front", "enqueue 4 enqueue 5 front", "accepted", "4"),
    Program("pop", "enqueue 4 enqueue 5 enqueue 6 pop", "accepted", "6"),
    Program("retire", "enqueue 4 enqueue 0 drop front", "accepted", None, search=("0", "front")),
)
QUEUE_K = (
    "      <job multiplicity=\"*\" type=\"List\">\n",
    "    <queue>\n"
    "        (<job>\n"
    "            <payload> P:Int </payload>\n"
    "            ...\n"
    "        </job> => .Bag)\n"
    "        ...\n"
    "    </queue>\n",
    "    <queue>\n"
    "        _Instances1:Bag\n"
    "        (.Bag => <job>\n"
    "            <payload> V:Int </payload>\n"
    "            ...\n"
    "        </job>)\n"
    "    </queue>\n",
    "  rule [retire]:\n"
    "    <queue>\n"
    "        (<job>\n"
    "            <payload> 0 </payload>\n"
    "        </job> => .Bag)\n"
    "        ...\n"
    "    </queue>\n",
)

GROUP_CORE = "krs-configuration-cells-group-core"
GROUP_SMALL = Fixture(MANIFEST, "krs-configuration-cells-group-small", dependencies=(f"{GROUP_CORE}:main",))
GROUP_BOARD = Fixture(MANIFEST, "krs-configuration-cells-group-board", dependencies=(f"{GROUP_CORE}:main",))
GROUP_MODULE = "KRS-GROUP-CORE"
# Each program, the whole computation cell and the other cells it ends with in both
# definitions, and `board`'s timer: one tick per `load` and `store` the bus answers. Each load
# reads a value other than the accumulator it replaces, so a load that leaves the accumulator
# unchanged ends differently; `overwrite` reads the second of two stores at one address, and
# `unmapped` is stuck at the read of an address `mem` does not map, in both definitions.
GROUP_RUNS = (
    (
        "store-load", "inc ; inc ; store ( 7 ) ; inc ; load ( 7 ) ; done", ".K",
        (("pc", "5"), ("acc", "2"), ("mem", "7 |-> 2")), "2",
    ),
    (
        "overwrite", "inc ; store ( 1 ) ; inc ; store ( 1 ) ; inc ; load ( 1 ) ; done", ".K",
        (("pc", "6"), ("acc", "2"), ("mem", "1 |-> 2")), "3",
    ),
    (
        "unmapped", "inc ; load ( 3 ) ; done", "busRead ( 3 ) ~> done",
        (("pc", "2"), ("acc", "1"), ("mem", ".Map")), "0",
    ),
)
GROUP_SMALL_PROGRAMS = tuple(
    Program(name, text, "accepted", run, cells=cells, whole=True)
    for name, text, run, cells, _ in GROUP_RUNS
)
GROUP_BOARD_PROGRAMS = tuple(
    Program(name, text, "accepted", run, cells=(*cells, ("timer", timer)), whole=True)
    for name, text, run, cells, timer in GROUP_RUNS
)
# The cells of each definition's configuration, in order, and the group's own, the same text in
# both.
GROUP_CELLS = {
    "krs-configuration-cells-group-small": ("core", "k", "pc", "acc", "mem"),
    "krs-configuration-cells-group-board": ("core", "k", "pc", "acc", "timer", "mem"),
}
GROUP_CORE_CELLS = (
    "    <core>\n"
    "      <k> $PGM:Prog </k>\n"
    "      <pc> 0 </pc>\n"
    "      <acc> 0 </acc>\n"
    "    </core>\n"
)

END_CORE = "krs-configuration-cells-end-core"
END_SMALL = Fixture(MANIFEST, "krs-configuration-cells-end-small", dependencies=(f"{END_CORE}:main",))
END_BOARD = Fixture(MANIFEST, "krs-configuration-cells-end-board", dependencies=(f"{END_CORE}:main",))
END_MODULE = "KRS-END-CORE"
# The functions of the group's ends, each `false` unless a program says otherwise: the function
# that says whether the end holds is total, so it has a value at every state.
END_CORE_HOLDS = ("endHalt", "endTrap", "endDrained", "endOverflow")


def end_values(holds: tuple[str, ...], true: tuple[str, ...], reasons: tuple[tuple[str, str, str], ...] = ()):
    """The ends of one program: each function of `holds` is `true` if named in `true` and `false`
    otherwise, and each reason `(label, sort, text)` has the text as its value."""

    return (
        *((label, "Bool", "true" if label in true else "false") for label in holds),
        *reasons,
    )


END_SMALL_HOLDS = (*END_CORE_HOLDS, "endUnmappedRead", "endGuarded")
END_BOARD_HOLDS = (*END_CORE_HOLDS, "endRefusedRom")
# Each program of `Small`: the whole computation cell it ends with, its other cells, and the
# ends that hold there. `mapped` reads the address the memory maps; `unmapped` and `guarded` read
# addresses it does not, the second the guarded one, at which a rule applies.
END_SMALL_PROGRAMS = tuple(
    Program(name, text, "accepted", run, cells=cells, whole=True, ends=end_values(END_SMALL_HOLDS, true, reasons))
    for name, text, run, cells, true, reasons in (
        ("halt", "inc ; halt ; done", "halt ~> done", (("pc", "1"), ("acc", "1")), ("endHalt",), ()),
        (
            "trap", "trap ( 7 ) ; done", "trap ( 7 ) ~> done", (("pc", "0"), ("acc", "0")),
            ("endTrap",), (("endTrapReason", "Instr", "trap ( 7 )"),),
        ),
        ("drained", "inc ; done", ".K", (("pc", "1"), ("acc", "1")), ("endDrained",), ()),
        (
            "overflow", "inc ; inc ; inc ; inc ; done", "inc ~> done", (("pc", "3"), ("acc", "3")),
            ("endOverflow",), (("endOverflowReason", "Int", "3"),),
        ),
        ("mapped", "load ( 7 ) ; done", ".K", (("pc", "1"), ("acc", "2")), ("endDrained",), ()),
        (
            "unmapped", "load ( 9 ) ; done", "busRead ( 9 ) ~> done", (("pc", "1"), ("acc", "0")),
            ("endUnmappedRead",), (("endUnmappedReadReason", "Int", "9"),),
        ),
        (
            "guarded", "load ( 13 ) ; done", "guarded ( 13 ) ~> done", (("pc", "1"), ("acc", "0")),
            ("endGuarded",), (("endGuardedReason", "Fault", "guarded ( 13 )"),),
        ),
    )
)
# Each program of `Board` with its ROM number. `refused-input` is at the end `refused_rom` at
# its initial state: no step ran, and the timer and the counters hold what the initializer
# wrote. The other programs have a ROM number `accept` takes, and `refused_rom` is false at each
# one's final state.
# `gap` is stuck at a read the board has no memory to answer, where no end holds.
END_BOARD_PROGRAMS = tuple(
    Program(
        name, text, "accepted", run, cells=cells, whole=True, variables=(("ROM", rom),),
        ends=end_values(END_BOARD_HOLDS, true, reasons),
    )
    for name, rom, text, run, cells, true, reasons in (
        (
            "refused-input", "-1", "inc ; done", "boot ( -1 , inc ; done )",
            (("pc", "0"), ("acc", "0"), ("timer", "0")),
            ("endRefusedRom",), (("endRefusedRomReason", "Start", "boot ( -1 , inc ; done )"),),
        ),
        (
            "accepted", "5", "inc ; halt ; done", "halt ~> done",
            (("pc", "1"), ("acc", "1"), ("timer", "5")), ("endHalt",), (),
        ),
        (
            "trap", "0", "inc ; trap ( 2 ) ; done", "trap ( 2 ) ~> done",
            (("pc", "1"), ("acc", "1"), ("timer", "0")),
            ("endTrap",), (("endTrapReason", "Instr", "trap ( 2 )"),),
        ),
        (
            "gap", "0", "load ( 9 ) ; done", "busRead ( 9 ) ~> done",
            (("pc", "1"), ("acc", "0"), ("timer", "0")), (), (),
        ),
    )
)
# The group's ends as each definition's `ends.json` names them, and each definition's own.
END_CORE_ENDS = (
    ("finished", "end_core::drained", "clause", "endDrained", None),
    ("finished", "end_core::halt", "constructor", "endHalt", None),
    ("refused", "end_core::overflow", "clause", "endOverflow", ("endOverflowReason", "Int")),
    ("refused", "end_core::trap", "constructor", "endTrap", ("endTrapReason", "Instr")),
)
END_OWN_ENDS = {
    "krs-configuration-cells-end-small": (
        ("refused", "crate::guarded", "constructor", "endGuarded", ("endGuardedReason", "Fault")),
        ("refused", "crate::unmapped_read", "clause", "endUnmappedRead", ("endUnmappedReadReason", "Int")),
    ),
    "krs-configuration-cells-end-board": (
        ("refused", "crate::refused_rom", "clause", "endRefusedRom", ("endRefusedRomReason", "Start")),
    ),
}
# What the emitted K writes for an end: its total function of the configuration, its clause
# over the open configuration, and the equation that makes it false elsewhere; and a refused
# end's reason, with the clause's left side.
END_K = (
    '  syntax Bool ::= "endHalt" "(" GeneratedTopCell ")" [symbol(endHalt), function, total]\n',
    "  rule endHalt ( <generatedTop>\n"
    "    <k> halt ... </k>\n"
    "    ... </generatedTop> ) => true [label(krs_end_core--halt)]\n",
    "  rule endHalt ( _:GeneratedTopCell ) => false [owise, label(krs_end_core--halt_otherwise)]\n",
    '  syntax Int ::= "endOverflowReason" "(" GeneratedTopCell ")" [symbol(endOverflowReason), function]\n',
    "  rule endOverflow ( <generatedTop>\n"
    "    <k> inc ... </k>\n"
    "    <acc> Acc:Int </acc>\n"
    "    ... </generatedTop> ) => true\n"
    "    requires 3 <=Int Acc:Int [label(krs_end_core--overflow)]\n",
    "  rule endOverflowReason ( <generatedTop>\n"
    "    <k> inc ... </k>\n"
    "    <acc> Acc:Int </acc>\n"
    "    ... </generatedTop> ) => Acc:Int\n"
    "    requires 3 <=Int Acc:Int [label(krs_end_core--overflow_reason)]\n",
)
# What `krs expand` prints for the end `refused_rom`: the fn as written, with its condition,
# typed by the configuration and naming the group's computation cell.
END_BOARD_EXPANSION = (
    "#[k::end(refused)]\n"
    "#[k::requires(int::lt(rom, 0))]\n"
    "fn refused_rom(\n"
    "    rom: Term<Int>,\n"
    "    pgm: Term<end_core::Prog>,\n"
    "    k::cells! {\n"
    "        end_core::Core::k : k::configuration::KCell(Boot { rom, pgm }, ..), ..\n"
    "    }: Board,\n"
    ") -> Term<Start> {\n"
    "    Boot { rom, pgm }\n"
    "}\n"
)

GROUP_BOOT_ROM = "krs-configuration-cells-group-boot-rom"
GROUP_BOOT = Fixture(
    MANIFEST, "krs-configuration-cells-group-boot-board",
    dependencies=(f"{GROUP_CORE}:main", f"{GROUP_BOOT_ROM}:main"),
)
GROUP_BOOT_CONFIGURATION = "KRS-GROUP-BOOT-BOARD-CONFIGURATION"
# `start` ends with the state the initializer's functions compute: `cost ( store ( 0 ) )` is 3,
# `tick ( 1 )` is 11, and the two memories are `romImage ( )` and `shadow ( )`. `bus` loads the
# word `romImage` maps at 4 and stores it at 5, each access one `tick` and the mode `warm`.
GROUP_BOOT_PROGRAMS = (
    Program(
        "start", "done", "accepted", ".K",
        cells=(
            ("pc", "0"), ("acc", "3"), ("timer", "11"), ("mode", "cold"),
            ("mem", "3 |-> 9 4 |-> 10"), ("shadow", "0 |-> 10"),
        ),
        whole=True,
    ),
    Program(
        "bus", "inc ; load ( 4 ) ; store ( 5 ) ; done", "accepted", ".K",
        cells=(
            ("pc", "3"), ("acc", "10"), ("timer", "31"), ("mode", "warm"),
            ("mem", "3 |-> 9 4 |-> 10 5 |-> 10"), ("shadow", "0 |-> 10"),
        ),
        whole=True,
    ),
)
# The productions the configuration names, declared in its module, and the one only an equation
# names, declared in its package's.
GROUP_BOOT_DECLARED = (
    '  syntax Int ::= "cost" "(" Instr ")" [symbol(cost), function, total]\n',
    '  syntax Phase ::= "cold" [symbol(modeCold), format(%1)]\n',
    '  syntax Map ::= "romImage" "(" ")" [symbol(romImage), function, total]\n',
    '  syntax Map ::= "shadow" "(" ")" [symbol(shadow), function, total]\n',
    '  syntax Int ::= "tick" "(" Int ")" [symbol(tick), function, total]\n',
)
GROUP_BOOT_KEPT = (
    ("KRS-GROUP-BOOT-ROM", '  syntax Int ::= "romWord" "(" ")" [symbol(romWord), function, total]\n'),
    ("KRS-GROUP-BOOT-ROM", "  rule romImage ( ) => "),
    ("KRS-GROUP-BOOT-ROM", "  rule cost ( inc ) => 1 "),
    ("KRS-GROUP-BOOT-BOARD", '  syntax Phase ::= "warm" [symbol(modeWarm), private, format(%1)]\n'),
    ("KRS-GROUP-BOOT-BOARD", "  rule shadow ( ) => "),
    ("KRS-GROUP-BOOT-BOARD", "  rule tick ( Timer:Int ) => "),
)

GROUP_SLOT = Fixture(MANIFEST, "krs-configuration-cells-group-slot", dependencies=(f"{GROUP_CORE}:main",))
GROUP_SLOT_MODULE = "KRS-GROUP-SLOT"
GROUP_SLOT_CONFIGURATION = "KRS-GROUP-SLOT-CONFIGURATION"
# `start` ends with the state the initializer states: `store` and the journal's field hold the
# `Map` that `image ( )` computes, and `trail` a one-item `List`. `bus` loads the word `image`
# maps at 4 and stores it at 5; `write` keeps the memory in `store` and the address in `trail`.
GROUP_SLOT_PROGRAMS = (
    Program(
        "start", "done", "accepted", ".K",
        cells=(
            ("pc", "0"), ("acc", "0"), ("mem", "3 |-> 9 4 |-> 10"), ("store", "3 |-> 9 4 |-> 10"),
            ("trail", "ListItem ( 0 )"), ("journal", "was ( 3 |-> 9 4 |-> 10 )"),
        ),
        whole=True,
    ),
    Program(
        "bus", "inc ; load ( 4 ) ; store ( 5 ) ; done", "accepted", ".K",
        cells=(
            ("pc", "3"), ("acc", "10"), ("mem", "3 |-> 9 4 |-> 10 5 |-> 10"),
            ("store", "3 |-> 9 4 |-> 10 5 |-> 10"), ("trail", "ListItem ( 5 )"),
            ("journal", "was ( 3 |-> 9 4 |-> 10 )"),
        ),
        whole=True,
    ),
)
# The sentences the configuration depends on that are not program syntax, held in its module:
# the production it names and the subsort sentences its typing reads.
GROUP_SLOT_HELD = (
    '  syntax Map ::= "image" "(" ")" [symbol(image), function, total]\n',
    "  syntax Store ::= Map\n",
    "  syntax Trail ::= List\n",
)

GROUP_HARTS_LIBRARY = "krs-configuration-cells-group-harts-hart"
GROUP_HARTS_MODULE = "KRS-GROUP-HART"
GROUP_HARTS = tuple(
    (Fixture(MANIFEST, f"krs-configuration-cells-group-harts-{name}", dependencies=(f"{GROUP_HARTS_LIBRARY}:main",)),
     f"KRS-GROUP-HARTS-{name.upper()}-CONFIGURATION")
    for name in ("smp", "nested", "opt")
)
# Every form a rule for `Hart` holds inside the hart: from pc 0, `inc` counts 1, `reserve` and
# `release` add the reserved 1, `wait ( here )` and `hop ( here )` each double it to 8; `swap`
# exchanges the registers 1 and 2, `post` creates the job keyed 0 and `work` counts it once.
GROUP_HARTS_FORMS = "inc ; swap ; reserve ; release ; post ; work ; wait ( here ) ; hop ( here )"
GROUP_HARTS_CELLS = (("pc", "8"), ("a", "2"), ("b", "1"), ("payload", "1"))
# Two harts store their ids at address 0; after hart 1 is joined, hart 0 reads the later store.
GROUP_HARTS_RACE = Program(
    "race", "spawn { store ( 0 ) } ; store ( 0 ) ; join ( 1 ) ; load ( 0 )", "accepted", None,
    search=("0", "1"),
)
# Two harts run every form, interleaved: hart 1 from pc 0 ends with pc 8, `a` 2 and one job's
# payload 1, and reports `8 + 10 * 2 + 100 * 1` at address 1 before hart 0 joins it; hart 0 runs
# `guard ( here )` with `a` 1, so its operand is evaluated, and ends with pc 24 and two `work`s on
# its job. Every order of the two harts' steps reaches that one final state, on both routes.
GROUP_HARTS_PAIR = Program(
    "pair",
    "spawn { inc ; swap ; reserve ; release ; post ; work ; wait ( here ) ; hop ( here ) ; report ( 1 ) } ; "
    "inc ; guard ( here ) ; inc ; reserve ; release ; post ; work ; work ; wait ( here ) ; hop ( here ) ; "
    "join ( 1 ) ; load ( 1 )",
    "accepted", "128",
    search=("128",),
    cells=(("pc", "24"), ("a", "1"), ("b", "2"), ("payload", "2"), ("mem", "1 |-> 128")),
)
# Two harts each `leap` past their own program counter, which `pcPlus` reads through its function
# context: hart 1 from pc 1 leaps 10 and reports `11 + 10 * 1 + 100 * 0` at address 1, and hart 0
# from pc 0 leaps 100 before it joins hart 1 and loads the report. Every order of their steps reads
# each hart's own counter, so it reaches that one final state, on both routes.
GROUP_HARTS_LEAP = Program(
    "leap",
    "spawn { post ; inc ; leap ( 10 ) ; report ( 1 ) } ; leap ( 100 ) ; join ( 1 ) ; load ( 1 )",
    "accepted", "21",
    search=("21",),
    cells=(("pc", "100"), ("mem", "1 |-> 21")),
)
GROUP_HARTS_PROGRAMS = {
    "krs-configuration-cells-group-harts-smp": (
        Program("forms", f"{GROUP_HARTS_FORMS} ; store ( 0 ) ; load ( 0 )", "accepted", "0",
                cells=(*GROUP_HARTS_CELLS, ("mem", "0 |-> 0"))),
        GROUP_HARTS_RACE,
        GROUP_HARTS_PAIR,
    ),
    "krs-configuration-cells-group-harts-nested": (
        Program("forms", f"{GROUP_HARTS_FORMS} ; store ( 0 ) ; load ( 0 )", "accepted", "0",
                cells=(*GROUP_HARTS_CELLS, ("mem", "0 |-> 0"))),
        GROUP_HARTS_RACE,
        GROUP_HARTS_PAIR,
        GROUP_HARTS_LEAP,
    ),
    # `opt` answers no bus item, so the load stays open; after `swap` the register `a` is 2, so
    # `guard`'s operand is not evaluated and the hart is stuck at it.
    "krs-configuration-cells-group-harts-opt": (
        Program("forms", f"{GROUP_HARTS_FORMS} ; load ( 0 )", "accepted", "busRead ( 0 )",
                cells=GROUP_HARTS_CELLS),
        Program("guarded", "swap ; guard ( here )", "accepted", "guard ( here )"),
    ),
}
# Each form inside the hart, as the library's module states it in every definition.
GROUP_HARTS_K = (
    "  context alias [hartEval]:\n"
    "    <hart>\n"
    "        <k> HERE ~> Tail:K </k>\n"
    "        ...\n"
    "    </hart>\n",
    "  context [hop-operand]:\n"
    "    <hart>\n"
    "        <k> hop ( HOLE:Exp ) ... </k>\n"
    "        ...\n"
    "    </hart>\n",
    "  context [guard-operand]:\n"
    "    <hart>\n"
    "        <k> guard ( HOLE:Exp ) ... </k>\n"
    "        <a> One:Int </a>\n"
    "        ...\n"
    "    </hart>\n"
    "    requires One:Int ==Int 1\n",
    "  rule [swap]:\n"
    "    <hart>\n"
    "        <k> swap => .K ... </k>\n"
    "        (<regs> <a> A:Int </a> <b> B:Int </b> </regs> => <regs> <a> B:Int </a> <b> A:Int </b> </regs>)\n"
    "        ...\n"
    "    </hart>\n",
    "        (.Bag => <reservation> Pc:Int </reservation>)\n",
    "        (<reservation> R:Int </reservation> => .Bag)\n",
    "        (.Bag => <job>\n"
    "            <jid> Me:Int </jid>\n"
    "            <payload> 0 </payload>\n"
    "        </job>)\n",
    "  rule [work]:\n"
    "    <hart>\n"
    "        <k> work => .K ... </k>\n"
    "        <job>\n"
    "            <payload> P:Int => P:Int +Int 1 </payload>\n"
    "            ...\n"
    "        </job>\n"
    "        ...\n"
    "    </hart>\n",
)

NEGATIVE = (
    "unguarded-framed-rule",
    "identity-framed-rule",
    "group-and-leaf",
    "reused-cell-declaration",
    "group-literal",
    "cell-bag",
    "collection-without-type",
    "collection-siblings",
    "optional-plain-field",
    "optional-without-multiplicity",
    "optional-none-template",
    "unknown-instance-label",
    "list-braces",
    "list-both-ends",
    "map-created-without-key",
    "stream-in-optional",
    "optional-config-var",
    "end-named-by-rule",
    "end-in-collection",
    "end-on-function",
)

# Accepted: a `?` cell that reads a configuration variable, written `Some(..)`.
PRESENT = "optional-config-var-initial"
PRESENT_PROGRAMS = (Program("go", "go 2", "accepted", "5", variables=(("START", "3"),)),)
PRESENT_K = "    <counter multiplicity=\"?\" initial=\"\">"


def materialize(name: str, workspace: Path) -> Path:
    """Copy one negative fixture into the workspace with the facade path filled in."""

    destination = workspace / "fixtures" / name
    shutil.copytree(FIXTURES / name, destination)
    facade = json.dumps(str((ROOT / "crates" / "krs").resolve()))
    for template in sorted(destination.rglob("Cargo.toml.in")):
        manifest = template.read_text(encoding="utf-8").replace("@KRS_CRATE_PATH@", facade)
        template.with_name("Cargo.toml").write_text(manifest, encoding="utf-8")
        template.unlink()
    return destination / "Cargo.toml"


def final_cells(harness: FixtureGate, emitted, program: Program, cells: dict[str, str]) -> None:
    """Require the native final state of `program` to hold the given cell texts."""

    with krs_gate.Session(harness.gate, environment=harness.environment) as session:
        session.load(emitted.definition_ir, emitted.main_module)
        pattern = session.configure({"PGM": program.text, **dict(program.variables)})["pattern"]
        session.execute(pattern, keep=program.name)
        for cell, text in cells.items():
            session.expect(program.name, cell, text=text)


def verify_framing(harness: FixtureGate) -> None:
    harness.check(FRAMING)
    expansion = harness.expand(FRAMING)
    if BURN_REFERENCE not in expansion:
        raise GateError("the reference form of `burn` gained a computation-cell entry or lost its guard")
    emitted = harness.emit(FRAMING)
    source = emitted.source.read_text(encoding="utf-8")
    if BURN_K not in source:
        raise GateError(f"emitted K changed the k-less `burn` rule:\n{source}")
    harness.compare(emitted, FRAMING_PROGRAMS, sort="Stmt")
    final_cells(harness, emitted, FRAMING_PROGRAMS[0], {"fuel": "0", "acc": "6"})


def verify_groups(harness: FixtureGate) -> None:
    harness.check(GROUPS)
    expansion = harness.expand(GROUPS)
    if PUSH_REFERENCE not in expansion:
        raise GateError("the reference form of `push` lost its unwrapped group entry or its `crate::Frame` binder")
    flat = " ".join(expansion.split())
    for text in JUMP_REFERENCE:
        if text not in flat:
            raise GateError(f"the readable group record of `jump` is not a fragment in the reference form:\n{text}")
    emitted = harness.emit(GROUPS)
    source = emitted.source.read_text(encoding="utf-8")
    for rule in (PUSH_K, POP_K, JUMP_K, WRAP_K):
        if rule not in source:
            raise GateError(f"emitted K changed a whole-cell rule:\n{source}")
    harness.compare(emitted, (*GROUPS_PROGRAMS, GROUPS_JUMP), sort="Stmt")
    for program in GROUPS_PROGRAMS:
        final_cells(harness, emitted, program, {"pc": "3", "gas": "10"})
    final_cells(harness, emitted, GROUPS_JUMP, {"pc": "11", "gas": "12"})


def verify_optional(harness: FixtureGate) -> None:
    harness.check(OPTIONAL)
    expansion = harness.expand(OPTIONAL)
    for text in OPTIONAL_REFERENCE:
        if text not in expansion:
            raise GateError(f"the reference form lost an optional-cell spelling:\n{text}")
    emitted = harness.emit(OPTIONAL)
    source = emitted.source.read_text(encoding="utf-8")
    for text in OPTIONAL_K:
        if text not in source:
            raise GateError(f"emitted K changed an optional-cell form:\n{text}\nin:\n{source}")
    harness.compare(emitted, OPTIONAL_PROGRAMS, sort="Stmt")


def verify_threads(harness: FixtureGate) -> None:
    harness.check(THREADS)
    expansion = harness.expand(THREADS)
    flat = " ".join(expansion.split())
    for text in THREADS_REFERENCE:
        if text not in flat:
            raise GateError(f"the reference form lost a collection spelling:\n{text}\nin:\n{expansion}")
    emitted = harness.emit(THREADS)
    source = emitted.source.read_text(encoding="utf-8")
    for text in THREADS_K:
        if text not in source:
            raise GateError(f"emitted K changed a collection form:\n{text}\nin:\n{source}")
    harness.compare(emitted, THREADS_PROGRAMS, sort="Stmt", search=True)


def verify_emitted(harness: FixtureGate, fixture: Fixture, texts: tuple[str, ...]):
    """Check, expand, and emit a fixture, and require the given emitted K forms."""

    harness.check(fixture)
    harness.expand(fixture)
    emitted = harness.emit(fixture)
    source = emitted.source.read_text(encoding="utf-8")
    for text in texts:
        if text not in source:
            raise GateError(f"emitted K changed a collection form:\n{text}\nin:\n{source}")
    return emitted


def modules(source: str) -> dict[str, str]:
    """The body of each module of an emitted definition, by name."""

    return {
        match.group(1): match.group(2)
        for match in re.finditer(r"^module (\S+)\n(.*?)^endmodule$", source, re.MULTILINE | re.DOTALL)
    }


def library_modules(source: str, configuration: str, module: str = GROUP_MODULE) -> dict[str, str]:
    """The emitted modules of the group's library `module`, without the main one's import of `configuration`'s module."""

    library = {
        name: body for name, body in modules(source).items()
        if name == module or name.startswith(f"{module}-")
    }
    if set(library) != {module, f"{module}-SYNTAX"}:
        raise GateError(f"the library's modules are {sorted(library)}, not {module} and its syntax:\n{source}")
    imported = f"  imports {configuration}\n"
    if imported not in library[module]:
        raise GateError(f"{module} does not import {configuration}:\n{library[module]}")
    library[module] = library[module].replace(imported, "", 1)
    return library


def configuration_text(source: str, configuration: str) -> str:
    """The `configuration` declaration of the module `configuration`."""

    body = modules(source).get(configuration, "")
    match = re.search(r"^  configuration\n(.*)", body, re.MULTILINE | re.DOTALL)
    if match is None:
        raise GateError(f"no configuration in module {configuration}:\n{source}")
    return match.group(1)


def verify_group(harness: FixtureGate) -> None:
    library = {}
    for fixture, configuration, programs in (
        (GROUP_SMALL, "KRS-GROUP-SMALL-CONFIGURATION", GROUP_SMALL_PROGRAMS),
        (GROUP_BOARD, "KRS-GROUP-BOARD-CONFIGURATION", GROUP_BOARD_PROGRAMS),
    ):
        harness.check(fixture)
        harness.expand(fixture)
        emitted = harness.emit(fixture)
        source = emitted.source.read_text(encoding="utf-8")
        library[fixture.package] = library_modules(source, configuration)
        cells = configuration_text(source, configuration)
        declared = tuple(re.findall(r"<([a-z][\w-]*)>", cells))
        if declared != GROUP_CELLS[fixture.package] or GROUP_CORE_CELLS not in cells:
            raise GateError(
                f"{fixture.package}: the configuration does not hold the cells {GROUP_CELLS[fixture.package]}, "
                f"the group's as declared:\n{cells}"
            )
        harness.compare(emitted, programs, sort="Prog")
    if library[GROUP_SMALL.package] != library[GROUP_BOARD.package]:
        raise GateError(
            "the group's modules differ between its definitions:\n"
            + json.dumps(library, indent=2)
        )


def end_rows(table: dict) -> tuple:
    """An `ends.json` table's ends as `(class, item, form, holds label, (reason label, sort))`."""

    return tuple(
        (
            end["class"], end["item"], end["form"], end["holds"]["label"],
            (end["reason"]["label"], end["reason"]["sort"]) if "reason" in end else None,
        )
        for end in table["ends"]
    )


def verify_ends(harness: FixtureGate) -> None:
    """Each declared end is a total function of the configuration on both routes, a group's ends
    are one item in every holder, and only a declaring definition writes `ends.json`."""

    library = {}
    tables = {}
    for fixture, configuration, programs in (
        (END_SMALL, "KRS-END-SMALL-CONFIGURATION", END_SMALL_PROGRAMS),
        (END_BOARD, "KRS-END-BOARD-CONFIGURATION", END_BOARD_PROGRAMS),
    ):
        harness.check(fixture)
        expansion = harness.expand(fixture)
        if fixture is END_BOARD and END_BOARD_EXPANSION not in expansion:
            raise GateError(f"{fixture.package}: krs expand does not print the end `refused_rom` with its condition:\n{expansion}")
        if "#[k::end(refused)]\npub struct" in expansion or "#[k::end(refused)]\n    #[k::syntax" in expansion:
            raise GateError(f"{fixture.package}: krs expand left an end on a constructor:\n{expansion}")
        emitted = harness.emit(fixture)
        source = emitted.source.read_text(encoding="utf-8")
        library[fixture.package] = library_modules(source, configuration, END_MODULE)
        for text in END_K:
            if text not in library[fixture.package][END_MODULE]:
                raise GateError(f"{fixture.package}: the emitted K does not hold\n{text}in:\n{source}")
        table = json.loads((emitted.directory / "ends.json").read_text(encoding="utf-8"))
        if table.get("schema") != "krs-ends/2" or table.get("argument_sort") != "GeneratedTopCell":
            raise GateError(f"{fixture.package}: ends.json is not a krs-ends/2 table:\n{table}")
        rows = end_rows(table)
        expected = tuple(sorted((*END_CORE_ENDS, *END_OWN_ENDS[fixture.package]), key=lambda row: row[1]))
        if tuple(sorted(rows, key=lambda row: row[1])) != expected:
            raise GateError(f"{fixture.package}: ends.json declares {rows}, not {expected}")
        tables[fixture.package] = [end for end in table["ends"] if end["package"] == END_CORE]
        harness.compare(emitted, programs, sort="Prog", kore=True)
    if library[END_SMALL.package] != library[END_BOARD.package]:
        raise GateError("the group's modules differ between its definitions:\n" + json.dumps(library, indent=2))
    if tables[END_SMALL.package] != tables[END_BOARD.package]:
        raise GateError("the group's ends differ between its definitions:\n" + json.dumps(tables, indent=2))
    # A definition that declares no end writes no table.
    for package in (GROUP_SMALL.package, GROUP_BOARD.package):
        if (harness.workspace / "emitted" / package / "ends.json").exists():
            raise GateError(f"{package}: a definition that declares no end wrote ends.json")


def verify_group_boot(harness: FixtureGate) -> None:
    """The configuration module declares the productions the initializer names, their equations
    stay in their packages' modules, and both routes start from the state they compute."""

    harness.check(GROUP_BOOT)
    harness.expand(GROUP_BOOT)
    emitted = harness.emit(GROUP_BOOT)
    source = emitted.source.read_text(encoding="utf-8")
    bodies = modules(source)
    declared = tuple(
        line + "\n" for line in bodies.get(GROUP_BOOT_CONFIGURATION, "").splitlines()
        if line.startswith("  syntax ")
    )
    if declared != GROUP_BOOT_DECLARED:
        raise GateError(
            f"{GROUP_BOOT_CONFIGURATION} declares {declared}, not the productions its configuration names:\n{source}"
        )
    for module, text in GROUP_BOOT_KEPT:
        if text not in bodies.get(module, ""):
            raise GateError(f"{module} lost a sentence that stays in its package's module:\n{text}\nin:\n{source}")
    harness.compare(emitted, GROUP_BOOT_PROGRAMS, sort="Prog")


def verify_group_slot(harness: FixtureGate) -> None:
    """The configuration module holds the subsort sentences the configuration's typing reads, the
    module of their package holds none of them, and both routes start from the same state."""

    harness.check(GROUP_SLOT)
    harness.expand(GROUP_SLOT)
    emitted = harness.emit(GROUP_SLOT)
    source = emitted.source.read_text(encoding="utf-8")
    bodies = modules(source)
    held = tuple(
        line + "\n" for line in bodies.get(GROUP_SLOT_CONFIGURATION, "").splitlines()
        if line.startswith("  syntax ")
    )
    if held != GROUP_SLOT_HELD:
        raise GateError(
            f"{GROUP_SLOT_CONFIGURATION} holds {held}, not the sentences its configuration depends on:\n{source}"
        )
    kept = [line for line in bodies.get(GROUP_SLOT_MODULE, "").splitlines() if line.startswith("  syntax ")]
    if kept:
        raise GateError(f"{GROUP_SLOT_MODULE} holds {kept}, which its configuration module holds:\n{source}")
    harness.compare(emitted, GROUP_SLOT_PROGRAMS, sort="Prog")


def verify_group_harts(harness: FixtureGate) -> None:
    """Each definition holding harts in an instance emits the library's rules inside `<hart>`,
    and runs them alike on both routes."""

    library = {}
    for fixture, configuration in GROUP_HARTS:
        harness.check(fixture)
        harness.expand(fixture)
        emitted = harness.emit(fixture)
        source = emitted.source.read_text(encoding="utf-8")
        library[fixture.package] = library_modules(source, configuration, GROUP_HARTS_MODULE)
        for text in GROUP_HARTS_K:
            if text not in library[fixture.package][GROUP_HARTS_MODULE]:
                raise GateError(f"{fixture.package}: emitted K changed a form inside the hart:\n{text}\nin:\n{source}")
        programs = GROUP_HARTS_PROGRAMS[fixture.package]
        harness.compare(
            emitted, programs, sort="Prog",
            search=any(program.search is not None for program in programs), kore=True,
        )
    texts = list(library.values())
    if any(text != texts[0] for text in texts):
        raise GateError(
            "the hart library's modules differ between its definitions:\n"
            + json.dumps(library, indent=2)
        )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="run the gate and rewrite the output pins it measured")
    add_refresh_argument(parser)
    arguments = parser.parse_args()
    pins = Ledger(PINS, record=arguments.record)
    if pins.get("schema") != 1:
        raise GateError("pins.json is not the schema-1 configuration-cells ledger")

    environment = {**z3_environment(), **target_environment(), "CARGO_TERM_COLOR": "never"}
    krs = build(environment)
    gate = krs_gate.configured_or_build()
    check_packages("configuration-cells", krs=krs, env=environment)

    with tempfile.TemporaryDirectory(prefix="krs-configuration-cells-") as temporary:
        workspace = Path(temporary)
        harness = FixtureGate(
            "configuration-cells", pins, workspace, krs, gate, environment,
            refresh=arguments.refresh_reference,
            divergences=pins.get("known_divergences", {}),
            check_prints=True,
        )

        verify_framing(harness)
        print("PASS framing: burn frames k on both routes, done ends with fuel 0 and acc 6, report writes 6")

        verify_groups(harness)
        print("PASS groups: push/pop, save/restore and call/ret each end with pc 3 and gas 10, report writes 310; jump rebuilds the frame from a readable record")

        verify_optional(harness)
        print("PASS optional: enable creates, inc/dec update, read reads, disable deletes; a second enable is stuck")

        verify_threads(harness)
        print("PASS threads: spawn creates and join removes Map instances; the race reaches return 2 and return 3 on both routes")

        harness.compare(verify_emitted(harness, OBJECTS, OBJECTS_K), OBJECTS_PROGRAMS, sort="Stmt")
        print("PASS objects: Set instances are created with defaults, updated, removed, and matched exactly")

        harness.check(SET_INSTANCES)
        harness.expand(SET_INSTANCES)
        harness.compare(harness.emit(SET_INSTANCES), SET_INSTANCES_PROGRAMS, sort="Stmt")
        print(
            "PASS set-instances: computed ids, hits, and set and map cells select the same Set instances "
            "on both routes"
        )

        harness.compare(
            verify_emitted(harness, SHARED_MEMORY, SHARED_MEMORY_K), SHARED_MEMORY_PROGRAMS,
            sort="Prog", search=True, kore=True,
        )
        print(
            "PASS shared-memory: a core's step reads the memory beside the cores, its clause at the top; "
            "peek passes the core's key; the race reaches every order of the marks on both routes"
        )

        harness.compare(verify_emitted(harness, QUEUE, QUEUE_K), QUEUE_PROGRAMS, sort="Stmt", search=True)
        print(
            "PASS queue: enqueue appends at the back and dequeue removes the front, first in first out; "
            "brackets read by the cell's declared type"
        )

        verify_group(harness)
        print(
            "PASS group: the library's rules for Core run in small and board alike, each resolving the bus "
            "with its own rules; only board's timer counts the bus accesses; an unmapped load is stuck at busRead"
        )

        verify_group_boot(harness)
        print(
            "PASS group-boot: the configuration module declares the productions the initializer names, "
            "of the holder's package and of one that depends on the group's; both routes start from the "
            "state they compute"
        )

        verify_group_slot(harness)
        print(
            "PASS group-slot: the configuration module holds the subsort sentences its configuration's typing "
            "reads, into Map and List; both routes start from the same state"
        )

        verify_ends(harness)
        print(
            "PASS ends: each declared end is a total function of the configuration, true exactly at its "
            "states on both routes; the group's ends are one item in both holders, and ends.json is "
            "written only by a definition that declares an end"
        )

        verify_group_harts(harness)
        print(
            "PASS group-harts: the library's rules for Hart run inside one hart in a Map collection, a nested "
            "collection and an optional cell; both routes agree, and two harts' racing stores reach both orders"
        )

        for name in NEGATIVE:
            manifest = materialize(name, workspace)
            message = harness.diagnostic(name, Fixture(manifest, f"krs-configuration-cells-{name}"))
            print(f"PASS negative {name}: {message.splitlines()[0]}")

        present = Fixture(materialize(PRESENT, workspace), f"krs-configuration-cells-{PRESENT}")
        warnings = diagnostic_lines(harness.check(present).stderr)
        if warnings:
            raise GateError(f"{PRESENT}: krs check reported diagnostics:\n" + "\n".join(warnings))
        harness.expand(present)
        emitted = harness.emit(present)
        source = emitted.source.read_text(encoding="utf-8")
        if PRESENT_K not in source:
            raise GateError(f"{PRESENT}: the emitted counter is not `initial`:\n{source}")
        harness.compare(emitted, PRESENT_PROGRAMS, sort="Stmt")
        print(f"PASS {PRESENT}: the counter written `Some(start)` starts as $START on both routes, without a warning")

    pins.finish("configuration-cells")
    print("PASS configuration-cells")
    return 0


if __name__ == "__main__":
    entry("configuration-cells", main, errors=(OSError,))
