"""Reference-K results: a per-user cache of reduced Java K evidence, pinned by digest.

A reference-K (Java K) invocation is a function of the K release, the tool, its
argument vector, the upstream revisions it reads, and the bytes of its inputs.
None of these change between ordinary gate runs, so a gate replays a stored
result instead of running Java K again. A stored result is a cache entry that
any run with the pinned K tools can regenerate, not repository content.

A snapshot is the evidence of the invocations one gate step runs together,
spelled as a directory whose `manifest.toml` holds the key and the digest of
every stored file:

- the key: the K version from `Krs.lock`, the K tool names the snapshot may
  run, the upstream revisions it reads, and the digests of its declared input
  files (fixtures, corpora, and the files they `require`);
- one `[[invocation]]` table per tool run: a label, the argument vector, the
  digest of every regular file the argument vector names (so a KRS-emitted
  `.k` or `spec.k` is keyed by its digest), the exit status, the standard
  stream digests, and the digests of the declared output files the
  comparators read.

A declared output, and either standard stream, may name a reducer that
removes what no comparator reads, or what varies between runs of the same
invocation, before it is stored. A live run hands the comparators the reduced
text too, so live and replayed runs check the same evidence.
`json_without_members` removes named object members, such as source-location
attributes, from a JSON file; `indented_json` spells a JSON document one member
per line so a stored proof result or claim reads and diffs as text;
`substitute` rewrites a regular expression.
Before any of these, a live run applies `reduce_run_dependent_text` to both
streams of every invocation: the K tools themselves print text that differs
between runs of one invocation (the number before each `kore-exec` log line,
the temporary directory and files of a shell-wrapped tool such as `krun`, the
places where such a tool folds an error message that names those paths, and
the suffix K's frontend gives a generated `#lambda` label), so no snapshot that
records it could be reproduced.
A declared output whose path the tool chooses (such as the `spec.kore` that
`kprove --dry-run` writes under a fresh directory in its `--temp-dir`) names a
`locate` function; a live run reads the file it finds, and both modes leave
the evidence at the declared path.

Every other file in the directory is a stored stream or output named after its
invocation label; only the evidence the comparators consume is stored, never a
whole kompiled directory.
Absolute paths of the gate workspace, the repository, and its parent directory
are stored as the placeholders `{{work}}`, `{{root}}`, and `{{external}}`, and
restored on replay, so a snapshot is independent of the checkout location.

The SHA-256 of `manifest.toml` names the whole snapshot, because the manifest
holds the digest of every other file. A gate pins it in its ledger table
`reference_sha256` (an output pin that `--record` rewrites), and the cache
stores the snapshot under it:

    ${XDG_CACHE_HOME:-~/.cache}/krs/reference-outputs/v1/entries/<first two digits>/<digest>/

`KRS_REFERENCE_CACHE_DIR` names another store directory; it must not lie in
the repository. The store belongs to one Unix user. An entry unused for
`KRS_REFERENCE_CACHE_MAX_UNUSED_DAYS` (30) days is deleted, at most once a day.

A gate opens a snapshot in one of three ways:

- hit: the cache holds a valid entry under the pinned digest. The entry's key
  must equal the current key, each requested invocation must have been
  recorded with the same argument vector and input digests, and every recorded
  invocation must be requested exactly once. Any difference fails closed: the
  pinned evidence no longer describes what the gate runs, which only an
  intended change explains, and `--refresh-reference --record` re-records it.
  A hit never falls back to running Java K and needs no K tool;
- miss: no digest is pinned, or the cache holds no valid entry under it. The
  pinned K tools run live, located on the first invocation; a missing tool
  fails closed and says how to provide one;
- refresh (`--refresh-reference`): the K tools run live whatever the pinned
  entry holds.

A live run is complete only when `Snapshot.finish` is called, which a gate
does after every step passed. The digest of its manifest must equal the pin
(with `--record` it becomes the pin), so a different or nondeterministic K
installation fails instead of replacing the evidence; only then is the entry
written, to a temporary directory in the store that is renamed into place.
A failing run therefore stores no snapshot.

A reference answer is what the reference tool returned for one input, which
does not depend on what the gate later concludes from it. A snapshot opened
with `per_invocation` therefore keeps the answer of each live invocation as
soon as its tool exits, whatever the gate's later steps find:

    <store>/invocations/<first two digits>/<key>/answer.json

The key is the SHA-256 of the invocation's preimage: the snapshot key, the
installation (each K tool's resolved file and its digest, since the K version
`Krs.lock` pins does not tell two builds of one release apart), the argument
vector, the digests of its argument files and `<stdin>`, the contents of the
files and whole directory trees the gate declares the tool `reads` (such as
the definition `kprove -d` names), and the declared output and product paths.
The answer is kept as the tool wrote it: both streams and every declared
output before any reduction, with the paths of that run, and each declared
product directory whole, such as a kompiled definition: a text file with
placeholders for its paths, any other file byte for byte, so the paths of
the run that kept it, which such a file may hold, are replaced by their
placeholders in whatever a later tool prints (`relocated_paths`); a live run
hands the gate its streams in this run's spelling of them too, while an
unreduced output file keeps the tool's own text. A later miss or
refresh replays a kept answer instead of running the tool: it restores the
products before returning, so a later live invocation reads them, and reduces
the streams and outputs as a live run does, so a reducer change cannot make a
kept answer stale. The manifest of a replayed invocation is what its live run
records, and the pin checks it at `finish` as before; a pinned hit never
consults kept answers and still needs no K tool.

Only a run that ends in the tool's own exit with status 0, with every declared
output and product present, is kept. A timeout, a signal, or a missing file is
no answer. A nonzero status is not kept either: the JVM of a K tool that hits
the memory guard's address-space limit exits with an ordinary nonzero status,
which no observation of the run tells apart from the reference refusing its
input, and replaying that would make the machine's state the reference's
answer. A refusal fails early and is cheap to run again.

A replay restores nothing an invocation did not declare, so a gate opens a
snapshot with `per_invocation` only when every invocation declares the
products later steps read and the directories it reads. `Snapshot.produced`
says whether an invocation's products are in place: a pinned hit restores
only declared outputs.

`--refresh-reference` is distinct from `--record`: `--record` rewrites output
pins in a gate ledger, including `reference_sha256`, and `--refresh-reference`
reruns the K tools instead of replaying the cache. A gate accepts both together.

A gate that runs a snapshot-backed helper as a child process passes it
`--reference-staging DIR` and `--reference-sha256 DIGEST` (the pinned digest):
the helper writes its finished snapshot, replayed or live, to the staging
directory, and the gate's `Promotion` checks it against the pin and stores it
only after every one of its own steps passed.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import tempfile
import threading
import time
import tomllib
from typing import Any, Callable, Mapping, Sequence

from support import EXTERNAL_ROOT, ROOT, GateError
from support.hashing import sha256_bytes, sha256_file, sha256_text
from support.lock import k_version
from support.pins import Ledger
from support.process import run
from support.tools import install_k_advice, k_tool


SCHEMA = 1
MANIFEST = "manifest.toml"
PIN_TABLE = "reference_sha256"
"""The ledger table in which a gate pins the manifest digest of each of its snapshots."""
CACHE_VARIABLE = "KRS_REFERENCE_CACHE_DIR"
CACHE_LAYOUT = "v1"
MAX_UNUSED_VARIABLE = "KRS_REFERENCE_CACHE_MAX_UNUSED_DAYS"
DEFAULT_MAX_UNUSED_DAYS = 30.0
PRUNE_INTERVAL_SECONDS = 86400.0
REFRESH_OPTION = "--refresh-reference"
STAGING_OPTION = "--reference-staging"
DIGEST_OPTION = "--reference-sha256"
CHANGE_ADVICE = (
    f"if the change is intended, run the gate with {REFRESH_OPTION} --record "
    "(with the pinned K tools) to re-record it"
)
_LABEL = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._@+-]*(/[A-Za-z0-9][A-Za-z0-9._@+-]*)*$")
_DIGEST = re.compile(r"^[0-9a-f]{64}$")
_STREAMS = ("stdout", "stderr")
_ROLES = ("{{work}}", "{{root}}", "{{external}}")
INVOCATION_SCHEMA = 1
INVOCATIONS = "invocations"
"""The store directory, beside `entries`, that holds one answer per live invocation, under its key."""
ANSWER = "answer.json"
DIGEST_MEMO_MIN_AGE_SECONDS = 2.0
"""A directory digest is reused only while every entry is older than this."""


def add_refresh_argument(parser: argparse.ArgumentParser) -> None:
    """Add the `--refresh-reference` option every snapshot-backed gate shares."""

    parser.add_argument(
        REFRESH_OPTION,
        dest="refresh_reference",
        action="store_true",
        help=(
            "run the pinned Java K tools live instead of replaying the pinned reference cache entry; "
            "a snapshot that keeps per-invocation answers still replays those, and the snapshot "
            "itself is stored only if every step passes"
        ),
    )


def add_child_arguments(parser: argparse.ArgumentParser) -> None:
    """Add the options a gate passes to a snapshot-backed helper it runs as a child process."""

    parser.add_argument(
        STAGING_OPTION,
        dest="reference_staging",
        type=Path,
        help="write the finished snapshot to this directory for the calling gate to check and store",
    )
    parser.add_argument(
        DIGEST_OPTION,
        dest="reference_sha256",
        help="the manifest digest the calling gate pins, which names the cache entry to replay",
    )


def child_arguments(staging: Path, pin: "Pin", refresh: bool) -> list[str]:
    """The arguments that let a child process replay or run the snapshot `pin` names."""

    expected = pin.value()
    return [
        STAGING_OPTION, os.fspath(staging),
        *([DIGEST_OPTION, expected] if expected else []),
        *([REFRESH_OPTION] if refresh else []),
    ]


def live_tools(names: Sequence[str]) -> dict[str, str]:
    """Locate each named K tool and require the `Krs.lock` K version.

    Only a live run calls this; a cache hit needs no K tool.
    """

    return {name: k_tool(name, k_version()) for name in names}


@dataclass(frozen=True)
class Key:
    """What a snapshot depends on besides each invocation's argument vector.

    `inputs` maps a stable name (a repository-relative path) to a file whose
    digest enters the key; it must cover every file a recorded tool reads that
    no upstream revision or argument-vector digest already fixes, including
    the files a definition `require`s.
    """

    tools: tuple[str, ...]
    upstream: Mapping[str, str] = field(default_factory=dict)
    inputs: Mapping[str, Path] = field(default_factory=dict)

    def render(self) -> dict[str, Any]:
        """The manifest spelling of the key, with every input digested now."""

        return {
            "k_version": k_version(),
            "tools": sorted(set(self.tools)),
            "upstream": {name: str(self.upstream[name]) for name in sorted(self.upstream)},
            "inputs": {name: sha256_file(self.inputs[name]) for name in sorted(self.inputs)},
        }


@dataclass(frozen=True)
class Output:
    """A file a recorded tool writes and a comparator reads.

    `reduce` maps the file's text to the stored evidence; it must keep
    everything a comparator reads and be deterministic.
    `locate`, when the tool chooses where it writes the file, finds that one
    file after a live run; its reduced text is then written to `path`, where
    replay also restores it, so a comparator always reads `path`.
    """

    path: Path
    reduce: Callable[[str], str] | None = None
    locate: Callable[[], Path] | None = None


def json_without_members(names: Sequence[str]) -> Callable[[str], str]:
    """A reducer that drops every JSON object member with one of `names`, at any depth.

    The result is canonical JSON: sorted keys, no insignificant whitespace,
    and a final newline.
    """

    dropped = frozenset(names)

    def strip(value: Any) -> Any:
        if isinstance(value, dict):
            return {key: strip(item) for key, item in value.items() if key not in dropped}
        if isinstance(value, list):
            return [strip(item) for item in value]
        return value

    def reduce(text: str) -> str:
        return json.dumps(strip(json.loads(text)), sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n"

    return reduce


def json_sorted_lists(names: Sequence[str]) -> Callable[[str], str]:
    """A reducer that sorts every JSON list that is the value of a member named in `names`.

    Elements are ordered by their canonical spelling, and the result is
    canonical JSON as `json_without_members` writes it. Use it only for a list
    the comparators read as a multiset, such as the sentences of a module.
    """

    sorted_names = frozenset(names)

    def canonical(value: Any) -> str:
        return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)

    def order(value: Any) -> Any:
        if isinstance(value, dict):
            return {
                key: sorted((order(item) for item in child), key=canonical)
                if key in sorted_names and isinstance(child, list) else order(child)
                for key, child in value.items()
            }
        if isinstance(value, list):
            return [order(item) for item in value]
        return value

    def reduce(text: str) -> str:
        return canonical(order(json.loads(text))) + "\n"

    return reduce


def indented_json(text: str) -> str:
    """A reducer that spells one JSON document with one member or element per line.

    Member order and every value are kept, so the stored text is the same
    JSON value as the tool's output, readable and diffable as text.
    Text that is not one JSON document, such as the empty output of a failed
    run, is kept unchanged.
    """

    try:
        value = json.loads(text)
    except ValueError:
        return text
    return json.dumps(value, indent=1, ensure_ascii=False) + "\n"


def substitute(pattern: str, replacement: str) -> Callable[[str], str]:
    """A reducer that replaces every match of the regular expression `pattern`."""

    compiled = re.compile(pattern)
    return lambda text: compiled.sub(replacement, text)


# upstream k/run-dependent-output-text covers this and the reducers below that remove
# run-dependent Java K text: k-util temp names, fold -s breaks, and kprove temp
# directories. A stored KORE output is reduced by `krs-gate kore-canonicalize`
# (`support.krs_gate.kore_canonicalizer`).
reduce_kore_exec_log = substitute(r"(?m)^kore-exec: \[\d+\]", "kore-exec: [-]")
"""kore-exec prefixes each log line with a run-dependent number; no comparator reads it."""

_K_UTIL_TEMP = re.compile(r"[^\s'\"]*/\.(k[a-z]*)-[0-9]{4}(?:-[0-9]{2}){5}-[A-Za-z0-9]{10}(?![A-Za-z0-9])")
_K_UTIL_TEMP_FILE = re.compile(r"(\.k[a-z]*-TEMP/tmp\.(?:[^\s/'\"]+\.)?)[A-Za-z0-9]{10}(?![A-Za-z0-9])")


def reduce_k_util_temp(text: str) -> str:
    """Replace the temporary directory, and the `mktemp` files in it, of a shell-wrapped K tool.

    K's `k-util.sh` creates `<TMPDIR>/.<tool>-<date and time>-XXXXXXXXXX` for
    each run of a tool such as `krun`, which names it and its
    `tmp.<kind>.XXXXXXXXXX` files in an error message; the directory becomes
    `TMPDIR/.<tool>-TEMP` and each file `tmp.<kind>.TEMP`.
    """

    text = _K_UTIL_TEMP.sub(lambda match: f"TMPDIR/.{match.group(1)}-TEMP", text)
    return _K_UTIL_TEMP_FILE.sub(lambda match: f"{match.group(1)}TEMP", text)


# upstream k/resolvefun-lambda-label-nondeterminism
_K_LAMBDA = re.compile(r"(#lambda[^\s()`'\"]*_)[0-9]*(?![A-Za-z0-9_])")


def reduce_lambda_suffixes(text: str) -> str:
    """Replace the suffix of every generated `#lambda<hint1>_<hint2>_<n>` label with `N`.

    K's `ResolveFun` numbers the lambdas that share both hints in an order
    that depends on hashes of the sentences, source paths included, so one
    definition kompiled from different checkouts names a lambda differently;
    its warnings and `krun`'s output of a stuck lambda application print that
    name. A label
    whose hint contains a parenthesis or quote is left as it is; a stored KORE
    definition is renumbered by `krs-gate kore-canonicalize` instead.
    """

    return _K_LAMBDA.sub(r"\1N", text)


_K_UTIL_ERROR = re.compile(r"\[Error\] (?:krun|kparse|kparse-gen|kore-print): ")
_K_UTIL_FOLD_WIDTH = 80
_BLANKS = " \t"


def _fold_columns(segment: str) -> int:
    """The column `fold` reaches at the end of `segment`, counting UTF-8 bytes as `fold` does."""

    column = 0
    for character in segment:
        if character == "\t":
            column += 8 - column % 8
        elif character == "\b":
            column = max(column - 1, 0)
        elif character == "\r":
            column = 0
        else:
            column += len(character.encode("utf-8"))
    return column


def _fold_break(segment: str, following: str) -> bool:
    """Whether `fold -s` ended `segment` only because `following` did not fit beside it.

    `fold -s -w 80` breaks a line after its last blank when the next word
    would pass column 80, and inside a word only when the 80 columns hold no
    blank; either way it inserts nothing but the newline.
    """

    if not following or following[0] in _BLANKS:
        return False
    columns = _fold_columns(segment)
    if columns > _K_UTIL_FOLD_WIDTH:
        return False
    if segment.endswith(tuple(_BLANKS)):
        word = re.match(r"[^ \t]*", following)
        assert word is not None
        return columns + _fold_columns(word.group()) >= _K_UTIL_FOLD_WIDTH
    return columns == _K_UTIL_FOLD_WIDTH and not any(blank in segment for blank in _BLANKS)


# upstream k/run-dependent-output-text
def unfold_k_util_errors(text: str) -> str:
    """Rejoin the lines `fold -s` split in an error message of a shell-wrapped K tool.

    K's `k-util.sh` pipes each `[Error] <tool>: <message>` of `krun`, `kparse`,
    `kparse-gen`, and `kore-print` through `fold -s` at 80 columns. A failed
    command is reported as its argument vector, whose paths (the gate
    workspace, `TMPDIR`) have run-dependent lengths, so the breaks move from
    run to run even after the paths themselves are reduced. Rejoining makes
    each message one line again; it must see the text before any path is
    replaced, because the breaks depend on the original lengths.
    """

    lines = text.split("\n")
    joined: list[str] = []
    index = 0
    while index < len(lines):
        line = segment = lines[index]
        if _K_UTIL_ERROR.match(line):
            while index + 1 < len(lines) and _fold_break(segment, lines[index + 1]):
                index += 1
                segment = lines[index]
                line += segment
        joined.append(line)
        index += 1
    return "\n".join(joined)


def reduce_run_dependent_text(text: str) -> str:
    """Remove the text that a K tool prints differently on each run of one invocation.

    A live run applies it to both streams of every invocation before the
    invocation's own reducers: `unfold_k_util_errors` (first, while the
    original path lengths are still visible), `reduce_kore_exec_log`,
    `reduce_k_util_temp`, and `reduce_lambda_suffixes`.
    """

    text = unfold_k_util_errors(text)
    return reduce_lambda_suffixes(reduce_k_util_temp(reduce_kore_exec_log(text)))


# upstream k/run-dependent-output-text
reduce_kprove_temp = substitute(r"\.kprove-[0-9a-f-]+", ".kprove-TEMP")
"""kprove names its directory under `--temp-dir` by time and a random UUID; no comparator reads it."""

def repository_inputs(paths: Sequence[Path]) -> dict[str, Path]:
    """Name each input file by its repository-relative path."""

    return {path.resolve().relative_to(ROOT).as_posix(): path for path in paths}


_RELOCATED_LOCK = threading.Lock()
_RELOCATED: dict[str, set[str]] = {}


def relocated_paths() -> dict[str, list[str]]:
    """The earlier locations of the product directories this process restored, by placeholder.

    A restored product may hold its original absolute paths in bytes that no
    substitution can rewrite, such as a compiled binary, and a tool that reads
    the product may print them. Such a path names, in this run, what its
    placeholder names, so `Placeholders.store` replaces it too.
    """

    with _RELOCATED_LOCK:
        return {placeholder: sorted(paths) for placeholder, paths in sorted(_RELOCATED.items()) if paths}


def _relocate(placeholder: str, path: str) -> None:
    with _RELOCATED_LOCK:
        _RELOCATED.setdefault(placeholder, set()).add(path)


class Placeholders:
    """The reversible substitution of checkout-specific absolute paths.

    `roots` maps each placeholder to its path in the run the text belongs to.
    `aliases` maps a placeholder to further paths that `store` also replaces
    by it; by default they are this process's `relocated_paths` at each call.
    """

    def __init__(
        self,
        workspace: Path | None = None,
        *,
        roots: Mapping[str, str] | None = None,
        aliases: Mapping[str, Sequence[str]] | None = None,
    ) -> None:
        if roots is None:
            if workspace is None:
                raise GateError("snapshot placeholders need a workspace or recorded roots")
            roots = {
                "{{work}}": os.fspath(workspace.resolve()),
                "{{root}}": os.fspath(ROOT),
                "{{external}}": os.fspath(EXTERNAL_ROOT),
            }
        self.roots = dict(roots)
        self._aliases = None if aliases is None else {name: list(paths) for name, paths in aliases.items()}

    def aliases(self) -> dict[str, list[str]]:
        return dict(self._aliases) if self._aliases is not None else relocated_paths()

    @property
    def pairs(self) -> list[tuple[str, str]]:
        current = set(self.roots.values())
        pairs = list(self.roots.items())
        pairs.extend(
            (placeholder, path)
            for placeholder, paths in self.aliases().items() for path in paths if path not in current
        )
        # The longest path is replaced first, so a path inside another keeps
        # its more specific placeholder.
        return sorted(pairs, key=lambda pair: len(pair[1]), reverse=True)

    def store(self, text: str) -> str:
        for placeholder in self.roots:
            if placeholder in text:
                raise GateError(f"tool output already contains the snapshot placeholder {placeholder}")
        for placeholder, path in self.pairs:
            text = text.replace(path, placeholder)
        return text

    def restore(self, text: str) -> str:
        for placeholder, path in self.roots.items():
            text = text.replace(placeholder, path)
        return text


@dataclass
class _Invocation:
    label: str
    argv: list[str]
    inputs: dict[str, str]
    returncode: int
    streams: dict[str, str]
    outputs: dict[str, str]
    """Normalized output path -> stored text."""

    def stored_files(self) -> dict[str, str]:
        """Snapshot-relative file name -> stored text, omitting empty streams."""

        files = {
            f"{self.label}.{stream}": text for stream, text in self.streams.items() if text
        }
        for path, text in self.outputs.items():
            files[f"{self.label}.out.{path.rsplit('/', 1)[-1]}"] = text
        return files

    def manifest(self) -> dict[str, Any]:
        return {
            "label": self.label,
            "argv": self.argv,
            "returncode": self.returncode,
            **{stream: sha256_text(self.streams[stream]) for stream in _STREAMS},
            "inputs": dict(sorted(self.inputs.items())),
            "outputs": {path: sha256_text(text) for path, text in sorted(self.outputs.items())},
        }


def _canonical_json(value: Any) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def _observed_streams(raw: Mapping[str, str], reducers: Mapping[str, Callable[[str], str]]) -> dict[str, str]:
    """The streams a comparator reads: `reduce_run_dependent_text`, then the invocation's own reducers."""

    observed = {stream: reduce_run_dependent_text(raw[stream]) for stream in _STREAMS}
    for stream, reduce in reducers.items():
        observed[stream] = reduce(observed[stream])
    return observed


def _walk(directory: Path) -> list[tuple[str, Path, os.stat_result]]:
    """Every entry below `directory`, by relative path in sorted order, with its `lstat`."""

    entries = []
    for current, names, files in os.walk(directory):
        names.sort()
        base = Path(current)
        for name in (*names, *files):
            path = base / name
            entries.append((path.relative_to(directory).as_posix(), path, path.lstat()))
    return sorted(entries, key=lambda entry: entry[0])


def _relocatable(data: bytes, placeholders: Placeholders) -> tuple[str, bytes]:
    """How a product file is stored: ("text", its placeholder spelling) or ("bytes", itself).

    A file is text when it is UTF-8 without a NUL byte; its absolute paths are
    then stored as placeholders, as every stored stream and output is. Any
    other file is kept byte for byte, since a substitution could change its
    meaning; `relocated_paths` covers the paths it may hold.
    """

    if b"\0" not in data:
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError:
            pass
        else:
            try:
                return "text", placeholders.store(text).encode("utf-8")
            except GateError:
                pass
    return "bytes", data


class _Unstorable(Exception):
    """The answer of a live invocation cannot be kept: a product holds something other than files and directories."""


class _Damaged(Exception):
    """A per-invocation entry differs from its own digests while it is replayed."""


@dataclass(frozen=True)
class Answer:
    """A valid per-invocation entry: its directory and its parsed `answer.json`."""

    directory: Path
    record: Mapping[str, Any]

    def data(self, name: str) -> bytes:
        data = (self.directory / name).read_bytes()
        if sha256_bytes(data) != self.record["files"][name]:
            raise _Damaged(name)
        return data

    def text(self, name: str) -> str:
        try:
            return self.data(name).decode("utf-8")
        except UnicodeDecodeError as error:
            raise _Damaged(name) from error

    def intact(self) -> bool:
        """Whether every stored file still has its recorded digest."""

        try:
            for name in self.record["files"]:
                self.data(name)
        except (_Damaged, OSError):
            return False
        return True


def _answer_problem(record: Any, preimage: Mapping[str, Any]) -> str | None:
    """Why a parsed `answer.json` is not an answer to `preimage`, or None."""

    if not isinstance(record, dict) or record.get("schema") != INVOCATION_SCHEMA:
        return "has another schema"
    if record.get("preimage") != preimage:
        return "answers another invocation"
    files = record.get("files")
    if not isinstance(files, dict) or ANSWER in files:
        return "has no file table"
    if not isinstance(record.get("returncode"), int):
        return "has no returncode"
    roots, aliases = record.get("roots"), record.get("aliases")
    if not isinstance(roots, dict) or set(roots) != set(_ROLES) or not isinstance(aliases, dict):
        return "has no recorded placeholders"
    outputs, products = record.get("outputs"), record.get("products")
    if not isinstance(outputs, dict) or sorted(outputs) != preimage["outputs"]:
        return "lacks a declared output"
    if not isinstance(products, dict) or sorted(products) != preimage["products"]:
        return "lacks a declared product"
    named = {*_STREAMS, *outputs.values()}
    for product in products.values():
        if (
            not isinstance(product, dict) or not isinstance(product.get("root"), str)
            or not isinstance(product.get("directories"), list) or not isinstance(product.get("files"), dict)
        ):
            return "has a malformed product"
        for relative in (*product["directories"], *product["files"]):
            parts = PurePosixPath(relative).parts if isinstance(relative, str) else ()
            if not parts or parts[0] == "/" or ".." in parts:
                return f"names a product path {relative!r} outside its product"
        for member in product["files"].values():
            if not isinstance(member, dict) or member.get("form") not in ("text", "bytes") or not isinstance(member.get("mode"), int):
                return "has a malformed product file"
        named.update(f"{product['root']}/{relative}" for relative in product["files"])
    if named != set(files):
        return "names other files than it stores"
    return None



def cache_root(environ: Mapping[str, str] = os.environ) -> Path:
    """The store directory: `KRS_REFERENCE_CACHE_DIR`, or the per-user default.

    The default is `${XDG_CACHE_HOME:-~/.cache}/krs/reference-outputs/v1`.
    A store inside the repository is refused, so an entry is never committed.
    """

    explicit = environ.get(CACHE_VARIABLE)
    if explicit:
        root = Path(explicit).expanduser()
    else:
        base = environ.get("XDG_CACHE_HOME") or os.path.join(os.path.expanduser("~"), ".cache")
        root = Path(base) / "krs" / "reference-outputs" / CACHE_LAYOUT
    root = root.absolute()
    resolved = root.resolve()
    if resolved == ROOT or ROOT in resolved.parents:
        raise GateError(f"the reference cache {root} is inside the repository; set {CACHE_VARIABLE} to a directory outside it")
    return root


def max_unused_seconds(environ: Mapping[str, str] = os.environ) -> float:
    value = environ.get(MAX_UNUSED_VARIABLE, "")
    try:
        days = float(value) if value else DEFAULT_MAX_UNUSED_DAYS
    except ValueError as error:
        raise GateError(f"{MAX_UNUSED_VARIABLE} must be a number of days: {value!r}") from error
    if not days > 0:
        raise GateError(f"{MAX_UNUSED_VARIABLE} must be positive: {value!r}")
    return days * 86400.0


def manifest_files(manifest: Mapping[str, Any]) -> dict[str, str]:
    """Every file a snapshot directory holds besides its manifest, as name -> digest.

    An empty standard stream is not stored. Raises `ValueError` for a
    malformed manifest.
    """

    if manifest.get("schema") != SCHEMA:
        raise ValueError(f"has schema {manifest.get('schema')!r}, not {SCHEMA}")
    invocations = manifest.get("invocation", [])
    if not isinstance(invocations, list):
        raise ValueError("manifest invocation is not an array of tables")
    files: dict[str, str] = {}
    labels: set[str] = set()
    for entry in invocations:
        label = entry.get("label") if isinstance(entry, dict) else None
        if not isinstance(label, str) or not _LABEL.match(label) or label in labels:
            raise ValueError(f"manifest invocation label {label!r} is missing, invalid, or repeated")
        labels.add(label)
        for stream in _STREAMS:
            digest = entry.get(stream)
            if not isinstance(digest, str):
                raise ValueError(f"invocation {label} has no {stream} digest")
            if digest != sha256_text(""):
                files[f"{label}.{stream}"] = digest
        outputs = entry.get("outputs", {})
        if not isinstance(outputs, dict):
            raise ValueError(f"invocation {label} outputs are not a table")
        for path, digest in outputs.items():
            files[f"{label}.out.{path.rsplit('/', 1)[-1]}"] = digest
    return files


def snapshot_problem(files: Mapping[str, bytes]) -> str | None:
    """Why a snapshot directory, as name -> bytes, is not complete and intact, or None."""

    data = files.get(MANIFEST)
    if data is None:
        return f"has no {MANIFEST}"
    try:
        expected = manifest_files(tomllib.loads(data.decode("utf-8")))
    except (UnicodeError, tomllib.TOMLDecodeError, ValueError) as error:
        return f"has an unreadable manifest: {error}"
    actual = set(files) - {MANIFEST}
    if actual != set(expected):
        return (
            f"files differ from the manifest: unexpected={sorted(actual - set(expected))}, "
            f"missing={sorted(set(expected) - actual)}"
        )
    for name, digest in sorted(expected.items()):
        if sha256_bytes(files[name]) != digest:
            return f"{name} differs from its manifest digest"
    return None


@dataclass(frozen=True)
class Entry:
    """A valid cache entry: its directory, its manifest digest, and the parsed manifest."""

    directory: Path
    digest: str
    manifest: Mapping[str, Any]


class Cache:
    """The per-user store of snapshots, each under the SHA-256 of its manifest."""

    def __init__(self, root: Path | None = None) -> None:
        self.root = root if root is not None else cache_root()

    def entry_path(self, digest: str) -> Path:
        return self.root / "entries" / digest[:2] / digest

    def load(self, digest: str | None) -> Entry | None:
        """The valid entry stored under `digest`, or None; a hit marks the entry used."""

        if not digest or not _DIGEST.match(digest):
            return None
        directory = self.entry_path(digest)
        files = directory_files(directory)
        if MANIFEST not in files or sha256_bytes(files[MANIFEST]) != digest or snapshot_problem(files):
            return None
        try:
            os.utime(directory)
        except OSError:
            pass
        return Entry(directory, digest, tomllib.loads(files[MANIFEST].decode("utf-8")))

    def holds(self, digest: str | None) -> bool:
        return self.load(digest) is not None

    def store(self, files: Mapping[str, bytes]) -> str:
        """Store a complete snapshot under its manifest digest and return the digest.

        The files are written to a new directory below the store's `tmp/` and
        renamed into place, so an interrupted store leaves no partial entry.
        An existing valid entry is kept: equal digests mean equal contents.
        """

        problem = snapshot_problem(files)
        if problem:
            raise GateError(f"refusing to store an incomplete reference snapshot: it {problem}")
        digest = sha256_bytes(files[MANIFEST])
        if self.load(digest) is not None:
            return digest
        temporary_root = self.root / "tmp"
        temporary_root.mkdir(parents=True, exist_ok=True)
        staging = Path(tempfile.mkdtemp(prefix=f".{digest[:12]}.", dir=temporary_root))
        try:
            for name, data in files.items():
                path = staging / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
            final = self.entry_path(digest)
            final.parent.mkdir(parents=True, exist_ok=True)
            if final.exists():
                # An invalid entry under this digest is replaced.
                stale = final.with_name(f".{digest}.stale.{os.getpid()}.{time.time_ns()}")
                os.rename(final, stale)
                shutil.rmtree(stale, ignore_errors=True)
            try:
                os.rename(staging, final)
            except OSError:
                # Another process stored the same digest first.
                if self.load(digest) is None:
                    raise
        finally:
            if staging.exists():
                shutil.rmtree(staging, ignore_errors=True)
        self.prune()
        return digest

    def invocation_path(self, key: str) -> Path:
        return self.root / INVOCATIONS / key[:2] / key

    def load_invocation(self, key: str, preimage: Mapping[str, Any]) -> Answer | None:
        """The valid answer stored under the invocation key `key` for `preimage`, or None.

        A hit marks the entry used. The digests of the stored files are
        checked as a replay reads them, which then treats a mismatch as a miss.
        """

        if not _DIGEST.match(key):
            return None
        directory = self.invocation_path(key)
        try:
            record = json.loads((directory / ANSWER).read_text(encoding="utf-8"))
        except (OSError, UnicodeError, ValueError):
            return None
        if _answer_problem(record, preimage) is not None:
            return None
        stored = {path.relative_to(directory).as_posix() for path in directory.rglob("*") if path.is_file()}
        if stored - {ANSWER} != set(record["files"]):
            return None
        try:
            os.utime(directory)
        except OSError:
            pass
        return Answer(directory, record)

    def _holds_answer(self, key: str, preimage: Mapping[str, Any]) -> bool:
        answer = self.load_invocation(key, preimage)
        return answer is not None and answer.intact()

    def store_invocation(self, key: str, preimage: Mapping[str, Any], write: Callable[[Path], dict[str, Any]]) -> bool:
        """Store the answer that `write` writes into a new directory, under the invocation key `key`.

        `write` fills the directory and returns the `answer.json` record. The
        directory is written below the store's `tmp/` and renamed into place,
        so an interrupted store leaves no partial entry. An intact answer
        already stored under the key is kept, since both answer the same input,
        and a damaged one is replaced; the result says whether this one was stored.
        """

        temporary_root = self.root / "tmp"
        temporary_root.mkdir(parents=True, exist_ok=True)
        staging = Path(tempfile.mkdtemp(prefix=f".{key[:12]}.invocation.", dir=temporary_root))
        try:
            record = write(staging)
            (staging / ANSWER).write_text(_canonical_json(record) + "\n", encoding="utf-8")
            if self._holds_answer(key, preimage):
                return False
            final = self.invocation_path(key)
            final.parent.mkdir(parents=True, exist_ok=True)
            if final.exists():
                # An invalid entry under this key is replaced.
                stale = final.with_name(f".{key}.stale.{os.getpid()}.{time.time_ns()}")
                os.rename(final, stale)
                shutil.rmtree(stale, ignore_errors=True)
            try:
                os.rename(staging, final)
            except OSError:
                # Another process stored an answer under this key first.
                if not self._holds_answer(key, preimage):
                    raise
                return False
        finally:
            if staging.exists():
                shutil.rmtree(staging, ignore_errors=True)
        self.prune()
        return True

    def prune(self, *, force: bool = False) -> int:
        """Delete snapshot and invocation entries unused for the maximum unused age, at most once a day; return the count."""

        stamp = self.root / "last-prune"
        now = time.time()
        try:
            if not force and stamp.exists() and now - stamp.stat().st_mtime < PRUNE_INTERVAL_SECONDS:
                return 0
            self.root.mkdir(parents=True, exist_ok=True)
            stamp.touch()
        except OSError:
            return 0
        limit = max_unused_seconds()
        removed = 0
        stored = [*(self.root / "entries").glob("*/*"), *(self.root / INVOCATIONS).glob("*/*")]
        for directory in sorted(stored):
            try:
                unused = now - directory.stat().st_mtime
            except OSError:
                continue
            if directory.is_dir() and unused > limit:
                shutil.rmtree(directory, ignore_errors=True)
                removed += 1
        for directory in sorted((self.root / "tmp").glob("*")):
            try:
                if now - directory.stat().st_mtime > PRUNE_INTERVAL_SECONDS:
                    shutil.rmtree(directory, ignore_errors=True)
            except OSError:
                continue
        return removed


@dataclass(frozen=True)
class Pin:
    """Where a gate pins one snapshot's manifest digest: `ledger[PIN_TABLE][name]`."""

    ledger: Ledger
    name: str

    def value(self) -> str | None:
        pinned = self.ledger.get(PIN_TABLE)
        value = pinned.get(self.name) if isinstance(pinned, dict) else None
        return value if isinstance(value, str) else None

    def expect(self, digest: str) -> None:
        self.ledger.expect((PIN_TABLE, self.name), digest)

    def describe(self) -> str:
        return f"{self.ledger.path.name} {PIN_TABLE}.{self.name}"


def entry_difference(cache: Cache, expected: str | None, manifest: Mapping[str, Any]) -> str:
    """Name what differs between the cached entry `expected` and a measured manifest."""

    entry = cache.load(expected)
    if entry is None:
        return "the pinned entry is not in the reference cache, so the differing invocations are unknown"
    parts = []
    if entry.manifest.get("key") != manifest.get("key"):
        parts.append(f"key: {describe_difference(entry.manifest.get('key'), manifest.get('key'))}")
    recorded = {item["label"]: item for item in entry.manifest.get("invocation", [])}
    measured = {item["label"]: item for item in manifest.get("invocation", [])}
    labels = sorted(label for label in set(recorded) | set(measured) if recorded.get(label) != measured.get(label))
    if labels:
        parts.append(f"invocations {labels[:8]}{' and more' if len(labels) > 8 else ''}")
    return "; ".join(parts) or "nothing but the manifest spelling"


def check_pin(cache: Cache, pin: Pin | None, expected: str | None, digest: str, manifest: Mapping[str, Any], name: str) -> None:
    """Compare a measured snapshot digest with its pin, or keep it under `--record`."""

    if pin is None:
        return
    if not pin.ledger.record and expected is not None and digest != expected:
        raise GateError(
            f"reference snapshot {name}: the measured K evidence {digest} differs from its pin "
            f"{pin.describe()}={expected} ({entry_difference(cache, expected, manifest)}); "
            "a different or nondeterministic K installation produced it, or a reference input changed; "
            "if the change is intended, run the gate with --record"
        )
    pin.expect(digest)


class Snapshot:
    """One snapshot, replayed from the reference cache or run live."""

    def __init__(
        self,
        name: str,
        key: Key,
        *,
        workspace: Path,
        refresh: bool,
        pin: Pin | None = None,
        expected: str | None = None,
        staging: Path | None = None,
        tools: Callable[[], Mapping[str, str]] | None = None,
        cache: Cache | None = None,
        per_invocation: bool = False,
    ) -> None:
        """Open the snapshot `name`; a hit checks the entry's key now and fails closed.

        `pin` names the gate ledger entry that holds the manifest digest;
        a helper run as a child process gets the digest as `expected` and
        writes its finished snapshot to `staging` instead of the cache.
        `tools` locates the K tools of a live run (default `live_tools` for
        the key's tools); it is called once, on the first live invocation.
        `per_invocation` keeps each live invocation's answer in the cache as
        soon as the tool exits, and replays a kept answer instead of running
        the tool on a later miss or refresh. A gate passes it only when every
        `run` declares the `products` later steps read and the directories it
        `reads`, since a replay restores nothing else.
        """

        self.name = name
        self.key = key
        self.pin = pin
        self.expected = pin.value() if pin is not None else expected
        self.staging = staging
        self.cache = cache if cache is not None else Cache()
        self.placeholders = Placeholders(workspace)
        self.rendered_key = key.render()
        self._tools = tools
        self._executables: dict[str, str] | None = None
        self._tool_error: GateError | None = None
        self._lock = threading.Lock()
        self._tools_lock = threading.Lock()
        self._invocations: dict[str, _Invocation] = {}
        self._recorded: dict[str, dict[str, Any]] = {}
        self._consumed: set[str] = set()
        self.per_invocation = per_invocation
        self._identity: dict[str, dict[str, str]] | None = None
        self._produced: set[str] = set()
        self._answered: set[str] = set()
        self._kept = 0
        self._digest_lock = threading.Lock()
        self._digests: dict[tuple[Any, ...], str] = {}
        self.entry: Entry | None = None
        if refresh:
            self.mode, self.reason = "refresh", f"{REFRESH_OPTION} runs the K tools live"
        else:
            self.entry = self.cache.load(self.expected)
            if self.entry is not None:
                self.mode, self.reason = "hit", f"replays the reference cache entry {self.expected}"
                self._load(self.entry)
            elif self.expected is None:
                self.mode, self.reason = "miss", "no reference digest is pinned for it"
            else:
                self.mode = "miss"
                self.reason = f"the reference cache {self.cache.root} holds no entry {self.expected}"

    @property
    def live(self) -> bool:
        """Whether the K tools run live (a miss or a refresh) rather than replay."""

        return self.mode != "hit"

    def produced(self, label: str) -> bool:
        """Whether the products of the invocation `label` are in place in this run.

        They are when its tool ran live, or when a replay of its kept answer
        restored them. A replay of the pinned snapshot entry restores only the
        declared outputs, so a gate checks a product's contents only when this
        holds.
        """

        with self._lock:
            return label in self._produced

    def _fail(self, problem: str) -> GateError:
        return GateError(f"reference snapshot {self.name}: {problem}; {CHANGE_ADVICE}")

    def _load(self, entry: Entry) -> None:
        recorded_key = entry.manifest.get("key")
        if recorded_key != self.rendered_key:
            raise self._fail(
                f"the pinned entry {entry.digest} was recorded for another key: "
                f"{describe_difference(recorded_key, self.rendered_key)}"
            )
        for item in entry.manifest.get("invocation", []):
            self._recorded[item["label"]] = item

    def _stored_text(self, name: str, digest: str) -> str:
        if digest == sha256_text(""):
            return ""
        assert self.entry is not None
        text = (self.entry.directory / name).read_text(encoding="utf-8")
        if sha256_text(text) != digest:
            raise GateError(f"reference cache entry {self.entry.directory}: {name} changed while it was replayed")
        return text

    def _normalize_argv(self, argv: Sequence[str]) -> list[str]:
        return [self.placeholders.store(argument) for argument in argv]

    def _input_digests(self, argv: Sequence[str], outputs: Sequence[Output]) -> dict[str, str]:
        excluded = {os.fspath(output.path) for output in outputs}
        digests = {}
        for argument in argv:
            if argument in excluded:
                continue
            path = Path(argument)
            if path.is_absolute() and path.is_file():
                digests[self.placeholders.store(argument)] = sha256_file(path)
        return digests

    def _live_executables(self) -> Mapping[str, str]:
        """Locate the K tools once, on the first live invocation, or fail closed."""

        with self._tools_lock:
            if self._tool_error is not None:
                raise self._tool_error
            if self._executables is None:
                try:
                    found = dict(self._tools() if self._tools is not None else live_tools(self.key.tools))
                    missing = sorted(set(self.key.tools) - set(found))
                    if missing:
                        raise GateError(f"the K tools {', '.join(missing)} are unavailable; {install_k_advice()}")
                except GateError as error:
                    self._tool_error = GateError(
                        f"reference snapshot {self.name}: {self.reason}, so its K invocations must run live: {error}"
                    )
                    raise self._tool_error from error
                self._executables = found
            return self._executables

    def _tool_identity(self) -> dict[str, dict[str, str]]:
        """The installation this live run uses: each tool's resolved file and that file's digest.

        The key's `k_version` is the release `Krs.lock` pins, which two
        installations can share. The file a tool resolves to tells them apart:
        a nix store path names one build, and its wrapper script names the
        store paths of the backend and of every program it runs.
        """

        executables = self._live_executables()
        with self._tools_lock:
            if self._identity is None:
                identity = {}
                for name in sorted(set(self.key.tools)):
                    resolved = Path(os.path.realpath(executables[name]))
                    identity[name] = {"path": os.fspath(resolved), "sha256": sha256_file(resolved)}
                self._identity = identity
            return self._identity

    def _content_digest(self, path: Path) -> str | None:
        """The digest of a file or a whole directory tree an invocation reads; None for a missing path.

        A tree's digest covers each entry's relative path and kind, each file's
        permission bits and contents, and each link's target. A text file is
        digested in its placeholder spelling, as `_relocatable` stores it, so a
        tree restored at another location digests as the tree it was kept from.
        A tree is digested again whenever an entry's size, time, or inode
        changed, and always while an entry is younger than
        `DIGEST_MEMO_MIN_AGE_SECONDS`, since a write within the file system's
        time granularity leaves those unchanged. Raises `OSError` when an
        entry changes while it is read.
        """

        if path.is_file():
            digest = hashlib.sha256()
            with path.open("rb") as stream:
                for chunk in iter(lambda: stream.read(1 << 20), b""):
                    digest.update(chunk)
            return digest.hexdigest()
        if not path.is_dir():
            return None
        entries = _walk(path)
        signature = (
            os.fspath(path),
            _canonical_json(self.placeholders.aliases()),
            tuple((relative, entry.st_mode, entry.st_size, entry.st_mtime_ns, entry.st_ino) for relative, _, entry in entries),
        )
        settled = all(
            time.time_ns() - entry.st_mtime_ns > DIGEST_MEMO_MIN_AGE_SECONDS * 1e9 for _, _, entry in entries
        )
        with self._digest_lock:
            known = self._digests.get(signature) if settled else None
        if known is not None:
            return known
        items: list[list[Any]] = []
        for relative, member, entry in entries:
            if stat.S_ISDIR(entry.st_mode):
                items.append([relative, "directory"])
            elif stat.S_ISREG(entry.st_mode):
                form, data = _relocatable(member.read_bytes(), self.placeholders)
                items.append([relative, "file", stat.S_IMODE(entry.st_mode), form, sha256_bytes(data)])
            elif stat.S_ISLNK(entry.st_mode):
                items.append([relative, "link", os.readlink(member)])
            else:
                items.append([relative, "other", stat.S_IFMT(entry.st_mode)])
        digest = sha256_text(_canonical_json(items))
        if settled:
            with self._digest_lock:
                self._digests[signature] = digest
        return digest

    def _read_digests(self, reads: Sequence[Path]) -> dict[str, str | None]:
        return {self.placeholders.store(os.fspath(path)): self._content_digest(path) for path in reads}

    def _answer_preimage(
        self, argv: list[str], inputs: Mapping[str, str], outputs: Sequence[Output],
        products: Sequence[Path], reads: Sequence[Path],
    ) -> dict[str, Any]:
        """What makes two live invocations the same input to the same installation.

        The snapshot key fixes the K release, the upstream revisions, and the
        declared input files; the argument vector, the digest of every regular
        file it names, and `<stdin>` fix the invocation; `reads` adds the
        contents of the files and directories the gate declares the tool reads
        through it; and `tools` fixes the installation. The declared output and
        product paths are what a kept answer must hold.
        """

        return {
            "schema": INVOCATION_SCHEMA,
            "key": self.rendered_key,
            "tools": self._tool_identity(),
            "argv": list(argv),
            "inputs": dict(sorted(inputs.items())),
            "reads": self._read_digests(reads),
            "outputs": sorted(self.placeholders.store(os.fspath(output.path)) for output in outputs),
            "products": sorted(self.placeholders.store(os.fspath(path)) for path in products),
        }

    def run(
        self,
        label: str,
        tool: str,
        arguments: Sequence[str | os.PathLike[str]],
        *,
        timeout: float,
        outputs: Sequence[Path | Output] = (),
        prefix: Sequence[str] = (),
        streams: Mapping[str, Callable[[str], str]] | None = None,
        stdin: Path | None = None,
        products: Sequence[Path] = (),
        reads: Sequence[Path] = (),
    ) -> subprocess.CompletedProcess[str]:
        """Run or replay one K tool invocation and return its completed process.

        `outputs` names the files the tool writes that a comparator reads;
        they are stored (reduced, when an `Output` names a reducer), and
        replay writes the stored text back to the same paths.
        `prefix` names a wrapper command (such as `timeout`) and its options;
        its first element is resolved on PATH only in a live run.
        `streams` maps `stdout` or `stderr` to a reducer applied before storing,
        after `reduce_run_dependent_text`, which a live run applies to both.
        `stdin` names a file fed to the tool's standard input; its digest is an
        input of the invocation, recorded under `<stdin>`.
        `products` names the directories the tool writes that later steps
        read, such as a kompiled definition; `reads` names the files and
        directories it reads that no regular file of the argument vector
        covers, such as the definition of `kprove -d` or a `requires`d source.
        Both serve only a snapshot that keeps per-invocation answers: the
        products are kept whole and restored before a replay returns, and the
        contents of `reads` enter the invocation's key.
        """

        if not _LABEL.match(label):
            raise GateError(f"invalid reference invocation label: {label!r}")
        if tool not in self.key.tools:
            raise GateError(f"reference snapshot {self.name} does not declare the K tool {tool!r}")
        declared = [output if isinstance(output, Output) else Output(output) for output in outputs]
        if len({output.path.name for output in declared}) != len(declared):
            raise GateError(f"reference invocation {label} declares outputs with one file name twice")
        made = [Path(product) for product in products]
        if len({os.fspath(product) for product in made}) != len(made):
            raise GateError(f"reference invocation {label} declares one product twice")
        reducers = dict(streams or {})
        if not set(reducers) <= set(_STREAMS):
            raise GateError(f"reference invocation {label} reduces unknown streams {sorted(reducers)}")
        resolved = [os.fspath(argument) for argument in arguments]
        argv = self._normalize_argv([*prefix, tool, *resolved])
        inputs = self._input_digests(resolved, declared)
        if stdin is not None:
            inputs["<stdin>"] = sha256_file(stdin)
        with self._lock:
            # The label is reserved before a live run starts, so two
            # concurrent runs cannot both record under it.
            if label in self._consumed:
                raise GateError(f"reference invocation label {label} is used twice")
            self._consumed.add(label)
        if not self.live:
            return self._replay(label, argv, inputs, [output.path for output in declared])
        executable = self._live_executables()[tool]
        answer: tuple[str, dict[str, Any]] | None = None
        read = [Path(path) for path in reads]
        if self.per_invocation:
            self._tool_identity()
            try:
                preimage = self._answer_preimage(argv, inputs, declared, made, read)
            except OSError:
                # What the tool reads changed while it was digested, so the
                # invocation has no key: it runs live and keeps nothing.
                preimage = None
            if preimage is not None:
                key = sha256_text(_canonical_json(preimage))
                replayed = self._replay_answer(label, key, preimage, argv, inputs, declared, made, reducers)
                if replayed is not None:
                    return replayed
                answer = (key, preimage)
        return self._run_live(
            label, executable, resolved, argv, inputs, timeout, declared, prefix, reducers,
            stdin=stdin, answer=answer, products=made, reads=read,
        )

    def _run_live(
        self,
        label: str,
        executable: str,
        resolved: list[str],
        argv: list[str],
        inputs: dict[str, str],
        timeout: float,
        outputs: Sequence[Output],
        prefix: Sequence[str],
        reducers: Mapping[str, Callable[[str], str]],
        *,
        stdin: Path | None = None,
        answer: tuple[str, dict[str, Any]] | None = None,
        products: Sequence[Path] = (),
        reads: Sequence[Path] = (),
    ) -> subprocess.CompletedProcess[str]:
        command = list(prefix)
        if command:
            wrapper = shutil.which(command[0])
            if wrapper is None:
                raise GateError(f"the wrapper command {command[0]} is unavailable")
            command[0] = wrapper
        command = [*command, executable, *resolved]
        # A timeout raises here, after the process group is terminated, so it is never an answer.
        process = run(
            command, timeout=timeout, check=False,
            input=stdin.read_text(encoding="utf-8") if stdin is not None else None,
        )
        raw_streams = {"stdout": process.stdout or "", "stderr": process.stderr or ""}
        captured: list[tuple[Output, Path, str]] = []
        for output in outputs:
            source = output.locate() if output.locate is not None else output.path
            if source.is_file():
                captured.append((output, source, source.read_text(encoding="utf-8")))
        if (
            answer is not None and process.returncode == 0 and len(captured) == len(outputs)
            and self._reads_unchanged(answer[1], reads)
        ):
            # Kept before the reduced outputs are written, so the products hold what the tool wrote.
            self._keep(*answer, process.returncode, raw_streams, captured, products)
        stored_outputs = {}
        for output, source, text in captured:
            if output.reduce is not None:
                text = output.reduce(text)
            if output.reduce is not None or source != output.path:
                output.path.parent.mkdir(parents=True, exist_ok=True)
                output.path.write_text(text, encoding="utf-8")
            stored_outputs[self.placeholders.store(os.fspath(output.path))] = self.placeholders.store(text)
        observed = _observed_streams(raw_streams, reducers)
        stored_streams = {stream: self.placeholders.store(text) for stream, text in observed.items()}
        invocation = _Invocation(
            label=label,
            argv=argv,
            inputs=inputs,
            returncode=process.returncode,
            streams=stored_streams,
            outputs=stored_outputs,
        )
        with self._lock:
            self._invocations[label] = invocation
            self._produced.add(label)
        # The streams the gate reads are the stored ones in this run's paths, so
        # a path a restored product carried from the run that kept it reads as
        # this run's, as it does on replay.
        restored = {stream: self.placeholders.restore(text) for stream, text in stored_streams.items()}
        return subprocess.CompletedProcess(process.args, process.returncode, restored["stdout"], restored["stderr"])

    def _reads_unchanged(self, preimage: Mapping[str, Any], reads: Sequence[Path]) -> bool:
        """Whether everything the tool reads is as it was when its key was taken.

        A sibling invocation may write into a directory this one reads while
        it runs; the answer is then not known to answer the keyed contents,
        so it is not kept.
        """

        try:
            return self._read_digests(reads) == preimage["reads"]
        except OSError:
            return False

    def _keep(
        self,
        key: str,
        preimage: dict[str, Any],
        returncode: int,
        streams: Mapping[str, str],
        captured: Sequence[tuple[Output, Path, str]],
        products: Sequence[Path],
    ) -> None:
        """Keep a live invocation's answer under its key, as the tool wrote it.

        The streams and outputs are kept before any reduction, with the paths
        of this run and the roots that name them, so a replay reduces them as
        a live run does and a change of a reducer cannot make a kept answer
        stale. Each product is kept whole. A product that holds anything but
        files and directories cannot be restored as it was, so nothing is kept.
        """

        placeholders = self.placeholders

        def write(directory: Path) -> dict[str, Any]:
            files: dict[str, str] = {}

            def put(name: str, data: bytes) -> None:
                path = directory / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
                files[name] = sha256_bytes(data)

            for stream in _STREAMS:
                put(stream, streams[stream].encode("utf-8"))
            kept_outputs = {}
            named = sorted((placeholders.store(os.fspath(output.path)), text) for output, _, text in captured)
            for index, (normalized, text) in enumerate(named):
                put(f"output/{index}", text.encode("utf-8"))
                kept_outputs[normalized] = f"output/{index}"
            kept_products = {}
            for index, (normalized, product) in enumerate(
                sorted((placeholders.store(os.fspath(product)), product) for product in products)
            ):
                if product.is_symlink() or not product.is_dir():
                    raise _Unstorable(f"the product {product} is not a directory")
                root, directories, members = f"product/{index}", [], {}
                for relative, member, entry in _walk(product):
                    if stat.S_ISDIR(entry.st_mode):
                        directories.append(relative)
                    elif stat.S_ISREG(entry.st_mode):
                        form, data = _relocatable(member.read_bytes(), placeholders)
                        put(f"{root}/{relative}", data)
                        members[relative] = {"form": form, "mode": stat.S_IMODE(entry.st_mode)}
                    else:
                        raise _Unstorable(f"the product {product} holds {relative}, which is neither a file nor a directory")
                kept_products[normalized] = {"root": root, "directories": directories, "files": members}
            return {
                "schema": INVOCATION_SCHEMA,
                "preimage": preimage,
                "roots": dict(placeholders.roots),
                "aliases": placeholders.aliases(),
                "returncode": returncode,
                "files": files,
                "outputs": kept_outputs,
                "products": kept_products,
            }

        try:
            kept = self.cache.store_invocation(key, preimage, write)
        except _Unstorable:
            return
        if kept:
            with self._lock:
                self._kept += 1

    def _stage_product(self, answer: Answer, product: Mapping[str, Any], destination: Path) -> Path:
        """Write a kept product into a new directory beside `destination`, checking every digest."""

        destination.parent.mkdir(parents=True, exist_ok=True)
        staged = Path(tempfile.mkdtemp(prefix=f".{destination.name}.replay.", dir=destination.parent))
        try:
            os.chmod(staged, 0o755)
            for relative in product["directories"]:
                (staged / relative).mkdir(parents=True, exist_ok=True)
            for relative, member in product["files"].items():
                data = answer.data(f"{product['root']}/{relative}")
                if member["form"] == "text":
                    data = self.placeholders.restore(data.decode("utf-8")).encode("utf-8")
                path = staged / relative
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
                os.chmod(path, member["mode"])
        except BaseException:
            shutil.rmtree(staged, ignore_errors=True)
            raise
        return staged

    def _replay_answer(
        self,
        label: str,
        key: str,
        preimage: Mapping[str, Any],
        argv: list[str],
        inputs: dict[str, str],
        outputs: Sequence[Output],
        products: Sequence[Path],
        reducers: Mapping[str, Callable[[str], str]],
    ) -> subprocess.CompletedProcess[str] | None:
        """Replay the answer kept under `key`, or return None when there is none to replay.

        Every kept file is read and checked against its digest before anything
        is written, and a damaged entry is a miss. The products are restored
        whole before the call returns, so a later live invocation reads them;
        the streams and outputs are reduced as a live run reduces them, with
        the paths of the run that kept them.
        """

        answer = self.cache.load_invocation(key, preimage)
        if answer is None:
            return None
        record = answer.record
        staged: list[tuple[Path, Path]] = []
        try:
            raw_streams = {stream: answer.text(stream) for stream in _STREAMS}
            raw_outputs = {path: answer.text(name) for path, name in record["outputs"].items()}
            for product in products:
                kept = record["products"][self.placeholders.store(os.fspath(product))]
                staged.append((self._stage_product(answer, kept, product), product))
        except (_Damaged, OSError):
            for directory, _ in staged:
                shutil.rmtree(directory, ignore_errors=True)
            return None
        recorded = Placeholders(roots=record["roots"], aliases=record["aliases"])
        if products:
            for placeholder, path in record["roots"].items():
                if path != self.placeholders.roots[placeholder]:
                    _relocate(placeholder, path)
            for placeholder, paths in record["aliases"].items():
                for path in paths:
                    _relocate(placeholder, path)
        for directory, product in staged:
            if product.is_symlink() or product.is_file():
                product.unlink()
            elif product.exists():
                shutil.rmtree(product)
            os.rename(directory, product)
        stored_outputs = {}
        for output in outputs:
            normalized = self.placeholders.store(os.fspath(output.path))
            text = raw_outputs[normalized]
            if output.reduce is not None:
                text = output.reduce(text)
            stored = recorded.store(text)
            output.path.parent.mkdir(parents=True, exist_ok=True)
            output.path.write_text(self.placeholders.restore(stored), encoding="utf-8")
            stored_outputs[normalized] = stored
        observed = _observed_streams(raw_streams, reducers)
        stored_streams = {stream: recorded.store(text) for stream, text in observed.items()}
        returncode = record["returncode"]
        invocation = _Invocation(
            label=label, argv=argv, inputs=inputs, returncode=returncode,
            streams=stored_streams, outputs=stored_outputs,
        )
        with self._lock:
            self._invocations[label] = invocation
            self._produced.add(label)
            self._answered.add(label)
        command = [self.placeholders.restore(argument) for argument in argv]
        restored = {stream: self.placeholders.restore(text) for stream, text in stored_streams.items()}
        return subprocess.CompletedProcess(command, returncode, restored["stdout"], restored["stderr"])

    def _replay(
        self, label: str, argv: list[str], inputs: dict[str, str], outputs: Sequence[Path]
    ) -> subprocess.CompletedProcess[str]:
        entry = self._recorded.get(label)
        if entry is None:
            raise self._fail(f"the pinned entry has no recorded invocation {label}")
        if entry.get("argv") != argv:
            raise self._fail(
                f"invocation {label} was recorded for another argument vector: "
                f"recorded={entry.get('argv')}, requested={argv}"
            )
        if entry.get("inputs") != inputs:
            raise self._fail(
                f"invocation {label} input digests differ: "
                f"{describe_difference(entry.get('inputs'), inputs)}"
            )
        recorded_outputs = entry.get("outputs", {})
        requested_outputs = {self.placeholders.store(os.fspath(path)): path for path in outputs}
        if not set(recorded_outputs) <= set(requested_outputs):
            raise self._fail(
                f"invocation {label} recorded outputs {sorted(recorded_outputs)} "
                f"that were not requested: {sorted(requested_outputs)}"
            )
        for normalized, digest in recorded_outputs.items():
            text = self._stored_text(f"{label}.out.{normalized.rsplit('/', 1)[-1]}", digest)
            destination = requested_outputs[normalized]
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_text(self.placeholders.restore(text), encoding="utf-8")
        streams = {
            stream: self.placeholders.restore(self._stored_text(f"{label}.{stream}", entry.get(stream, "")))
            for stream in _STREAMS
        }
        returncode = entry.get("returncode")
        if not isinstance(returncode, int):
            raise self._fail(f"invocation {label} has no integer returncode")
        command = [self.placeholders.restore(argument) for argument in argv]
        return subprocess.CompletedProcess(command, returncode, streams["stdout"], streams["stderr"])

    def finish(self) -> str:
        """Complete the snapshot after every gate step passed; return a report line.

        A hit requires that every recorded invocation was requested. A live
        run checks its manifest digest against the pin and only then stores
        the snapshot in the cache, or in the staging directory of a child.
        The manifest of an invocation replayed from its kept answer is the one
        its live run would record, so the pin checks it like any other.
        """

        if not self.live:
            assert self.entry is not None
            unused = sorted(set(self._recorded) - self._consumed)
            if unused:
                raise self._fail(f"recorded invocations were not requested: {unused}")
            if self.pin is not None:
                self.pin.expect(self.entry.digest)
            if self.staging is not None:
                replace_directory(self.staging, directory_files(self.entry.directory))
            return f"{self.name}: replayed {len(self._consumed)} invocations from the reference cache entry {self.entry.digest[:12]}"
        files = {name: text.encode("utf-8") for name, text in self.render().items()}
        digest = sha256_bytes(files[MANIFEST])
        manifest = tomllib.loads(files[MANIFEST].decode("utf-8"))
        check_pin(self.cache, self.pin, self.expected, digest, manifest, self.name)
        if self.staging is not None:
            replace_directory(self.staging, files)
            stored = f"staged {digest[:12]} for the calling gate"
        else:
            self.cache.store(files)
            stored = f"stored the reference cache entry {digest[:12]}"
        if not self.per_invocation:
            return f"{self.name}: ran {len(self._invocations)} invocations live ({self.reason}); {stored}"
        with self._lock:
            replayed, kept = len(self._answered), self._kept
        return (
            f"{self.name}: ran {len(self._invocations) - replayed} invocations live and replayed {replayed} "
            f"from their kept answers ({self.reason}); kept {kept} new answers; {stored}"
        )

    def render(self) -> dict[str, str]:
        """The complete snapshot of a live run as file name -> text."""

        files: dict[str, str] = {}
        entries = []
        for label in sorted(self._invocations):
            invocation = self._invocations[label]
            for name, text in invocation.stored_files().items():
                if name in files or name == MANIFEST:
                    raise GateError(f"reference snapshot file name {name} is produced twice")
                files[name] = text
            entries.append(invocation.manifest())
        manifest = {"schema": SCHEMA, "key": self.rendered_key, "invocation": entries}
        files[MANIFEST] = dump_manifest(manifest)
        return files


def directory_files(directory: Path) -> dict[str, bytes]:
    """Every regular file below `directory` as relative path -> bytes."""

    if not directory.is_dir():
        return {}
    return {
        path.relative_to(directory).as_posix(): path.read_bytes()
        for path in directory.rglob("*") if path.is_file()
    }


def replace_directory(directory: Path, files: Mapping[str, bytes]) -> bool:
    """Make `directory` hold exactly `files`; return whether anything changed.

    The new contents are written beside it first and then renamed into place.
    """

    if directory_files(directory) == dict(files):
        return False
    staging = directory.with_name(f".{directory.name}.refresh")
    if staging.exists():
        shutil.rmtree(staging)
    for name, data in files.items():
        path = staging / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    if directory.exists():
        shutil.rmtree(directory)
    staging.rename(directory)
    return True


@dataclass(frozen=True)
class Promotion:
    """A snapshot a child process finished into `staged`, checked and stored by the calling gate.

    `finish` has the same contract as `Snapshot.finish`: the gate calls it only
    after every step passed, and only then is the snapshot stored in the cache.
    """

    staged: Path
    name: str
    pin: Pin
    cache: Cache | None = None

    def finish(self) -> str:
        cache = self.cache if self.cache is not None else Cache()
        files = directory_files(self.staged)
        problem = snapshot_problem(files)
        if problem:
            raise GateError(f"the child's reference snapshot {self.name} in {self.staged} {problem}")
        digest = sha256_bytes(files[MANIFEST])
        manifest = tomllib.loads(files[MANIFEST].decode("utf-8"))
        check_pin(cache, self.pin, self.pin.value(), digest, manifest, self.name)
        cache.store(files)
        return f"{self.name}: checked the child's snapshot against its pin; the reference cache holds entry {digest[:12]}"


def describe_difference(recorded: Any, current: Any) -> str:
    """Name the top-level entries that differ between two manifest tables."""

    if not isinstance(recorded, dict) or not isinstance(current, dict):
        return f"recorded={json.dumps(recorded, sort_keys=True)}, current={json.dumps(current, sort_keys=True)}"
    names = sorted(set(recorded) | set(current))
    parts = []
    for name in names:
        if recorded.get(name) != current.get(name):
            parts.append(
                f"{name}: recorded={json.dumps(recorded.get(name), sort_keys=True)}, "
                f"current={json.dumps(current.get(name), sort_keys=True)}"
            )
    return "; ".join(parts) or "none"


_BARE_KEY = re.compile(r"^[A-Za-z0-9_-]+$")


def _key(name: str) -> str:
    return name if _BARE_KEY.match(name) else json.dumps(name, ensure_ascii=False)


def _value(value: Any) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value)
    if isinstance(value, str):
        return json.dumps(value, ensure_ascii=False)
    if isinstance(value, list) and all(isinstance(item, str) for item in value):
        return "[" + ", ".join(_value(item) for item in value) + "]"
    raise GateError(f"the snapshot manifest cannot spell {value!r}")


def _table(header: str, values: Mapping[str, Any]) -> list[str]:
    lines = [header] if header else []
    lines.extend(f"{_key(name)} = {_value(value)}" for name, value in values.items() if not isinstance(value, dict))
    return lines


def dump_manifest(manifest: Mapping[str, Any]) -> str:
    """Spell a manifest as deterministic TOML: scalars, string lists, and one array of tables.

    Nested tables keep the order of their mapping, which the snapshot already sorts.
    """

    sections = ["\n".join(_table("", {"schema": manifest["schema"]}))]
    key = manifest["key"]
    sections.append("\n".join(_table("[key]", key)))
    for name, value in key.items():
        if isinstance(value, dict):
            sections.append("\n".join(_table(f"[key.{_key(name)}]", value)))
    for entry in manifest["invocation"]:
        block = _table("[[invocation]]", entry)
        for name, value in entry.items():
            if isinstance(value, dict):
                block.append("")
                block.extend(_table(f"[invocation.{_key(name)}]", value))
        sections.append("\n".join(block))
    return "\n\n".join(sections) + "\n"
