#!/usr/bin/env python3
"""Render the differential TOML as JSON after expanding checkout placeholders."""

from __future__ import annotations

import json
import os
import re
from pathlib import Path
from string import Template
import sys
import tomllib


ROOT = Path(__file__).resolve().parent.parent
MANIFEST = Path(__file__).with_name("reference-differential.toml")
VARIABLES = {
    "workspace": os.environ.get("WORKSPACE", str(ROOT)),
    "k": os.environ.get("K_CHECKOUT", str(ROOT / "k")),
    "imp": os.environ.get("IMP_SEMANTICS_CHECKOUT", str(ROOT / "imp-semantics")),
    "wasm": os.environ.get("WASM_SEMANTICS_CHECKOUT", str(ROOT / "wasm-semantics")),
    "evm": os.environ.get("EVM_SEMANTICS_CHECKOUT", str(ROOT / "evm-semantics")),
    "evm_equivalence": os.environ.get(
        "EVM_EQUIVALENCE_CHECKOUT", str(ROOT / "evm-equivalence")
    ),
    "mir": os.environ.get("MIR_SEMANTICS_CHECKOUT", str(ROOT / "mir-semantics")),
}


def expand(value: object) -> object:
    if isinstance(value, str):
        return Template(value).substitute(VARIABLES)
    if isinstance(value, list):
        return [expand(item) for item in value]
    if isinstance(value, dict):
        return {key: expand(item) for key, item in value.items()}
    return value


def validate_requirements(manifest: dict) -> None:
    """Reject prerequisites the gates cannot enforce."""
    allowed = {"reference-toolchain", "semantics-support"}
    for section in ("compile", "kast", "execution", "proof", "rpc", "symbolic"):
        for case in manifest.get(section, []):
            requirements = case.get("requires")
            if not isinstance(requirements, list) or not requirements:
                raise ValueError(f"{section} case {case.get('name')} needs a requires array")
            for requirement in requirements:
                if not isinstance(requirement, str) or requirement not in allowed:
                    raise ValueError(
                        f"unknown requirement {requirement!r} on {section} case {case.get('name')}"
                    )


COMPILE_OUTCOMES = {"accept", "reject", "port-accepts"}


def validate_compile_outcomes(manifest: dict) -> None:
    """Every compile outcome is one the gate enforces; a divergence carries its reason and
    the reference diagnostic it pins."""
    for case in manifest.get("compile", []):
        name = case.get("name")
        expect = case.get("expect", "accept")
        if expect not in COMPILE_OUTCOMES:
            raise ValueError(f"unknown expect {expect!r} on compile case {name}")
        reason = case.get("reason")
        reference_error = case.get("reference-error")
        if expect == "port-accepts":
            if not isinstance(reason, str) or not reason.strip():
                raise ValueError(f"port-accepts compile case {name} needs a written reason")
            if not isinstance(reference_error, str) or not reference_error.strip():
                raise ValueError(
                    f"port-accepts compile case {name} needs the reference-error it pins"
                )
            if case.get("comparisons"):
                raise ValueError(
                    f"port-accepts compile case {name} has no reference artifact to compare"
                )
        else:
            if reason is not None:
                raise ValueError(f"reason on compile case {name} is only read for port-accepts")
            if reference_error is not None:
                raise ValueError(
                    f"reference-error on compile case {name} is only read for port-accepts"
                )


KAST_ENTRY_KINDS = {"accept", "reject", "port-accepts", "port-rejects"}


def validate_kast_entries(manifest: dict) -> None:
    """Every parse entry of a kast case is of a kind the gate runs. A recorded divergence states
    its reason: port-accepts (k-rust accepts what the reference rejects) also names the reference
    diagnostic it pins; port-rejects (k-rust rejects what the reference accepts) has no
    diagnostic to pin."""
    for case in manifest.get("kast", []):
        name = case.get("name")
        for kind, entries in case.items():
            if not (isinstance(entries, list) and entries and isinstance(entries[0], dict)):
                continue
            if kind not in KAST_ENTRY_KINDS:
                raise ValueError(f"unknown kast entry kind {kind!r} on kast case {name}")
            for entry in entries:
                label = f"{kind} entry {entry.get('name')} of kast case {name}"
                reason = entry.get("reason")
                reference_error = entry.get("reference-error")
                if kind in ("port-accepts", "port-rejects"):
                    if not isinstance(reason, str) or not reason.strip():
                        raise ValueError(f"{label} needs a written reason")
                elif reason is not None:
                    raise ValueError(f"reason on {label} is only read for a recorded divergence")
                if kind == "port-accepts":
                    if not isinstance(reference_error, str) or not reference_error.strip():
                        raise ValueError(f"{label} needs the reference-error it pins")
                elif reference_error is not None:
                    raise ValueError(f"reference-error on {label} is only read for port-accepts")


def validate_reference_kompile_options(manifest: dict) -> None:
    """Options that change the reference definition an execution case compares against are read
    only by the execution gate, and each case that carries them states why its programs cannot
    reach what they change."""
    for section in ("compile", "kast", "proof", "rpc", "symbolic"):
        for case in manifest.get(section, []):
            for key in ("reference-kompile-options", "reference-kompile-options-reason"):
                if key in case:
                    raise ValueError(
                        f"{key} on {section} case {case.get('name')} is only read for execution"
                    )
    for case in manifest.get("execution", []):
        name = case.get("name")
        options = case.get("reference-kompile-options")
        reason = case.get("reference-kompile-options-reason")
        if options is None:
            if reason is not None:
                raise ValueError(
                    f"reference-kompile-options-reason on execution case {name} has no options"
                )
            continue
        if (
            not isinstance(options, list)
            or not options
            or not all(isinstance(option, str) and option.startswith("--") for option in options)
        ):
            raise ValueError(
                f"reference-kompile-options on execution case {name} must be a non-empty array of options"
            )
        if not isinstance(reason, str) or not reason.strip():
            raise ValueError(
                f"reference-kompile-options on execution case {name} need a written reason"
            )


def validate_reference_result_simplification(manifest: dict) -> None:
    """N41: the execution gate compares a case's program results against the reference result as
    the reference's own simplifier rewrites it only when the case says why
    (reference-result-simplification-reason). The step is defined for program results, so a case
    with search or any runs, or with an oracle exception, cannot carry it."""
    key = "reference-result-simplification-reason"
    for section in ("compile", "kast", "proof", "rpc", "symbolic"):
        for case in manifest.get(section, []):
            if key in case:
                raise ValueError(
                    f"{key} on {section} case {case.get('name')} is only read for execution"
                )
    for case in manifest.get("execution", []):
        if key not in case:
            continue
        name = case.get("name")
        reason = case[key]
        if not isinstance(reason, str) or not reason.strip():
            raise ValueError(f"{key} on execution case {name} must be a written reason")
        if not case.get("programs"):
            raise ValueError(f"{key} on execution case {name} needs programs")
        for other in ("search", "any", "oracle-exception"):
            if other in case:
                raise ValueError(f"{key} on execution case {name} cannot be combined with {other}")


LIFTED_CELL_NAME = re.compile(r"[A-Za-z][A-Za-z0-9]*")


def validate_lifted_cells(manifest: dict) -> None:
    """N45: an accepted [[compile]] case lists the axioms whose rule writes a cell inside a cell
    that does not contain it in the configuration (lifted-cells, one {rule, cell} table per
    axiom: the KORE label of the rule and the cell's name without its angle brackets), and says
    why in lifted-cells-reason. The semantic KORE comparison reads nothing else."""
    keys = ("lifted-cells", "lifted-cells-reason")
    for section in ("kast", "execution", "proof", "rpc", "symbolic"):
        for case in manifest.get(section, []):
            for key in keys:
                if key in case:
                    raise ValueError(
                        f"{key} on {section} case {case.get('name')} is only read for compile"
                    )
    for case in manifest.get("compile", []):
        name = case.get("name")
        entries = case.get("lifted-cells")
        reason = case.get("lifted-cells-reason")
        if entries is None:
            if reason is not None:
                raise ValueError(f"lifted-cells-reason on compile case {name} has no lifted-cells")
            continue
        if case.get("expect", "accept") != "accept":
            raise ValueError(f"lifted-cells on compile case {name} needs an accept case")
        if not isinstance(entries, list) or not entries:
            raise ValueError(f"lifted-cells on compile case {name} must be a non-empty array")
        seen = set()
        for entry in entries:
            if (
                not isinstance(entry, dict)
                or set(entry) != {"rule", "cell"}
                or not isinstance(entry["rule"], str)
                or not entry["rule"].strip()
                or not isinstance(entry["cell"], str)
                or not LIFTED_CELL_NAME.fullmatch(entry["cell"])
            ):
                raise ValueError(
                    f"lifted-cells entry {entry!r} on compile case {name} must be "
                    "{rule = <label>, cell = <alphanumeric cell name>}"
                )
            if (entry["rule"], entry["cell"]) in seen:
                raise ValueError(f"lifted-cells entry {entry!r} on compile case {name} is repeated")
            seen.add((entry["rule"], entry["cell"]))
        if not isinstance(reason, str) or not reason.strip():
            raise ValueError(f"lifted-cells on compile case {name} need a written lifted-cells-reason")


UNIQUE_ID = re.compile(r"[0-9a-f]{64}")


def validate_divergent_axioms(manifest: dict) -> None:
    """An accepted [[compile]] case lists the axioms, by UNIQUE'Unds'ID, whose KORE k-rust writes
    differently from the pinned frontend because the two state different things
    (divergent-axioms), and says why in divergent-axioms-reason. The semantic KORE comparison
    reads nothing else; it requires each listed axiom once on each side, different, and leaves
    both out."""
    keys = ("divergent-axioms", "divergent-axioms-reason")
    for section in ("kast", "execution", "proof", "rpc", "symbolic"):
        for case in manifest.get(section, []):
            for key in keys:
                if key in case:
                    raise ValueError(
                        f"{key} on {section} case {case.get('name')} is only read for compile"
                    )
    for case in manifest.get("compile", []):
        name = case.get("name")
        entries = case.get("divergent-axioms")
        reason = case.get("divergent-axioms-reason")
        if entries is None:
            if reason is not None:
                raise ValueError(
                    f"divergent-axioms-reason on compile case {name} has no divergent-axioms"
                )
            continue
        if case.get("expect", "accept") != "accept":
            raise ValueError(f"divergent-axioms on compile case {name} needs an accept case")
        if not isinstance(entries, list) or not entries:
            raise ValueError(f"divergent-axioms on compile case {name} must be a non-empty array")
        seen = set()
        for entry in entries:
            if not isinstance(entry, str) or not UNIQUE_ID.fullmatch(entry):
                raise ValueError(
                    f"divergent-axioms entry {entry!r} on compile case {name} must be an axiom's "
                    "UNIQUE'Unds'ID (64 lowercase hexadecimal digits)"
                )
            if entry in seen:
                raise ValueError(
                    f"divergent-axioms entry {entry!r} on compile case {name} is repeated"
                )
            seen.add(entry)
        if not isinstance(reason, str) or not reason.strip():
            raise ValueError(
                f"divergent-axioms on compile case {name} need a written divergent-axioms-reason"
            )


READING_NAME = re.compile(r"[a-z][a-z0-9]*(?:-[a-z0-9]+)*")
# A parameter of KCore's registry is named like a reading; it is never a catalogue id (t<digits>).
CATALOGUE_ID_PART = re.compile(r"(?:^|-)t[0-9]+(?:-|$)")


REGISTRY = ROOT / "kcore" / "open-points.toml"


def load_registry() -> dict:
    """KCore's open-point registry by parameter name (kcore/open-points.toml)."""
    with REGISTRY.open("rb") as source:
        return {entry["name"]: entry for entry in tomllib.load(source).get("parameter", [])}


def validate_open_points(manifest: dict) -> None:
    """The two per-program tables of an [[execution]] case (N53).

    execution.open-point lists each program at which krust stops at a step depending on an
    undecided parameter of KCore's registry, in either reading mode: the program, one of the
    case's programs; the parameter krust names (open(<parameter>), a name of the registry whose
    status is not "decided"); the reference's result there, a committed file (reference), and the
    reading of the parameter's catalogue entry it is (reading); and why (reason). The gate runs the
    reference and requires that file, runs krust and requires it to halt naming the parameter, and
    compares nothing else at that program.

    execution.decided-reading is the decided-readings table: each row names a program of the case,
    a decided parameter of the registry and the reading a default-mode run takes of it (its
    default, or one its policy picks), and why (reason). The gate requires the readings the
    default-mode run records at a listed program to be exactly its rows, requires a strict run of it
    to halt naming one of them, and compares its answer with the reference's as at any program.
    An optional reference-reading names the other reading the reference's answer is; the program
    then needs an oracle-exception holding the two answers."""
    for section in ("compile", "kast", "proof", "rpc", "symbolic"):
        for case in manifest.get(section, []):
            for table in ("open-point", "decided-reading"):
                if table in case:
                    raise ValueError(
                        f"{table} on {section} case {case.get('name')} is only read for execution"
                    )
    registry = None
    for case in manifest.get("execution", []):
        open_points = case.get("open-point")
        decided = case.get("decided-reading")
        if open_points is None and decided is None:
            continue
        if registry is None:
            registry = load_registry()
        name = case.get("name")
        programs = case.get("programs") or []
        exceptions = {entry.get("program") for entry in case.get("oracle-exception", [])}
        open_programs = set()
        if open_points is not None:
            if not isinstance(open_points, list) or not open_points:
                raise ValueError(f"open-point on execution case {name} must be a non-empty array")
            for entry in open_points:
                if set(entry) != {"program", "parameter", "reference", "reading", "reason"}:
                    raise ValueError(
                        f"open-point on execution case {name} needs exactly program, parameter, "
                        "reference, reading and reason"
                    )
                program = entry["program"]
                if program not in programs:
                    raise ValueError(
                        f"open-point {program} on execution case {name} is no program of it"
                    )
                if program in open_programs:
                    raise ValueError(
                        f"open-point {program} on execution case {name} is listed twice"
                    )
                if program in exceptions:
                    raise ValueError(
                        f"open-point {program} on execution case {name} is also an oracle-exception"
                    )
                open_programs.add(program)
                parameter = registry_parameter(registry, entry["parameter"], f"open-point {program} on execution case {name}")
                if parameter.get("status") == "decided":
                    raise ValueError(
                        f"open-point {program} on execution case {name} names the decided "
                        f"parameter {entry['parameter']}: a default-mode run takes its reading, so "
                        "the program belongs in the decided-reading table"
                    )
                if not isinstance(entry["reading"], str) or not READING_NAME.fullmatch(entry["reading"]):
                    raise ValueError(f"open-point {program} on execution case {name} needs a reading")
                for key in ("reference", "reason"):
                    if not isinstance(entry[key], str) or not entry[key].strip():
                        raise ValueError(f"open-point {program} on execution case {name} needs {key}")
        if decided is not None:
            if not isinstance(decided, list) or not decided:
                raise ValueError(
                    f"decided-reading on execution case {name} must be a non-empty array"
                )
            rows = set()
            for entry in decided:
                keys = set(entry)
                if not {"program", "parameter", "reading", "reason"} <= keys or not keys <= {
                    "program", "parameter", "reading", "reason", "reference-reading"
                }:
                    raise ValueError(
                        f"decided-reading on execution case {name} needs exactly program, "
                        "parameter, reading and reason, and optionally reference-reading"
                    )
                program = entry["program"]
                where = f"decided-reading {program} on execution case {name}"
                if program not in programs:
                    raise ValueError(f"{where} is no program of it")
                if program in open_programs:
                    raise ValueError(f"{where} is also an open-point")
                if (program, entry["parameter"]) in rows:
                    raise ValueError(f"{where} lists {entry['parameter']} twice")
                rows.add((program, entry["parameter"]))
                parameter = registry_parameter(registry, entry["parameter"], where)
                if parameter.get("status") != "decided":
                    raise ValueError(
                        f"{where} names the undecided parameter {entry['parameter']}: a run takes "
                        "no reading of it, so the program belongs in the open-point table"
                    )
                reading = entry["reading"]
                readings = (
                    [parameter["default"]] if "default" in parameter else parameter.get("picks", [])
                )
                if reading not in readings:
                    raise ValueError(
                        f"{where} names the reading {reading!r} of {entry['parameter']}, which a "
                        f"default-mode run does not take (kcore/open-points.toml: {readings})"
                    )
                if not isinstance(entry["reason"], str) or not entry["reason"].strip():
                    raise ValueError(f"{where} needs reason")
                if "reference-reading" in entry:
                    other = entry["reference-reading"]
                    if not isinstance(other, str) or not READING_NAME.fullmatch(other) or other == reading:
                        raise ValueError(
                            f"{where} needs a reference-reading other than its reading"
                        )
                    if program not in exceptions:
                        raise ValueError(
                            f"{where} names a reference-reading, so the program needs an "
                            "oracle-exception holding the two answers"
                        )
        if "reference-result-simplification-reason" in case and set(programs) <= open_programs:
            raise ValueError(
                f"reference-result-simplification-reason on execution case {name} applies to no "
                "compared program"
            )


def registry_parameter(registry: dict, parameter, where: str) -> dict:
    """The registry row of `parameter`, a name of KCore's registry (never a catalogue id)."""
    if (
        not isinstance(parameter, str)
        or not READING_NAME.fullmatch(parameter)
        or CATALOGUE_ID_PART.search(parameter)
        or parameter not in registry
    ):
        raise ValueError(
            f"{where} needs a parameter name of KCore's registry, not a catalogue id"
        )
    return registry[parameter]


def main() -> int:
    try:
        with MANIFEST.open("rb") as source:
            manifest = expand(tomllib.load(source))
        validate_requirements(manifest)
        validate_compile_outcomes(manifest)
        validate_kast_entries(manifest)
        validate_reference_kompile_options(manifest)
        validate_reference_result_simplification(manifest)
        validate_lifted_cells(manifest)
        validate_divergent_axioms(manifest)
        validate_open_points(manifest)
    except (OSError, tomllib.TOMLDecodeError, KeyError, ValueError) as error:
        print(f"error: invalid differential manifest: {error}", file=sys.stderr)
        return 2
    if sys.argv[1:] == ["--validate"]:
        return 0
    if sys.argv[1:]:
        print("usage: reference-manifest.py [--validate]", file=sys.stderr)
        return 2
    json.dump(manifest, sys.stdout, separators=(",", ":"))
    sys.stdout.write("\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
