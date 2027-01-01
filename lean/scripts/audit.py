#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Check the comparison list, the paper map and Lean's axiom reports."""

import argparse
import csv
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
BANNED = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|extern|implemented_by|csimp|"
    r"debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b|\bdecide\s+\+native\b"
)
REPORT = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])[ \t]*$", re.M)
NAME = re.compile(r"Landau(?:\.[A-Za-z_][A-Za-z0-9_']*)+")


def check(condition, message):
    if not condition:
        raise ValueError(message)


def inventory():
    config = json.loads((ROOT / "comparator.json").read_text())
    with (ROOT / "CLAIM_MAP.tsv").open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    names = {row["lean_declaration"] for row in rows}
    compared = {row["lean_declaration"] for row in rows if row["comparator"] == "yes"}
    targets = config["theorem_names"]
    check(all(NAME.fullmatch(name) for name in names), "Invalid declaration name")
    check(compared and compared == set(targets) and len(targets) == len(compared),
          "Claim map and comparison disagree")
    check(set(config["permitted_axioms"]) == AXIOMS, "Unexpected axiom list")
    return sorted(names), targets


def scan(targets):
    for path in ROOT.rglob("*.lean"):
        if ".lake" in path.relative_to(ROOT).parts:
            continue
        source = path.read_text()
        if path == ROOT / "RegistryChallenge.lean":
            source, count = re.subn(r"^  sorry$", "", source, flags=re.M)
            check(count == len(targets), "Unexpected number of open comparison statements")
        match = BANNED.search(source)
        check(not match, f"Forbidden construct in {path.name}: {match}")
    checks = (ROOT / "PrintAxioms.lean").read_text().splitlines()
    expected = [f"#print axioms {name}" for name in targets]
    check([line for line in checks if line.startswith("#print")] == expected,
          "Axiom probe does not match the comparison list")


def parse(output, names):
    reports = REPORT.findall(output)
    check(len(reports) == len(names) and {name for name, _ in reports} == set(names),
          "Missing, duplicated or unexpected axiom report")
    for name, raw in reports:
        extra = {word.strip() for word in raw.split(",") if word.strip()} - AXIOMS
        check(not extra, f"Additional axioms for {name}: {sorted(extra)}")
    return dict(reports)


def run_probe(args, source, names):
    result = subprocess.run(["lake", "env", "lean", *args], cwd=ROOT, input=source,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="")
    result.check_returncode()
    return parse(result.stdout, names)


def audit(names, targets):
    run_probe(["PrintAxioms.lean"], None, targets)
    query = "import Landau\n" + "".join(f"#print axioms {name}\n" for name in names)
    run_probe(["--stdin"], query, names)
    print(f"PASS All {len(names)} mapped declarations use only permitted axioms.")


def self_test():
    parse("'t' depends on axioms: [propext,\n Classical.choice, Quot.sound]", ["t"])
    for bad in ["", "'t' depends on axioms: [sorryAx]",
                "'u' does not depend on any axioms", "'t' depends on axioms: [other]"]:
        try:
            parse(bad, ["t"])
        except ValueError:
            continue
        raise ValueError("Bad axiom report accepted")
    check(BANNED.search("by native_decide"), "Failed source scan control")
    print("PASS Report parser and source scan controls.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    parser.add_argument("--scan", action="store_true")
    args = parser.parse_args()
    if args.test:
        self_test()
        return
    names, targets = inventory()
    scan(targets)
    print(f"PASS Source scan and map of {len(targets)} comparison targets.")
    if not args.scan:
        audit(names, targets)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"FAIL {error}")
