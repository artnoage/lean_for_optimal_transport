#!/usr/bin/env python3
"""Check the canonical declaration names and dependencies in a Lean axiom audit.

Run as python3 tools/check_axioms.py logs/hk_axioms.txt.
Exact report-name verification and regression coverage by codex.
"""
from collections import Counter
from pathlib import Path
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(
    r"^'(?P<name>[^\r\n]+)' (?:depends on axioms: \[(?P<axioms>[^\]]*)\]"
    r"|does not depend on any axioms)\.?[ \t]*$", re.MULTILINE
)
DIAGNOSTIC = re.compile(r"\berror\b|\bwarning\b|sorryAx")


def check_log(commands, text):
    expected = Counter(commands)
    reported = Counter()
    used = set()
    with_axioms = 0
    failures = []
    for match in REPORT.finditer(text):
        name = match["name"]
        reported[name] += 1
        if match["axioms"] is not None:
            with_axioms += 1
            axioms = {item.strip() for item in match["axioms"].split(",") if item.strip()}
            used.update(axioms)
            if extra := axioms - ALLOWED:
                failures.append(f"{name} depends on {', '.join(sorted(extra))}")
    if not expected:
        failures.append("no declarations requested")
    for name, count in expected.items():
        if count > 1:
            failures.append(f"{name} requested {count} times")
    for name, count in (expected - reported).items():
        failures.append(f"{count} missing report(s) for {name}")
    for name, count in (reported - expected).items():
        failures.append(f"{count} unexpected report(s) for {name}")
    failures.extend(line for line in text.splitlines() if DIAGNOSTIC.search(line))
    total = reported.total()
    summary = [
        f"axiom audit: {len(commands)} commands, {total} reports for {len(reported)} distinct "
        f"declarations ({with_axioms} with axioms, {total - with_axioms} without)",
        "axioms used: " + ", ".join(sorted(used)),
    ]
    return summary, failures


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    log = Path(sys.argv[1]) if len(sys.argv) > 1 else root / "logs" / "hk_axioms.txt"
    audit = (root / "tools" / "AxiomAudit.lean").read_text(encoding="utf-8")
    commands = re.findall(r"^[ \t]*#print[ \t]+axioms[ \t]+(\S+)", audit, re.MULTILINE)
    summary, failures = check_log(commands, log.read_text(encoding="utf-8"))
    for line in summary:
        print(line)
    for failure in failures:
        print("FAILED: " + failure)
    if failures:
        return 1
    print("OK: every requested declaration is reported once and uses only allowed axioms")
    return 0


if __name__ == "__main__":
    sys.exit(main())
