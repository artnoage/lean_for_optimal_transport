#!/usr/bin/env python3
"""Validate the seven intended failures in `lake env lean tools/Sanity.lean`.

Require exactly one diagnostic per false declaration, with the expected error
class and proof term. Syntax errors, unknown identifiers, extra errors and
warnings cannot stand in for a rejected false inequality.
"""
import pathlib
import re
import sys


EXPECTED = [
    ("bogus_no_envelope", "Type mismatch", ("prelim_eq_MSerror ", "moreauYosida")),
    (None, "linarith failed to find a contradiction", ("this : 0 ≤ E.K", "⊢ False")),
    ("bogus_young", "Type mismatch", ("young_shift hν hN", "(1 + N)")),
    ("bogus_G", "Type mismatch", ("EVIPaper.Sec7.shk_eq_G hx hxy hy", "≤ -(y - x)", "≤ -2 * (y - x)")),
    (None, "Type mismatch", ("\n  sl_zero\n", "SL (fun x => 0) (fun x => 1) id")),
    ("bogus_cut", "Type mismatch", ("cut_factor_le hp ha0 ha", "1 + 2 * (2 ^ p - 1) * a")),
    ("bogus_caseA", "Type mismatch", ("sub_resolvent_caseA ha hε hI h", "a < 16 * ε", "a < 4 * ε")),
]
DIAGNOSTIC = re.compile(r"^(.+\.lean):(\d+):(\d+): (error|warning|info|information): ([^\n]*)", re.M)


def validate(source: str, log: str) -> list[str]:
    lines = source.splitlines()
    part_b = next(i for i, line in enumerate(lines, 1) if line.startswith("/-! ## PART B"))
    decls = [(i, re.match(r"(?:example|theorem)(?:\s+(\w+))?", line).group(1)
              if line.startswith("theorem ") else None)
             for i, line in enumerate(lines, 1)
             if i > part_b and re.match(r"(example|theorem)\b", line)]
    failures = []
    if [name for _, name in decls] != [name for name, _, _ in EXPECTED]:
        return ["the seven Part B declarations differ from the checked inventory"]
    matches = list(DIAGNOSTIC.finditer(log))
    if len(matches) != len(EXPECTED):
        failures.append(f"expected 7 diagnostics, found {len(matches)}")
    if re.search(r"^(?:error:|PANIC|uncaught exception)", log, re.M):
        failures.append("compiler reported a failure outside a declaration diagnostic")
    bounds = [i for i, _ in decls] + [len(lines) + 1]
    grouped = [[] for _ in EXPECTED]
    for k, match in enumerate(matches):
        path, line, _, severity, header = match.groups()
        line = int(line)
        body = log[match.end():matches[k + 1].start() if k + 1 < len(matches) else len(log)]
        if pathlib.Path(path).name != "Sanity.lean" or line < part_b:
            failures.append(f"unexpected diagnostic outside Part B: {path}:{line}")
            continue
        indices = [i for i, (a, b) in enumerate(zip(bounds, bounds[1:])) if a <= line < b]
        if not indices:
            failures.append(f"diagnostic outside the expected declarations: {path}:{line}")
            continue
        grouped[indices[0]].append((severity, header, body))
    for i, ((name, header, needles), diagnostics) in enumerate(zip(EXPECTED, grouped), 1):
        label = name or f"anonymous example {i}"
        if len(diagnostics) != 1:
            failures.append(f"{label}: expected exactly one diagnostic, found {len(diagnostics)}")
            continue
        severity, actual, body = diagnostics[0]
        if severity != "error" or actual != header or any(needle not in body for needle in needles):
            failures.append(f"{label}: diagnostic does not match the intended rejection")
        if header == "Type mismatch" and not all(s in body for s in ("\nhas type\n", "\nbut is expected to have type\n")):
            failures.append(f"{label}: missing actual/expected type comparison")
    return failures


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    log = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else root / "logs" / "hk_sanity.txt"
    failures = validate((root / "tools" / "Sanity.lean").read_text(encoding="utf-8"),
                        log.read_text(encoding="utf-8"))
    for failure in failures:
        print(f"FAILED: {failure}")
    if not failures:
        print("OK: Part A elaborates; exactly 7 intended rejections (6 type mismatches, 1 linarith failure)")
    return int(bool(failures))


if __name__ == "__main__":
    sys.exit(main())
