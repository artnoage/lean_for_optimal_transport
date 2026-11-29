#!/usr/bin/env python3
"""Check dependency layers, cycles, root coverage and trust tokens.

Foundation extension: codex, 2026-11-17. See BLUEPRINT.md for the exact matrix.
The parser preserves source line numbers and ignores nested comments and strings.
Usage: uv run --no-project python tools/check_layers.py [project_root]
"""
import pathlib
import re
import sys

FORBIDDEN = ("sorry", "admit", "axiom", "native_decide", "unsafe")
IMPORT_RE = re.compile(
    r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z_][\w.'«»]*)\s*$"
)
IMPORT_WORD_RE = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\b")
SEC_RE = re.compile(r"^Sec(\d+)$")
FORBIDDEN_RE = re.compile(r"(?<![\w.'])(" + "|".join(FORBIDDEN) + r")(?![\w'])")


def strip_comments_and_strings(text: str) -> str:
    """Remove nested /- -/ comments, -- line comments and "..." string literals,
    keeping line breaks so that line numbers survive."""
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        two = text[i:i + 2]
        if depth > 0:
            if two == "/-":
                depth += 1
                i += 2
            elif two == "-/":
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if two == "/-":
            depth = 1
            i += 2
        elif two == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i] == '"':
            i += 1
            while i < n and text[i] != '"':
                if text[i] == "\\":
                    i += 1
                if i < n and text[i] == "\n":
                    out.append("\n")
                i += 1
            i += 1
            out.append('""')
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def imports_of(code: str):
    """Yield (line_number, module_name or None) for every import line."""
    for lineno, line in enumerate(code.split("\n"), 1):
        if IMPORT_WORD_RE.match(line):
            m = IMPORT_RE.match(line)
            yield lineno, (m.group(1) if m else None), line.strip()


FOUNDATIONS = {"Defs", "G", "M", "T", "E", "S", "R", "C"}


def layer(module):
    """Return the checked architectural layer; codex, checkpoint 2."""
    parts = module.split(".")
    if len(parts) < 3 or parts[0] != "EVIPaper":
        return None
    if SEC_RE.fullmatch(parts[1]):
        return ("Sec", int(parts[1][3:]))
    if parts[1] == "Found" and len(parts) >= 4 and parts[2] in FOUNDATIONS:
        return ("Found", parts[2])
    if parts[1] == "Contracts":
        return ("Contracts", 0)
    if parts[1] == "Inst" and len(parts) >= 4 and SEC_RE.fullmatch(parts[2]):
        return ("Inst", int(parts[2][3:]))
    return None


def allowed(source, target):
    if source[0] == "Found":
        return target[0] == "Found" and (source[1] != "Defs" or target[1] == "Defs")
    if source[0] == "Contracts":
        return target[0] in {"Found", "Contracts"}
    if source[0] == "Sec":
        return target[0] in {"Found", "Contracts"} or (
            target[0] == "Sec" and target[1] <= source[1])
    if source[0] == "Inst":
        return target[0] == "Found" or (
            target[0] == "Sec" and target[1] <= source[1]) or (
            target[0] == "Inst" and target[1] < source[1])
    return False


def check(root):
    src = root / "EVIPaper"
    files = sorted(src.rglob("*.lean"))
    modules = {".".join(p.relative_to(root).with_suffix("").parts): p for p in files}
    errors, report, edges = [], [], {}
    if not files:
        errors.append(f"no Lean files found under {src}")
    rootfile = root / "EVIPaper.lean"
    if not rootfile.exists():
        errors.append("EVIPaper.lean: root file missing")
    root_imports = set()
    for mod, path in list(modules.items()) + ([("EVIPaper", rootfile)] if rootfile.exists() else []):
        rel = path.relative_to(root)
        own_layer = layer(mod)
        is_root = mod == "EVIPaper"
        if not is_root and own_layer is None:
            errors.append(f"{rel}: unknown layer")
        code = strip_comments_and_strings(path.read_text(encoding="utf-8"))
        edges[mod] = []
        for lineno, imp, line in imports_of(code):
            prefix = f"{rel}:{lineno}: "
            if imp is None:
                errors.append(prefix + f"cannot parse import line: {line!r}")
                continue
            if not is_root and (imp == "Mathlib" or imp.startswith("Mathlib.")):
                continue
            if imp not in modules:
                errors.append(prefix + f"forbidden or missing module `{imp}`")
                continue
            target = layer(imp)
            edges[mod].append(imp)
            if is_root:
                root_imports.add(imp)
            elif own_layer is not None and (target is None or not allowed(own_layer, target)):
                errors.append(prefix + f"layer violation: {mod} imports `{imp}`")
        for lineno, line in enumerate(code.split("\n"), 1):
            for hit in FORBIDDEN_RE.finditer(line):
                errors.append(f"{rel}:{lineno}: forbidden word `{hit.group(1)}`")
        if not is_root:
            report.append(f"  {mod} <- " + (", ".join(edges[mod]) or "(Mathlib only)"))
    for mod in sorted(modules.keys() - root_imports):
        errors.append(f"EVIPaper.lean: module `{mod}` is not imported by the root file")
    active, done = [], set()

    def visit(node):
        if node in active:
            errors.append("import cycle: " + " -> ".join(active[active.index(node):] + [node]))
            return
        if node in done:
            return
        active.append(node)
        for dep in edges.get(node, []):
            visit(dep)
        active.pop()
        done.add(node)

    for mod in modules:
        visit(mod)
    return files, report, errors


def main() -> int:
    root = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parent.parent
    files, report, errors = check(root)
    print(f"layer check: {len(files)} modules; author of foundation extension: codex")
    for line in report:
        print(line)
    if errors:
        print(f"FAILED: {len(errors)} problem(s)")
        for error in errors:
            print("  " + error)
        return 1
    print("OK: foundation/contract/section/assembly layers, acyclic imports, root coverage; "
          "no sorry / admit / axiom / native_decide / unsafe")
    return 0


if __name__ == "__main__":
    sys.exit(main())
