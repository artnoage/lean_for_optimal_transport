#!/usr/bin/env python3
"""Regression tests for the negative-test log checker, using a fresh Lean log."""
import pathlib
import sys

from check_sanity import DIAGNOSTIC, EXPECTED, validate


def main() -> None:
    root = pathlib.Path(__file__).resolve().parent.parent
    path = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else root / "logs/hk_sanity.txt"
    source = (root / "tools/Sanity.lean").read_text(encoding="utf-8")
    log = path.read_text(encoding="utf-8")
    assert not validate(source, log), "the fresh baseline must pass"
    matches = list(DIAGNOSTIC.finditer(log))
    count = 0
    for i, match in enumerate(matches):
        end = matches[i + 1].start() if i + 1 < len(matches) else len(log)
        prefix, block, suffix = log[:match.start()], log[match.start():end], log[end:]
        for title in ("unexpected token 'broken'", "Unknown identifier `broken`"):
            bad = log[:match.start(5)] + title + log[match.end(5):]
            assert validate(source, bad), f"accepted {title} at test {i + 1}"
            count += 1
        for title, bad in (
            ("duplicate", prefix + block + block + suffix),
            ("missing", prefix + suffix),
            ("unrelated proof term", prefix + block.replace(EXPECTED[i][2][0], "unrelated") + suffix),
        ):
            assert validate(source, bad), f"accepted {title} at test {i + 1}"
            count += 1
    for extra in ("tools/Sanity.lean:1:1: error: unexpected token\n",
                  "tools/Sanity.lean:1:1: warning: declaration uses 'sorry'\n",
                  "error: compiler terminated\n"):
        assert validate(source, extra + log), "accepted an extra compiler diagnostic"
        count += 1
    print(f"OK: fresh baseline accepted; {count} malformed or unintended diagnostic logs rejected")


if __name__ == "__main__":
    main()
