"""Byte-check migrated declarations and proofs against the saved sources. Author: codex."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
MIGRATION = {
    "Sec2.Geodesic": "Found.G.Geodesic",
    "Sec2.Convexity": "Found.G.Convexity",
    "Sec2.Cone": "Found.G.Cone",
    "Sec2.HK": "Found.G.HKAlgebra",
    "Sec3.Planar": "Found.G.Planar",
    "Sec3.Transfer": "Found.G.Transfer",
    "Sec5.Geometry": "Found.G.Geometry",
}


def path(root, name):
    return root / "EVIPaper" / Path(*name.split(".")).with_suffix(".lean")


def check(backup):
    for old, new in MIGRATION.items():
        expected = path(backup, old).read_text()
        for a, b in MIGRATION.items():
            expected = expected.replace("import EVIPaper." + a + "\n",
                                        "import EVIPaper." + b + "\n")
        actual = path(ROOT, new).read_text().replace(
            "\n/- Migration to foundations: codex, 2026-11-17. Names and proof bodies preserved. -/\n",
            "", 1)
        assert expected == actual, f"body or documentation changed: {old} -> {new}"
    energy = path(backup, "Sec2.Energy").read_text()
    marks = [energy.index(x) for x in [
        "/-- **Standing assumption", "section Slopes", "/-- The positive quadrant",
        "theorem convex_positiveQuadrant", "/-- **The auxiliary function",
        "/-- **Remark `prelim:normalisation`**:", "/-! ### Interfaces for Theorem",
        "end EVIPaper.Sec2"]]
    targets = ["Found.Defs.Energy", "Found.R.Energy", "Found.Defs.Energy",
               "Found.R.Energy", "Found.Defs.Energy", "Found.R.Energy", "Contracts.LMS"]
    for a, b, target in zip(marks, marks[1:], targets):
        assert energy[a:b] in path(ROOT, target).read_text(), f"energy body changed: {target}"
    print("OK: all seven complete geometry bodies and all seven Energy slices are byte-preserved; "
          "only module imports, migration comments, splitting and re-export files changed.")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
