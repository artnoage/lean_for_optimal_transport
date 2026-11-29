"""Compare the complete public declaration manifest. Author: codex.

Only the known module-path component in generated hygienic binder names is
normalized. Types, explicit hypotheses, binder modes, universes and documentation
otherwise must match exactly. Newly added declarations are reported separately.
"""
import json
from pathlib import Path
import sys

MIGRATION = {
    "Found.G.Geodesic": "Sec2.Geodesic",
    "Found.G.Convexity": "Sec2.Convexity",
    "Found.G.Cone": "Sec2.Cone",
    "Found.G.HKAlgebra": "Sec2.HK",
    "Found.G.Planar": "Sec3.Planar",
    "Found.G.Transfer": "Sec3.Transfer",
    "Found.G.Geometry": "Sec5.Geometry",
    "Found.Defs.Energy": "Sec2.Energy",
    "Found.R.Energy": "Sec2.Energy",
    "Contracts.LMS": "Sec2.Energy",
    # codex, 4cf. The original modules re-export these unchanged proof sources.
    "Sec2.MeasureGeometry": "Inst.Sec2.HKMeasure",
    "Sec5.CompactMeasureGeometry": "Inst.Sec5.CompactBallCover",
    "Sec5.CompactMeasureRegularity": "Inst.Sec5.NoUphill",
    # codex, 4cg. The compact minimiser import still re-exports the original proofs.
    "Sec5.CompactMeasureMinimisers": "Inst.Sec5.CompactMinimisers",
    # codex, 4cw. The two anonymous instance binders of normalizedBlock moved with its definition.
    "Found.M.NormalizedBlock": "Inst.Sec4.ReactionEnergy",
}


def read(path):
    rows = json.loads(Path(path).read_text())
    result = {}
    for row in rows:
        assert row["name"] not in result, "duplicate declaration"
        for new, old in MIGRATION.items():
            row["type"] = row["type"].replace(
                ".«_@».EVIPaper." + new + " ", ".«_@».EVIPaper." + old + " ")
        result[row["name"]] = row
    return result


def main():
    before, after = map(read, sys.argv[1:3])
    changed = [name for name in before if before[name] != after.get(name)]
    print(f"Existing declarations: {len(before)}; changed/missing: {len(changed)}; "
          f"new: {len(after.keys() - before.keys())}")
    for name in changed:
        print(name, [k for k in before[name]
                     if name not in after or before[name][k] != after[name][k]])
    return bool(changed)


if __name__ == "__main__":
    sys.exit(main())
