"""Recheck each archived proof and its transitive axioms. Author: codex."""

import argparse
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


ARCHIVE = Path(__file__).resolve().parent
GROUPS = ("sources", "geometry", "measures", "applications")
GATE = """import MODULE
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `MODULE | throwError "proof module missing"
  let localNames := env.header.moduleData[idx.toNat]!.constNames
  let hasLocalProof := localNames.any fun n => (env.find? n) matches some (.thmInfo _)
  let names := if hasLocalProof then localNames else (#[REPLAY_NAMES] : Array Name)
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems := 0
  let mut used : NameSet := {}
  for n in names do
    let some info := env.find? n | throwError "audited declaration {n} missing"
    if info matches .thmInfo _ then theorems := theorems + 1
    for a in ← collectAxioms n do
      unless allowed.contains a do throwError "{n} depends on unexpected axiom {a}"
      used := used.insert a
  if theorems == 0 then throwError "no theorem found"
  logInfo m!"Checked MODULE: {names.size} declarations, {theorems} theorems. Axioms: {used.toList}"
"""


def run_lean(source, env, output, olean=None):
    args = ["lean", "-DwarningAsError=true", "--root", str(source.parent)]
    if olean is not None:
        args.extend(["-o", str(olean)])
    subprocess.run([*args, str(source)], env=env, stdout=output,
                   stderr=subprocess.STDOUT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--logs", type=Path, required=True)
    options = parser.parse_args()
    if options.jobs < 1:
        parser.error("--jobs must be positive")
    if not os.environ.get("LEAN_PATH") or not Path("EVIPaper.lean").is_file():
        parser.error("run from the project root using lake env")
    options.logs.mkdir(parents=True, exist_ok=True)
    sources = sorted(p for group in GROUPS for p in (ARCHIVE / group).glob("*.lean"))
    with tempfile.TemporaryDirectory(prefix="evi-lean-audits-") as temporary:
        cache = Path(temporary)
        env = dict(os.environ, LEAN_PATH=str(cache) + os.pathsep + os.environ["LEAN_PATH"])
        with (options.logs / "AngularCutoffChecks.log").open("w") as output:
            run_lean(Path("tools/AngularCutoffChecks.lean").resolve(), env, output,
                     cache / "AngularCutoffChecks.olean")

        def check(source):
            relative = source.relative_to(ARCHIVE)
            work = cache / relative.with_suffix("")
            work.mkdir(parents=True)
            local_env = dict(env, LEAN_PATH=str(work) + os.pathsep + env["LEAN_PATH"])
            log = options.logs / relative.with_suffix(".log")
            log.parent.mkdir(exist_ok=True)
            with log.open("w") as output:
                try:
                    run_lean(source, local_env, output, work / (source.stem + ".olean"))
                    gate = work / "Verify.lean"
                    # A replay file can import promoted proofs and explicitly name each one.
                    names = re.findall(r"^#print axioms ([\w']+(?:\.[\w']+)+)$",
                                       source.read_text(), flags=re.MULTILINE)
                    quoted = ", ".join("`" + name for name in names)
                    gate.write_text(GATE.replace("MODULE", source.stem).replace("REPLAY_NAMES", quoted))
                    run_lean(gate, local_env, output)
                except subprocess.CalledProcessError:
                    print(f"FAILED {relative}   {log}", flush=True)
                    return False
            print(f"passed {relative}", flush=True)
            return True

        with ThreadPoolExecutor(max_workers=options.jobs) as pool:
            results = list(pool.map(check, sources))
    print(f"{sum(results)} of {len(sources)} standalone files passed.")
    return 0 if sources and all(results) else 1


if __name__ == "__main__":
    sys.exit(main())
