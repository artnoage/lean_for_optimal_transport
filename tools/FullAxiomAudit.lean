/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper
import Lean

/-! Author: codex. Check every imported declaration defined in an EVIPaper module,
including private and compiler-generated declarations, using Lean's axiom collector.
Run from the project root with `lake env lean tools/FullAxiomAudit.lean`. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut declarations := 0
  let mut theorems := 0
  let mut used : NameSet := {}
  for (name, info) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    unless (`EVIPaper).isPrefixOf env.header.moduleNames[index.toNat]! do continue
    declarations := declarations + 1
    if info matches .thmInfo _ then theorems := theorems + 1
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on an unexpected axiom {dependency}"
      used := used.insert dependency
  if declarations == 0 then throwError "found no declarations from EVIPaper modules"
  logInfo m!"Checked {declarations} project declarations, including {theorems} theorems. Axioms used: {used.toList}"
