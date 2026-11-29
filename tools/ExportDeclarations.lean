/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper
import Lean

/-! Author: codex. Export exact public types and documentation for migration auditing.
Run `lake env lean tools/ExportDeclarations.lean` and save the single JSON line.
Expression representation preserves binder names, implicitness, universes and hypotheses.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut rows : Array Json := #[]
  for (name, info) in env.constants.toList do
    -- The original source-paper declarations retain the namespaces of their audit files.
    let fromProject := (env.getModuleIdxFor? name).any fun idx =>
      (`EVIPaper).isPrefixOf env.header.moduleNames[idx.toNat]!
    if (`EVIPaper).isPrefixOf name || (fromProject && !isPrivateName name && !name.isInternal) then
      let doc ← findDocString? env name
      let kind := match info with
        | .axiomInfo _ => "axiom"
        | .defnInfo _ => "definition"
        | .thmInfo _ => "theorem"
        | .opaqueInfo _ => "opaque"
        | .quotInfo _ => "quotient"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor"
      rows := rows.push (Json.mkObj [
        ("name", toJson name.toString),
        ("kind", toJson kind),
        ("universes", toJson (info.levelParams.map Name.toString)),
        ("type", toJson (reprStr info.type)),
        ("doc", toJson doc)])
  liftIO <| IO.println (Json.arr rows).compress
