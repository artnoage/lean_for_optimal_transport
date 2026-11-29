module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.PhysicalBallCone
public import EVIPaper.Found.G.SphereAnglePhysicalLocal
import Mathlib.Tactic

/-! codex. Exact arbitrary-diameter physical-cone to ordinary-base Gram transfer.
The physical cone retains its angular truncation at π. The base metric in the
conclusion is unchanged; only the proof's geodesic families are localized. -/

@[expose] public section

namespace EVIPaper.SphereAngle

open Sec5 Metric

variable {X : Type*} [MetricSpace X]

/-- Gram m-LAC of the physical cone at radius one implies Gram m-LAC of its
ordinary metric base, with no global diameter or completeness hypothesis. -/
theorem gramLAC_base_of_physicalCone {m : ℕ} {x : X}
    (hGram : GramLAC m (PhysicalCone.unitLift x)) : GramLAC m x := by
  let b : closedBall x (Real.pi / 4) := ⟨x, mem_closedBall_self (by positivity)⟩
  have hb := PhysicalCone.gramLAC_subtype_unitLift b hGram
  have hc : GramLAC m ((PhysicalCone.metricConeClosedBall x).scale 1 b) := by
    simpa only [PhysicalCone.metricConeClosedBall_scale, PhysicalCone.scale_one] using hb
  exact gramLAC_of_closedBall (by positivity)
    (gramLAC_base_of_cone (PhysicalCone.metricConeClosedBall x) hc)

/-- The corresponding three-direction local angle condition in the untruncated base. -/
theorem lac_base_of_gram_physicalCone {x : X}
    (hGram : GramLAC 3 (PhysicalCone.unitLift x)) : LAC x :=
  (gramLAC_base_of_physicalCone hGram).lac

end EVIPaper.SphereAngle
