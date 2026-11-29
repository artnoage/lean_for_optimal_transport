/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! codex. Regression checks for the slope choice in §132.2 and normalization
when all the target mass is selected in §132.1. -/

namespace Codex.PlanGrowthChecks

open EVIPaper EVIPaper.Sec2

/-- A permitted strict lower slope and the exact slope give different constants. -/
theorem lower_slope_counterexample :
    IsEnergyDensity (fun c : ℝ ↦ c) ∧ slopeZero (fun c : ℝ ↦ c) = (1 : EReal) ∧
    (0 : EReal) < slopeZero (fun c : ℝ ↦ c) ∧
    (0 : ℝ) ≠ (slopeZero (fun c : ℝ ↦ c)).toReal ∧
    (1 + 2 * (1 : ℝ) * 0)⁻¹ = 1 ∧ (1 + 2 * (1 : ℝ) * 1)⁻¹ = 1 / 3 := by
  have hE : IsEnergyDensity (fun c : ℝ ↦ c) :=
    ⟨convexOn_id (convex_Ici _), rfl, continuous_id.continuousWithinAt⟩
  have hs : slopeZero (fun c : ℝ ↦ c) = (1 : EReal) := by
    apply le_antisymm
    · simpa using slopeZero_le_quotient (fun c : ℝ ↦ c) one_pos
    · exact coe_le_slopeZero_iff.mpr (fun c _ ↦ by simp)
  refine ⟨hE, hs, ?_⟩
  rw [hs]
  norm_num

/-- Selecting the entire target preserves positive mass at every positive factor. -/
theorem full_target_mass {t : ℝ} (ht : 0 < t) :
    1 - (1 - t ^ 2) * 1 = t ^ 2 ∧ 0 < 1 - (1 - t ^ 2) * 1 := by
  constructor
  · ring
  · nlinarith only [sq_pos_of_pos ht]

#print axioms lower_slope_counterexample
#print axioms full_target_mass
#check AdmissiblePlan.targetRadius_competitor
#check Sec6.hk_growth_optimal_plan
#check Sec6.hk_growth_monge_step
#check Sec6.hk_growth_zero_source
#check SHKMeasure.targetRadius_normalization

end Codex.PlanGrowthChecks
