module

public import CurvatureSign.Transport.PotentialInteractionData

/-!
# All-step common-base comparison for potential and interaction energy

Integrating the synchronized product chords contributes twice the
endpoint cost to the interaction integral. Its coefficient one half
in the energy gives the modulus equal to the sum of the two moduli.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set MeasureTheory TopologicalSpace GradientFlows EVIPaper EVIPaper.Sec2 EVIPaper.Sec5

variable {Y : Type*} [MetricSpace Y] [GeodesicSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SeparableSpace Y]
variable {V : Y → EReal} {K : WithLp 2 (Y × Y) → EReal} {lamV lamK : ℝ}

namespace PotentialInteractionHypotheses

variable (H : PotentialInteractionHypotheses V K lamV lamK) (C : CAT0On (univ : Set Y))
include H

/-- All common-base interpolations between finite-energy laws satisfy the
endpoint convexity inequality for the full energy with modulus λV + λK. -/
theorem energy_atTime {a μ₀ μ₁ : Wasserstein Y 2} (P : CommonBasePlan a μ₀ μ₁)
    (h₀ : μ₀ ∈ dom (potentialInteractionEnergy V K)) (h₁ : μ₁ ∈ dom (potentialInteractionEnergy V K))
    (t : unitInterval) : potentialInteractionEnergy V K (P.atTime C t) ≤
      (((1-(t:ℝ))*(potentialInteractionEnergy V K μ₀).toReal+
        (t:ℝ)*(potentialInteractionEnergy V K μ₁).toReal-
        (lamV+lamK)/2*(t:ℝ)*(1-(t:ℝ))*P.modelCost : ℝ) : EReal) := by
  obtain ⟨o,c,_,bV,bK⟩ := H.minorants
  have F₀ := H.finite_components h₀
  have F₁ := H.finite_components h₁
  have mK := H.interaction_lsc_prod.measurable
  have B := P.potential_atTime C H.potential_lsc.measurable H.potential_convex o c bV F₀.1 F₁.1 t
  have D := P.interaction_atTime C mK H.interaction_convex o c bK F₀.2 F₁.2 t
  have half : (0:EReal) ≤ ((1/2:ℝ) : EReal) := EReal.coe_nonneg.mpr (by norm_num)
  apply (add_le_add B (mul_le_mul_of_nonneg_left D half)).trans_eq
  rw [← EReal.coe_mul,← EReal.coe_add,H.total_toReal h₀,H.total_toReal h₁]
  exact congrArg ((↑) : ℝ → EReal) (by ring)

variable [CompleteSpace Y]

include C in
/-- The AGS all-step comparison in the extended manuscript proposition.
Each triple has one joining curve for every h > 0 with 1 + (λV + λK) h > 0. -/
theorem all_base_comparison :
    HasConvexMMFunctionalAllBases (potentialInteractionEnergy V K) (lamV+lamK) := by
  apply hasConvexMMFunctionalAllBases_of_commonBase_energy C H.neverBot
  intro a _ μ₀ h₀ μ₁ h₁
  obtain ⟨P⟩ := exists_commonBasePlan a μ₀ μ₁
  exact ⟨P,H.energy_atTime C P h₀ h₁⟩

end PotentialInteractionHypotheses

end CurvatureSign.Transport

