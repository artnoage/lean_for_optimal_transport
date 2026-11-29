/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper
import Mathlib.Tactic

/-! Author: codex. Independent check of the concrete statements in Appendix A
of the 2026-11-18 revision. The examples specify the scopes of the interfaces
and of the claims about existence of optimal plans and geodesics. -/

open MeasureTheory Set
open scoped NNReal
open EVIPaper

namespace AppendixScope

/-- A mass identically equal to one cannot satisfy the cone's mass-zero axiom. -/
theorem unit_mass_cannot_be_hkSpace {Y : Type*} [MetricSpace Y] (H : Sec2.HKSpace Y) :
    ¬ ∀ y : Y, H.mass y = 1 := by
  intro h
  exact zero_ne_one (H.mass_zero.symm.trans (h H.zero))

/-- The optimality predicate on cone plans has concrete witnesses on every ray. -/
theorem radial_plan_attains {X : Type*} [MeasurableSpace X] [MetricSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    (μ : HKMeasure X) (r s : ℝ≥0) :
    ∃ α : FiniteMeasure (PhysicalCone X × PhysicalCone X),
      AdmissiblePlan (μ.scaleRadius r) (μ.scaleRadius s) α ∧
      conePlanCost α = hkCostInf (μ.scaleRadius r) (μ.scaleRadius s) := by
  have h := diagonalPlan_admissible μ
  have hopt := (diagonalPlan_cost μ).trans (hkCostInf_self μ).symm
  exact ⟨_, h.scaleRadii r s, h.cost_scaleRadii_of_optimal hopt r s⟩

/-- Measures on one ray admit a geodesic, including a zero endpoint. The radius
interpolates affinely and the measures scale by its square. -/
theorem radial_geodesic {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X] (μ : HKMeasure X) (r s : ℝ≥0) :
    ∃ γ : ℝ → HKMeasure X, Sec2.IsGeodesicBetween γ (μ.scaleRadius r) (μ.scaleRadius s) := by
  let rad (t : ℝ) := (1 - t) * (r : ℝ) + t * (s : ℝ)
  let γ (t : ℝ) := μ.scaleRadius (rad t).toNNReal
  have h₀ : γ 0 = μ.scaleRadius r := by simp [γ, rad]
  have h₁ : γ 1 = μ.scaleRadius s := by simp [γ, rad]
  refine ⟨γ, ⟨⟨?_⟩, h₀, h₁⟩⟩
  intro u hu v hv
  have hr {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ rad t :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) r.2) (mul_nonneg ht.1 s.2)
  have he : rad u - rad v = (v - u) * ((r : ℝ) - s) := by dsimp [rad]; ring
  rw [h₀, h₁]
  simp only [γ, HKMeasure.dist_eq_hkDistance, hkDistance_scaleRadius_same,
    Real.coe_toNNReal _ (hr hu), Real.coe_toNNReal _ (hr hv), he, abs_mul, mul_assoc]

end AppendixScope

#check EVIPaper.PhysicalCone.costSq
#print axioms EVIPaper.PhysicalCone.costSq
#check EVIPaper.AdmissiblePlan
#print axioms EVIPaper.AdmissiblePlan
#check EVIPaper.conePlanCost
#print axioms EVIPaper.conePlanCost
#check EVIPaper.hkCostInf
#print axioms EVIPaper.hkCostInf
#check EVIPaper.hkDistance
#print axioms EVIPaper.hkDistance
#check EVIPaper.HKMeasure.instMetricSpace
#print axioms EVIPaper.HKMeasure.instMetricSpace
#check EVIPaper.HKMeasure.hkSpace
#print axioms EVIPaper.HKMeasure.hkSpace
#check EVIPaper.SHKMeasure.instMetricSpace
#print axioms EVIPaper.SHKMeasure.instMetricSpace
#check EVIPaper.SHKMeasure.sphere
#print axioms EVIPaper.SHKMeasure.sphere
#check EVIPaper.SHKMeasure.dist_eq_arccos
#print axioms EVIPaper.SHKMeasure.dist_eq_arccos
#check EVIPaper.Sec2.HKSpace.Sphere.dist_eq_two_arcsin
#print axioms EVIPaper.Sec2.HKSpace.Sphere.dist_eq_two_arcsin
#check EVIPaper.Sec2.HKSpace.Sphere.dist_toM_le
#print axioms EVIPaper.Sec2.HKSpace.Sphere.dist_toM_le
#check EVIPaper.Sec2.HKSpace.Sphere.dist_le_mul_dist_toM
#print axioms EVIPaper.Sec2.HKSpace.Sphere.dist_le_mul_dist_toM
#check EVIPaper.SHKMeasure.metricCone
#print axioms EVIPaper.SHKMeasure.metricCone
#check EVIPaper.SHKMeasure.metricCone_scale
#print axioms EVIPaper.SHKMeasure.metricCone_scale
#check EVIPaper.Sec2.MetricCone.dist_sq
#print axioms EVIPaper.Sec2.MetricCone.dist_sq
#check EVIPaper.SHKMeasure.cos_dist_normalize
#print axioms EVIPaper.SHKMeasure.cos_dist_normalize
#check EVIPaper.hkDistance_sq_add_le
#print axioms EVIPaper.hkDistance_sq_add_le
#check EVIPaper.sqrt_mass_sub_sq_le_hkDistance_sq
#print axioms EVIPaper.sqrt_mass_sub_sq_le_hkDistance_sq
#check EVIPaper.hkDistance_sq_le_mass_add
#print axioms EVIPaper.hkDistance_sq_le_mass_add
#check EVIPaper.hkDistance_zero_right_sq
#print axioms EVIPaper.hkDistance_zero_right_sq
#check EVIPaper.hkDistance_sq_scaleRadius
#print axioms EVIPaper.hkDistance_sq_scaleRadius
#check EVIPaper.Sec2.prelim_eq_mass_measures
#print axioms EVIPaper.Sec2.prelim_eq_mass_measures
#check EVIPaper.HKMeasure.continuous_toFiniteMeasure
#print axioms EVIPaper.HKMeasure.continuous_toFiniteMeasure
#check EVIPaper.SHKMeasure.continuous_toProbabilityMeasure
#print axioms EVIPaper.SHKMeasure.continuous_toProbabilityMeasure
#check EVIPaper.Sec2.prelim_normalise_subdomain_dist
#print axioms EVIPaper.Sec2.prelim_normalise_subdomain_dist
#check EVIPaper.HKMeasure.isClosedEmbedding_extend
#print axioms EVIPaper.HKMeasure.isClosedEmbedding_extend
#check EVIPaper.SHKMeasure.isClosedEmbedding_extend
#print axioms EVIPaper.SHKMeasure.isClosedEmbedding_extend
#check EVIPaper.HKMeasure.range_extend
#print axioms EVIPaper.HKMeasure.range_extend
#check EVIPaper.SHKMeasure.range_extend
#print axioms EVIPaper.SHKMeasure.range_extend
#check EVIPaper.relaxedEnergy_extend
#print axioms EVIPaper.relaxedEnergy_extend
#check EVIPaper.Sec2.prelim_normalise_hk_evi
#print axioms EVIPaper.Sec2.prelim_normalise_hk_evi
#check EVIPaper.Sec2.prelim_normalise_shk_evi
#print axioms EVIPaper.Sec2.prelim_normalise_shk_evi
#check EVIPaper.relaxedEnergy
#print axioms EVIPaper.relaxedEnergy
#check EVIPaper.energyNegative_ne_top_of_slopeZero_ne_bot
#print axioms EVIPaper.energyNegative_ne_top_of_slopeZero_ne_bot
#check EVIPaper.energyNegative_ne_top_of_finite_reference
#print axioms EVIPaper.energyNegative_ne_top_of_finite_reference
#check EVIPaper.relaxedEnergy_mass_lower
#print axioms EVIPaper.relaxedEnergy_mass_lower
#check EVIPaper.relaxedEnergy_mass_upper
#print axioms EVIPaper.relaxedEnergy_mass_upper
#check EVIPaper.Sec2.prelim_eq_energybounds
#print axioms EVIPaper.Sec2.prelim_eq_energybounds
#check EVIPaper.relaxedEnergy_dominated
#print axioms EVIPaper.relaxedEnergy_dominated
#check EVIPaper.relaxedEnergy_le_of_dominated
#print axioms EVIPaper.relaxedEnergy_le_of_dominated
#check EVIPaper.relaxedEnergy_restrict_add_le
#print axioms EVIPaper.relaxedEnergy_restrict_add_le
#check EVIPaper.Sec2.prelim_eq_truncHK
#print axioms EVIPaper.Sec2.prelim_eq_truncHK
#check EVIPaper.Sec2.prelim_eq_truncSHK
#print axioms EVIPaper.Sec2.prelim_eq_truncSHK
#check EVIPaper.Sec2.prelim_eq_truncEs
#print axioms EVIPaper.Sec2.prelim_eq_truncEs
#check EVIPaper.Sec2.prelim_trunc_recovery
#print axioms EVIPaper.Sec2.prelim_trunc_recovery
#check EVIPaper.relaxedEnergy_tendsto_restrict
#print axioms EVIPaper.relaxedEnergy_tendsto_restrict
#check EVIPaper.Sec7.shk_eq_energy_measures
#print axioms EVIPaper.Sec7.shk_eq_energy_measures
#check EVIPaper.Sec3.radialGrowthBound_relaxedEnergy
#print axioms EVIPaper.Sec3.radialGrowthBound_relaxedEnergy
#check EVIPaper.hkDistance_farCut_preimage_ball
#print axioms EVIPaper.hkDistance_farCut_preimage_ball
#check EVIPaper.hkDistance_farTarget_sq
#print axioms EVIPaper.hkDistance_farTarget_sq
#check EVIPaper.Sec7.SharpFarCut.shk_farcut_preimage_ball
#print axioms EVIPaper.Sec7.SharpFarCut.shk_farcut_preimage_ball
#check EVIPaper.Sec7.SharpFarCut.shk_farcut_sharp
#print axioms EVIPaper.Sec7.SharpFarCut.shk_farcut_sharp
#check EVIPaper.AdmissiblePlan.cost_scaleRadii_of_optimal
#print axioms EVIPaper.AdmissiblePlan.cost_scaleRadii_of_optimal
#check EVIPaper.Sec8.sub_eq_cut_integral
#print axioms EVIPaper.Sec8.sub_eq_cut_integral
#check EVIPaper.Sec8.sub_eq_cut
#print axioms EVIPaper.Sec8.sub_eq_cut
#check AppendixScope.unit_mass_cannot_be_hkSpace
#print axioms AppendixScope.unit_mass_cannot_be_hkSpace
#check AppendixScope.radial_plan_attains
#print axioms AppendixScope.radial_plan_attains
#check AppendixScope.radial_geodesic
#print axioms AppendixScope.radial_geodesic

