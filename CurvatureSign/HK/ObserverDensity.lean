module

public import EVIPaper.Found.E.LETOptimalConeBalance
public import EVIPaper.Found.E.LETOptimizerContact
public import EVIPaper.Found.E.Mass
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Density floors for short-diameter HK observers

Integrating one row of the optimizer's cosine constraint uses its actual
transported mass. This keeps the two endpoint masses in their correct ratio.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.HK

open Set Real MeasureTheory EVIPaper EVIPaper.LogEntropyTransport

variable {X : Type*} [MeasurableSpace X]

noncomputable def massRadius (μ : FiniteMeasure X) : ℝ := √(μ.toMeasure.real univ)

theorem massRadius_nonneg (μ : FiniteMeasure X) : 0 ≤ massRadius μ := sqrt_nonneg _

theorem massRadius_sq (μ : FiniteMeasure X) : massRadius μ ^ 2 = μ.toMeasure.real univ :=
  sq_sqrt ENNReal.toReal_nonneg

private theorem density_floor_of_row (μ m : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure m]
    (hac : m ≪ μ) {r R c b : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (hμ : μ.real univ = r^2)
    (hm : m.real univ ≤ r*R) (hb : 0 ≤ b)
    (row : ∀ᵐ x ∂μ, c^2 ≤ (m.rnDeriv μ x).toReal*b) : c^2*r ≤ R*b := by
  rcases hr.eq_or_lt with hz | hr
  · rw [← hz,mul_zero]
    exact mul_nonneg hR hb
  have hint := integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv m μ).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top m μ).ne
  have h := integral_mono_ae (integrable_const (c^2)) (hint.mul_const b) row
  rw [integral_mul_const, Measure.integral_toReal_rnDeriv hac,integral_const,smul_eq_mul,hμ] at h
  have up := h.trans (mul_le_mul_of_nonneg_right hm hb)
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith only [up]

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] {μ ν : FiniteMeasure X}

/-- The mass transported by every ordinary optimizer is at most the product
of the endpoint mass radii, also if one endpoint is zero. -/
theorem optimal_mass_le (η : OrdinaryPlan μ ν)
    (hmin : ∀ κ : OrdinaryPlan μ ν, objective μ ν η.1 ≤ objective μ ν κ.1) :
    η.1.toMeasure.real univ ≤ massRadius μ * massRadius ν := by
  have H := hkDistance_sq_add_twice_mass_of_minimizes η hmin
  have h := sqrt_mass_sub_sq_le_hkDistance_sq (⟨μ⟩ : HKMeasure X) ⟨ν⟩
  change (massRadius μ - massRadius ν)^2 ≤ _ at h
  linarith only [H,h,massRadius_sq μ,massRadius_sq ν]

/-- On short supports, almost every source and target marginal density of an
ordinary optimizer has the one-sided bound with its own mass ratio. -/
theorem optimal_density_floors (η : OrdinaryPlan μ ν)
    (hmin : ∀ κ : OrdinaryPlan μ ν, objective μ ν η.1 ≤ objective μ ν κ.1)
    {D : ℝ} (hD : 0 ≤ D) (hπ : D < π/2)
    (diam : ∀ x ∈ μ.toMeasure.support, ∀ y ∈ ν.toMeasure.support, dist x y ≤ D) :
    (∀ᵐ x ∂μ.toMeasure, cos D^2 * massRadius ν ≤
      massRadius μ * (η.1.toMeasure.fst.rnDeriv μ x).toReal) ∧
    ∀ᵐ y ∂ν.toMeasure, cos D^2 * massRadius μ ≤
      massRadius ν * (η.1.toMeasure.snd.rnDeriv ν y).toReal := by
  obtain ⟨A,B,hA,hB,prod,_⟩ := exists_optimal_density_sets η hmin
  have hmass := optimal_mass_le η hmin
  have hcos : 0 ≤ cos D := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hπ.le⟩
  have pair {x y : X} (hx : x ∈ A) (hy : y ∈ B) :
      cos D^2 ≤ (η.1.toMeasure.fst.rnDeriv μ x).toReal*(η.1.toMeasure.snd.rnDeriv ν y).toReal := by
    have d := diam x (hA.subset_support hx) y (hB.subset_support hy)
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (hA.finite x hx) (hB.finite y hy)) (prod x hx y hy)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),hopfLaxCos,min_eq_left (d.trans hπ.le)] at h
    exact (pow_le_pow_left₀ hcos (cos_le_cos_of_nonneg_of_le_pi dist_nonneg
      (hπ.le.trans (by linarith [pi_pos])) d) 2).trans h
  constructor
  · filter_upwards [show ∀ᵐ x ∂μ.toMeasure, x ∈ A from hA.conull] with x hx
    apply density_floor_of_row ν η.1.toMeasure.snd η.2.2 (massRadius_nonneg ν) (massRadius_nonneg μ) (massRadius_sq ν).symm
      (by simpa only [measureReal_def,Measure.snd_univ,mul_comm (massRadius ν) _] using hmass)
      ENNReal.toReal_nonneg
    filter_upwards [show ∀ᵐ y ∂ν.toMeasure, y ∈ B from hB.conull] with y hy
    simpa only [mul_comm] using pair hx hy
  · filter_upwards [show ∀ᵐ y ∂ν.toMeasure, y ∈ B from hB.conull] with y hy
    apply density_floor_of_row μ η.1.toMeasure.fst η.2.1 (massRadius_nonneg μ) (massRadius_nonneg ν) (massRadius_sq μ).symm
      (by simpa only [measureReal_def,Measure.fst_univ] using hmass) ENNReal.toReal_nonneg
    exact (show ∀ᵐ x ∂μ.toMeasure, x ∈ A from hA.conull).mono fun _ hx ↦ pair hx hy

end CurvatureSign.HK

