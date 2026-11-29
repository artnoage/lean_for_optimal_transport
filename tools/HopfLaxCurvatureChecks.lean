/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.HopfLaxCharacteristicCurvature
import EVIPaper.Found.E.HopfLaxCutoffCharacteristic
import EVIPaper.Found.E.HopfLaxCutoffGradient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! codex. Endpoint degeneracy and curvature checks for the actual cutoff characteristic. -/

namespace EVIPaper.HopfLaxCurvatureChecks

open Filter MeasureTheory Metric Real Set HopfLaxCutoff
open scoped Topology ENNReal

/-- On the entire open contact interval both endpoint maps are locally constant,
so their spatial Jacobians vanish at every point. -/
theorem cutoff_endpoint_jacobians_on_open_segment {s x : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hx : x ∈ Ioo 0 (π / 2)) :
    hopfLaxCharacteristicJacobian s 0 initial terminal x = 0 ∧
      hopfLaxCharacteristicJacobian s 1 initial terminal x = 0 := by
  have hI := isOpen_Ioo.mem_nhds hx
  have hS : hopfLaxContactSet s initial terminal ∈ 𝓝 x :=
    mem_of_superset hI (Ioo_subset_Icc_self.trans (segment_subset_contactSet hs hs'))
  have h₀ : hopfLaxCharacteristicMap s 0 initial =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hI] with z hz using (characteristic_endpoints_on_open_segment hs hs' hz).1
  have h₁ : hopfLaxCharacteristicMap s 1 initial =ᶠ[𝓝 x] (fun _ ↦ π / 2) := by
    filter_upwards [hI] with z hz using (characteristic_endpoints_on_open_segment hs hs' hz).2
  simp [hopfLaxCharacteristicJacobian, hopfLaxCharacteristicDifferential,
    fderivWithin_of_mem_nhds hS, h₀.fderiv_eq (𝕜 := ℝ), h₁.fderiv_eq (𝕜 := ℝ)]

/-- Off both static sets the common endpoint zero locus has positive Lebesgue measure
for the two-site admissible potentials. -/
theorem cutoff_endpoint_zero_locus_pos {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    0 < volume {x : ℝ | x ∈ hopfLaxContactSet s initial terminal ∧
      x ∉ hopfLaxCreationSet terminal ∧ x ∉ hopfLaxAnnihilationSet initial ∧
      hopfLaxCharacteristicJacobian s 0 initial terminal x = 0 ∧
      hopfLaxCharacteristicJacobian s 1 initial terminal x = 0} := by
  have hpos : 0 < volume (Ioo (0 : ℝ) (π / 2)) := by
    rw [Real.volume_Ioo]
    simpa using pi_div_two_pos
  apply hpos.trans_le (measure_mono ?_)
  intro x hx
  refine ⟨segment_subset_contactSet hs hs' (Ioo_subset_Icc_self hx), ?_, ?_,
    cutoff_endpoint_jacobians_on_open_segment hs hs' hx⟩
  · simp [hopfLaxCreationSet, terminal, hx.2.ne]
  · simp [hopfLaxAnnihilationSet, initial, well, hx.1.ne']

local notation "s₀" => (1 / 2 : ℝ)
local notation "x₀" => (π / 4)

private theorem midpoint_interior : x₀ ∈ Ioo (0 : ℝ) (π / 2) :=
  ⟨by positivity, by linarith [pi_pos]⟩

private theorem open_segment_data {t x : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hx : x ∈ Ioo 0 (π / 2)) :
    x ∈ hopfLaxDifferentiabilitySet volume t initial terminal ∧
      ∀ w, hopfLaxContactDifferential t initial terminal x w =
        w * (cos (2 * x) * 2 / (2 * t * (1 - t))) := by
  have hI := Icc_mem_nhds hx.1 hx.2
  have hS := mem_of_superset hI (segment_subset_contactSet ht ht')
  have hD : FullDensityAt volume (hopfLaxContactSet t initial terminal) x := by
    have hsub := (tendsto_closedBall_smallSets x).eventually (eventually_smallSets_subset.mpr hS)
    apply (tendsto_congr' (f₂ := fun _ ↦ (1 : ENNReal)) ?_).mpr tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hsub] with r hr hball
    rw [inter_eq_right.mpr hball]
    exact ENNReal.div_self (measure_closedBall_pos volume x hr).ne' measure_closedBall_lt_top.ne
  have hlin : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
  have hg : HasDerivAt (hopfLaxContactGradient t initial)
      (cos (2 * x) * 2 / (2 * t * (1 - t))) x := by
    apply (hlin.sin.div_const (2 * t * (1 - t))).congr_of_eventuallyEq
    filter_upwards [hI] with y hy using contactGradient_on_segment ht ht' hy
  refine ⟨⟨⟨mem_of_mem_nhds hS, hD⟩, hg.differentiableAt.differentiableWithinAt⟩, ?_⟩
  intro w
  rw [hopfLaxContactDifferential, fderivWithin_of_mem_nhds hS, hg.hasFDerivAt.fderiv]
  rfl

private theorem midpoint_data :
    (forwardHopfLax s₀ initial x₀).toReal = 0 ∧ hopfLaxContactGradient s₀ initial x₀ = 2 ∧
      hopfLaxContactDifferential s₀ initial terminal x₀ = 0 := by
  have hx := Ioo_subset_Icc_self midpoint_interior
  have hangle : 2 * x₀ = π / 2 := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [(contact_profiles_on_segment (by norm_num) (by norm_num) hx).1, EReal.toReal_coe,
      sin_pi_div_four, div_pow, sq_sqrt (by norm_num)]
    norm_num
  · rw [contactGradient_on_segment (by norm_num) (by norm_num) hx, hangle, sin_pi_div_two]
    norm_num
  · apply ContinuousLinearMap.ext
    intro w
    rw [(open_segment_data (t := s₀) (by norm_num) (by norm_num) midpoint_interior).2, hangle,
      cos_pi_div_two]
    simp

/-- The moving midpoint stays strictly between the cutoff sites at every interior time. -/
theorem cutoff_midpoint_path {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    hopfLaxCharacteristicMap s₀ t initial x₀ = x₀ + arctan ((t - s₀) * 2) ∧
      hopfLaxCharacteristicMap s₀ t initial x₀ ∈ Ioo 0 (π / 2) := by
  have heq : hopfLaxCharacteristicMap s₀ t initial x₀ = x₀ + arctan ((t - s₀) * 2) := by
    rw [hopfLaxCharacteristicMap, hopfLaxCharTarget, midpoint_data.1, midpoint_data.2.1,
      hopfLaxCharFactor]
    norm_num [smul_eq_mul]
    simpa using radialArctan_real_smul ((t - s₀) * 2) (1 : ℝ)
  refine ⟨heq, ?_⟩
  rw [heq]
  have hlo := arctan_strictMono (show -1 < (t - s₀) * 2 by linarith)
  have hhi := arctan_strictMono (show (t - s₀) * 2 < 1 by linarith)
  rw [arctan_neg, arctan_one] at hlo
  rw [arctan_one] at hhi
  exact ⟨by linarith, by linarith⟩

/-- The explicit midpoint belongs to the simultaneous Haar differentiability domain
used in the curvature theorem at all real target times. -/
theorem cutoff_midpoint_rational_differentiability :
    x₀ ∈ hopfLaxRationalDifferentiabilitySet volume s₀ initial terminal := by
  refine ⟨(open_segment_data (by norm_num) (by norm_num) midpoint_interior).1, fun q hq hq' ↦ ?_⟩
  exact (open_segment_data hq hq' (cutoff_midpoint_path hq hq').2).1

/-- The dimension-one case gives equality along this nonconstant characteristic
at every real time in the open interval. -/
theorem cutoff_midpoint_curvature_all_times {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    let γ := fun r ↦ hopfLaxCharacteristicGrowth s₀ r initial x₀
    let ρ := fun r ↦ hopfLaxCharacteristicRho s₀ r initial terminal x₀
    deriv (deriv ρ) t / ρ t = -3 * (deriv (deriv γ) t / γ t) :=
  (hopfLaxCharacteristic_curvature (by norm_num) (by norm_num) (fun z ↦ (endpoint_bounds z).1)
    endpoint_admissible (by simp) cutoff_midpoint_rational_differentiability ht ht').2.2 (by simp)

/-- The three normalized accelerations distinguish the growth, determinant, and
volume variables of the actual midpoint trajectory. -/
theorem cutoff_midpoint_curvature_values :
    let γ := fun r ↦ hopfLaxCharacteristicGrowth s₀ r initial x₀
    let δ := fun r ↦ hopfLaxCharacteristicJacobian s₀ r initial terminal x₀
    let ρ := fun r ↦ hopfLaxCharacteristicRho s₀ r initial terminal x₀
    deriv (deriv γ) s₀ / γ s₀ = 4 ∧ deriv (deriv δ) s₀ / δ s₀ = -16 ∧
      deriv (deriv ρ) s₀ / ρ s₀ = -12 := by
  intro γ δ ρ
  have h₀ : 0 < s₀ := by norm_num
  have h₁ : s₀ < 1 := by norm_num
  have hu := fun z ↦ (endpoint_bounds z).1
  have hx := cutoff_midpoint_rational_differentiability.1
  have hy : hopfLaxCharacteristicMap s₀ s₀ initial x₀ ∈
      hopfLaxDifferentiabilitySet volume s₀ initial terminal := by simpa using hx
  have hγ : deriv (deriv γ) s₀ / γ s₀ = 4 := by
    have H := (hasDerivAt_pair_hopfLaxCharacteristicGrowth h₀ h₁ h₀ h₁ hu
      endpoint_admissible hx.1.1).2.deriv
    simpa only [hopfLaxCharacteristicMap_self, midpoint_data.2.1, γ,
      hopfLaxCharacteristicGrowth_self, show ‖(2 : ℝ)‖ ^ 2 = 4 by norm_num, mul_one,
      div_one] using H
  have hδ := (hasDerivAt_pair_hopfLaxCharacteristicJacobian h₀ h₁ h₀ h₁ hu
    endpoint_admissible hx hy).2.deriv
  have hR := cutoff_midpoint_curvature_all_times h₀ h₁
  change deriv (deriv ρ) s₀ / ρ s₀ = -3 * (deriv (deriv γ) s₀ / γ s₀) at hR
  refine ⟨hγ, ?_, by rw [hR, hγ]; norm_num⟩
  apply (div_eq_iff (hopfLaxCharacteristicJacobian_pos h₀ h₁ h₀ h₁ hu endpoint_admissible hx).ne').2
  norm_num [δ, midpoint_data.1, midpoint_data.2.1, midpoint_data.2.2, Real.norm_eq_abs] at hδ ⊢
  exact hδ

/-- Reflection in the real axis has eigenvalues 1 and −1. Its normalized trace
correction in the two-dimensional curvature identity is strictly negative. -/
theorem plane_reflection_trace_gap :
    let A := Complex.conjAe.toLinearEquiv.toLinearMap
    let d : ℝ := Module.finrank ℝ ℂ
    A.IsSymmetric ∧ (LinearMap.trace ℝ ℂ A) ^ 2 < d * LinearMap.trace ℝ ℂ (A ^ 2) ∧
      ((LinearMap.trace ℝ ℂ A) ^ 2 - d * LinearMap.trace ℝ ℂ (A ^ 2)) / d ^ 2 = -1 := by
  intro A d
  have htr : LinearMap.trace ℝ ℂ A = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Complex.toMatrix_conjAe,
      Matrix.trace_fin_two]
    norm_num
  have hsq : A ^ 2 = 1 := by
    ext z
    simp [A, pow_two, Module.End.mul_apply]
  refine ⟨?_, ?_⟩
  · intro z w
    change inner ℝ (star z) w = inner ℝ z (star w)
    simp [Complex.inner, Complex.mul_re]
  · rw [htr, hsq, LinearMap.trace_one]
    norm_num [d, Complex.finrank_real_complex]

#print axioms cutoff_midpoint_path
#print axioms cutoff_midpoint_rational_differentiability
#print axioms cutoff_midpoint_curvature_all_times
#print axioms cutoff_midpoint_curvature_values
#print axioms plane_reflection_trace_gap
#print axioms cutoff_endpoint_jacobians_on_open_segment
#print axioms cutoff_endpoint_zero_locus_pos

end EVIPaper.HopfLaxCurvatureChecks
