/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.HopfLaxJacobianTime
import EVIPaper.Found.E.HopfLaxCharacteristicTime
import EVIPaper.Found.E.HopfLaxCutoffGradient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! codex. Spatial Jacobians of the actual two-site cutoff characteristic from
LMS23 Example 4.5, at the midpoint of its half-time contact segment. -/

namespace EVIPaper.HopfLaxJacobianChecks

open Filter MeasureTheory Metric Real Set HopfLaxCutoff
open scoped Topology

local notation "s₀" => (1 / 2 : ℝ)
local notation "x₀" => (Real.pi / 4)

private theorem segment_nhds : Icc (0 : ℝ) (π / 2) ∈ 𝓝 x₀ :=
  Icc_mem_nhds (by positivity) (by linarith [pi_pos])

private theorem contact_nhds : hopfLaxContactSet s₀ initial terminal ∈ 𝓝 x₀ :=
  mem_of_superset segment_nhds (segment_subset_contactSet (by norm_num) (by norm_num))

private theorem half_time_midpoint_data :
    (forwardHopfLax s₀ initial x₀).toReal = 0 ∧ hopfLaxContactGradient s₀ initial x₀ = 2 ∧
    HasDerivAt (hopfLaxContactGradient s₀ initial) 0 x₀ := by
  have hx : x₀ ∈ Icc (0 : ℝ) (π / 2) := mem_of_mem_nhds segment_nhds
  have hangle : 2 * x₀ = π / 2 := by ring
  have hsin : sin x₀ ^ 2 = 1 / 2 := by
    rw [sin_pi_div_four, div_pow, sq_sqrt (by norm_num)]
    norm_num
  constructor
  · rw [(contact_profiles_on_segment (by norm_num) (by norm_num) hx).1, EReal.toReal_coe, hsin]
    norm_num
  constructor
  · rw [contactGradient_on_segment (by norm_num) (by norm_num) hx, hangle, sin_pi_div_two]
    norm_num
  · have hlin : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 x₀ := by
      simpa using (hasDerivAt_id' x₀).const_mul (2 : ℝ)
    have hs : HasDerivAt (fun z : ℝ ↦ 2 * sin (2 * z)) 0 x₀ := by
      simpa [hangle] using hlin.sin.const_mul (2 : ℝ)
    apply hs.congr_of_eventuallyEq
    filter_upwards [segment_nhds] with y hy
    rw [contactGradient_on_segment (by norm_num) (by norm_num) hy]
    ring

/-- The midpoint is in the actual volume differentiability domain and lies outside
the creation and annihilation sets at the two physical endpoints. -/
theorem cutoff_midpoint_regular_for_both_endpoints :
    x₀ ∈ hopfLaxDifferentiabilitySet volume s₀ initial terminal ∧
    x₀ ∉ hopfLaxCreationSet terminal ∧ x₀ ∉ hopfLaxAnnihilationSet initial := by
  have hD : FullDensityAt volume (hopfLaxContactSet s₀ initial terminal) x₀ := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp contact_nhds
    apply (tendsto_congr' (f₂ := fun _ ↦ (1 : ENNReal)) ?_).mpr tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with r hr hlt
    have hsub := (closedBall_subset_ball hlt).trans hball
    change volume (hopfLaxContactSet s₀ initial terminal ∩ closedBall x₀ r) /
      volume (closedBall x₀ r) = 1
    rw [inter_eq_right.mpr hsub]
    exact ENNReal.div_self (measure_closedBall_pos volume x₀ hr).ne' measure_closedBall_lt_top.ne
  refine ⟨⟨⟨mem_of_mem_nhds contact_nhds, hD⟩,
    half_time_midpoint_data.2.2.differentiableAt.differentiableWithinAt⟩, ?_, ?_⟩
  · have h : x₀ ≠ π / 2 := ne_of_lt (by linarith [pi_pos])
    simp [hopfLaxCreationSet, terminal, h]
  · have h : x₀ ≠ 0 := ne_of_gt (by positivity)
    simp [hopfLaxAnnihilationSet, initial, well, h]

/-- At the midpoint the potential, gradient and contact differential are respectively
zero, two and zero. The characteristic denominator is one at every target time. -/
theorem cutoff_midpoint_source_data (t : ℝ) :
    (forwardHopfLax s₀ initial x₀).toReal = 0 ∧ hopfLaxContactGradient s₀ initial x₀ = 2 ∧
    hopfLaxContactDifferential s₀ initial terminal x₀ = 0 ∧
    hopfLaxCharFactor (t - s₀) (forwardHopfLax s₀ initial x₀).toReal = 1 := by
  obtain ⟨hU, hg, hd⟩ := half_time_midpoint_data
  refine ⟨hU, hg, ?_, by rw [hU]; simp [hopfLaxCharFactor]⟩
  rw [hopfLaxContactDifferential, fderivWithin_of_mem_nhds contact_nhds, hd.hasFDerivAt.fderiv]
  apply ContinuousLinearMap.ext
  intro w
  simp

private theorem radialArctan_real_eq : (radialArctan : ℝ → ℝ) = arctan := by
  funext z
  simpa using radialArctan_real_smul z (1 : ℝ)

/-- Direct differentiation of the actual scalar characteristic at the contact midpoint. -/
theorem cutoff_midpoint_hasDerivAt (t : ℝ) :
    HasDerivAt (hopfLaxCharacteristicMap s₀ t initial)
      ((1 - 4 * (t - s₀) ^ 2) / (1 + 4 * (t - s₀) ^ 2)) x₀ := by
  let τ := t - s₀
  let U (z : ℝ) := (forwardHopfLax s₀ initial z).toReal
  let g := hopfLaxContactGradient s₀ initial
  obtain ⟨hU, hg, hdg⟩ := half_time_midpoint_data
  have hU₀ : U x₀ = 0 := hU
  have hg₀ : g x₀ = 2 := hg
  have hdU : HasDerivAt U 2 x₀ := by
    have H := hopfLaxContactGradient_spec (a := ((-1 / 2 : ℝ) : EReal))
      (b := ((-1 / 2 : ℝ) : EReal)) (t := s₀) (by norm_num) (by norm_num) le_rfl le_rfl
      (fun z ↦ (endpoint_bounds z).1)
      (fun z ↦ by simpa only [neg_div, EReal.coe_neg, neg_neg] using (endpoint_bounds z).2)
      endpoint_admissible (mem_of_mem_nhds contact_nhds)
    simpa only [hg] using H.2.1.hasDerivAt'
  let Q (z : ℝ) := 1 + 2 * τ * U z
  have hQ₀ : Q x₀ = 1 := by simp [Q, hU₀]
  have hdQ : HasDerivAt Q (4 * τ) x₀ := by
    convert! (hdU.const_mul (2 * τ)).const_add 1 using 1
    ring
  have hdscale : HasDerivAt (fun z ↦ τ / Q z) (-(4 * τ ^ 2)) x₀ := by
    convert! (hasDerivAt_const x₀ τ).div hdQ (by simp [hQ₀]) using 1
    rw [hQ₀]
    ring
  have harg := hdscale.mul (show HasDerivAt g 0 x₀ from hdg)
  rw [show hopfLaxCharacteristicMap s₀ t initial =
      fun z ↦ z + arctan ((τ / Q z) * g z) by
    funext z
    simp only [hopfLaxCharacteristicMap, hopfLaxCharTarget, radialArctan_real_eq, smul_eq_mul]
    rfl]
  convert! (hasDerivAt_id' x₀).add harg.arctan using 1
  simp only [Pi.mul_apply, hQ₀, div_one, hg₀, mul_zero, add_zero]
  change (1 - 4 * τ ^ 2) / (1 + 4 * τ ^ 2) = _
  field_simp
  ring

/-- The continuous linear map of the actual relative differential acts by the scalar
computed from the explicit profile. -/
theorem cutoff_midpoint_differential (t : ℝ) :
    hopfLaxCharacteristicDifferential s₀ t initial terminal x₀ =
      ((1 - 4 * (t - s₀) ^ 2) / (1 + 4 * (t - s₀) ^ 2)) • ContinuousLinearMap.id ℝ ℝ := by
  rw [hopfLaxCharacteristicDifferential, fderivWithin_of_mem_nhds contact_nhds,
    (cutoff_midpoint_hasDerivAt t).hasFDerivAt.fderiv]
  apply ContinuousLinearMap.ext
  intro w
  simp [smul_eq_mul, mul_comm]

/-- The independently differentiated characteristic agrees with the closed formula (4.59a). -/
theorem cutoff_midpoint_operator_agrees (t : ℝ) :
    hopfLaxCharacteristicDifferential s₀ t initial terminal x₀ =
      hopfLaxJacobianOperator (t - s₀) 0 (2 : ℝ) 0 := by
  rw [cutoff_midpoint_differential]
  generalize t - s₀ = h
  apply ContinuousLinearMap.ext
  intro w
  simp [hopfLaxJacobianOperator, hopfLaxCharFactor, radialArctan_real_eq,
    (Real.hasDerivAt_arctan _).hasFDerivAt.fderiv, smul_eq_mul]
  field_simp
  ring

/-- The determinant of the actual spatial differential is this rational function of time. -/
theorem cutoff_midpoint_jacobian (t : ℝ) :
    hopfLaxCharacteristicJacobian s₀ t initial terminal x₀ =
      (1 - 4 * (t - s₀) ^ 2) / (1 + 4 * (t - s₀) ^ 2) := by
  rw [hopfLaxCharacteristicJacobian, cutoff_midpoint_differential]
  simp

/-- The spatial Jacobian collapses at both endpoints although its characteristic factor is one. -/
theorem cutoff_midpoint_jacobian_values :
    hopfLaxCharacteristicJacobian s₀ 0 initial terminal x₀ = 0 ∧
    hopfLaxCharacteristicJacobian s₀ (1 / 4) initial terminal x₀ = 3 / 5 ∧
    hopfLaxCharacteristicJacobian s₀ s₀ initial terminal x₀ = 1 ∧
    hopfLaxCharacteristicJacobian s₀ (3 / 4) initial terminal x₀ = 3 / 5 ∧
    hopfLaxCharacteristicJacobian s₀ 1 initial terminal x₀ = 0 := by
  simp only [cutoff_midpoint_jacobian]
  norm_num

#print axioms cutoff_midpoint_regular_for_both_endpoints
#print axioms cutoff_midpoint_source_data
#print axioms cutoff_midpoint_hasDerivAt
#print axioms cutoff_midpoint_differential
#print axioms cutoff_midpoint_operator_agrees
#print axioms cutoff_midpoint_jacobian
#print axioms cutoff_midpoint_jacobian_values

end EVIPaper.HopfLaxJacobianChecks
