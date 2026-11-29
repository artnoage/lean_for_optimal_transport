/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.G.HopfLaxKernel
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic

/-! codex. At the critical time the forward infimum can lie strictly below the
cap without being attained, even for a bounded continuous real initial potential on ℝ. -/

namespace EVIPaper.HopfLaxCutoffChecks

open Filter Set
open scoped Topology

noncomputable def k (y : ℝ) : ℝ := hopfLaxCos (dist (0 : ℝ) y)

noncomputable def profile (y : ℝ) : ℝ := (k y ^ 2 * (1 + k y) - 1) / 2

noncomputable def initial (y : ℝ) : EReal := (profile y : EReal)

private theorem continuous_k : Continuous k :=
  Real.continuous_cos.comp ((continuous_const.dist continuous_id).min continuous_const)

theorem continuous_profile : Continuous profile := by
  exact (((continuous_k.pow 2).mul (continuous_const.add continuous_k)).sub
    continuous_const).div_const 2

theorem continuous_initial : Continuous initial :=
  continuous_coe_real_ereal.comp continuous_profile

private theorem nonneg_k (y : ℝ) : 0 ≤ k y := hopfLaxCos_nonneg dist_nonneg

theorem profile_bounds (y : ℝ) : -(1 / 2 : ℝ) ≤ profile y ∧ profile y ≤ 1 / 2 := by
  have h₀ := nonneg_k y
  have h₁ : k y ≤ 1 := hopfLaxCos_le_one _
  have h₂ : k y ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (by linarith : 0 ≤ 1 + k y)]
  have h₃ : k y ^ 2 * (1 + k y) ≤ 2 := calc
    _ ≤ 1 * (1 + k y) := mul_le_mul_of_nonneg_right h₂ (by linarith)
    _ ≤ 2 := by linarith
  unfold profile
  constructor
  · linarith [mul_nonneg (sq_nonneg (k y)) (by linarith : 0 ≤ 1 + k y)]
  · linarith

theorem initial_bounds (y : ℝ) :
    ((-(1 / 2) : ℝ) : EReal) ≤ initial y ∧ initial y ≤ ((1 / 2 : ℝ) : EReal) :=
  ⟨EReal.coe_le_coe_iff.mpr (profile_bounds y).1, EReal.coe_le_coe_iff.mpr (profile_bounds y).2⟩

private theorem denominator (y : ℝ) : 1 + 2 * 1 * profile y = k y ^ 2 * (1 + k y) := by
  unfold profile
  ring

private theorem kernel_at_pos {y : ℝ} (hk : 0 < k y) :
    hopfLaxKernel 1 (k y) (initial y) = ((k y / (2 * (1 + k y)) : ℝ) : EReal) := by
  have hden : 0 < 1 + 2 * 1 * profile y := by rw [denominator]; positivity
  rw [initial, hopfLaxKernel_regular hden, denominator]
  congr 1
  field_simp [ne_of_gt hk, show 1 + k y ≠ 0 by positivity]
  ring

private theorem kernel_at_zero {y : ℝ} (hk : k y = 0) :
    hopfLaxKernel 1 (k y) (initial y) = ((1 / 2 : ℝ) : EReal) := by
  have hden : 1 + 2 * 1 * profile y = 0 := by rw [denominator, hk]; norm_num
  rw [initial, hk, hopfLaxKernel_critical_zero hden]
  norm_num

theorem candidate_pos (y : ℝ) : 0 < hopfLaxKernel 1 (hopfLaxCos (dist (0 : ℝ) y)) (initial y) := by
  change 0 < hopfLaxKernel 1 (k y) (initial y)
  rcases (nonneg_k y).eq_or_lt with hz | hp
  · rw [kernel_at_zero hz.symm]
    exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 2)
  · rw [kernel_at_pos hp]
    exact_mod_cast (show 0 < k y / (2 * (1 + k y)) by positivity)

private theorem k_pos_before_cutoff {y : ℝ} (hy₀ : 0 < y) (hyπ : y < Real.pi / 2) : 0 < k y :=
  hopfLaxCos_pos dist_nonneg (by simpa [Real.dist_eq, abs_of_pos hy₀] using hyπ)

private theorem k_at_cutoff : k (Real.pi / 2) = 0 := by
  apply hopfLaxCos_of_far
  simp [Real.dist_eq, abs_of_pos Real.pi_div_two_pos]

theorem forward_at_zero : forwardHopfLax 1 initial 0 = 0 := by
  apply le_antisymm
  · have hcont : Continuous (fun y ↦ k y / (2 * (1 + k y))) :=
      continuous_k.div (continuous_const.mul (continuous_const.add continuous_k))
        (fun y ↦ by have := nonneg_k y; positivity)
    have hlim : Tendsto (fun y ↦ ((k y / (2 * (1 + k y)) : ℝ) : EReal))
        (𝓝[<] (Real.pi / 2)) (𝓝 (0 : EReal)) := by
      have h := ((continuous_coe_real_ereal.comp hcont).continuousWithinAt
        (x := Real.pi / 2) (s := Iio (Real.pi / 2))).tendsto
      simpa [Function.comp_def, k_at_cutoff] using h
    apply ge_of_tendsto hlim
    have hpos : ∀ᶠ y : ℝ in 𝓝[<] (Real.pi / 2), 0 < y :=
      (eventually_gt_nhds Real.pi_div_two_pos).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hpos] with y hyπ hy₀
    rw [← kernel_at_pos (k_pos_before_cutoff hy₀ hyπ)]
    exact forwardHopfLax_le_kernel (by norm_num : (0 : ℝ) < 1) initial 0 y
  · rw [forwardHopfLax_of_pos zero_lt_one]
    exact le_iInf fun y ↦ (candidate_pos y).le

/-- A bounded continuous potential with value strictly below the cap and no minimizing point. -/
theorem critical_time_nonattainment :
    Continuous initial ∧
      (∀ y, ((-(1 / 2) : ℝ) : EReal) ≤ initial y ∧ initial y ≤ ((1 / 2 : ℝ) : EReal)) ∧
      forwardHopfLax 1 initial 0 = 0 ∧
      forwardHopfLax 1 initial 0 < ((1 / 2 : ℝ) : EReal) ∧
      ¬ ∃ y : ℝ, hopfLaxKernel 1 (hopfLaxCos (dist (0 : ℝ) y)) (initial y) =
        forwardHopfLax 1 initial 0 := by
  refine ⟨continuous_initial, initial_bounds, forward_at_zero, ?_, ?_⟩
  · rw [forward_at_zero]
    exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 2)
  · rintro ⟨y, hy⟩
    rw [forward_at_zero] at hy
    exact (candidate_pos y).ne' hy

#print axioms critical_time_nonattainment

end EVIPaper.HopfLaxCutoffChecks
