module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec4.BernsteinRegularity
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! codex. The simpler kernel criterion and the finite-first-moment asymptotics
in Remark 4.14. -/

@[expose] public section

namespace EVIPaper.Sec4

open Filter MeasureTheory Set
open scoped Topology

/-- Ratio of the two reduced Hessian quantities for the rational kernel. -/
theorem kernel_A_div_R {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 < c) :
    Aq (curvature d) c / Rq (kernel d) (slope d) c =
      ((d : ℝ) - 1) / d + 2 / (d * (1 + root d c)) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs := root_pos (d := (d : ℝ)) hc
  have hp : 0 < 1 + root d c := by linarith
  rw [Rq_kernel hd.ne' hc]
  unfold Aq curvature
  field_simp [hd'.ne', hc.ne', hs.ne', hp.ne']
  ring

/-- Outside dimension two the sufficient condition in (4.7) fails
at every sufficiently large positive density for this kernel. -/
theorem eventually_kernel_fails_Kd {d : ℕ} (hd : 0 < d) (hd₂ : d ≠ 2) :
    ∀ᶠ c : ℝ in atTop,
      Aq (curvature d) c < (3 * (d : ℝ) - 2) / (2 * (d + 2)) * Rq (kernel d) (slope d) c := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have h₂ : (d : ℝ) ≠ 2 := by exact_mod_cast hd₂
  have hgap : (3 * (d : ℝ) - 2) / (2 * (d + 2)) - ((d : ℝ) - 1) / d =
      ((d : ℝ) - 2) ^ 2 / (2 * d * (d + 2)) := by
    have hp : (d : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hd'.ne', hp]
    ring
  have hlt : ((d : ℝ) - 1) / d < (3 * (d : ℝ) - 2) / (2 * (d + 2)) := by
    apply sub_pos.mp
    rw [hgap]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h₂)) (by positivity)
  have hr : Tendsto (root (d : ℝ)) atTop atTop := tendsto_rpow_atTop (one_div_pos.mpr hd')
  have hz := (tendsto_atTop_add_const_left _ 1 hr).const_div_atTop (2 / (d : ℝ))
  have hlim := hz.const_add (((d : ℝ) - 1) / d)
  rw [add_zero] at hlim
  filter_upwards [hlim.eventually_lt_const hlt, eventually_gt_atTop (0 : ℝ)] with c h hc
  have hR : 0 < Rq (kernel d) (slope d) c := by
    rw [Rq_kernel hd.ne' hc]
    have := root_pos (d := (d : ℝ)) hc
    positivity
  apply (div_lt_iff₀ hR).mp
  rw [kernel_A_div_R hd hc]
  simpa only [div_div] using h

variable {m : Measure ℝ}

private theorem kernel_profile_bounds {b s : ℝ} (hb : 0 < b) (hs : 0 ≤ s) :
    0 ≤ b * s / (b + s) ∧ b * s / (b + s) ≤ b := by
  have hp := add_pos_of_pos_of_nonneg hb hs
  exact ⟨div_nonneg (mul_nonneg hb.le hs) hp.le, (div_le_iff₀ hp).mpr (by nlinarith)⟩

private theorem integrable_kernel_profile (hm : ∀ᵐ b ∂m, 0 < b) (hI : Integrable id m)
    {s : ℝ} (hs : 0 ≤ s) : Integrable (fun b ↦ b * s / (b + s)) m := by
  refine hI.mono' ((measurable_id.mul_const s).div (measurable_id.add_const s)).aestronglyMeasurable ?_
  filter_upwards [hm] with b hb
  rw [Real.norm_eq_abs, abs_of_nonneg (kernel_profile_bounds hb hs).1]
  exact (kernel_profile_bounds hb hs).2

/-- With integrable first moment the zero-drift Bernstein profile increases
on [0,∞) and converges to the first moment. -/
theorem bernsteinProfile_mono_tendsto (hm : ∀ᵐ b ∂m, 0 < b) (hI : Integrable id m) :
    MonotoneOn (bernsteinProfile 0 m) (Ici 0) ∧
      Tendsto (bernsteinProfile 0 m) atTop (𝓝 (∫ b, b ∂m)) := by
  have heq : bernsteinProfile 0 m = fun s ↦ ∫ b, b * s / (b + s) ∂m := by
    funext s
    simp [bernsteinProfile]
  rw [heq]
  constructor
  · intro s hs t ht hst
    apply integral_mono_ae (integrable_kernel_profile hm hI hs) (integrable_kernel_profile hm hI ht)
    filter_upwards [hm] with b hb
    apply (div_le_div_iff₀ (add_pos_of_pos_of_nonneg hb hs) (add_pos_of_pos_of_nonneg hb ht)).mpr
    nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hst)]
  · apply tendsto_integral_filter_of_dominated_convergence (fun b : ℝ ↦ b) _ _ hI
    · filter_upwards [hm] with b hb
      have hz := (tendsto_atTop_add_const_left atTop b tendsto_id).const_div_atTop (b ^ 2)
      have hlim := (tendsto_const_nhds (x := b)).sub hz
      rw [sub_zero] at hlim
      apply hlim.congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      have hp := (add_pos_of_pos_of_nonneg hb hs).ne'
      dsimp
      field_simp [hp]
      ring
    · exact Eventually.of_forall fun s ↦
        ((measurable_id.mul_const s).div (measurable_id.add_const s)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      filter_upwards [hm] with b hb
      rw [Real.norm_eq_abs, abs_of_nonneg (kernel_profile_bounds hb hs).1]
      exact (kernel_profile_bounds hb hs).2

/-- The zero-drift Bernstein density is asymptotically equivalent to minus the
first moment times the indicated power, including the constant limit in dimension one. -/
theorem bernstein_isEquivalent_firstMoment {d : ℕ} (hd : 0 < d) (hm : ∀ᵐ b ∂m, 0 < b)
    (hI : Integrable id m) (hm₀ : m ≠ 0) :
    Asymptotics.IsEquivalent atTop (bernstein d 0 m)
      (fun c ↦ -(∫ b, b ∂m) * c ^ (((d : ℝ) - 1) / d)) := by
  have hne : (∫ b, b ∂m) ≠ 0 := by
    intro hzero
    have : (ae m).NeBot := ae_neBot.mpr hm₀
    have hz := (integral_eq_zero_iff_of_nonneg_ae (hm.mono fun b hb ↦ hb.le) hI).mp hzero
    obtain ⟨b, hb, hb₀⟩ := (hm.and hz).exists
    exact hb.ne' hb₀
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hr : Tendsto (root (d : ℝ)) atTop atTop := tendsto_rpow_atTop (one_div_pos.mpr hd')
  have hlim := ((bernsteinProfile_mono_tendsto hm hI).2.comp hr).div_const (∫ b, b ∂m)
  rw [div_self hne] at hlim
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  change bernsteinProfile 0 m (root d c) / (∫ b, b ∂m) = bernstein d 0 m c / _
  rw [bernstein_eq_profile hd.ne' hm 0 hc.le]
  have hp := (Real.rpow_pos_of_pos hc (((d : ℝ) - 1) / d)).ne'
  field_simp [hp, hne]

end EVIPaper.Sec4
