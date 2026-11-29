module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! The spherical angle estimates in D2–D3 (3.9).
Proof of the squared-angle bound by antigravity. Canonical integration by codex. -/

@[expose] public section

namespace EVIPaper.Sec8

open Set

/-- The sinc factor in a spherical minimising step, including its value at zero. -/
noncomputable abbrev shkSinc := Real.sinc

@[simp] theorem shkSinc_zero : shkSinc 0 = 1 := Real.sinc_zero

theorem shkSinc_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) : shkSinc θ = Real.sin θ / θ :=
  Real.sinc_of_ne_zero hθ

theorem shkSinc_pos {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2) : 0 < shkSinc θ :=
  Real.sinc_pos (by rw [abs_of_nonneg h0]; linarith [Real.pi_pos])

theorem shkSinc_le_one {θ : ℝ} (_h0 : 0 ≤ θ) : shkSinc θ ≤ 1 := Real.sinc_le_one θ

theorem continuousAt_shkSinc (θ : ℝ) : ContinuousAt shkSinc θ := Real.continuous_sinc.continuousAt

theorem one_sub_sq_div_two_le_cos {θ : ℝ} (_h0 : 0 ≤ θ) : 1 - θ ^ 2 / 2 ≤ Real.cos θ :=
  Real.one_sub_sq_div_two_le_cos

theorem one_sub_sq_div_six_le_shkSinc {θ : ℝ} (h0 : 0 ≤ θ) : 1 - θ ^ 2 / 6 ≤ shkSinc θ := by
  rcases h0.eq_or_lt with rfl | hpos
  · simp
  · rw [shkSinc_of_ne_zero hpos.ne', le_div_iff₀ hpos]
    nlinarith [Real.sin_ge_sub_cube hpos.le]

private theorem mul_cos_le_sin {u : ℝ} (h0 : 0 ≤ u) (hpi : u ≤ Real.pi / 2) :
    u * Real.cos u ≤ Real.sin u := by
  let g : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt g (t * Real.sin t) t := by
    intro t
    have h1 := Real.hasDerivAt_sin t
    have h2 := (hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)
    have h3 := h1.sub h2
    have heq : Real.cos t - (1 * Real.cos t + t * -Real.sin t) = t * Real.sin t := by ring
    rwa [heq] at h3
  have hmono : MonotoneOn g (Icc 0 (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hderiv t).deriv]
        rw [interior_Icc] at ht
        exact mul_nonneg ht.1.le
          (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.le.trans (by linarith [Real.pi_pos]))))
  have hle : g 0 ≤ g u := hmono ⟨le_rfl, by positivity⟩ ⟨h0, hpi⟩ h0
  dsimp [g] at hle
  norm_num at hle
  linarith

/-- `u ↦ u / sin u` is monotone increasing on `(0, π / 2]`. -/
private theorem monotoneOn_div_sin : MonotoneOn (fun u : ℝ ↦ u / Real.sin u) (Ioc 0 (Real.pi / 2)) := by
  have hsin : ∀ u ∈ Ioc (0 : ℝ) (Real.pi / 2), 0 < Real.sin u := fun u hu ↦
    Real.sin_pos_of_pos_of_lt_pi hu.1 (hu.2.trans_lt (by linarith [Real.pi_pos]))
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t : ℝ ↦ t / Real.sin t)
        ((Real.sin u - u * Real.cos u) / Real.sin u ^ 2) u := by
    intro u hu
    have h := (hasDerivAt_id' u).div (Real.hasDerivAt_sin u) (hsin u ⟨hu.1, hu.2.le⟩).ne'
    have heq : (1 * Real.sin u - u * Real.cos u) / Real.sin u ^ 2 =
        (Real.sin u - u * Real.cos u) / Real.sin u ^ 2 := by ring
    rwa [heq] at h
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (Real.pi / 2)) ?_ ?_ ?_
  · exact continuousOn_id.div Real.continuous_sin.continuousOn (fun u hu ↦ (hsin u hu).ne')
  · intro u hu
    rw [interior_Ioc] at hu
    exact (hderiv u hu).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ioc] at hu
    rw [(hderiv u hu).deriv]
    exact div_nonneg (sub_nonneg.mpr (mul_cos_le_sin hu.1.le hu.2.le)) (sq_nonneg _)

/-- Global convexity bound for `x ↦ (arccos x)² / 2` in angle coordinates:
for all `θ, φ ∈ [0, π / 2]`, `(φ² - θ²) / 2 ≤ (shkSinc φ)⁻¹ * (cos θ - cos φ)`.
Handles `θ = 0`, `φ = 0`, and `π / 2` uniformly. -/
theorem half_sq_sub_le_inv_shkSinc_mul_cos_sub {θ φ : ℝ}
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2)
    (hφ0 : 0 ≤ φ) (hφpi : φ ≤ Real.pi / 2) :
    (φ ^ 2 - θ ^ 2) / 2 ≤ (shkSinc φ)⁻¹ * (Real.cos θ - Real.cos φ) := by
  let α := (shkSinc φ)⁻¹
  let h : ℝ → ℝ := fun t ↦ α * (Real.cos t - Real.cos φ) - (φ ^ 2 - t ^ 2) / 2
  have hderiv : ∀ t : ℝ, HasDerivAt h (t - α * Real.sin t) t := by
    intro t
    have h1 := ((Real.hasDerivAt_cos t).sub_const (Real.cos φ)).const_mul α
    have h2 := ((hasDerivAt_const t (φ ^ 2)).fun_sub (hasDerivAt_pow 2 t)).div_const 2
    have h3 := h1.fun_sub h2
    convert h3 using 1
    norm_num
    ring
  have hφ_zero : h φ = 0 := by simp [h]
  suffices 0 ≤ h θ by
    dsimp [h, α] at this
    linarith
  rcases eq_or_lt_of_le hφ0 with rfl | hφpos
  · have hα : α = 1 := by simp [α]
    have hmono : MonotoneOn h (Icc 0 (Real.pi / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
        (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hderiv t).deriv, hα, one_mul]
          rw [interior_Icc] at ht
          linarith [Real.sin_le ht.1.le])
    rw [← hφ_zero]
    exact hmono ⟨le_rfl, by positivity⟩ ⟨hθ0, hθpi⟩ hθ0
  · have hα : α = φ / Real.sin φ := by
      simp [α, shkSinc_of_ne_zero hφpos.ne']
    rcases le_total θ φ with hle | hge
    · have hanti : AntitoneOn h (Icc 0 φ) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 φ)
          (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            rw [(hderiv t).deriv, hα]
            rw [interior_Icc] at ht
            have hst : 0 < Real.sin t :=
              Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_le (hφpi.trans (by linarith [Real.pi_pos])))
            have hrat := monotoneOn_div_sin ⟨ht.1, ht.2.le.trans hφpi⟩ ⟨hφpos, hφpi⟩ ht.2.le
            have hmul := (div_le_iff₀ hst).mp hrat
            linarith)
      rw [← hφ_zero]
      exact hanti ⟨hθ0, hle⟩ ⟨hφ0, le_rfl⟩ hle
    · have hmono : MonotoneOn h (Icc φ (Real.pi / 2)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc φ (Real.pi / 2))
          (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            rw [(hderiv t).deriv, hα]
            rw [interior_Icc] at ht
            have hst : 0 < Real.sin t :=
              Real.sin_pos_of_pos_of_lt_pi (hφpos.trans ht.1)
                (ht.2.trans (by linarith [Real.pi_pos]))
            have hrat := monotoneOn_div_sin ⟨hφpos, hφpi⟩ ⟨hφpos.trans ht.1, ht.2.le⟩ ht.1.le
            have hmul := (le_div_iff₀ hst).mp hrat
            linarith)
      rw [← hφ_zero]
      exact hmono ⟨le_rfl, hφpi⟩ ⟨hge, hθpi⟩ hge

end EVIPaper.Sec8
