module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! Author: codex. First and second derivatives of the radial cosine on a unit line. -/

@[expose] public section
namespace EVIPaper

private theorem radialCosineLine_pos (c : ℝ) {B : ℝ} (hB : 0 < B) :
    let R (s : ℝ) := Real.sqrt ((s + c) ^ 2 + B)
    ∃ k₁ k₂ : ℝ → ℝ, (∀ s, HasDerivAt (fun r ↦ Real.cos (R r)) (k₁ s) s) ∧
      (∀ s, HasDerivAt k₁ (k₂ s) s) ∧ ∀ s, -2 ≤ k₂ s + Real.cos (R s) := by
  intro R
  let v (s : ℝ) := (s + c) / R s
  let w (s : ℝ) := B / R s ^ 2
  have hpos (s : ℝ) : 0 < R s := Real.sqrt_pos.mpr (by positivity)
  have hsq (s : ℝ) : R s ^ 2 = (s + c) ^ 2 + B := Real.sq_sqrt (by positivity)
  have hvw (s : ℝ) : v s ^ 2 + w s = 1 := by
    dsimp only [v, w]
    rw [div_pow, ← add_div, ← hsq s, div_self (pow_ne_zero _ (hpos s).ne')]
  have hlin (s : ℝ) : HasDerivAt (fun r ↦ r + c) 1 s := (hasDerivAt_id s).add_const c
  have hR (s : ℝ) : HasDerivAt R (v s) s := by
    have hg : HasDerivAt (fun r ↦ (r + c) ^ 2 + B) (2 * (s + c)) s := by
      simpa using ((hlin s).pow 2).add_const B
    have hcomp := (Real.hasDerivAt_sqrt (by positivity : (s + c) ^ 2 + B ≠ 0)).comp s hg
    change HasDerivAt R ((1 / (2 * R s)) * (2 * (s + c))) s at hcomp
    convert hcomp using 1
    dsimp only [v]
    field_simp [(hpos s).ne']
  have hv (s : ℝ) : HasDerivAt v (w s / R s) s := by
    convert (hlin s).div (hR s) (hpos s).ne' using 1
    dsimp only [v, w]
    field_simp [(hpos s).ne']
    nlinarith only [hsq s]
  let k₁ (s : ℝ) := -Real.sin (R s) * v s
  let k₂ (s : ℝ) := w s * (Real.cos (R s) - Real.sin (R s) / R s) - Real.cos (R s)
  refine ⟨k₁, k₂, fun s ↦ (hR s).cos, ?_, ?_⟩
  · intro s
    convert (hR s).sin.fun_neg.mul (hv s) using 1
    dsimp only [k₂]
    simp only [div_eq_mul_inv]
    linear_combination Real.cos (R s) * hvw s
  · intro s
    dsimp only [k₂]
    rw [sub_add_cancel]
    have hw0 : 0 ≤ w s := div_nonneg hB.le (sq_nonneg _)
    have hw1 : w s ≤ 1 := by linarith only [hvw s, sq_nonneg (v s)]
    have hsin : Real.sin (R s) / R s ≤ 1 := (div_le_one (hpos s)).mpr (Real.sin_le (hpos s).le)
    have hsc : -2 ≤ Real.cos (R s) - Real.sin (R s) / R s := by
      linarith only [Real.neg_one_le_cos (R s), hsin]
    exact (show -2 ≤ w s * -2 by linarith only [hw1]).trans (mul_le_mul_of_nonneg_left hsc hw0)

/-- Along any unit affine line, the radial cosine has two derivatives everywhere and
its second derivative plus the cosine is bounded below by `-2`, including at the origin. -/
theorem radialCosineLine_derivatives {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b e : E) (he : ‖e‖ = 1) :
    ∃ k₁ k₂ : ℝ → ℝ, (∀ s, HasDerivAt (fun r : ℝ ↦ Real.cos ‖b + r • e‖) (k₁ s) s) ∧
      (∀ s, HasDerivAt k₁ (k₂ s) s) ∧ ∀ s, -2 ≤ k₂ s + Real.cos ‖b + s • e‖ := by
  let c := inner ℝ b e
  let B := ‖b‖ ^ 2 - c ^ 2
  have hsq (s : ℝ) : ‖b + s • e‖ ^ 2 = (s + c) ^ 2 + B := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
    dsimp only [B, c]
    ring
  have hB : 0 ≤ B := (sq_nonneg ‖b + (-c) • e‖).trans_eq (by simpa using hsq (-c))
  have hR (s : ℝ) : ‖b + s • e‖ = Real.sqrt ((s + c) ^ 2 + B) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rcases hB.eq_or_lt with hzero | hpos
  · have hk (s : ℝ) : Real.cos ‖b + s • e‖ = Real.cos (s + c) := by
      rw [hR, ← hzero, add_zero, Real.sqrt_sq_eq_abs, Real.cos_abs]
    simp only [hk]
    refine ⟨fun s ↦ -Real.sin (s + c), fun s ↦ -Real.cos (s + c), ?_, ?_, ?_⟩
    · intro s
      simpa using ((hasDerivAt_id s).add_const c).cos
    · intro s
      simpa using ((hasDerivAt_id s).add_const c).sin.fun_neg
    · intro s
      linarith
  · simp only [hR]
    exact radialCosineLine_pos c hpos

end EVIPaper
