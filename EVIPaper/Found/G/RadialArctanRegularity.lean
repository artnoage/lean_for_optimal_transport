module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.RadialTrigonometry
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! codex. The radial arctangent is 1-Lipschitz on real inner-product spaces. -/

@[expose] public section

namespace EVIPaper

open scoped InnerProductSpace

private theorem lipschitzWith_real_arctan : LipschitzWith 1 Real.arctan := by
  apply lipschitzWith_of_nnnorm_deriv_le Real.differentiable_arctan
  intro x
  change ‖deriv Real.arctan x‖ ≤ (1 : ℝ)
  rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by nlinarith [sq_nonneg x]) (by positivity)

/-- Applying arctangent to the radius while fixing each ray decreases distances. -/
theorem lipschitzWith_radialArctan {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    LipschitzWith 1 (radialArctan : E → E) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  let k (v : E) := Real.arctan ‖v‖ / ‖v‖
  have hk (v : E) : 0 ≤ k v := div_nonneg (Real.arctan_nonneg.mpr (norm_nonneg v)) (norm_nonneg v)
  have hk₁ (v : E) : k v ≤ 1 :=
    div_le_one_of_le₀ (Real.arctan_le_self (norm_nonneg v)) (norm_nonneg v)
  have hkr (v : E) : k v * ‖v‖ = Real.arctan ‖v‖ := by
    by_cases h : v = 0
    · simp [h]
    exact div_mul_cancel₀ _ (norm_pos_iff.mpr h).ne'
  have hrad := lipschitzWith_real_arctan.dist_le_mul ‖x‖ ‖y‖
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hrad
  have hrad₂ := (sq_le_sq).mpr hrad
  have hang : 0 ≤ ‖x‖ * ‖y‖ - ⟪x, y⟫_ℝ := sub_nonneg.mpr (real_inner_le_norm x y)
  have hkk : k x * k y ≤ 1 := (mul_le_mul_of_nonneg_right (hk₁ x) (hk y)).trans
    (by simpa only [one_mul] using hk₁ y)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖radialArctan x - radialArctan y‖ ^ 2 =
        (Real.arctan ‖x‖ - Real.arctan ‖y‖) ^ 2 + 2 * (k x * k y) * (‖x‖ * ‖y‖ - ⟪x, y⟫_ℝ) := by
      rw [norm_sub_sq_real, norm_radialArctan, norm_radialArctan]
      change _ - 2 * ⟪k x • x, k y • y⟫_ℝ + _ = _
      rw [real_inner_smul_left, real_inner_smul_right, ← hkr x, ← hkr y]
      ring
    _ ≤ (‖x‖ - ‖y‖) ^ 2 + 2 * (‖x‖ * ‖y‖ - ⟪x, y⟫_ℝ) := by
      apply add_le_add hrad₂
      exact mul_le_mul_of_nonneg_right (by linarith only [hkk]) hang
    _ = ‖x - y‖ ^ 2 := by rw [norm_sub_sq_real]; ring

end EVIPaper
