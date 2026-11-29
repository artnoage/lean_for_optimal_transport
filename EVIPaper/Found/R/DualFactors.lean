module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib

/-!
# Exponential factors of the HK dual potentials

codex, 2026-11-21. The logarithmic constraint in LMS23 (2.36) yields the
clipped cosine product in (2.40) at pairs where both exponential factors are
finite. At the angular cutoff the bound also allows zero factors.
-/

@[expose] public section

namespace EVIPaper

open scoped ENNReal

/-- Source exponential in the scaled entropy–transport duality. -/
noncomputable def dualSourceFactor (τ : ℝ) (a : EReal) : ℝ≥0∞ :=
  EReal.exp (((2 * τ : ℝ) : EReal) * a)

/-- Target exponential in the scaled entropy–transport duality. -/
noncomputable def dualTargetFactor (τ : ℝ) (b : EReal) : ℝ≥0∞ :=
  EReal.exp (((-(2 * τ) : ℝ) : EReal) * b)

@[fun_prop] theorem measurable_dualSourceFactor (τ : ℝ) : Measurable (dualSourceFactor τ) := by
  unfold dualSourceFactor
  fun_prop

@[fun_prop] theorem measurable_dualTargetFactor (τ : ℝ) : Measurable (dualTargetFactor τ) := by
  unfold dualTargetFactor
  fun_prop

/-- Short-distance logarithmic admissibility implies the clipped-cosine product
bound whenever the two exponential factors are finite. -/
theorem cos_sq_le_dualFactor_product {τ d : ℝ} {a b : EReal}
    (hτ : 0 < τ) (hd : 0 ≤ d)
    (hA : dualSourceFactor τ a ≠ ⊤) (hB : dualTargetFactor τ b ≠ ⊤)
    (hadm : d < Real.pi / 2 → b ≤ a + ((-Real.log (Real.cos d) / τ : ℝ) : EReal)) :
    Real.cos (min d (Real.pi / 2)) ^ 2 ≤
      (dualSourceFactor τ a).toReal * (dualTargetFactor τ b).toReal := by
  by_cases hshort : d < Real.pi / 2
  · have h := hadm hshort
    have hτ₂ : 0 < 2 * τ := by positivity
    have ha : a ≠ ⊤ := by
      rintro rfl
      exact hA (by rw [dualSourceFactor, EReal.coe_mul_top_of_pos hτ₂, EReal.exp_top])
    have hb : b ≠ ⊥ := by
      rintro rfl
      exact hB (by rw [dualTargetFactor, EReal.coe_mul_bot_of_neg (neg_lt_zero.mpr hτ₂),
        EReal.exp_top])
    have ha' : a ≠ ⊥ := by
      rintro rfl
      exact hb (by simpa using h)
    have hb' : b ≠ ⊤ := by
      rintro rfl
      exact EReal.add_ne_top ha (EReal.coe_ne_top _) (top_le_iff.mp h)
    lift a to ℝ using ⟨ha, ha'⟩
    lift b to ℝ using ⟨hb', hb⟩
    have hreal : b ≤ a + -Real.log (Real.cos d) / τ := by exact_mod_cast h
    have hmul : (b - a) * τ ≤ -Real.log (Real.cos d) :=
      (le_div_iff₀ hτ).mp (by linarith)
    have hcos : 0 < Real.cos d :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hshort⟩
    rw [min_eq_left hshort.le]
    calc
      Real.cos d ^ 2 = Real.exp (2 * Real.log (Real.cos d)) := by
        rw [two_mul, Real.exp_add, Real.exp_log hcos, pow_two]
      _ ≤ Real.exp ((2 * τ) * a + (-(2 * τ)) * b) :=
        Real.exp_le_exp.mpr (by nlinarith [hmul])
      _ = _ := by
        simp only [dualSourceFactor, dualTargetFactor, ← EReal.coe_mul, EReal.exp_coe,
          ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.exp_add]
  · rw [min_eq_right (le_of_not_gt hshort), Real.cos_pi_div_two, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- The same admissibility estimate in the nonnegative extended reals. -/
theorem ofReal_cos_sq_le_dualFactor_product {τ d : ℝ} {a b : EReal}
    (hτ : 0 < τ) (hd : 0 ≤ d)
    (hA : dualSourceFactor τ a ≠ ⊤) (hB : dualTargetFactor τ b ≠ ⊤)
    (hadm : d < Real.pi / 2 → b ≤ a + ((-Real.log (Real.cos d) / τ : ℝ) : EReal)) :
    ENNReal.ofReal (Real.cos (min d (Real.pi / 2)) ^ 2) ≤
      dualSourceFactor τ a * dualTargetFactor τ b := by
  apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hA hB)).mp
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul] using
    cos_sq_le_dualFactor_product hτ hd hA hB hadm

end EVIPaper
