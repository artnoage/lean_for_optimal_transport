module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.DualFactors

/-! codex. Equality in the positive short-distance product constraint determines
the additive contact of the original extended logarithmic potentials. -/

@[expose] public section

namespace EVIPaper

open scoped ENNReal

/-- At a short transported pair with finite factors, multiplicative contact
forces both logarithmic potentials to be real and fixes their difference. -/
theorem exists_real_dual_contact_of_factor_eq {τ d : ℝ} {a b : EReal}
    (hτ : 0 < τ) (hd : 0 ≤ d) (hshort : d < Real.pi / 2)
    (hA : dualSourceFactor τ a ≠ ⊤) (hB : dualTargetFactor τ b ≠ ⊤)
    (hprod : dualSourceFactor τ a * dualTargetFactor τ b = ENNReal.ofReal (Real.cos d ^ 2)) :
    ∃ u v : ℝ, a = (u : EReal) ∧ b = (v : EReal) ∧ v - u = -Real.log (Real.cos d) / τ := by
  have hc : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hshort⟩
  have h₂ : 0 < 2 * τ := by positivity
  have hn := (hprod.trans_ne (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc)).ne')
  have ha : a ≠ ⊤ := by
    rintro rfl
    exact hA (by rw [dualSourceFactor, EReal.coe_mul_top_of_pos h₂, EReal.exp_top])
  have hb : b ≠ ⊥ := by
    rintro rfl
    exact hB (by rw [dualTargetFactor, EReal.coe_mul_bot_of_neg (neg_lt_zero.mpr h₂), EReal.exp_top])
  have ha' : a ≠ ⊥ := by
    rintro rfl
    apply hn
    rw [dualSourceFactor, EReal.coe_mul_bot_of_pos h₂, EReal.exp_bot, zero_mul]
  have hb' : b ≠ ⊤ := by
    rintro rfl
    apply hn
    rw [dualTargetFactor, EReal.coe_mul_top_of_neg (neg_lt_zero.mpr h₂), EReal.exp_bot, mul_zero]
  lift a to ℝ using ⟨ha,ha'⟩
  lift b to ℝ using ⟨hb',hb⟩
  refine ⟨a,b,rfl,rfl,(eq_div_iff hτ.ne').2 ?_⟩
  have he := congrArg ENNReal.toReal hprod
  simp only [dualSourceFactor, dualTargetFactor, ← EReal.coe_mul, EReal.exp_coe,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _), ← Real.exp_add] at he
  have hl := congrArg Real.log he
  rw [Real.log_exp, Real.log_pow] at hl
  push_cast at hl
  linarith only [hl]

end EVIPaper
