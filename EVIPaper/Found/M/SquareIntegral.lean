module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib

/-! Author: codex. The square-integral triangle bound, specialized from Mathlib's
extended-nonnegative Minkowski inequality. Finiteness is checked before real conversion;
zero integrals need no separate division or positivity assumption. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A nonnegative function dominated by `f + g` satisfies the real square-root integral
bound. Only the two majorants must be measurable and have finite squared integrals. -/
theorem sqrt_lintegral_sq_le_add {f g h : Ω → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hf₀ : ∀ w, 0 ≤ f w) (hg₀ : ∀ w, 0 ≤ g w) (hh₀ : ∀ w, 0 ≤ h w)
    (hle : ∀ w, h w ≤ f w + g w)
    (hfint : (∫⁻ w, ENNReal.ofReal (f w ^ 2) ∂μ) ≠ ⊤)
    (hgint : (∫⁻ w, ENNReal.ofReal (g w ^ 2) ∂μ) ≠ ⊤) :
    Real.sqrt (∫⁻ w, ENNReal.ofReal (h w ^ 2) ∂μ).toReal ≤
      Real.sqrt (∫⁻ w, ENNReal.ofReal (f w ^ 2) ∂μ).toReal +
        Real.sqrt (∫⁻ w, ENNReal.ofReal (g w ^ 2) ∂μ).toReal := by
  have hM := ENNReal.lintegral_Lp_add_le hf.ennreal_ofReal hg.ennreal_ofReal
    (by norm_num : (1 : ℝ) ≤ 2)
  simp only [Pi.add_apply, ENNReal.rpow_two,
    ← ENNReal.ofReal_add (hf₀ _) (hg₀ _),
    ← ENNReal.ofReal_pow (add_nonneg (hf₀ _) (hg₀ _)),
    ← ENNReal.ofReal_pow (hf₀ _), ← ENNReal.ofReal_pow (hg₀ _)] at hM
  have hsq : (∫⁻ w, ENNReal.ofReal (h w ^ 2) ∂μ) ≤
      ∫⁻ w, ENNReal.ofReal ((f w + g w) ^ 2) ∂μ := by
    apply lintegral_mono
    intro w
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hh₀ w) (hle w) 2)
  have hroot := (ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans hM
  have hft := ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hfint
  have hgt := ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hgint
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hft, hgt⟩) hroot
  simpa only [ENNReal.toReal_add hft hgt, ← ENNReal.toReal_rpow,
    ← Real.sqrt_eq_rpow] using hreal

end EVIPaper
