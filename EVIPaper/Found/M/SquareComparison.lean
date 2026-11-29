module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.SquareIntegral

/-! Author: codex. Comparing square-root integrals through the measurable difference
of two nonnegative functions. The dominating transport cost need not be measurable. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory
open scoped ENNReal

/-- The difference of two nonnegative square-root integrals is bounded by the
square-root integral of their pointwise difference. All three integrals are finite. -/
theorem abs_sqrt_lintegral_sq_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hf₀ : ∀ w, 0 ≤ f w) (hg₀ : ∀ w, 0 ≤ g w)
    (hfint : (∫⁻ w, ENNReal.ofReal (f w ^ 2) ∂μ) ≠ ⊤)
    (hgint : (∫⁻ w, ENNReal.ofReal (g w ^ 2) ∂μ) ≠ ⊤)
    (hdint : (∫⁻ w, ENNReal.ofReal (|f w - g w| ^ 2) ∂μ) ≠ ⊤) :
    |Real.sqrt (∫⁻ w, ENNReal.ofReal (f w ^ 2) ∂μ).toReal -
      Real.sqrt (∫⁻ w, ENNReal.ofReal (g w ^ 2) ∂μ).toReal| ≤
        Real.sqrt (∫⁻ w, ENNReal.ofReal (|f w - g w| ^ 2) ∂μ).toReal := by
  have hd : AEMeasurable (fun w ↦ |f w - g w|) μ := (hf.sub hg).abs
  have hfg := sqrt_lintegral_sq_le_add hg hd hg₀
    (fun w ↦ abs_nonneg (f w - g w)) hf₀
    (fun w ↦ by linarith [le_abs_self (f w - g w)]) hgint hdint
  have hgf := sqrt_lintegral_sq_le_add hf hd hf₀
    (fun w ↦ abs_nonneg (f w - g w)) hg₀
    (fun w ↦ by linarith [neg_le_abs (f w - g w)]) hfint hdint
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end EVIPaper
