module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# AGS Lemma 8.1.10: Jensen's inequality for convolutions

* `lintegral_mul_enorm_rpow_le`: `(∫ w ‖e‖)^p ≤ (∫ w)^(p−1) ∫ w ‖e‖^p` for a weight `w ≥ 0`, `p ≥ 1` (Hölder).
* `lintegral_conv_div_le`: Lemma 8.1.10, `∫ ‖E ∗ ρ‖^p / (μ ∗ ρ)^(p−1) dν ≤ (∫ ρ dν) ∫ ‖E/μ‖^p dμ` for any
  right-invariant `ν`, s-finite `μ`, vector density `e = E/μ` and kernel `ρ ≥ 0`. The book's perspective
  function `Φ(z, t) = |z|^p / t^(p−1)` is replaced by Hölder's inequality with weight `ρ(x − ·) μ`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace GradientFlows

section ConvolutionJensen

variable {G F : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedAddCommGroup G] [BorelSpace G] [SecondCountableTopology G] [NormedSpace ℝ F] in
/-- Hölder's inequality for the weight `w`: `(∫ w ‖e‖)^p ≤ (∫ w)^(p−1) ∫ w ‖e‖^p`, `p ≥ 1`. -/
theorem lintegral_mul_enorm_rpow_le {μ : Measure G} {w : G → ℝ≥0∞} {e : G → F}
    (hw : AEMeasurable w μ) (he : AEStronglyMeasurable e μ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ y, w y * ‖e y‖ₑ ∂μ) ^ p ≤
      (∫⁻ y, w y ∂μ) ^ (p - 1) * ∫⁻ y, w y * ‖e y‖ₑ ^ p ∂μ := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp
  set q := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  -- `w ‖e‖ = (w^(1/p) ‖e‖) · w^(1/q)`
  have hsplit : ∀ y, w y * ‖e y‖ₑ = (w y ^ (1 / p) * ‖e y‖ₑ) * w y ^ (1 / q) := fun y ↦ by
    rw [mul_comm (w y ^ (1 / p)), mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity)
      (by positivity), hpq.one_div_add_one_div, div_one, ENNReal.rpow_one, mul_comm]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    ((hw.pow_const (1 / p)).mul he.enorm) (hw.pow_const (1 / q))
  simp only [Pi.mul_apply, ← hsplit] at hH
  have h1 : ∀ y, (w y ^ (1 / p) * ‖e y‖ₑ) ^ p = w y * ‖e y‖ₑ ^ p := fun y ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  have h2 : ∀ y, (w y ^ (1 / q)) ^ q = w y := fun y ↦ by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  simp only [h1, h2] at hH
  calc (∫⁻ y, w y * ‖e y‖ₑ ∂μ) ^ p
      ≤ ((∫⁻ y, w y * ‖e y‖ₑ ^ p ∂μ) ^ (1 / p) * (∫⁻ y, w y ∂μ) ^ (1 / q)) ^ p :=
        ENNReal.rpow_le_rpow hH hp0.le
    _ = (∫⁻ y, w y ∂μ) ^ (p - 1) * ∫⁻ y, w y * ‖e y‖ₑ ^ p ∂μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one, mul_comm]
        congr 1
        rw [one_div, ← div_eq_inv_mul, hpq.div_conj_eq_sub_one]

/-- **Lemma 8.1.10** (Jensen's inequality for convolutions). Let `ν` be a right-invariant measure on
`G`, `μ` an s-finite measure, `e` a vector field (the density `E/μ` of the book) and `ρ ≥ 0` a kernel.
With `(μ ∗ ρ)(x) = ∫ ρ(x − y) dμ(y)` and `(E ∗ ρ)(x) = ∫ ρ(x − y) e(y) dμ(y)`,
`∫ ‖E ∗ ρ‖^p / (μ ∗ ρ)^(p−1) dν ≤ (∫ ρ dν) ∫ ‖e‖^p dμ` for `p ≥ 1`. For a normalised kernel this is the
book's `∫ |E∗ρ / μ∗ρ|^p (μ∗ρ) dx ≤ ∫ |E/μ|^p dμ`. No integrability of `e` is assumed: where the Bochner
integral is undefined, the left side only gets smaller. -/
theorem lintegral_conv_div_le (ν : Measure G) [ν.IsAddRightInvariant] [SFinite ν]
    (μ : Measure G) [SFinite μ] {ρ : G → ℝ≥0} (hρ : Measurable ρ) {e : G → F}
    (he : StronglyMeasurable e) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x, ‖∫ y, (ρ (x - y) : ℝ) • e y ∂μ‖ₑ ^ p / (∫⁻ y, (ρ (x - y) : ℝ≥0∞) ∂μ) ^ (p - 1) ∂ν ≤
      (∫⁻ x, (ρ x : ℝ≥0∞) ∂ν) * ∫⁻ y, ‖e y‖ₑ ^ p ∂μ := by
  have hp0 : 0 ≤ p := by linarith
  have hρ2 : Measurable fun z : G × G ↦ (ρ (z.1 - z.2) : ℝ≥0∞) :=
    (measurable_coe_nnreal_ennreal.comp hρ).comp (measurable_fst.sub measurable_snd)
  -- pointwise: the integrand is at most `∫ ρ(x − y) ‖e y‖^p dμ(y)`
  have hpt : ∀ x, ‖∫ y, (ρ (x - y) : ℝ) • e y ∂μ‖ₑ ^ p / (∫⁻ y, (ρ (x - y) : ℝ≥0∞) ∂μ) ^ (p - 1) ≤
      ∫⁻ y, (ρ (x - y) : ℝ≥0∞) * ‖e y‖ₑ ^ p ∂μ := fun x ↦ by
    refine ENNReal.div_le_of_le_mul ?_
    calc ‖∫ y, (ρ (x - y) : ℝ) • e y ∂μ‖ₑ ^ p
        ≤ (∫⁻ y, (ρ (x - y) : ℝ≥0∞) * ‖e y‖ₑ ∂μ) ^ p := by
          refine ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm _).trans_eq ?_) hp0
          refine lintegral_congr fun y ↦ ?_
          rw [enorm_smul, Real.enorm_of_nonneg (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
      _ ≤ _ := lintegral_mul_enorm_rpow_le
          ((measurable_coe_nnreal_ennreal.comp (hρ.comp (measurable_const.sub measurable_id)))).aemeasurable
          he.aestronglyMeasurable hp
      _ = _ := mul_comm _ _
  calc _ ≤ ∫⁻ x, ∫⁻ y, (ρ (x - y) : ℝ≥0∞) * ‖e y‖ₑ ^ p ∂μ ∂ν := lintegral_mono hpt
    _ = ∫⁻ y, ∫⁻ x, (ρ (x - y) : ℝ≥0∞) * ‖e y‖ₑ ^ p ∂ν ∂μ :=
        lintegral_lintegral_swap ((hρ2.mul ((he.enorm.pow_const p).comp measurable_snd)).aemeasurable)
    _ = ∫⁻ y, (∫⁻ x, (ρ x : ℝ≥0∞) ∂ν) * ‖e y‖ₑ ^ p ∂μ := by
        refine lintegral_congr fun y ↦ ?_
        rw [lintegral_mul_const (f := fun x ↦ (ρ (x - y) : ℝ≥0∞)) _
          (measurable_coe_nnreal_ennreal.comp (hρ.comp (measurable_id.sub measurable_const))),
          lintegral_sub_right_eq_self (fun x ↦ (ρ x : ℝ≥0∞)) y]
    _ = _ := lintegral_const_mul _ (he.enorm.pow_const p)

end ConvolutionJensen

end GradientFlows
