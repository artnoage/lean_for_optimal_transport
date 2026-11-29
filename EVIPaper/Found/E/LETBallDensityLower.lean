module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETOptimalDensities
import Mathlib.Tactic

/-! Author: codex. Lower bounds for both marginal densities of an ordinary LET optimizer
from lower bounds on the opposite endpoint's ball masses. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]

/-- Integrating a row of the contact inequality on the ball bounds its fixed endpoint factor.
The estimate only uses the total marginal mass and also applies if the marginal has
a singular part. -/
theorem cos_sq_mul_ball_div_le_of_ae_product (μ m : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure m] (y : X) {r c M w : ℝ} (hr : 0 < r) (hrπ : r < Real.pi / 2)
    (hM : 0 < M) (hw : 0 ≤ w) (hm : m.real univ ≤ M) (hball : c ≤ μ.real (Metric.ball y r))
    (hprod : ∀ᵐ x ∂μ, hopfLaxCos (dist x y) ^ 2 ≤ (m.rnDeriv μ x).toReal * w) :
    Real.cos r ^ 2 * c / M ≤ w := by
  let B := Metric.ball y r
  have hcos : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [Real.pi_pos, hr], hrπ.le⟩
  have hrow : ∀ᵐ x ∂μ, x ∈ B → Real.cos r ^ 2 ≤ (m.rnDeriv μ x).toReal * w := by
    filter_upwards [hprod] with x hx
    intro hxB
    have hd : dist x y < r := Metric.mem_ball.mp hxB
    apply le_trans _ hx
    rw [hopfLaxCos, min_eq_left (hd.trans hrπ).le]
    exact pow_le_pow_left₀ hcos
      (Real.cos_le_cos_of_nonneg_of_le_pi dist_nonneg (by linarith only [hrπ, Real.pi_pos]) hd.le) 2
  have hint : IntegrableOn (fun x ↦ (m.rnDeriv μ x).toReal) B μ :=
    Measure.integrableOn_toReal_rnDeriv (measure_ne_top m B)
  have hmass : (∫ x in B, (m.rnDeriv μ x).toReal ∂μ) ≤ M :=
    (Measure.setIntegral_toReal_rnDeriv_le (measure_ne_top m B)).trans
      ((measureReal_mono (subset_univ B)).trans hm)
  apply (div_le_iff₀ hM).mpr
  calc
    Real.cos r ^ 2 * c ≤ Real.cos r ^ 2 * μ.real B :=
      mul_le_mul_of_nonneg_left hball (sq_nonneg _)
    _ = ∫ _ in B, Real.cos r ^ 2 ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in B, (m.rnDeriv μ x).toReal * w ∂μ :=
      setIntegral_mono_on_ae (integrable_const _) (hint.mul_const w)
        Metric.isOpen_ball.measurableSet hrow
    _ ≤ M * w := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right hmass hw
    _ = w * M := mul_comm _ _

variable [SecondCountableTopology X] {μ ν : FiniteMeasure X}

/-- Any ordinary LET minimizer has Borel conull endpoint density sets on which both lower
bounds hold at every point. The opposite endpoint supplies the ball mass at that point. -/
theorem exists_optimal_density_sets_ball_lower (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1)
    {r c M : ℝ} (hr : 0 < r) (hrπ : r < Real.pi / 2) (hM : 0 < M)
    (hμ : μ.toMeasure.real univ ≤ M) (hν : ν.toMeasure.real univ ≤ M)
    (hballμ : ∀ y ∈ ν.toMeasure.support, c ≤ μ.toMeasure.real (Metric.ball y r))
    (hballν : ∀ x ∈ μ.toMeasure.support, c ≤ ν.toMeasure.real (Metric.ball x r)) :
    ∃ A B, IsEndpointDensitySet μ ν γ.1.toMeasure.fst A ∧
      IsEndpointDensitySet ν μ γ.1.toMeasure.snd B ∧
      (∀ x ∈ A, Real.cos r ^ 2 * c / M ≤ (γ.1.toMeasure.fst.rnDeriv μ x).toReal) ∧
      ∀ y ∈ B, Real.cos r ^ 2 * c / M ≤ (γ.1.toMeasure.snd.rnDeriv ν y).toReal := by
  obtain ⟨A, B, hA, hB, hprod, _⟩ := exists_optimal_density_sets γ hmin
  have hplan : γ.1.toMeasure.real univ ≤ M := by
    linarith only [hkDistance_sq_add_twice_mass_of_minimizes γ hmin,
      sq_nonneg (hkDistance ⟨μ⟩ ⟨ν⟩), hμ, hν]
  have hp (x : X) (hx : x ∈ A) (y : X) (hy : y ∈ B) :
      hopfLaxCos (dist x y) ^ 2 ≤
        (γ.1.toMeasure.fst.rnDeriv μ x).toReal * (γ.1.toMeasure.snd.rnDeriv ν y).toReal := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (hA.finite x hx) (hB.finite y hy)) (hprod x hx y hy)
  refine ⟨A, B, hA, hB, ?_, ?_⟩
  · intro x hx
    apply cos_sq_mul_ball_div_le_of_ae_product ν γ.1.toMeasure.snd x hr hrπ hM ENNReal.toReal_nonneg
      (by simpa only [measureReal_def, Measure.snd_univ] using hplan)
      (hballν x (hA.subset_support hx))
    exact (show ∀ᵐ y ∂ν.toMeasure, y ∈ B from hB.conull).mono fun y hy ↦ by
      simpa only [dist_comm y x, mul_comm (γ.1.toMeasure.snd.rnDeriv ν y).toReal] using hp x hx y hy
  · intro y hy
    apply cos_sq_mul_ball_div_le_of_ae_product μ γ.1.toMeasure.fst y hr hrπ hM ENNReal.toReal_nonneg
      (by simpa only [measureReal_def, Measure.fst_univ] using hplan)
      (hballμ y (hB.subset_support hy))
    exact (show ∀ᵐ x ∂μ.toMeasure, x ∈ A from hA.conull).mono fun x hx ↦ hp x hx y hy

/-- Opposite-support ball mass floors imply a common almost-everywhere lower bound for
the two canonical marginal densities. -/
theorem ae_rnDeriv_lower_of_minimizes_ball (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1)
    {r c M : ℝ} (hr : 0 < r) (hrπ : r < Real.pi / 2) (hM : 0 < M)
    (hμ : μ.toMeasure.real univ ≤ M) (hν : ν.toMeasure.real univ ≤ M)
    (hballμ : ∀ y ∈ ν.toMeasure.support, c ≤ μ.toMeasure.real (Metric.ball y r))
    (hballν : ∀ x ∈ μ.toMeasure.support, c ≤ ν.toMeasure.real (Metric.ball x r)) :
    (∀ᵐ x ∂μ.toMeasure, Real.cos r ^ 2 * c / M ≤ (γ.1.toMeasure.fst.rnDeriv μ x).toReal) ∧
    ∀ᵐ y ∂ν.toMeasure, Real.cos r ^ 2 * c / M ≤ (γ.1.toMeasure.snd.rnDeriv ν y).toReal := by
  obtain ⟨A, B, hA, hB, h₀, h₁⟩ :=
    exists_optimal_density_sets_ball_lower γ hmin hr hrπ hM hμ hν hballμ hballν
  exact ⟨(show ∀ᵐ x ∂μ.toMeasure, x ∈ A from hA.conull).mono h₀,
    (show ∀ᵐ y ∂ν.toMeasure, y ∈ B from hB.conull).mono h₁⟩

end EVIPaper.LogEntropyTransport
