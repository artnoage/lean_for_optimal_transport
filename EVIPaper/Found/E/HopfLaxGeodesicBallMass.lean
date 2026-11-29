module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicResidual
public import EVIPaper.Found.M.TransportGrowthBall
import Mathlib.Tactic

/-!
Author: codex. Endpoint ball-mass bounds along an actual finite-dimensional HK geodesic.

The midpoint characteristic represents every time in the closed interval. Zero ordinary
residuals and the endpoint displacement bound give positive endpoint factors, while the
nonnegative polar cross term gives the factor four on either half of the interval.
-/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual characteristic squared growth dominates the two endpoint-square terms
when its endpoint base distance is at most `π/2`. The source time is arbitrary. -/
theorem hopfLaxCharacteristicGrowth_sq_endpoint_lower {s t : ℝ} (u : E → EReal) (x : E)
    (ht : t ∈ Icc (0 : ℝ) 1)
    (h₀ : 0 < hopfLaxCharFactor (0 - s) (forwardHopfLax s u x).toReal)
    (h₁ : 0 < hopfLaxCharFactor (1 - s) (forwardHopfLax s u x).toReal)
    (hd : dist (hopfLaxCharacteristicMap s 0 u x)
      (hopfLaxCharacteristicMap s 1 u x) ≤ Real.pi / 2) :
    (1 - t) ^ 2 * hopfLaxCharacteristicGrowth s 0 u x ^ 2 +
      t ^ 2 * hopfLaxCharacteristicGrowth s 1 u x ^ 2 ≤
        hopfLaxCharacteristicGrowth s t u x ^ 2 := by
  have hh := hopfLaxCharGrowth_sq_chord_lower (hopfLaxContactGradient s u x) x ht h₀.le h₁.le
    (fun hz ↦ (h₀.ne' hz).elim) (fun hz ↦ (h₁.ne' hz).elim) hd
  rw [show (1 - t) * (0 - s) + t * (1 - s) = t - s by ring] at hh
  exact hh

private theorem endpoint_sq_le_four {q₀ q₁ q t : ℝ}
    (h : (1 - t) ^ 2 * q₀ ^ 2 + t ^ 2 * q₁ ^ 2 ≤ q ^ 2) :
    (t ≤ 1 / 2 → q₀ ^ 2 ≤ 4 * q ^ 2) ∧
      (1 / 2 ≤ t → q₁ ^ 2 ≤ 4 * q ^ 2) := by
  constructor
  · intro ht'
    have he : 1 / 4 ≤ (1 - t) ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hm := mul_le_mul_of_nonneg_right he (sq_nonneg q₀)
    nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg q₁)]
  · intro ht'
    have he : 1 / 4 ≤ t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hm := mul_le_mul_of_nonneg_right he (sq_nonneg q₁)
    nlinarith [mul_nonneg (sq_nonneg (1 - t)) (sq_nonneg q₀)]

private theorem toNNReal_sq_le_four {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : p ^ 2 ≤ 4 * q ^ 2) :
    (p.toNNReal : ℝ≥0∞) ^ 2 ≤ (4 : ℝ≥0∞) * (q.toNNReal : ℝ≥0∞) ^ 2 := by
  have hh : (p.toNNReal : ℝ) ^ 2 ≤ (4 : ℝ) * (q.toNNReal : ℝ) ^ 2 := by
    simpa only [Real.coe_toNNReal _ hp, Real.coe_toNNReal _ hq] using h
  exact_mod_cast hh

namespace LogEntropyTransport.IsTightOptimalDualPair

variable [MeasurableSpace E] [BorelSpace E] {γ : ℝ → HKMeasure E} {f g : E → EReal}
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {D : ℝ} (hD : D ≤ Real.pi / 2)
    (hends : ∀ η : OrdinaryPlan (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure,
      (∀ π : OrdinaryPlan (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure,
        objective (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure η.1 ≤
          objective (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure π.1) →
      (γ 0).toFiniteMeasure.toMeasure.singularPart η.1.toMeasure.fst = 0 ∧
      (γ 1).toFiniteMeasure.toMeasure.singularPart η.1.toMeasure.snd = 0 ∧
      ∀ᵐ q ∂η.1.toMeasure, dist q.1 q.2 ≤ D)

include h hγ hD hends

/-- On either half of the closed interval, the corresponding endpoint ball has mass
at most four times the intermediate mass of the ball enlarged by `D`. This includes
zero measures, zero or negative radii, equality at `D = π/2`, and both endpoint times. -/
theorem ball_mass_endpoints_ennreal (y : E) (ρ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t ≤ 1 / 2 → (γ 0).toFiniteMeasure.toMeasure (Metric.ball y ρ) ≤
      4 * (γ t).toFiniteMeasure.toMeasure (Metric.ball y (ρ + D))) ∧
    (1 / 2 ≤ t → (γ 1).toFiniteMeasure.toMeasure (Metric.ball y ρ) ≤
      4 * (γ t).toFiniteMeasure.toMeasure (Metric.ball y (ρ + D))) := by
  let u := fun x ↦ dualSourcePotential 1 (f x)
  let T := fun r ↦ hopfLaxCharacteristicMap (1 / 2) r u
  let q := fun r x ↦ (hopfLaxCharacteristicGrowth (1 / 2) r u x).toNNReal
  let μ := (γ (1 / 2)).toFiniteMeasure.toMeasure
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf' : (1 / 2 : ℝ) < 1 := by norm_num
  have hu (x : E) : ((-1 / 2 : ℝ) : EReal) ≤ u x :=
    half_floor_le_dualSourcePotential_one (f x)
  have hT (r : ℝ) : Measurable (T r) :=
    measurable_hopfLaxCharacteristicMap hhalf hhalf' hu r
  have himage {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
      transportGrowthMeasure μ (T r) (q r) = (γ r).toFiniteMeasure.toMeasure :=
    (h.characteristic_monge hγ hhalf hhalf' hr).weightedImage
  have hg := h.ae_characteristic_endpoints_of_zero_residual hγ hhalf hhalf' hends
  have hbound : ∀ᵐ x ∂μ,
      ((t ≤ 1 / 2 → (q 0 x : ℝ≥0∞) ^ 2 ≤ 4 * (q t x : ℝ≥0∞) ^ 2) ∧
        (1 / 2 ≤ t → (q 1 x : ℝ≥0∞) ^ 2 ≤ 4 * (q t x : ℝ≥0∞) ^ 2)) ∧
      dist (T 0 x) (T t x) ≤ D ∧ dist (T 1 x) (T t x) ≤ D := by
    filter_upwards [hg] with x hx
    have hlo := hopfLaxCharacteristicGrowth_sq_endpoint_lower u x ht hx.2.1 hx.2.2.1
      (hx.2.2.2.2.2.trans hD)
    have hw := endpoint_sq_le_four hlo
    have hi := (hopfLaxCharacteristic_interval_of_endpoint_bounds u x hx.2.1 hx.2.2.1
      hx.2.2.2.2.2).2
    refine ⟨⟨fun ht' ↦ ?_, fun ht' ↦ ?_⟩, hi 0 (by simp) t ht, hi 1 (by simp) t ht⟩
    · exact toNNReal_sq_le_four (hopfLaxCharGrowth_nonneg _ _ _)
        (hopfLaxCharGrowth_nonneg _ _ _) (hw.1 ht')
    · exact toNNReal_sq_le_four (hopfLaxCharGrowth_nonneg _ _ _)
        (hopfLaxCharGrowth_nonneg _ _ _) (hw.2 ht')
  constructor
  · intro ht'
    rw [← himage (by simp : (0 : ℝ) ∈ Icc 0 1), ← himage ht]
    exact transportGrowthMeasure_ball_le_mul μ (C := 4) (hT 0) (hT t)
      (hbound.mono fun _ hx ↦ hx.1.1 ht') (hbound.mono fun _ hx ↦ hx.2.1) y ρ
  · intro ht'
    rw [← himage (by simp : (1 : ℝ) ∈ Icc 0 1), ← himage ht]
    exact transportGrowthMeasure_ball_le_mul μ (C := 4) (hT 1) (hT t)
      (hbound.mono fun _ hx ↦ hx.1.2 ht') (hbound.mono fun _ hx ↦ hx.2.2) y ρ

/-- Real-valued endpoint-to-interior ball comparison on the first half of the interval. -/
theorem ball_mass_left (y : E) (ρ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    (γ 0).toFiniteMeasure.toMeasure.real (Metric.ball y ρ) / 4 ≤
      (γ t).toFiniteMeasure.toMeasure.real (Metric.ball y (ρ + D)) := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
  have hb := (h.ball_mass_endpoints_ennreal hγ hD hends y ρ ht').1 ht.2
  have hf : (4 : ℝ≥0∞) * (γ t).toFiniteMeasure.toMeasure (Metric.ball y (ρ + D)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
  have hr := ENNReal.toReal_mono hf hb
  norm_num only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hr
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  simpa only [Measure.real, mul_comm] using hr

/-- Real-valued endpoint-to-interior ball comparison on the second half of the interval. -/
theorem ball_mass_right (y : E) (ρ : ℝ) {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    (γ 1).toFiniteMeasure.toMeasure.real (Metric.ball y ρ) / 4 ≤
      (γ t).toFiniteMeasure.toMeasure.real (Metric.ball y (ρ + D)) := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1, ht.2⟩
  have hb := (h.ball_mass_endpoints_ennreal hγ hD hends y ρ ht').2 ht.1
  have hf : (4 : ℝ≥0∞) * (γ t).toFiniteMeasure.toMeasure (Metric.ball y (ρ + D)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
  have hr := ENNReal.toReal_mono hf hb
  norm_num only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hr
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  simpa only [Measure.real, mul_comm] using hr

end LogEntropyTransport.IsTightOptimalDualPair
end EVIPaper
