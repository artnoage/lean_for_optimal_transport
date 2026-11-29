module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.BallMassBounds
public import EVIPaper.Sec5.RecoveryDensityClass

/-! codex. The real-parameter density classes of the compact HK geometry and their
uniform mass estimates on every measurable subset. -/

@[expose] public section
namespace EVIPaper.Sec5

open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] (m : Measure X)

/-- The class of finite measures with density between δ and its reciprocal. -/
def symmetricDensityClass [SigmaFinite m] (δ : ℝ) : Set (HKMeasure X) :=
  {μ | μ.toFiniteMeasure.toMeasure ≪ m ∧ ∀ᵐ x ∂m, measureDensity μ m x ∈ Icc δ δ⁻¹}

theorem mem_symmetricDensityClass_iff_recovery [SigmaFinite m] (j : ℕ) (μ : HKMeasure X) :
    μ ∈ symmetricDensityClass m (1 / ((j : ℝ) + 2)) ↔ recoveryDensityClass m j μ := by
  simp only [symmetricDensityClass, mem_ofPred_eq, recoveryDensityClass, one_div, inv_inv, mem_Icc]

/-- An endpoint density band gives the same two-sided comparison on each measurable set. -/
theorem measureReal_bounds_of_symmetricDensityClass [IsFiniteMeasure m] {δ : ℝ} {μ : HKMeasure X}
    (hμ : μ ∈ symmetricDensityClass m δ) (A : Set X) (hA : MeasurableSet A) :
    δ * m.real A ≤ μ.toFiniteMeasure.toMeasure.real A ∧
      μ.toFiniteMeasure.toMeasure.real A ≤ δ⁻¹ * m.real A := by
  obtain ⟨hac, hbounds⟩ := hμ
  rw [← Measure.setIntegral_toReal_rnDeriv hac A]
  have hi := Measure.integrableOn_toReal_rnDeriv (ν := m)
    (measure_ne_top μ.toFiniteMeasure.toMeasure A)
  constructor
  · calc
      δ * m.real A = ∫ _ in A, δ ∂m := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := setIntegral_mono_on_ae (integrable_const _) hi hA
        (hbounds.mono fun _ hx _ ↦ hx.1)
  · calc
      _ ≤ ∫ _ in A, δ⁻¹ ∂m := setIntegral_mono_on_ae hi (integrable_const _) hA
        (hbounds.mono fun _ hx _ ↦ hx.2)
      _ = δ⁻¹ * m.real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- Endpoint data in the density class belong to a one-sided ball class at every radius. -/
theorem ballMassBoundsOn_of_symmetricDensityClass [PseudoMetricSpace X] [BorelSpace X]
    [IsFiniteMeasure m] {δ : ℝ} (hδ : 0 ≤ δ) {μ : HKMeasure X}
    (hμ : μ ∈ symmetricDensityClass m δ) (r : ℝ) :
    BallMassBoundsOn μ.toFiniteMeasure.toMeasure univ r (δ * ballMassInf m r) (δ⁻¹ * m.real univ) :=
  ⟨(measureReal_bounds_of_symmetricDensityClass m hμ univ MeasurableSet.univ).2,
    fun x _ ↦ (mul_le_mul_of_nonneg_left (ballMassInf_le m x r) hδ).trans
      (measureReal_bounds_of_symmetricDensityClass m hμ (Metric.ball x r) measurableSet_ball).1⟩

end EVIPaper.Sec5
