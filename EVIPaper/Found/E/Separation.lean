module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.Mass
public import EVIPaper.Found.M.ConeTestIntegrals

/-! Author: codex. Squared bounded Lipschitz tests separate the finite measures at HK distance zero. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

variable {X : Type*} [MeasurableSpace X] [MetricSpace X]

/-- The square root of the second moment of a [0,1]-valued K-Lipschitz test varies
by at most (1 + πK/2) times the cone-infimum distance. -/
theorem abs_sqrt_test_sub_le_hkDistance [OpensMeasurableSpace X] (μ ν : HKMeasure X)
    {f : X → ℝ} {K : ℝ≥0} (hK : LipschitzWith K f) (hf : ∀ x, f x ∈ Icc 0 1) :
    |Real.sqrt (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(μ.toFiniteMeasure : Measure X)).toReal -
      Real.sqrt (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(ν.toFiniteMeasure : Measure X)).toReal| ≤
      (1 + Real.pi / 2 * K) * hkDistance μ ν := by
  let C : ℝ := 1 + Real.pi / 2 * K
  have hC : 0 < C := by dsimp [C]; positivity
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨α, hα, hcost⟩ := exists_admissiblePlan_sqrt_cost_lt μ ν (div_pos hε hC)
  calc
    _ ≤ C * Real.sqrt (conePlanCost α).toReal := hα.abs_sqrt_test_sub_le hK hf
    _ ≤ C * (hkDistance μ ν + ε / C) := mul_le_mul_of_nonneg_left hcost.le hC.le
    _ = C * hkDistance μ ν + ε := by field_simp

private theorem lintegral_test_eq_of_zero [OpensMeasurableSpace X] {μ ν : HKMeasure X}
    (hz : hkDistance μ ν = 0) {f : X → ℝ} {K : ℝ≥0} (hK : LipschitzWith K f)
    (hf : ∀ x, f x ∈ Icc 0 1) :
    (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(μ.toFiniteMeasure : Measure X)) =
      ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(ν.toFiniteMeasure : Measure X) := by
  have h := abs_sqrt_test_sub_le_hkDistance μ ν hK hf
  rw [hz, mul_zero, abs_nonpos_iff, sub_eq_zero,
    Real.sqrt_inj ENNReal.toReal_nonneg ENNReal.toReal_nonneg] at h
  exact (ENNReal.toReal_eq_toReal_iff' (lintegral_sq_unitTest_ne_top _ hf)
    (lintegral_sq_unitTest_ne_top _ hf)).mp h

/-- All closed-set masses agree at zero distance. The thickened indicators
work for the empty set as well as for the full space. -/
theorem measure_isClosed_eq_of_hkDistance_zero [OpensMeasurableSpace X] {μ ν : HKMeasure X}
    (hz : hkDistance μ ν = 0) {F : Set X} (hF : IsClosed F) :
    (μ.toFiniteMeasure : Measure X) F = (ν.toFiniteMeasure : Measure X) F := by
  let δ := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  let cut (n : ℕ) := thickenedIndicator (hδ n) F
  have hle (n : ℕ) (x : X) : cut n x ≤ 1 := thickenedIndicator_le_one _ _ _
  have hpoint := thickenedIndicator_tendsto_indicator_closure hδ
    tendsto_one_div_add_atTop_nhds_zero_nat F
  rw [hF.closure_eq, tendsto_pi_nhds] at hpoint
  have hlim (m : Measure X) [IsFiniteMeasure m] :
      Tendsto (fun n ↦ ∫⁻ x, ((cut n x ^ 2 : ℝ≥0) : ℝ≥0∞) ∂m) atTop (𝓝 (m F)) := by
    suffices h : Tendsto (fun n ↦ ∫⁻ x, (((cut n ^ 2) x : ℝ≥0) : ℝ≥0∞) ∂m) atTop (𝓝 (m F)) by
      simpa only [BoundedContinuousFunction.pow_apply] using h
    apply measure_of_cont_bdd_of_tendsto_indicator (c := 1) m hF.measurableSet (fun n ↦ cut n ^ 2)
    · intro n x
      simpa only [BoundedContinuousFunction.pow_apply, one_pow] using
        (pow_le_pow_left₀ (zero_le : 0 ≤ cut n x) (hle n x) 2)
    · apply tendsto_pi_nhds.mpr
      intro x
      by_cases hx : x ∈ F <;>
        simpa [BoundedContinuousFunction.pow_apply, indicator, hx, cut] using (hpoint x).pow 2
  have hcut (n : ℕ) : (∫⁻ x, ((cut n x ^ 2 : ℝ≥0) : ℝ≥0∞) ∂(μ.toFiniteMeasure : Measure X)) =
      ∫⁻ x, ((cut n x ^ 2 : ℝ≥0) : ℝ≥0∞) ∂(ν.toFiniteMeasure : Measure X) := by
    let f := fun x : X ↦ (cut n x : ℝ)
    have hK : LipschitzWith (1 * (δ n).toNNReal⁻¹) f :=
      NNReal.isometry_coe.lipschitzWith.comp (lipschitzWith_thickenedIndicator (hδ n) F)
    have hf (x : X) : f x ∈ Icc 0 1 := ⟨(cut n x).coe_nonneg, by exact_mod_cast hle n x⟩
    simpa only [f, ← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal] using
      lintegral_test_eq_of_zero hz hK hf
  have hμ := hlim (μ.toFiniteMeasure : Measure X)
  simp_rw [hcut] at hμ
  exact tendsto_nhds_unique hμ (hlim (ν.toFiniteMeasure : Measure X))

/-- Zero cone-infimum distance separates all finite measures on a Borel metric space.
The infimum need not be attained, and the base can be empty or incomplete. -/
theorem hkDistance_eq_zero_iff [BorelSpace X] (μ ν : HKMeasure X) :
    hkDistance μ ν = 0 ↔ μ = ν := by
  constructor
  · intro hz
    apply HKMeasure.equiv.injective
    apply FiniteMeasure.toMeasure_injective
    exact ext_of_generate_finite {s : Set X | IsClosed s}
      ((BorelSpace.measurable_eq (α := X)).trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
      (fun _ hs ↦ measure_isClosed_eq_of_hkDistance_zero hz hs)
      (measure_isClosed_eq_of_hkDistance_zero hz isClosed_univ)
  · rintro rfl
    exact hkDistance_self μ

/-- The cone infimum defines a genuine metric on finite measures. Completeness and second
countability of the base are the hypotheses used for gluing in the triangle inequality. -/
noncomputable instance HKMeasure.instMetricSpace [BorelSpace X] [CompleteSpace X]
    [SecondCountableTopology X] : MetricSpace (HKMeasure X) where
  dist := hkDistance
  dist_self := hkDistance_self
  dist_comm := hkDistance_comm
  dist_triangle := hkDistance_triangle
  eq_of_dist_eq_zero := (hkDistance_eq_zero_iff _ _).mp

theorem HKMeasure.dist_eq_hkDistance [BorelSpace X] [CompleteSpace X]
    [SecondCountableTopology X] (μ ν : HKMeasure X) : dist μ ν = hkDistance μ ν := rfl

end EVIPaper
