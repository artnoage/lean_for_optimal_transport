/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.R.EnergyUpper

/-! codex. Dyadic cell averages of a unit point mass in the first cell of [0,1]. -/

namespace CellAverageConvergenceChecks

open MeasureTheory Set Filter Topology

/-- The density on the first cell, up to the endpoints of Lebesgue measure zero. -/
noncomputable def firstCellDensity (r x : ℝ) : ℝ :=
  (Ioc 0 r).indicator (fun _ ↦ 1 / r) x

theorem firstCell_mass {r : ℝ} (hr : 0 < r) : (∫ x : ℝ, firstCellDensity r x) = 1 := by
  change (∫ x : ℝ, (Ioc 0 r).indicator (fun _ ↦ 1 / r) x) = 1
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hr.le]
  simp [smul_eq_mul, hr.ne']

/-- Halving any cell preserves the discrepancy one. In particular the dyadic sequence
of densities cannot be Cauchy in L¹, although it recovers the point mass narrowly. -/
theorem halving_L1_distance {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ, |firstCellDensity (r / 2) x - firstCellDensity r x|) = 1 := by
  have hhalf : 1 / (r / 2) - 1 / r = 1 / r := by field_simp; ring
  have hpoint (x : ℝ) : |firstCellDensity (r / 2) x - firstCellDensity r x| =
      firstCellDensity r x := by
    by_cases hx : x ∈ Ioc 0 (r / 2)
    · have hxr : x ∈ Ioc 0 r := ⟨hx.1, hx.2.trans (by linarith)⟩
      simp only [firstCellDensity, indicator_of_mem hx, indicator_of_mem hxr, hhalf,
        abs_of_pos (one_div_pos.mpr hr)]
    · by_cases hxr : x ∈ Ioc 0 r
      · simp only [firstCellDensity, indicator_of_notMem hx, indicator_of_mem hxr, zero_sub,
          abs_neg, abs_of_pos (one_div_pos.mpr hr)]
      · simp [firstCellDensity, hx, hxr]
  simp_rw [hpoint]
  exact firstCell_mass hr

/-- These same densities recover the integral of every continuous test function against
the point mass at zero. This holds as the cell radius tends to zero from above. -/
theorem firstCell_test_limit (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun r : ℝ ↦ ∫ x : ℝ, firstCellDensity r x * f x) (𝓝[>] 0) (𝓝 (f 0)) := by
  have hder := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := 0)
    (hf.intervalIntegrable _ _) hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have h : Tendsto (fun r : ℝ ↦ r⁻¹ * ∫ x in (0 : ℝ)..r, f x) (𝓝[>] 0) (𝓝 (f 0)) := by
    simpa [smul_eq_mul] using hder.tendsto_slope_zero_right
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [intervalIntegral.integral_of_le hr.le, ← integral_const_mul, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioc 0 r <;> simp [firstCellDensity, hx]

/-- At finite recession the domain contains every finite measure for any finite reference. -/
theorem finite_energy_at_finite_recession {X : Type*} [MeasurableSpace X] (m : Measure X)
    [IsFiniteMeasure m] {E : ℝ → ℝ} (hE : EVIPaper.Sec2.IsEnergyDensity E)
    (hL : EVIPaper.Sec2.slopeInf E ≠ ⊤) (μ : EVIPaper.HKMeasure X) :
    EVIPaper.relaxedEnergy E hE m μ (EVIPaper.energyNegative_ne_top_of_finite_reference hE m μ) < ⊤ :=
  (EVIPaper.relaxedEnergy_mass_upper hE m μ
    (EReal.coe_toReal hL (EVIPaper.Sec2.bot_lt_slopeInf E).ne').ge _).trans_lt (EReal.coe_lt_top _)

#print axioms firstCell_mass
#print axioms halving_L1_distance
#print axioms firstCell_test_limit
#print axioms finite_energy_at_finite_recession
end CellAverageConvergenceChecks
