module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.ConeTestBounds
public import EVIPaper.Found.M.HomogeneousCalculus
public import EVIPaper.Found.M.PlanMass

/-! Author: codex. Squared Lipschitz tests of the homogeneous endpoints of a finite plan. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X] {f : X → ℝ}

/-- The square of the degree-one lift integrates the square of the base test. -/
theorem lintegral_linearTest_sq (β : Measure (PhysicalCone X)) (hf : Measurable f) :
    ∫⁻ p, ENNReal.ofReal (linearTest f p ^ 2) ∂β =
      ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂homogeneousMarginal β := by
  rw [lintegral_homogeneousMarginal _ (hf.pow_const 2).ennreal_ofReal]
  apply lintegral_congr
  rintro ⟨u | q⟩
  · simp [linearTest, liftTest]
  · simp only [linearTest, liftTest, Sum.elim_inr, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]

theorem lintegral_sq_unitTest_ne_top (m : Measure X) [IsFiniteMeasure m] (hf : ∀ x, f x ∈ Icc 0 1) :
    (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂m) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (b := ∫⁻ _ : X, (1 : ℝ≥0∞) ∂m) (by simp)
  apply lintegral_mono
  intro x
  rw [ENNReal.ofReal_le_one]
  simpa only [one_pow] using pow_le_pow_left₀ (hf x).1 (hf x).2 2

theorem lintegral_coord_linearTest_sq (i : Fin 2) (α : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    (hf : Measurable f) :
    (∫⁻ p, ENNReal.ofReal (linearTest f (ConePair.coord i p) ^ 2)
      ∂(α : Measure (PhysicalCone X × PhysicalCone X))) =
      ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂homogeneousMarginalAt i α := by
  change _ = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂homogeneousMarginal
    ((α : Measure (PhysicalCone X × PhysicalCone X)).map (ConePair.coord i))
  rw [← lintegral_linearTest_sq _ hf, lintegral_map
    ((measurable_linearTest hf).pow_const 2).ennreal_ofReal (ConePair.measurable_coord i)]

variable [MetricSpace X] [OpensMeasurableSpace X] {K : ℝ≥0}

/-- Quantitative control of endpoint tests by the square root of each admissible plan's cost.
Only the individual coordinates need to be measurable. -/
theorem AdmissiblePlan.abs_sqrt_test_sub_le {μ ν : HKMeasure X}
    {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (h : AdmissiblePlan μ ν α)
    (hK : LipschitzWith K f) (hf : ∀ x, f x ∈ Icc 0 1) :
    |Real.sqrt (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(μ.toFiniteMeasure : Measure X)).toReal -
      Real.sqrt (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(ν.toFiniteMeasure : Measure X)).toReal| ≤
      (1 + Real.pi / 2 * K) * Real.sqrt (conePlanCost α).toReal := by
  let C : ℝ := 1 + Real.pi / 2 * K
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let a := fun p : PhysicalCone X × PhysicalCone X ↦ linearTest f p.1
  let b := fun p : PhysicalCone X × PhysicalCone X ↦ linearTest f p.2
  let β : Measure (PhysicalCone X × PhysicalCone X) := α
  have hm := hK.continuous.measurable
  have ha : Measurable a := (measurable_linearTest hm).comp measurable_fst
  have hb : Measurable b := (measurable_linearTest hm).comp measurable_snd
  have ha' : (∫⁻ p, ENNReal.ofReal (a p ^ 2) ∂β) =
      ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(μ.toFiniteMeasure : Measure X) := by
    simpa only [ConePair.coord, ite_true, h.1] using lintegral_coord_linearTest_sq 0 α hm
  have hb' : (∫⁻ p, ENNReal.ofReal (b p ^ 2) ∂β) =
      ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(ν.toFiniteMeasure : Measure X) := by
    simpa only [ConePair.coord, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false, h.2] using
      lintegral_coord_linearTest_sq 1 α hm
  have hd : (∫⁻ p, ENNReal.ofReal (|a p - b p| ^ 2) ∂β) ≤ ENNReal.ofReal (C ^ 2) * conePlanCost α := by
    rw [conePlanCost, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro p
    change ENNReal.ofReal (|a p - b p| ^ 2) ≤ ENNReal.ofReal (C ^ 2) * cost p.1 p.2
    rw [cost_eq_ofReal_dist_sq p.1 p.2, ← ENNReal.ofReal_mul (sq_nonneg C), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (abs_linearTest_sub_le hK hf p.1 p.2) 2)
  have hfinite : ENNReal.ofReal (C ^ 2) * conePlanCost α ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.cost_ne_top_of_dist
  have hcomp := abs_sqrt_lintegral_sq_sub_le (μ := β) ha.aemeasurable hb.aemeasurable
    (fun p ↦ (linearTest_mem hf p.1).1) (fun p ↦ (linearTest_mem hf p.2).1)
    (by rw [ha']; exact lintegral_sq_unitTest_ne_top _ hf)
    (by rw [hb']; exact lintegral_sq_unitTest_ne_top _ hf)
    (ne_top_of_le_ne_top hfinite hd)
  rw [ha', hb'] at hcomp
  have result := hcomp.trans (Real.sqrt_le_sqrt (ENNReal.toReal_mono hfinite hd))
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg C), Real.sqrt_mul (sq_nonneg C),
    Real.sqrt_sq hC] using result

end EVIPaper
