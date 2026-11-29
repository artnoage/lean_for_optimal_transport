/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. Exact domain of the draft's scaling formula on real factors,
and the zero-mass edge case in a review. -/

namespace Codex.ScalingSignReview

open EVIPaper MeasureTheory Set
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X]

noncomputable def squaredMultiple (μ : HKMeasure X) (r : ℝ) : HKMeasure X :=
  ⟨(r ^ 2).toNNReal • μ.toFiniteMeasure⟩

private theorem squaredMultiple_eq_abs (μ : HKMeasure X) (r : ℝ) :
    squaredMultiple μ r = μ.scaleRadius (|r|).toNNReal := by
  apply congrArg (fun k : ℝ≥0 ↦ HKMeasure.mk (k • μ.toFiniteMeasure))
  rw [← Real.toNNReal_pow (abs_nonneg r), sq_abs]

private noncomputable def mass (μ : HKMeasure X) : ℝ := ((μ.toFiniteMeasure : Measure X) univ).toReal

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Squaring arbitrary signed factors produces the cross coefficient |rs|. -/
theorem signed_scaling (μ ν : HKMeasure X) (r s : ℝ) :
    hkDistance (squaredMultiple μ r) (squaredMultiple ν s) ^ 2 =
      |r * s| * hkDistance μ ν ^ 2 + (r ^ 2 - |r * s|) * mass μ +
        (s ^ 2 - |r * s|) * mass ν := by
  rw [squaredMultiple_eq_abs, squaredMultiple_eq_abs, hkDistance_sq_scaleRadius]
  simp [sq_abs, abs_mul, mass]

/-- For signed factors the expression written in the draft agrees with the distance
exactly when their product is nonnegative or the upper mass bound is an equality. -/
theorem printed_formula_iff (μ ν : HKMeasure X) (r s : ℝ) :
    (hkDistance (squaredMultiple μ r) (squaredMultiple ν s) ^ 2 =
      r * s * hkDistance μ ν ^ 2 + (r ^ 2 - r * s) * mass μ + (s ^ 2 - r * s) * mass ν) ↔
      0 ≤ r * s ∨ hkDistance μ ν ^ 2 = mass μ + mass ν := by
  rw [signed_scaling]
  constructor
  · intro h
    have hprod : (|r * s| - r * s) * (hkDistance μ ν ^ 2 - (mass μ + mass ν)) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp hprod with hsign | hmass
    · exact Or.inl (abs_eq_self.mp (sub_eq_zero.mp hsign))
    · exact Or.inr (sub_eq_zero.mp hmass)
  · rintro (hsign | hmass)
    · rw [abs_of_nonneg hsign]
    · rw [hmass]
      ring

/-- In the equal-endpoint example with factors −1,1, equality occurs precisely at zero mass. -/
theorem opposite_units_on_diagonal (μ : HKMeasure X) :
    (hkDistance (squaredMultiple μ (-1)) (squaredMultiple μ 1) ^ 2 =
      (-1 : ℝ) * 1 * hkDistance μ μ ^ 2 + ((-1 : ℝ) ^ 2 - (-1) * 1) * mass μ +
        ((1 : ℝ) ^ 2 - (-1) * 1) * mass μ) ↔ μ.toFiniteMeasure = 0 := by
  rw [printed_formula_iff, hkDistance_self]
  have hfinite := measure_ne_top (μ.toFiniteMeasure : Measure X) univ
  have hmass : mass μ = 0 ↔ μ.toFiniteMeasure = 0 := by
    rw [mass, ENNReal.toReal_eq_zero_iff, or_iff_left hfinite, Measure.measure_univ_eq_zero]
    exact (FiniteMeasure.toMeasure_injective (Ω := X)).eq_iff (a := μ.toFiniteMeasure) (b := 0)
  rw [← hmass]
  norm_num
  constructor <;> intro h <;> linarith

#print axioms signed_scaling
#print axioms printed_formula_iff
#print axioms opposite_units_on_diagonal

end Codex.ScalingSignReview
