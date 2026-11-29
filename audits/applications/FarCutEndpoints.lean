/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.FarCut
import EVIPaper.Found.E.Scaling

/-! Author: codex. Endpoint and sharpness checks for the Section 6 far-cut estimate. -/

namespace FarCutEndpoints

open EVIPaper MeasureTheory Set
open scoped ENNReal NNReal

/-- For nonnegative masses, the right side of the far-cut bound exceeds the old
squared distance precisely on the open interval between its two zeros. -/
theorem correction_pos_iff {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) :
    0 < -a + 2 * Real.sqrt (a * ε) ↔ 0 < a ∧ a < 4 * ε := by
  obtain rfl | hpos := ha.eq_or_lt
  · simp
  rw [and_iff_right hpos]
  calc
    _ ↔ a < 2 * Real.sqrt (a * ε) := by constructor <;> intro h <;> linarith
    _ ↔ a ^ 2 < (2 * Real.sqrt (a * ε)) ^ 2 := (sq_lt_sq₀ hpos.le (by positivity)).symm
    _ ↔ a * a < a * (4 * ε) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hpos.le hε)]
      constructor <;> intro h <;> nlinarith only [h]
    _ ↔ _ := mul_lt_mul_iff_right₀ hpos

/-- Both endpoints of the interval give a zero correction. -/
theorem correction_eq_zero_iff {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) :
    -a + 2 * Real.sqrt (a * ε) = 0 ↔ a = 0 ∨ a = 4 * ε := by
  calc
    _ ↔ a = 2 * Real.sqrt (a * ε) := by constructor <;> intro h <;> linarith
    _ ↔ a ^ 2 = (2 * Real.sqrt (a * ε)) ^ 2 := (sq_eq_sq₀ ha (by positivity)).symm
    _ ↔ a * (a - 4 * ε) = 0 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg ha hε)]
      constructor <;> intro h <;> nlinarith only [h]
    _ ↔ _ := by rw [mul_eq_zero, sub_eq_zero]

/-- A target-null cut leaves the actual measure unchanged, for every source tail mass. -/
theorem restrict_target_of_null {X : Type*} [MeasurableSpace X] {F : Set X}
    (ν : FiniteMeasure X) (h : (ν : Measure X) F = 0) : ν.restrict Fᶜ = ν := by
  apply FiniteMeasure.toMeasure_injective
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  simpa using h

/-- A source and target atom at the same far point attain the upper bound for every
choice of source-tail and target masses. One may take S and F to be the inner ball
and the complement of the enlarged ball. -/
theorem far_atom_attains {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] {S F : Set X} (x : X) (hxS : x ∉ S) (hxF : x ∈ F) (ε a : ℝ≥0) :
    let atom : HKMeasure X := ⟨FiniteMeasureOps.pointMass x⟩
    let μ := atom.scaleRadius (NNReal.sqrt ε)
    let ν := atom.scaleRadius (NNReal.sqrt a)
    ((μ.toFiniteMeasure : Measure X) Sᶜ).toReal = ε ∧
      ((ν.toFiniteMeasure : Measure X) F).toReal = a ∧
      hkDistance μ ⟨ν.toFiniteMeasure.restrict Fᶜ⟩ ^ 2 - hkDistance μ ν ^ 2 =
        -(a : ℝ) + 2 * Real.sqrt ((a : ℝ) * ε) := by
  intro atom μ ν
  have hat (w : ℝ≥0) (D : Set X) :
      ((atom.scaleRadius (NNReal.sqrt w)).toFiniteMeasure : Measure X) D =
        (w : ℝ≥0∞) * Measure.dirac x D := by
    change ((((NNReal.sqrt w) ^ 2) • FiniteMeasureOps.pointMass x : FiniteMeasure X) : Measure X) D
      = (w : ℝ≥0∞) * Measure.dirac x D
    rw [NNReal.sq_sqrt, FiniteMeasure.toMeasure_smul, Measure.smul_apply]
    rfl
  have hz : ν.toFiniteMeasure.restrict Fᶜ = 0 := by
    apply (FiniteMeasure.restrict_eq_zero_iff _ _).mpr
    apply (FiniteMeasure.null_iff_toMeasure_null _ _).mpr
    rw [hat]
    simp [hxF]
  refine ⟨?_, ?_, ?_⟩
  · rw [hat]
    simp [hxS]
  · rw [hat]
    simp [hxF]
  · have hm : ((atom.toFiniteMeasure : Measure X) univ).toReal = 1 := by
      change (Measure.dirac x univ).toReal = 1
      simp
    rw [hz, hkDistance_zero_right_sq, hat, hkDistance_scaleRadius_same, hm]
    simp only [Measure.dirac_apply_of_mem (mem_univ x), mul_one, ENNReal.coe_toReal,
      Real.sqrt_one, sq_abs, Real.coe_sqrt, Real.sqrt_mul a.coe_nonneg]
    nlinarith only [Real.sq_sqrt ε.coe_nonneg, Real.sq_sqrt a.coe_nonneg]

#print axioms correction_pos_iff
#print axioms correction_eq_zero_iff
#print axioms restrict_target_of_null
#print axioms far_atom_attains

end FarCutEndpoints
