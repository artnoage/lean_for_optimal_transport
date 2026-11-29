/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. Applications of two-radius HK scaling on actual finite measures. -/

open EVIPaper MeasureTheory Set
open scoped NNReal ENNReal

-- Unequal positive factors on the incomplete base ℚ give a negative first mass correction.
example (μ ν : HKMeasure ℚ) :
    hkDistance (μ.scaleRadius 2) (ν.scaleRadius 3) ^ 2 =
      6 * hkDistance μ ν ^ 2 - 2 * ((μ.toFiniteMeasure : Measure ℚ) univ).toReal +
        3 * ((ν.toFiniteMeasure : Measure ℚ) univ).toReal := by
  have h := hkDistance_sq_scaleRadius μ ν 2 3
  norm_num at h
  linarith only [h]

section
variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

-- Both orientations of collapse give just the surviving scaled mass.
example (μ ν : HKMeasure X) (r : ℝ≥0) :
    hkDistance (μ.scaleRadius 0) (ν.scaleRadius r) ^ 2 =
        (r : ℝ) ^ 2 * ((ν.toFiniteMeasure : Measure X) univ).toReal ∧
      hkDistance (μ.scaleRadius r) (ν.scaleRadius 0) ^ 2 =
        (r : ℝ) ^ 2 * ((μ.toFiniteMeasure : Measure X) univ).toReal := by
  constructor
  · simpa using hkDistance_sq_scaleRadius μ ν 0 r
  · simpa using hkDistance_sq_scaleRadius μ ν r 0

-- Common scaling multiplies squared distance by r², including r = 0.
example (μ ν : HKMeasure X) (r : ℝ≥0) :
    hkDistance (μ.scaleRadius r) (ν.scaleRadius r) ^ 2 = (r : ℝ) ^ 2 * hkDistance μ ν ^ 2 := by
  simpa only [← sq, sub_self, zero_mul, add_zero] using hkDistance_sq_scaleRadius μ ν r r

-- A probability measure has a unit-speed ray from the zero measure.
example (ν : SHKMeasure X) (r s : ℝ≥0) :
    hkDistance (ν.toHKMeasure.scaleRadius r) (ν.toHKMeasure.scaleRadius s) = |(r : ℝ) - s| := by
  rw [hkDistance_scaleRadius_same]
  change _ * Real.sqrt (((ν.toProbabilityMeasure : Measure X) univ).toReal) = _
  simp

-- The image is a finite, admissible minimizer for each scale pair when a minimizer is given.
example {μ ν : HKMeasure X} {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (h : AdmissiblePlan μ ν α) (hopt : conePlanCost α = hkCostInf μ ν) (r s : ℝ≥0) :
    let β := α.map (ConePair.scaleRadii r s)
    AdmissiblePlan (μ.scaleRadius r) (ν.scaleRadius s) β ∧ conePlanCost β ≠ ⊤ ∧
      conePlanCost β = hkCostInf (μ.scaleRadius r) (ν.scaleRadius s) :=
  ⟨h.scaleRadii r s, (h.scaleRadii r s).cost_ne_top, h.cost_scaleRadii_of_optimal hopt r s⟩

-- On collapsing the second endpoint, even an arbitrary feasible plan becomes optimal.
example {μ ν : HKMeasure X} {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (h : AdmissiblePlan μ ν α) (r : ℝ≥0) :
    conePlanCost (α.map (ConePair.scaleRadii r 0)) = hkCostInf (μ.scaleRadius r) (ν.scaleRadius 0) := by
  have h' := h.scaleRadii r 0
  rw [HKMeasure.scaleRadius_zero] at h' ⊢
  rw [h'.cost_zero_right, hkCostInf_zero_right]

-- The diagonal plan produces an actual minimizer at unequal weights of the same measure.
example (μ : HKMeasure X) :
    let diagonal := μ.toFiniteMeasure.map (fun x ↦ (PhysicalCone.unitLift x, PhysicalCone.unitLift x))
    conePlanCost (diagonal.map (ConePair.scaleRadii 2 3)) =
      hkCostInf (μ.scaleRadius 2) (μ.scaleRadius 3) :=
  (diagonalPlan_admissible μ).cost_scaleRadii_of_optimal
    ((diagonalPlan_cost μ).trans (hkCostInf_self μ).symm) 2 3
end

-- A unit atom of mass four and the same atom of mass nine have distance one.
example (x : ℝ) :
    let μ : HKMeasure ℝ := ⟨FiniteMeasureOps.pointMass x⟩
    hkDistance (μ.scaleRadius 2) (μ.scaleRadius 3) = 1 := by
  dsimp only
  rw [hkDistance_scaleRadius_same]
  change |((2 : ℝ≥0) : ℝ) - (3 : ℝ≥0)| * Real.sqrt (((Measure.dirac x) univ).toReal) = 1
  norm_num

-- Both zero factors are covered even on the empty base.
example (μ ν : HKMeasure Empty) :
    hkDistance (μ.scaleRadius 0) (ν.scaleRadius 0) ^ 2 = 0 := by
  simpa using hkDistance_sq_scaleRadius μ ν 0 0

-- A unit atom with signed factors −1 and 1 witnesses the missing radius condition in the draft.
example (x : ℝ) :
    let μ : HKMeasure ℝ := ⟨FiniteMeasureOps.pointMass x⟩
    let weighted (t : ℝ) : HKMeasure ℝ := ⟨(t ^ 2).toNNReal • μ.toFiniteMeasure⟩
    let m := ((μ.toFiniteMeasure : Measure ℝ) univ).toReal
    let θ := Real.arccos (1 - hkDistance μ μ ^ 2 / 2)
    hkDistance (weighted (-1)) (weighted 1) ^ 2 = 0 ∧
      (-1 : ℝ) * 1 * hkDistance μ μ ^ 2 + ((-1 : ℝ) ^ 2 - (-1) * 1) * m +
        ((1 : ℝ) ^ 2 - (-1) * 1) * m = 4 ∧
      (-1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 - 2 * (-1) * 1 * Real.cos θ = 4 := by
  have hm : ((FiniteMeasureOps.pointMass x : Measure ℝ) univ).toReal = 1 := by
    change ((Measure.dirac x univ).toReal) = 1
    simp
  dsimp only
  norm_num [hkDistance_self, hm]
