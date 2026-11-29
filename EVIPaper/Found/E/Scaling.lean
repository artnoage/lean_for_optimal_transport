module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.Mass
public import EVIPaper.Found.M.ScaledPlans

/-! Author: codex. Two-radius scaling for the concrete HK cone infimum. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- The balanced identity at the infimum, including when one or both factors vanish. -/
theorem hkCostInf_scaleRadius_balance (μ ν : HKMeasure X) (r s : ℝ≥0) :
    hkCostInf (μ.scaleRadius r) (ν.scaleRadius s) +
        (r * s : ℝ≥0) * ((μ.toFiniteMeasure : Measure X) univ + (ν.toFiniteMeasure : Measure X) univ) =
      (r * s : ℝ≥0) * hkCostInf μ ν + (r ^ 2 : ℝ≥0) * (μ.toFiniteMeasure : Measure X) univ +
        (s ^ 2 : ℝ≥0) * (ν.toFiniteMeasure : Measure X) univ := by
  by_cases hr : r = 0
  · subst r
    simp [hkCostInf_zero_left, HKMeasure.scaleRadius_mass]
  by_cases hs : s = 0
  · subst s
    simp [hkCostInf_zero_right, HKMeasure.scaleRadius_mass]
  let A := {α : FiniteMeasure (PhysicalCone X × PhysicalCone X) // AdmissiblePlan μ ν α}
  let B := {β : FiniteMeasure (PhysicalCone X × PhysicalCone X) //
    AdmissiblePlan (μ.scaleRadius r) (ν.scaleRadius s) β}
  let e := AdmissiblePlan.scaleRadiiEquiv μ ν hr hs
  let m := (μ.toFiniteMeasure : Measure X) univ
  let n := (ν.toFiniteMeasure : Measure X) univ
  let k : ℝ≥0∞ := ↑(r * s)
  have hk : k ≠ 0 := ENNReal.coe_ne_zero.mpr (mul_ne_zero hr hs)
  calc
    _ = ⨅ b : B, conePlanCost b.1 + k * (m + n) := ENNReal.iInf_add
    _ = ⨅ a : A, conePlanCost (e a).1 + k * (m + n) :=
      (e.surjective.iInf_comp (fun b : B ↦ conePlanCost b.1 + k * (m + n))).symm
    _ = ⨅ a : A, k * conePlanCost a.1 + (r ^ 2 : ℝ≥0) * m + (s ^ 2 : ℝ≥0) * n :=
      iInf_congr fun a ↦ a.2.cost_scaleRadii_balance r s
    _ = _ := by
      change _ = k * (⨅ a : A, conePlanCost a.1) + (r ^ 2 : ℝ≥0) * m + (s ^ 2 : ℝ≥0) * n
      rw [ENNReal.mul_iInf_of_ne hk ENNReal.coe_ne_top, ENNReal.iInf_add, ENNReal.iInf_add]

/-- Equation `prelim:eq-scaling` for actual finite measures and their cone-infimum distance.
The mass corrections are signed real numbers. No minimizing plan is required. -/
theorem hkDistance_sq_scaleRadius (μ ν : HKMeasure X) (r s : ℝ≥0) :
    hkDistance (μ.scaleRadius r) (ν.scaleRadius s) ^ 2 =
      (r : ℝ) * s * hkDistance μ ν ^ 2 +
        ((r : ℝ) ^ 2 - r * (s : ℝ)) * ((μ.toFiniteMeasure : Measure X) univ).toReal +
        ((s : ℝ) ^ 2 - r * (s : ℝ)) * ((ν.toFiniteMeasure : Measure X) univ).toReal := by
  have hm := measure_ne_top (μ.toFiniteMeasure : Measure X) univ
  have hn := measure_ne_top (ν.toFiniteMeasure : Measure X) univ
  have hd := hkCostInf_ne_top μ ν
  have hscaled := hkCostInf_ne_top (μ.scaleRadius r) (ν.scaleRadius s)
  have h := congrArg ENNReal.toReal (hkCostInf_scaleRadius_balance μ ν r s)
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul,
    ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_pow] at h
  simp only [hkDistance, Real.sq_sqrt ENNReal.toReal_nonneg]
  linarith only [h]

/-- On a single measure ray the distance is the radius difference times the square root
of its total mass. For a probability measure the mass factor is one. -/
theorem hkDistance_scaleRadius_same (μ : HKMeasure X) (r s : ℝ≥0) :
    hkDistance (μ.scaleRadius r) (μ.scaleRadius s) =
      |(r : ℝ) - s| * Real.sqrt ((μ.toFiniteMeasure : Measure X) univ).toReal := by
  apply (sq_eq_sq₀ (hkDistance_nonneg _ _) (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [hkDistance_sq_scaleRadius, hkDistance_self, mul_pow, sq_abs, Real.sq_sqrt ENNReal.toReal_nonneg]
  ring

/-- The pushforward of any minimizing cone plan minimizes after scaling. -/
theorem AdmissiblePlan.cost_scaleRadii_of_optimal {μ ν : HKMeasure X}
    {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (h : AdmissiblePlan μ ν α)
    (hopt : conePlanCost α = hkCostInf μ ν) (r s : ℝ≥0) :
    conePlanCost (α.map (ConePair.scaleRadii r s)) = hkCostInf (μ.scaleRadius r) (ν.scaleRadius s) := by
  have hfinite : (r * s : ℝ≥0) * ((μ.toFiniteMeasure : Measure X) univ +
      (ν.toFiniteMeasure : Measure X) univ) ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
  apply (ENNReal.add_left_inj hfinite).mp
  rw [h.cost_scaleRadii_balance, hkCostInf_scaleRadius_balance, hopt]

end EVIPaper
