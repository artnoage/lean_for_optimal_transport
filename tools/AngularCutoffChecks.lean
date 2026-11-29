/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.AngularCutoff
import EVIPaper.Found.E.Mass

/-! codex. Boundary checks for equality of the two finite-plan cone infima. -/

namespace AngularCutoffChecks

open EVIPaper PhysicalCone MeasureTheory Set
open scoped ENNReal

theorem empty_base : hkHalfCostInf (⟨0⟩ : HKMeasure Empty) ⟨0⟩ = 0 := by
  rw [← hkCostInf_eq_hkHalfCostInf, hkCostInf_self]

theorem zero_endpoint {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : HKMeasure X) :
    hkHalfCostInf μ ⟨0⟩ = (μ.toFiniteMeasure : Measure X) univ ∧
    hkHalfCostInf ⟨0⟩ μ = (μ.toFiniteMeasure : Measure X) univ := by
  simp only [← hkCostInf_eq_hkHalfCostInf, hkCostInf_zero_right, hkCostInf_zero_left, and_self]

theorem apex_costs {X : Type*} [Dist X] (p : PhysicalCone X) :
    halfCostSq p apex = radius p ^ 2 ∧ halfCostSq apex p = radius p ^ 2 := by
  simp [halfCostSq]

/-- A unit pair at distance π/2 is replaced by its two unit apex legs. -/
theorem right_angle :
    let p := unitLift (0 : ℝ)
    let q := unitLift (Real.pi / 2)
    cutoffPlan (FiniteMeasureOps.pointMass (p, q)) =
      FiniteMeasureOps.pointMass (p, apex) + FiniteMeasureOps.pointMass (apex, q) := by
  dsimp only
  let z := (unitLift (0 : ℝ), unitLift (Real.pi / 2))
  have hfar : z ∉ ConePair.shortPairs ℝ := by
    intro hz
    have h := (ConePair.positive_mem_shortPairs_iff ((0 : ℝ), ⟨1, by norm_num⟩)
      (Real.pi / 2, ⟨1, by norm_num⟩)).mp hz
    simp [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)] at h
  have hS := ConePair.measurableSet_shortPairs (X := ℝ)
  have h₀ : Measurable (fun p : PhysicalCone ℝ × PhysicalCone ℝ ↦ (p.1, (apex : PhysicalCone ℝ))) :=
    measurable_fst.prodMk measurable_const
  have h₁ : Measurable (fun p : PhysicalCone ℝ × PhysicalCone ℝ ↦ ((apex : PhysicalCone ℝ), p.2)) :=
    measurable_const.prodMk measurable_snd
  apply FiniteMeasure.toMeasure_injective
  change (Measure.dirac z).restrict (ConePair.shortPairs ℝ) +
    ((((Measure.dirac z).restrict (ConePair.shortPairs ℝ)ᶜ).map fun p ↦ (p.1, apex)) +
      (((Measure.dirac z).restrict (ConePair.shortPairs ℝ)ᶜ).map fun p ↦ (apex, p.2))) =
    Measure.dirac (z.1, apex) + Measure.dirac (apex, z.2)
  classical
  rw [restrict_dirac' hS, restrict_dirac' hS.compl, ite_eq_right hfar,
    ite_eq_left (mem_compl hfar), zero_add, Measure.map_dirac' h₀, Measure.map_dirac' h₁]

/-- For a single pair the two costs can differ, although their transport infima agree. -/
theorem opposite_unit_rays :
    costSq (unitLift (0 : ℝ)) (unitLift Real.pi) = 4 ∧
      halfCostSq (unitLift (0 : ℝ)) (unitLift Real.pi) = 2 := by
  have hd : dist (0 : ℝ) Real.pi = Real.pi := by simp [Real.dist_eq]
  have hc : costSq (unitLift (0 : ℝ)) (unitLift Real.pi) = 4 := by
    change 1 ^ 2 + 1 ^ 2 - 2 * 1 * 1 * Real.cos (min (dist (0 : ℝ) Real.pi) Real.pi) = 4
    rw [hd, min_self, Real.cos_pi]
    norm_num
  exact ⟨hc, by norm_num [halfCostSq, hc]⟩

#print axioms empty_base
#print axioms zero_endpoint
#print axioms apex_costs
#print axioms right_angle
#print axioms opposite_unit_rays

end AngularCutoffChecks
