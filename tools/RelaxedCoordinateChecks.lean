/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.RelaxedCoordinates

/-! codex. Boundary checks for corrected LMS18 Theorem 7.20(i) and Lemma 7.9(iii). -/

namespace RelaxedCoordinateChecks

open MeasureTheory Set EVIPaper EVIPaper.PhysicalCone EVIPaper.ConeCoordinates
  EVIPaper.LogEntropyTransport EVIPaper.FiniteMeasureOps
open scoped NNReal ENNReal

private theorem zero_coordinates_optimal {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    [BorelSpace X] [SecondCountableTopology X] :
    IsRelaxedOptimal (0 : FiniteMeasure X) 0 0 := by
  apply (isRelaxedOptimal_iff_value (by simp [radialMarginal]) (by simp [radialMarginal])).mpr
  rw [hkCostInf_self]
  simp [relaxedCost, halfCost, radialMarginal]

/-- With zero endpoints a positive-to-apex atom passes the two tests on the
right of printed (i), although its original source marginal exceeds the bound. -/
theorem missing_original_bound :
    let z := (unitLift (0 : ℝ), (apex : PhysicalCone ℝ))
    let α := pointMass z
    α.toMeasure (ConePair.longPairs ℝ) = 0 ∧ IsRelaxedOptimal (0 : FiniteMeasure ℝ) 0 (positiveCoordinates α) ∧
      ¬ homogeneousMarginalAt 0 α ≤ (0 : Measure ℝ) := by
  classical
  intro z α
  have hp : z ∉ ConePair.positivePairs ℝ := by simp [z, ConePair.positivePairs]
  have hr : α.restrict (ConePair.positivePairs ℝ) = 0 := by
    apply FiniteMeasure.toMeasure_injective
    change (Measure.dirac z).restrict _ = 0
    simp [restrict_dirac' ConePair.measurableSet_positivePairs, hp]
  have he := (project_positiveCoordinates α).trans hr
  have hzero := (Measure.map_eq_zero_iff measurable_projectPair.aemeasurable).mp
    (congrArg FiniteMeasure.toMeasure he)
  have hm : homogeneousMarginalAt 0 α = Measure.dirac (0 : ℝ) := by
    change homogeneousMarginal ((Measure.dirac z).map Prod.fst) = _
    rw [Measure.map_dirac' measurable_fst]
    change homogeneousMarginal (Measure.dirac (unitLift (0 : ℝ))) = _
    rw [← Measure.map_dirac' measurable_unitLift, homogeneousMarginal_unitLift]
  refine ⟨?_, ?_, ?_⟩
  · simp [α, pointMass, Measure.dirac_apply' _ ConePair.measurableSet_longPairs,
      show z ∉ ConePair.longPairs ℝ from ConePair.apex_right_notMem_longPairs _]
  · rw [show positiveCoordinates α = 0 from FiniteMeasure.toMeasure_injective hzero]
    exact zero_coordinates_optimal
  · rw [hm]
    intro h
    simpa using h univ

/-- The positive sector retains even a right-angle pair. -/
theorem positive_right_angle :
    let z := (unitLift (0 : ℝ), unitLift (Real.pi / 2))
    (positiveCoordinates (pointMass z)).map projectPair = pointMass z := by
  classical
  intro z
  rw [project_positiveCoordinates]
  apply FiniteMeasure.toMeasure_injective
  change (Measure.dirac z).restrict _ = _
  have hp : z ∈ ConePair.positivePairs ℝ := by simp [ConePair.positivePairs, z]
  simp [restrict_dirac' ConePair.measurableSet_positivePairs, hp, pointMass]

/-- For an empty base the positive coordinate plan is zero even if there is
ambient mass at the cone apex. -/
theorem empty_base {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] [IsEmpty X] (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    positiveCoordinates α = 0 ∧ IsRelaxedOptimal (0 : FiniteMeasure X) 0 (positiveCoordinates α) := by
  have h : positiveCoordinates α = 0 := FiniteMeasure.toMeasure_injective (Subsingleton.elim _ _)
  exact ⟨h, h ▸ zero_coordinates_optimal⟩

/-- At opposite Dirac endpoints the zero relaxed plan is optimal. A direct
unit-pair residual is feasible with cost four, while the apex residual achieves two. -/
theorem arbitrary_residual_fails :
    let μ := pointMass (0 : ℝ)
    let ν := pointMass Real.pi
    let γ := pointMass (unitLift (0 : ℝ), unitLift Real.pi)
    relaxedConeCost μ ν 0 = hkCostInf ⟨μ⟩ ⟨ν⟩ ∧ AdmissiblePlan ⟨μ⟩ ⟨ν⟩ γ ∧
      conePlanCost γ = 4 ∧ conePlanCost (apexSplitPlan ⟨μ⟩ ⟨ν⟩) = 2 ∧ hkCostInf ⟨μ⟩ ⟨ν⟩ = 2 := by
  intro μ ν γ
  have hd : dist (0 : ℝ) Real.pi = Real.pi := by simp [Real.dist_eq, abs_of_nonneg Real.pi_pos.le]
  have hs : ∀ x ∈ ({0} : Set ℝ), ∀ y ∈ ({Real.pi} : Set ℝ), Real.pi / 2 ≤ dist x y := by
    rintro _ (rfl : _ = 0) _ (rfl : _ = Real.pi)
    linarith [hd, Real.pi_pos]
  have hi := hkDistance_sq_of_separated (measurableSet_singleton (0 : ℝ)) (measurableSet_singleton Real.pi)
    hs (⟨μ⟩ : HKMeasure ℝ) ⟨ν⟩ (by simp [μ, pointMass]) (by simp [ν, pointMass])
  have hv : hkCostInf ⟨μ⟩ ⟨ν⟩ = 2 := by
    rw [← hkDistance_sq, hi]
    norm_num [μ, ν, pointMass]
  have hu (x : ℝ) : homogeneousMarginal (Measure.dirac (unitLift x)) = Measure.dirac x := by
    rw [← Measure.map_dirac' measurable_unitLift, homogeneousMarginal_unitLift]
  have ha : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ γ := by
    constructor
    · change homogeneousMarginal ((Measure.dirac _).map Prod.fst) = _
      rw [Measure.map_dirac' measurable_fst]
      exact hu 0
    · change homogeneousMarginal ((Measure.dirac _).map Prod.snd) = _
      rw [Measure.map_dirac' measurable_snd]
      exact hu Real.pi
  have hr : relaxedConeCost μ ν 0 = hkCostInf ⟨μ⟩ ⟨ν⟩ := by
    rw [hv]
    norm_num [relaxedConeCost, conePlanCost, homogeneousMarginalAt, μ, ν, pointMass]
  refine ⟨hr, ha, ?_, ?_, hv⟩
  · change (∫⁻ p, cost p.1 p.2 ∂Measure.dirac (unitLift (0 : ℝ), unitLift Real.pi)) = 4
    rw [lintegral_dirac]
    change ENNReal.ofReal (1 ^ 2 + 1 ^ 2 - 2 * 1 * 1 * Real.cos (min (dist (0 : ℝ) Real.pi) Real.pi)) = 4
    rw [hd, min_self, Real.cos_pi]
    norm_num
  · apply le_antisymm
    · exact (apexSplitPlan_cost_le ⟨μ⟩ ⟨ν⟩).trans (by norm_num [μ, ν, pointMass])
    · exact hv ▸ hkCostInf_le_cost (apexSplitPlan_admissible ⟨μ⟩ ⟨ν⟩)

/-- Equal unweighted base projections can give different cosine integrals.
This checks the integration-domain misprint in journal (6.32). -/
theorem base_projection_does_not_determine_cosine :
    let π := pointMass (((0 : ℝ), (1 : ℝ≥0)), ((0 : ℝ), (1 : ℝ≥0)))
    let η := pointMass (((0 : ℝ), (1 : ℝ≥0)), ((0 : ℝ), (0 : ℝ≥0)))
    let base := fun z : (ℝ × ℝ≥0) × (ℝ × ℝ≥0) ↦ (z.1.1, z.2.1)
    π.map base = η.map base ∧ (∫ z, halfInteraction z ∂π.toMeasure) = 2 ∧
      (∫ z, halfInteraction z ∂η.toMeasure) = 0 := by
  intro π η base
  have hb : Measurable base := (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  constructor
  · apply FiniteMeasure.toMeasure_injective
    change (Measure.dirac _).map base = (Measure.dirac _).map base
    rw [Measure.map_dirac' hb, Measure.map_dirac' hb]
  · norm_num [π, η, pointMass, halfInteraction, min_eq_left Real.pi_div_two_pos.le]

#print axioms missing_original_bound
#print axioms positive_right_angle
#print axioms empty_base
#print axioms arbitrary_residual_fails
#print axioms base_projection_does_not_determine_cosine

end RelaxedCoordinateChecks
