/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.LETMongeProblem
import EVIPaper.Found.E.Scaling
import EVIPaper.Found.M.FinitePlans

/-! codex. Direct regressions for the zero-growth and positive-growth cases of the
repaired Monge statement, using the concrete Monge cost and squared HK distance. -/

namespace EVIPaper.LogEntropyTransport.MongeBoundaryChecks

open MeasureTheory Set
open scoped ENNReal NNReal

/-- The constant base maps to zero and one differ on a unit atom. With radius zero,
every constant base map pushes that atom to zero at the exact squared HK cost one. -/
theorem distinct_base_maps_optimal_at_zero_growth :
    let μ := FiniteMeasureOps.pointMass (0 : ℝ)
    (¬ (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[μ.toMeasure] fun _ ↦ (1 : ℝ)) ∧
      hkDistance ⟨μ⟩ ⟨0⟩ ^ 2 = 1 ∧
      ∀ a : ℝ, IsOptimalMongePair μ 0 (fun _ ↦ a) (fun _ ↦ 0) := by
  let μ := FiniteMeasureOps.pointMass (0 : ℝ)
  have hdist : hkDistance ⟨μ⟩ ⟨0⟩ ^ 2 = 1 := by
    rw [hkDistance_zero_right_sq]
    change ((Measure.dirac (0 : ℝ)) univ).toReal = 1
    simp
  refine ⟨?_, hdist, ?_⟩
  · simp [FiniteMeasureOps.pointMass, Filter.EventuallyEq]
  · intro a
    refine ⟨measurable_const.aemeasurable, measurable_const.aemeasurable, ?_, ?_⟩
    · simp [transportGrowthMeasure, ← Pi.zero_def]
    · rw [hdist]
      simp [mongeCost, FiniteMeasureOps.pointMass]

/-- The unit atom moves to four times itself with radius two and identity base map.
Its Monge cost and the concrete squared HK distance both equal one. -/
theorem quadruple_atom_optimal_at_growth_two (z : ℝ) :
    let μ := FiniteMeasureOps.pointMass z
    IsOptimalMongePair μ ((4 : ℝ≥0) • μ) id (fun _ ↦ 2) ∧
      mongeCost μ id (fun _ ↦ 2) = 1 ∧ hkDistance ⟨μ⟩ ⟨(4 : ℝ≥0) • μ⟩ ^ 2 = 1 := by
  let μ := FiniteMeasureOps.pointMass z
  have hpush : transportGrowthMeasure μ.toMeasure id (fun _ ↦ 2) =
      ((4 : ℝ≥0) • μ).toMeasure := by
    simp only [transportGrowthMeasure, Measure.map_id, withDensity_const, FiniteMeasure.toMeasure_smul]
    change (((2 : ℝ≥0) : ℝ≥0∞) ^ 2) • μ.toMeasure = ((4 : ℝ≥0) : ℝ≥0∞) • μ.toMeasure
    norm_num
  have hcost : mongeCost μ id (fun _ ↦ 2) = 1 := by
    norm_num [mongeCost, μ, FiniteMeasureOps.pointMass]
  have hray := hkDistance_scaleRadius_same (⟨μ⟩ : HKMeasure ℝ) 1 2
  rw [HKMeasure.scaleRadius_one] at hray
  change hkDistance ⟨μ⟩ ⟨(2 : ℝ≥0) ^ 2 • μ⟩ =
    |((1 : ℝ≥0) : ℝ) - ((2 : ℝ≥0) : ℝ)| * Real.sqrt ((Measure.dirac z) univ).toReal at hray
  norm_num at hray
  have hdist : hkDistance ⟨μ⟩ ⟨(4 : ℝ≥0) • μ⟩ ^ 2 = 1 := by rw [hray, one_pow]
  exact ⟨⟨measurable_id.aemeasurable, measurable_const.aemeasurable, hpush, hcost.trans hdist.symm⟩,
    hcost, hdist⟩

#print axioms distinct_base_maps_optimal_at_zero_growth
#print axioms quadruple_atom_optimal_at_growth_two

end EVIPaper.LogEntropyTransport.MongeBoundaryChecks
