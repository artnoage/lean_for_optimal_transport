/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.AngularCutoff
import EVIPaper.Found.E.PlanSplitting
import EVIPaper.Found.M.TargetCut
import Mathlib.Topology.MetricSpace.Thickening

/-! Author: codex. Concentration of the homogeneous source obtained by a target
restriction of the cutoff cone plan, and a single optimal choice for all Borel cuts. -/

namespace EVIPaper.Audit

open MeasureTheory Set PhysicalCone
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- Over a positive target in F, the source radius outside the open thickening vanishes. -/
theorem cutoff_selected_source (α : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    {F : Set X} (hF : MeasurableSet F) :
    homogeneousMarginalAt 0 ((cutoffPlan α).restrict (ConePair.targetOver F))
      (Metric.thickening (Real.pi / 2) F)ᶜ = 0 := by
  rw [← lintegral_coord_radiusOver_sq Metric.isOpen_thickening.measurableSet.compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  rw [FiniteMeasure.restrict_measure_eq]
  filter_upwards [ae_restrict_of_ae (s := ConePair.targetOver F) (ae_cutoffPlan_short α),
    ae_restrict_mem (μ := (cutoffPlan α : Measure _)) (ConePair.measurableSet_targetOver hF)]
    with z hshort hz
  obtain ⟨x, y⟩ := z
  obtain ⟨q, hq, rfl⟩ : y ∈ positive '' (Prod.fst ⁻¹' F : Set (X × Ioi (0 : ℝ))) := hz
  rcases x with ⟨u | p⟩
  · simp [ConePair.coord, radiusOver, linearTest]
  · have hs : (positive p, positive q) ∈ ConePair.shortPairs X := by
      simpa [positive, apex] using hshort
    have hp : p.1 ∈ Metric.thickening (Real.pi / 2) F :=
      Metric.mem_thickening_iff.mpr ⟨q.1, hq, (ConePair.positive_mem_shortPairs_iff p q).mp hs⟩
    simp [ConePair.coord, radiusOver, linearTest, Set.indicator, hp]

/-- Any given optimizer yields one optimizer satisfying concentration for every Borel target. -/
theorem exists_optimal_with_concentrated_cuts {μ ν : HKMeasure X}
    {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (hα : AdmissiblePlan μ ν α)
    (hopt : conePlanCost α = hkCostInf μ ν) :
    ∃ β : FiniteMeasure (PhysicalCone X × PhysicalCone X),
      AdmissiblePlan μ ν β ∧ conePlanCost β = hkCostInf μ ν ∧
      ∀ F : Set X, MeasurableSet F → homogeneousMarginalAt 0 (β.restrict (ConePair.targetOver F))
        (Metric.thickening (Real.pi / 2) F)ᶜ = 0 :=
  ⟨cutoffPlan α, hα.cutoff, hα.cutoff_optimal hopt, fun _ hF ↦ cutoff_selected_source α hF⟩

end EVIPaper.Audit
