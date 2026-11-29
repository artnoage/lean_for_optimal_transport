/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec2.HKMeasure

/-! codex. Boundary checks for narrow convergence in HK and SHK. -/

namespace NarrowTopologyChecks

open EVIPaper MeasureTheory Filter Set TopologicalSpace
open scoped NNReal ENNReal Topology

/-- The empty base has exactly one finite measure, and the topology theorem also applies
to its empty space of probabilities. -/
theorem empty_base {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [IsEmpty X] (μ ν : HKMeasure X) :
    μ = ν ∧ IsEmpty (SHKMeasure X) ∧
      (inferInstance : TopologicalSpace (SHKMeasure X)) = SHKMeasure.narrowTopology := by
  refine ⟨HKMeasure.equiv.injective (FiniteMeasure.toMeasure_injective (Subsingleton.elim _ _)),
    ⟨fun p ↦ ?_⟩, SHKMeasure.metricTopology_eq_narrowTopology⟩
  have hp := measure_univ (μ := (p.toProbabilityMeasure : Measure X))
  rw [Subsingleton.elim (p.toProbabilityMeasure : Measure X) 0] at hp
  exact zero_ne_one hp

/-- Both metrics see a moving Dirac converge to the Dirac at zero, even though the
mass of the singleton is zero along the punctured neighborhood and one at the limit. -/
theorem dirac_at_boundary :
    Tendsto (fun x : ℝ ↦ (⟨FiniteMeasureOps.pointMass x⟩ : HKMeasure ℝ)) (𝓝[≠] 0)
      (𝓝 ⟨FiniteMeasureOps.pointMass 0⟩) ∧
    Tendsto (fun x : ℝ ↦ (⟨diracProba x⟩ : SHKMeasure ℝ)) (𝓝[≠] 0) (𝓝 ⟨diracProba 0⟩) ∧
    (∀ᶠ x : ℝ in 𝓝[≠] 0, FiniteMeasureOps.pointMass x {0} = 0) ∧
      FiniteMeasureOps.pointMass (0 : ℝ) {0} = 1 := by
  refine ⟨((HKMeasure.narrowHomeomorph.symm.continuous.comp
    FiniteMeasureOps.continuous_pointMass).tendsto 0).mono_left nhdsWithin_le_nhds,
    ((SHKMeasure.narrowHomeomorph.symm.continuous.comp continuous_diracProba).tendsto 0).mono_left
      nhdsWithin_le_nhds, ?_, by simp [FiniteMeasureOps.pointMass]⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp [FiniteMeasureOps.pointMass, show x ≠ 0 from hx]

/-- Zero approximating mass and an empty cell family recover exactly the cost of
discarding a whole finite measure. -/
theorem discard_all {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    (μ : FiniteMeasure X) (xs : ℕ → X) (w : ℕ → ℝ≥0) :
    hkDistance ⟨μ⟩ ⟨weightedAtoms ∅ xs w⟩ ^ 2 = (μ.mass : ℝ) := by
  simp only [weightedAtoms, Finset.sum_empty, hkDistance_zero_right_sq]
  rw [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]

example : SeparableSpace (SHKMeasure ℝ) := inferInstance

example : CompactSpace (SHKMeasure (Set.Icc (0 : ℝ) 1)) := inferInstance

example : CompleteSpace (SHKMeasure (Set.Icc (0 : ℝ) 1)) := inferInstance

end NarrowTopologyChecks
