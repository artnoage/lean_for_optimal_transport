module

public import GradientFlows.Ch5.Plans
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic

/-!
# Tightness from marginals

The proper-map criterion of Lemma 5.2.2 and compactness of the set of plans in
Remark 5.2.3 of Ambrosio, Gigli and Savaré, *Gradient Flows*, second edition (2008),
pp. 119–120. Written by codex.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Function Filter Topology
open scoped ENNReal

variable {ι : Type*} [Countable ι] {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    [∀ i, MeasurableSpace (E i)]

/-- A proper joint map and tight marginals give a tight family of measures. The proof also
works for countably many coordinates, by assigning a summable positive error to each. -/
theorem isTightMeasureSet_of_proper_marginals {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {S : Set (Measure X)} {r : (i : ι) → X → E i} (hr : ∀ i, Measurable (r i))
    (hp : IsProperMap (fun x i ↦ r i x))
    (ht : ∀ i, IsTightMeasureSet (Measure.map (r i) '' S)) : IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose K hK htail using fun i ↦ isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (ht i) (δ i) (hδ i)
  let C := (fun x i ↦ r i x) ⁻¹' (univ.pi K)
  refine ⟨C, hp.isCompact_preimage (isCompact_univ_pi hK), fun μ hμ ↦ ?_⟩
  have he : Cᶜ = ⋃ i, r i ⁻¹' (K i)ᶜ := by ext x; simp [C]
  rw [he]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun i ↦ ?_).trans hsum.le)
  exact (Measure.le_map_apply (hr i).aemeasurable _).trans (htail i _ ⟨μ, hμ, rfl⟩)

/-- Fixed tight coordinate laws make the whole family of joint plans uniformly tight. -/
theorem isTightMeasureSet_multiplePlans (μ : (i : ι) → ProbabilityMeasure (E i))
    (ht : ∀ i, IsTightMeasureSet {(μ i : Measure (E i))}) :
    IsTightMeasureSet (ProbabilityMeasure.toMeasure '' multiplePlans μ) := by
  apply isTightMeasureSet_of_proper_marginals (r := fun i ↦ eval i) (fun i ↦ measurable_pi_apply i)
    isProperMap_id
  intro i
  apply (ht i).subset
  rintro _ ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
  exact congrArg ProbabilityMeasure.toMeasure (hγ i)

/-- Coordinate constraints are closed for the narrow topologies when the laws can be separated. -/
theorem isClosed_multiplePlans [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]
    [∀ i, T2Space (ProbabilityMeasure (E i))] (μ : (i : ι) → ProbabilityMeasure (E i)) :
    IsClosed (multiplePlans μ) := by
  rw [multiplePlans, ofPred_forall]
  apply isClosed_iInter
  exact fun i ↦ isClosed_eq (ProbabilityMeasure.continuous_map (continuous_apply i)) continuous_const

/-- Joint plans with fixed tight marginals form a compact set. -/
theorem isCompact_multiplePlans [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]
    [∀ i, T2Space (E i)] [∀ i, T2Space (ProbabilityMeasure (E i))]
    (μ : (i : ι) → ProbabilityMeasure (E i))
    (ht : ∀ i, IsTightMeasureSet {(μ i : Measure (E i))}) : IsCompact (multiplePlans μ) := by
  simpa [(isClosed_multiplePlans μ).closure_eq] using
    isCompact_closure_of_isTightMeasureSet (isTightMeasureSet_multiplePlans μ ht)

section Binary

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y]

/-- Compactness of the binary plans, on the ordinary binary product. -/
theorem isCompact_transportPlans [T2Space X] [T2Space Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [T2Space (ProbabilityMeasure X)] [T2Space (ProbabilityMeasure Y)]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (hμ : IsTightMeasureSet {μ.toMeasure}) (hν : IsTightMeasureSet {ν.toMeasure}) :
    IsCompact (transportPlans μ ν) := by
  have hclosed : IsClosed (transportPlans μ ν) := by
    have h₁ := isClosed_eq (ProbabilityMeasure.continuous_map (continuous_fst (X := X) (Y := Y)))
      (continuous_const (y := μ))
    have h₂ := isClosed_eq (ProbabilityMeasure.continuous_map (continuous_snd (X := X) (Y := Y)))
      (continuous_const (y := ν))
    convert h₁.inter h₂ using 1
    ext γ
    simp only [transportPlans, mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun h ↦ ⟨Subtype.ext h.1, Subtype.ext h.2⟩,
      fun h ↦ ⟨congrArg ProbabilityMeasure.toMeasure h.1, congrArg ProbabilityMeasure.toMeasure h.2⟩⟩
  rw [← hclosed.closure_eq]
  apply isCompact_closure_of_isTightMeasureSet
  apply IsTightMeasureSet.prodMk
  · apply hμ.subset
    rintro _ ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    exact hγ.1
  · apply hν.subset
    rintro _ ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    exact hγ.2

end Binary

end GradientFlows
