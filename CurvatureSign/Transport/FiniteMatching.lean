module

public import CurvatureSign.Transport.StrictRowMinima
public import CurvatureSign.Transport.CouplingInterpolation

/-!
# Strict nearest-neighbour matching for finitely many labelled particles

The label coupling uses a common finite probability law. Labels may carry
unequal weights. For unique matching the source sites must be distinct
and every off-diagonal move must be strictly more expensive in its row.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set MeasureTheory TopologicalSpace GradientFlows
open scoped ENNReal

variable {ι Y : Type*} [MeasurableSpace ι] [Finite ι] [MeasurableSingletonClass ι]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SeparableSpace Y]

/-- Distribution of a finite labelled family of sites in quadratic Wasserstein space. -/
noncomputable def labelLaw (m : ProbabilityMeasure ι) (x : ι → Y) : Wasserstein Y 2 :=
  ⟨m.map x,by
    obtain ⟨i₀⟩ := m.nonempty
    exact hasFiniteMoment_of_mapped_radius m (measurable_of_finite x) (x i₀) Integrable.of_finite⟩

/-- Joint law pairing the two positions of the same label. -/
noncomputable def labelPlan (m : ProbabilityMeasure ι) (x y : ι → Y) : ProbabilityMeasure (Y × Y) :=
  m.map fun i ↦ (x i,y i)

/-- Mean squared displacement of the given labels. -/
noncomputable def labelCost (m : ProbabilityMeasure ι) (x y : ι → Y) : ℝ :=
  ∫ i, dist (x i) (y i)^2 ∂(m : Measure ι)

theorem labelPlan_mem (m : ProbabilityMeasure ι) (x y : ι → Y) :
    labelPlan m x y ∈ transportPlans (labelLaw m x).toProbabilityMeasure (labelLaw m y).toProbabilityMeasure :=
  ⟨Measure.fst_map_prodMk (measurable_of_finite x) (measurable_of_finite y),
    Measure.snd_map_prodMk (measurable_of_finite x) (measurable_of_finite y)⟩

theorem labelPlan_real_cost (m : ProbabilityMeasure ι) (x y : ι → Y) :
    (∫ p, dist p.1 p.2^2 ∂(labelPlan m x y : Measure (Y × Y))) = labelCost m x y :=
  integral_map (measurable_of_finite (fun i ↦ (x i,y i))).aemeasurable
    (show AEStronglyMeasurable (fun p : Y × Y ↦ dist p.1 p.2^2) _ from (by fun_prop : Measurable _).aestronglyMeasurable)

private theorem labelPlan_cost (m : ProbabilityMeasure ι) (x y : ι → Y) :
    planCost (distPowCost 2) (labelPlan m x y) = ENNReal.ofReal (labelCost m x y) := by
  rw [planCost,labelPlan,ProbabilityMeasure.toMeasure_map,lintegral_map (measurable_distPowCost 2) (measurable_of_finite _),
    labelCost,ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ fun i ↦ sq_nonneg (dist (x i) (y i)))]
  simp only [distPowCost,edist_dist,ENNReal.rpow_two,ENNReal.ofReal_pow dist_nonneg]

private theorem ae_mem_sites (m : ProbabilityMeasure ι) (x : ι → Y) :
    ∀ᵐ z ∂((m.map x : ProbabilityMeasure Y) : Measure Y), z ∈ range x :=
  (ae_map_iff (measurable_of_finite x).aemeasurable (finite_range x).measurableSet).mpr
    (ae_of_all _ fun i ↦ mem_range_self i)

/-- A strict least-cost label in every row determines the only optimal
quadratic coupling, including competitors that split mass. -/
theorem unique_label_matching (m : ProbabilityMeasure ι) {x y : ι → Y}
    (hx : Function.Injective x) (hrow : ∀ i j, i ≠ j → dist (x i) (y i) < dist (x i) (y j)) :
    labelPlan m x y ∈ optimalPlans (distPowCost 2) (labelLaw m x).toProbabilityMeasure (labelLaw m y).toProbabilityMeasure ∧
      ∀ ρ ∈ optimalPlans (distPowCost 2) (labelLaw m x).toProbabilityMeasure (labelLaw m y).toProbabilityMeasure,
        ρ = labelPlan m x y := by
  obtain ⟨i₀⟩ := m.nonempty
  have emb : MeasurableEmbedding x := ⟨hx,measurable_of_finite x,fun s _ ↦ ((s.toFinite).image x).measurableSet⟩
  obtain ⟨T,hT,hxy⟩ := emb.exists_measurable_extend (g := y) (measurable_of_finite y) (fun _ ↦ ⟨y i₀⟩)
  have hν : (m.map x).map T = m.map y := by
    apply Subtype.ext
    change ((m : Measure ι).map x).map T = (m : Measure ι).map y
    rw [Measure.map_map hT (measurable_of_finite x),hxy]
  have hg : labelPlan m x y = graphPlan (m.map x) T := by
    apply Subtype.ext
    change (m : Measure ι).map (fun i ↦ (x i,y i)) = ((m : Measure ι).map x).map (fun z ↦ (z,T z))
    have ht : Measurable (fun z : Y ↦ (z,T z)) := measurable_id.prodMk hT
    rw [Measure.map_map ht (measurable_of_finite x)]
    exact Measure.map_congr (ae_of_all _ fun i ↦ Prod.ext rfl (congrFun hxy i).symm)
  have hfin : planCost (distPowCost 2) (graphPlan (m.map x) T) ≠ ⊤ := by
    rw [← hg,labelPlan_cost]
    exact ENNReal.ofReal_ne_top
  have strict : ∀ z ∈ range x, ∀ w ∈ range y, w ≠ T z → distPowCost 2 (z,T z) < distPowCost 2 (z,w) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
    have e : T (x i) = y i := congrFun hxy i
    rw [e] at h ⊢
    have hij : i ≠ j := fun hij ↦ h (congrArg y hij.symm)
    apply ENNReal.rpow_lt_rpow _ (by norm_num)
    simpa only [edist_dist,ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] using hrow i j hij
  rw [hg]
  exact unique_plan_of_strict_row_minima (measurable_distPowCost 2) hT hν hfin (ae_mem_sites m x) (ae_mem_sites m y) strict

end CurvatureSign.Transport

