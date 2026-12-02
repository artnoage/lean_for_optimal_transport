module

/- Written by codex. -/

public import Mathlib.MeasureTheory.Measure.Regular

/-!
# A modulus of continuity from the mass of intervals

Ambrosio, Gigli and Savaré, *Gradient Flows* (2nd ed., 2008), Remark 3.3.2,
p. 69, use the mass of the closed interval between two times in Proposition 3.3.1.
The exceptional times are the points with positive singleton mass.
-/

@[expose] public section

namespace GradientFlows

open Filter MeasureTheory Set Topology

/-- An s-finite measure has at most countably many points of positive mass. -/
theorem countable_measure_singleton_ne_zero {I : Type*} [MeasurableSpace I]
    [MeasurableSingletonClass I] (μ : Measure I) [SFinite μ] :
    {r : I | μ {r} ≠ 0}.Countable := by
  simpa only [pos_iff_ne_zero] using Measure.countable_meas_pos_of_disjoint_iUnion
    (μ := μ) (fun r : I ↦ measurableSet_singleton r) (fun _ _ h ↦ disjoint_singleton.mpr h)

/-- **AGS Remark 3.3.2**. The mass of a closed interval tends to zero as both endpoints
approach a point of zero mass. This applies to finite Borel measures on real intervals,
including at their endpoints. -/
theorem tendsto_measure_uIcc_of_measure_singleton_zero {I : Type*} [LinearOrder I]
    [TopologicalSpace I] [OrderTopology I] [MeasurableSpace I] (μ : Measure I)
    [μ.OuterRegular] {r : I} (hr : μ {r} = 0) :
    Tendsto (fun z : I × I ↦ μ (uIcc z.1 z.2)) (𝓝 (r, r)) (𝓝 0) := by
  have hI : Tendsto (fun z : I × I ↦ uIcc z.1 z.2) (𝓝 (r, r)) (𝓝 r).smallSets :=
    (continuous_fst.tendsto (r, r)).uIcc (continuous_snd.tendsto (r, r))
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨U, hrU, hU, hμU⟩ := ({r} : Set I).exists_isOpen_lt_of_lt (μ := μ) ε (hr ▸ hε)
  have hsub := tendsto_smallSets_iff.mp hI U (hU.mem_nhds (hrU (mem_singleton r)))
  exact hsub.mono fun z hz ↦ (measure_mono hz).trans hμU.le

end GradientFlows
