module

public import CurvatureSign.Transport.FiniteMatching

/-!
# Short-time optimal matching of collision-free particle trajectories

Compactness of the time interval gives a positive separation for finitely
many disjoint labels at equal times. The label coupling is then uniquely
optimal on all sufficiently short subintervals.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set MeasureTheory TopologicalSpace GradientFlows EVIPaper.Sec2

variable {ι Y : Type*} [Finite ι] [MetricSpace Y] {c : ι → ℝ → Y}

/-- A finite family of paths continuous on the unit interval with distinct
positions at each time has a uniform positive separation of distinct labels. -/
theorem collision_free_separation [Nonempty ι] (hc : ∀ i, ContinuousOn (c i) (Icc 0 1))
    (hf : ∀ t ∈ Icc 0 1, Function.Injective (fun i ↦ c i t)) :
    ∃ δ > 0, ∀ t ∈ Icc 0 1, ∀ i j, i ≠ j → δ ≤ dist (c i t) (c j t) := by
  have pair (i j : ι) : ∃ d > 0, ∀ t ∈ Icc 0 1, i ≠ j → d ≤ dist (c i t) (c j t) := by
    by_cases h : i = j
    · exact ⟨1,one_pos,fun _ _ hij ↦ (hij h).elim⟩
    obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) (continuous_dist.comp_continuousOn ((hc i).prodMk (hc j)))
    exact ⟨_,dist_pos.mpr (fun e ↦ h (hf t ht e)),fun s hs _ ↦ isMinOn_iff.mp hm s hs⟩
  choose d hd hb using pair
  obtain ⟨k,hk⟩ := Finite.exists_min (fun p : ι × ι ↦ d p.1 p.2)
  exact ⟨d k.1 k.2,hd k.1 k.2,fun t ht i j hij ↦ (hk (i,j)).trans (hb i j t ht hij)⟩

/-- At sufficiently close times, the paired label is strictly closer than
every competing label. The time radius works uniformly across the interval. -/
theorem collision_free_strict_rows [Nonempty ι] (hc : ∀ i, IsGeodesic (c i))
    (hf : ∀ t ∈ Icc 0 1, Function.Injective (fun i ↦ c i t)) :
    ∃ ε > 0, ∀ s ∈ Icc 0 1, ∀ u ∈ Icc 0 1, |u-s| < ε →
      ∀ i j, i ≠ j → dist (c i s) (c i u) < dist (c i s) (c j u) := by
  obtain ⟨δ,hδ,sep⟩ := collision_free_separation (fun i ↦ (hc i).continuousOn) hf
  obtain ⟨k,hk⟩ := Finite.exists_max (fun i ↦ dist (c i 0) (c i 1))
  let L := dist (c k 0) (c k 1) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨δ/(2*L),by positivity,?_⟩
  intro s hs u hu close i j hij
  have short := (lt_div_iff₀ (by positivity : 0 < 2*L)).mp close
  have speed : dist (c i s) (c i u) ≤ |u-s| * L := by
    rw [(hc i).dist_eq s hs u hu]
    exact mul_le_mul_of_nonneg_left ((hk i).trans (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _)
  have T := dist_triangle (c i u) (c i s) (c j u)
  rw [dist_comm (c i u) (c i s)] at T
  linarith only [sep u hu i j hij,T,speed,short]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MeasurableSpace Y] [BorelSpace Y] [SeparableSpace Y]

omit [Finite ι] [MeasurableSingletonClass ι] [MeasurableSpace Y] [BorelSpace Y] [SeparableSpace Y] in
/-- Scaling of the mean squared label cost under restriction to any two times. -/
theorem labelCost_subinterval (m : ProbabilityMeasure ι) (hc : ∀ i, IsGeodesic (c i))
    {s u : ℝ} (hs : s ∈ Icc 0 1) (hu : u ∈ Icc 0 1) :
    labelCost m (fun i ↦ c i s) (fun i ↦ c i u) = (u-s)^2 * labelCost m (fun i ↦ c i 0) (fun i ↦ c i 1) := by
  unfold labelCost
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun i ↦ (hc i).dist_sq hs hu)

variable [CompleteSpace Y]

/-- On each short subinterval the label coupling is the unique optimal plan
and its squared Wasserstein cost is exactly the squared time length times
the mean squared full-interval label displacement. -/
theorem collision_free_local_matching (m : ProbabilityMeasure ι) (hc : ∀ i, IsGeodesic (c i))
    (hf : ∀ t ∈ Icc 0 1, Function.Injective (fun i ↦ c i t)) :
    ∃ ε > 0, ∀ s ∈ Icc 0 1, ∀ u ∈ Icc 0 1, |u-s| < ε →
      let x := fun i ↦ c i s
      let y := fun i ↦ c i u
      let plans := optimalPlans (distPowCost 2) (labelLaw m x).toProbabilityMeasure (labelLaw m y).toProbabilityMeasure
      labelPlan m x y ∈ plans ∧ (∀ ρ ∈ plans, ρ = labelPlan m x y) ∧
        dist (labelLaw m x) (labelLaw m y)^2 = (u-s)^2 * labelCost m (fun i ↦ c i 0) (fun i ↦ c i 1) := by
  let : Nonempty ι := m.nonempty
  obtain ⟨ε,hε,rows⟩ := collision_free_strict_rows hc hf
  refine ⟨ε,hε,?_⟩
  intro s hs u hu close
  dsimp only
  obtain ⟨ho,huq⟩ := unique_label_matching m (hf s hs) (rows s hs u hu close)
  have eq := (optimal_iff_coupling_cost_eq (labelPlan_mem m _ _)).mp ho
  exact ⟨ho,huq,eq.symm.trans ((labelPlan_real_cost m _ _).trans (labelCost_subinterval m hc hs hu))⟩

end CurvatureSign.Transport

