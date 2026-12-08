module

public import CurvatureSign.Transport.MeanPotential
public import CurvatureSign.Transport.NonlinearPotentialClock
public import GradientFlows.Ch5.Gluing
public import EVIPaper.Sec2.EVI

/-!
# Lifting exact particle steps through a nonlinear function of the mean

A transport plan supported on exact particle steps minimizes the mean potential
plus the quadratic Wasserstein penalty. Comparing on a common-source gluing
permits arbitrary mass splitting and every competing law. The scalar supporting
line then gives the physical time of the nonlinear step.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set MeasureTheory GradientFlows EVIPaper.Sec2 TopologicalSpace
open scoped NNReal

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SeparableSpace Y] [CompleteSpace Y]

private theorem mapped_pair_cost {Ω : Type*} [MeasurableSpace Ω] (m : ProbabilityMeasure Ω)
    {x y : Ω → Y} (hx : Measurable x) (hy : Measurable y) {π : ProbabilityMeasure (Y × Y)}
    (h : (m.map fun p ↦ (x p,y p)) = π) :
    (∫ p, dist (x p) (y p)^2 ∂m.toMeasure) = ∫ p, dist p.1 p.2^2 ∂π.toMeasure := by
  rw [← h,ProbabilityMeasure.toMeasure_map,integral_map (hx.prodMk hy).aemeasurable
    (show AEStronglyMeasurable (fun p : Y × Y ↦ dist p.1 p.2^2) _ from
      (by fun_prop : Measurable _).aestronglyMeasurable)]

private theorem compare_particle_step_cost {V : Y → ℝ} {K : ℝ≥0} (hV : LipschitzWith K V)
    {A X : Wasserstein Y 2} {s : ℝ} {π : ProbabilityMeasure (Y × Y)}
    (plan : π ∈ transportPlans A.toProbabilityMeasure X.toProbabilityMeasure)
    (steps : ∀ᵐ p ∂π.toMeasure, IsMMStep (fun y ↦ (V y : EReal)) s p.1 p.2)
    (ν : Wasserstein Y 2) :
    meanPotential V X + (∫ p, dist p.1 p.2^2 ∂π.toMeasure)/(2*s) ≤
      meanPotential V ν + dist A ν^2/(2*s) := by
  have radon := (inferInstance : Fact (RadonSpace Y)).out
  obtain ⟨β,opt⟩ := exists_mem_optimalPlans radon radon (continuous_distPowCost (X := Y) 2).lowerSemicontinuous
    A.toProbabilityMeasure ν.toProbabilityMeasure
  obtain ⟨m,hm⟩ := exists_commonSourceGluing_of_tight π β (plan.1.trans opt.1.1.symm)
    (by rw [opt.1.2]; exact radon.isTight _)
  let a := @Prod.fst Y (Y × Y)
  let x := fun p : Y × Y × Y ↦ p.2.1
  let y := fun p : Y × Y × Y ↦ p.2.2
  have ha : Measurable a := measurable_fst
  have hx : Measurable x := measurable_fst.comp measurable_snd
  have hy : Measurable y := measurable_snd.comp measurable_snd
  have L : (m.map fun p ↦ (a p,x p)) = π := Subtype.ext hm.1
  have R : (m.map fun p ↦ (a p,y p)) = β := Subtype.ext hm.2
  have margA : m.map a = A.toProbabilityMeasure := by
    apply Subtype.ext
    have H := plan.1
    rw [← L,ProbabilityMeasure.toMeasure_map,Measure.fst_map_prodMk ha hx] at H
    exact H
  have margX : m.map x = X.toProbabilityMeasure := by
    apply Subtype.ext
    have H := plan.2
    rw [← L,ProbabilityMeasure.toMeasure_map,Measure.snd_map_prodMk ha hx] at H
    exact H
  have margY : m.map y = ν.toProbabilityMeasure := by
    apply Subtype.ext
    have H := opt.1.2
    rw [← R,ProbabilityMeasure.toMeasure_map,Measure.snd_map_prodMk ha hy] at H
    exact H
  obtain ⟨IX,ex⟩ := mapped_meanPotential hV m hx margX
  obtain ⟨IY,ey⟩ := mapped_meanPotential hV m hy margY
  have C₁ := integrable_mapped_distance m ha hx (margA.symm ▸ A.hasFiniteMoment) (margX.symm ▸ X.hasFiniteMoment)
  have C₂ := integrable_mapped_distance m ha hy (margA.symm ▸ A.hasFiniteMoment) (margY.symm ▸ ν.hasFiniteMoment)
  have lifted : ∀ᵐ p ∂m.toMeasure, IsMMStep (fun v ↦ (V v : EReal)) s (a p) (x p) := by
    have on_pair : ∀ᵐ q ∂(m.toMeasure.map fun p ↦ (a p,x p)),
        IsMMStep (fun v ↦ (V v : EReal)) s q.1 q.2 := by
      change ∀ᵐ q ∂(m.map fun p ↦ (a p,x p)).toMeasure, _
      rwa [L]
    exact ae_of_ae_map (ha.prodMk hx).aemeasurable on_pair
  have bound : (fun p ↦ V (x p)+dist (a p) (x p)^2/(2*s)) ≤ᵐ[m.toMeasure]
      fun p ↦ V (y p)+dist (a p) (y p)^2/(2*s) := by
    filter_upwards [lifted] with p hp
    simpa only [mmFunctional,← EReal.coe_add,EReal.coe_le_coe_iff] using hp (y p)
  have H := integral_mono_ae (IX.add (C₁.div_const _)) (IY.add (C₂.div_const _)) bound
  simp only [Pi.add_apply] at H
  rw [integral_add IX (C₁.div_const _),integral_add IY (C₂.div_const _),integral_div,
    integral_div,ex,ey,mapped_pair_cost m ha hx L,mapped_pair_cost m ha hy R,
    (optimal_iff_coupling_cost_eq opt.1).mp opt] at H
  exact H

/-- A plan concentrated on exact particle steps is optimal for its endpoints and its
output is an exact step of the mean potential against every Wasserstein competitor. -/
theorem meanPotential_step_of_particle_plan {V : Y → ℝ} {K : ℝ≥0} (hV : LipschitzWith K V)
    {A X : Wasserstein Y 2} {s : ℝ} (hs : 0 < s) {π : ProbabilityMeasure (Y × Y)}
    (plan : π ∈ transportPlans A.toProbabilityMeasure X.toProbabilityMeasure)
    (steps : ∀ᵐ p ∂π.toMeasure, IsMMStep (fun y ↦ (V y : EReal)) s p.1 p.2) :
    π ∈ optimalPlans (distPowCost 2) A.toProbabilityMeasure X.toProbabilityMeasure ∧
    IsMMStep (fun μ ↦ (meanPotential V μ : EReal)) s A X := by
  have cmp := compare_particle_step_cost hV plan steps
  have upper := (div_le_div_iff_of_pos_right (by positivity : 0 < 2*s)).mp (le_of_add_le_add_left (cmp X))
  have lower := wasserstein_sq_le_particle_cost π measurable_fst measurable_snd
    (μ := A) (ν := X) (Subtype.ext plan.1) (Subtype.ext plan.2)
  have eq := le_antisymm upper lower
  refine ⟨(optimal_iff_coupling_cost_eq plan).mpr eq,fun ν ↦ ?_⟩
  simp only [mmFunctional,← EReal.coe_add,EReal.coe_le_coe_iff]
  simpa only [eq] using cmp ν

/-- A supporting-line time change carries any exact step of a real energy to an
exact step of its nonlinear transform. -/
theorem potentialTransform_exact_step {X : Type*} [PseudoMetricSpace X] {m : X → ℝ}
    {a x : X} {s : ℝ} (hs : 0 < s) (step : IsMMStep (fun y ↦ (m y : EReal)) s a x) :
    IsMMStep (fun y ↦ (potentialTransform (m y) : EReal)) (s / potentialRate (m x)) a x := by
  have rate : 0 < potentialRate (m x) := by linarith only [(potentialRate_bounds (m x)).1]
  have penalty (y : X) : dist a y^2/(2*(s/potentialRate (m x))) =
      potentialRate (m x)*(dist a y^2/(2*s)) := by field_simp
  intro y
  have best := step y
  simp only [mmFunctional,← EReal.coe_add,EReal.coe_le_coe_iff] at best ⊢
  rw [penalty,penalty]
  linarith only [mul_le_mul_of_nonneg_left best rate.le,potentialTransform_tangent (m x) (m y)]

end CurvatureSign.Transport
