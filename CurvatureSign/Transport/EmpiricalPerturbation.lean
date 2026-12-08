module

public import CurvatureSign.Transport.HyperbolicPerturbations
public import CurvatureSign.Transport.CollisionFreeConvexity
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure

/-!
# Passing the collision-free inequality to all finite hyperbolic couplings

Perturbations preserve every individual squared displacement and all label
weights. The endpoint and intermediate laws converge in quadratic
Wasserstein distance for the same sequence of perturbed paths.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Filter MeasureTheory TopologicalSpace GradientFlows EVIPaper EVIPaper.Sec2 EVIPaper.Sec5
open scoped UpperHalfPlane Topology

variable {ι : Type*} [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Pointwise convergence of finitely many labelled sites implies
Wasserstein convergence of their laws with the same probability weights. -/
theorem tendsto_labelLaw {Y A : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SeparableSpace Y] [CompleteSpace Y] (m : ProbabilityMeasure ι)
    {l : Filter A} {x : A → ι → Y} {y : ι → Y} (h : ∀ i, Tendsto (fun n ↦ x n i) l (𝓝 (y i))) :
    Tendsto (fun n ↦ labelLaw m (x n)) l (𝓝 (labelLaw m y)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall := eventually_all.mpr (fun i ↦ Metric.tendsto_nhds.mp (h i) (ε/2) (half_pos hε))
  filter_upwards [hsmall] with n hn
  have K := wasserstein_sq_le_particle_cost m (measurable_of_finite (x n)) (measurable_of_finite y)
    (μ := labelLaw m (x n)) (ν := labelLaw m y) rfl rfl
  have bound : (∫ i, dist (x n i) (y i)^2 ∂(m : Measure ι)) ≤ (ε/2)^2 := calc
    _ ≤ ∫ _ : ι, (ε/2)^2 ∂(m : Measure ι) := integral_mono Integrable.of_finite (integrable_const _)
      (fun i ↦ pow_le_pow_left₀ dist_nonneg (hn i).le 2)
    _ = _ := by simp
  exact (le_of_sq_le_sq (K.trans bound) (half_pos hε).le).trans_lt (half_lt_self hε)

/-- Every finite family of hyperbolic geodesics admits collision-free geodesic
approximations with exactly the original cost and W₂ convergence at each time. -/
theorem approximate_hyperbolic_labels (m : ProbabilityMeasure ι) {c : ι → ℝ → ℍ}
    (hc : ∀ i, IsGeodesic (c i)) :
    ∃ d : ℕ → ι → ℝ → ℍ, (∀ n i, IsGeodesic (d n i)) ∧
      (∀ n t, t ∈ Icc 0 1 → Function.Injective (fun i ↦ d n i t)) ∧
      (∀ n, labelCost m (fun i ↦ d n i 0) (fun i ↦ d n i 1) = labelCost m (fun i ↦ c i 0) (fun i ↦ c i 1)) ∧
      ∀ t : ℝ, Tendsto (fun n ↦ labelLaw m (fun i ↦ d n i t)) atTop (𝓝 (labelLaw m (fun i ↦ c i t))) := by
  obtain ⟨g,hg,hfree⟩ := collision_free_motion_sequence hc
  refine ⟨fun n i t ↦ hyperbolicMotion (g n i) (c i t),fun n i ↦ hyperbolicMotion_geodesic _ (hc i),hfree,?_,?_⟩
  · intro n
    exact integral_congr_ae (ae_of_all _ fun i ↦ congrArg (fun r : ℝ ↦ r^2) ((isometry_hyperbolicMotion (g n i)).dist_eq _ _))
  · intro t
    apply tendsto_labelLaw
    intro i
    simpa only [Function.comp_def, hyperbolicMotion_identity] using ((continuous_hyperbolicMotion (c i t)).tendsto identityMotion).comp (hg i)

/-- For a continuous real energy the full-cost inequality on collision-free
finite trajectories implies it on all finite trajectories of the hyperbolic plane. -/
theorem hyperbolic_empirical_of_collision_free (m : ProbabilityMeasure ι)
    {φ : Wasserstein ℍ 2 → ℝ} (hcont : Continuous φ) {lam : ℝ}
    (bound : ∀ d : ι → ℝ → ℍ, (∀ i, IsGeodesic (d i)) →
      (∀ t ∈ Icc 0 1, Function.Injective (fun i ↦ d i t)) → ∀ t : unitInterval,
      φ (labelLaw m (fun i ↦ d i t)) ≤ (1-(t:ℝ))*φ (labelLaw m (fun i ↦ d i 0)) +
        (t:ℝ)*φ (labelLaw m (fun i ↦ d i 1)) - lam/2*(t:ℝ)*(1-(t:ℝ))*labelCost m (fun i ↦ d i 0) (fun i ↦ d i 1))
    {c : ι → ℝ → ℍ} (hc : ∀ i, IsGeodesic (c i)) (t : unitInterval) :
    φ (labelLaw m (fun i ↦ c i t)) ≤ (1-(t:ℝ))*φ (labelLaw m (fun i ↦ c i 0)) +
      (t:ℝ)*φ (labelLaw m (fun i ↦ c i 1)) - lam/2*(t:ℝ)*(1-(t:ℝ))*labelCost m (fun i ↦ c i 0) (fun i ↦ c i 1) := by
  obtain ⟨d,hgeo,hfree,hcost,hlim⟩ := approximate_hyperbolic_labels m hc
  have E (u : ℝ) : Tendsto (fun n ↦ φ (labelLaw m (fun i ↦ d n i u))) atTop
      (𝓝 (φ (labelLaw m (fun i ↦ c i u)))) := by
    simpa only [Function.comp_def] using (hcont.tendsto _).comp (hlim u)
  apply le_of_tendsto_of_tendsto' (E t) (((tendsto_const_nhds.mul (E 0)).add (tendsto_const_nhds.mul (E 1))).sub tendsto_const_nhds)
  intro n
  simpa only [hcost n] using bound (d n) (hgeo n) (hfree n) t

/-- With the geodesic CAT(0) structure on the upper half-plane, the
manuscript inequality holds for all finite couplings, allowing collisions
and repeated endpoints and using the actual cost of the pairing. -/
theorem energy_on_hyperbolic_labelPlan [GeodesicSpace ℍ] (C : CAT0On (univ : Set ℍ))
    (m : ProbabilityMeasure ι) (x y : ι → ℍ) {φ : Wasserstein ℍ 2 → ℝ} (hcont : Continuous φ)
    {lam : ℝ} (hφ : MSConvex (fun μ ↦ (φ μ : EReal)) lam) (t : unitInterval) :
    φ (couplingChord C (labelPlan_mem m x y) t) ≤ (1-(t:ℝ))*φ (labelLaw m x)+(t:ℝ)*φ (labelLaw m y)-
      lam/2*(t:ℝ)*(1-(t:ℝ))*(∫ p, dist p.1 p.2^2 ∂(labelPlan m x y : Measure (ℍ × ℍ))) := by
  have B := hyperbolic_empirical_of_collision_free m hcont (lam := lam)
    (fun _ hd hf ↦ energy_on_collision_free_labels C m hd hf hcont hφ)
    (fun i ↦ (baseChord_between (x i) (y i)).1) t
  have h₀ : (fun i ↦ baseChord (x i) (y i) 0) = x := funext fun i ↦ (baseChord_between (x i) (y i)).2.1
  have h₁ : (fun i ↦ baseChord (x i) (y i) 1) = y := funext fun i ↦ (baseChord_between (x i) (y i)).2.2
  rw [h₀,h₁] at B
  rwa [couplingChord_labelPlan,labelPlan_real_cost]

end CurvatureSign.Transport

