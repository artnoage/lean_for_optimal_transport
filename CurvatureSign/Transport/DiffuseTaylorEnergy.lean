module

public import CurvatureSign.Transport.DisplacementMeanConvexity
public import CurvatureSign.Transport.MeanPotentialSteps
public import CurvatureSign.GraphCones.TaylorConvexity

/-!
# The nonlinear energy of measures on the tetrahedral cone

The physical tetrahedral cone carries its Borel structure. Its Taylor potential
has an integrable mean at every quadratic law. The nonlinear energy is globally
Lipschitz and convex along every ordinary Wasserstein geodesic. A particle
minimizer plan gives the associated exact proximal step at the physical time.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set MeasureTheory GradientFlows EVIPaper EVIPaper.Sec2 GraphCone
open scoped NNReal

noncomputable section

/-- Use the Borel sets of the physical metric on a finite graph cone. -/
scoped instance graphConeMeasurableSpace (G : EquilateralGraph) :
    MeasurableSpace (PhysicalCone G.Point) := borel (PhysicalCone G.Point)

scoped instance graphConeBorelSpace (G : EquilateralGraph) :
    BorelSpace (PhysicalCone G.Point) := ⟨rfl⟩

scoped instance graphConeProperSpace (G : EquilateralGraph) :
    ProperSpace (PhysicalCone G.Point) := G.finiteMetricLink.cone_proper

/-- The nonlinear transformation of the mean of the tetrahedral Taylor potential. -/
noncomputable def diffuseTaylorEnergy (E : TaylorPotential) (μ : Wasserstein E.Cone 2) : ℝ :=
  potentialTransform (meanPotential E.energy μ)

/-- The particle Lipschitz bound in the metric form used for integration. -/
theorem exists_taylorPotential_lipschitz (E : TaylorPotential) :
    ∃ K : ℝ≥0, LipschitzWith K E.energy := by
  obtain ⟨L,hL,h⟩ := E.energy_lipschitz
  exact ⟨⟨L,hL⟩,LipschitzWith.of_dist_le_mul fun x y ↦ by
    change dist (E.energy x) (E.energy y) ≤ L*dist x y
    simpa only [Real.dist_eq] using h x y⟩

/-- Finiteness of the defining integral, the global Lipschitz bound and convexity
on every Wasserstein geodesic, for the full range of tetrahedral edge lengths. -/
theorem diffuseTaylorEnergy_properties (E : TaylorPotential) :
    (∀ μ : Wasserstein E.Cone 2, Integrable E.energy μ.toProbabilityMeasure.toMeasure) ∧
    (∃ K : ℝ≥0, LipschitzWith K E.energy ∧ LipschitzWith ((3/2 : ℝ≥0)*K) (diffuseTaylorEnergy E)) ∧
    ∀ γ : ℝ → Wasserstein E.Cone 2, IsGeodesic γ →
      ConvexOn ℝ (Icc 0 1) (fun u ↦ diffuseTaylorEnergy E (γ u)) := by
  obtain ⟨K,hK⟩ := exists_taylorPotential_lipschitz E
  refine ⟨integrable_meanPotential hK,⟨K,hK,potentialTransform_lipschitz.comp (meanPotential_lipschitz hK)⟩,?_⟩
  intro γ hγ
  have C := meanPotential_convex_on_chord E.G.finiteMetricLink.cone_geodesic hK
    (fun _ hg ↦ E.energy_convex_on_chord hg) hγ
  refine ⟨C.1,?_⟩
  intro x hx y hy a b ha hb hab
  exact (potentialTransform_strictMono.monotone (C.2 hx hy ha hb hab)).trans
    (potentialTransform_strictConvex.convexOn.2 (mem_univ _) (mem_univ _) ha hb hab)

/-- Every plan concentrated on exact Taylor particle steps, including plans which
split a particle's mass, gives an optimal coupling and an exact nonlinear step. -/
theorem diffuseTaylorEnergy_step (E : TaylorPotential) {A X : Wasserstein E.Cone 2}
    {s : ℝ} (hs : 0 < s) {π : ProbabilityMeasure (E.Cone × E.Cone)}
    (plan : π ∈ transportPlans A.toProbabilityMeasure X.toProbabilityMeasure)
    (steps : ∀ᵐ p ∂π.toMeasure, IsMMStep (fun y ↦ (E.energy y : EReal)) s p.1 p.2) :
    π ∈ optimalPlans (distPowCost 2) A.toProbabilityMeasure X.toProbabilityMeasure ∧
    IsMMStep (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) (s / potentialRate (meanPotential E.energy X)) A X := by
  obtain ⟨_,hK⟩ := exists_taylorPotential_lipschitz E
  obtain ⟨opt,exactStep⟩ := meanPotential_step_of_particle_plan hK hs plan steps
  exact ⟨opt,potentialTransform_exact_step hs exactStep⟩

end

end CurvatureSign.Transport
