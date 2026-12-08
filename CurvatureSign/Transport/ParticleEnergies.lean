module

public import CurvatureSign.Transport.IntegratedConvexity
public import CurvatureSign.Transport.ProductChords

/-!
# Potential and interaction energies of a quadratic Wasserstein law

The interaction uses two independent particles with the same marginal.
Quadratic lower bounds give real integrable minorants both on the
particle space and on its independent square.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set MeasureTheory TopologicalSpace GradientFlows

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Extended potential integral on Wasserstein space. -/
noncomputable def potentialEnergy (V : Y → EReal) (μ : Wasserstein Y 2) : EReal :=
  erealIntegral μ.toProbabilityMeasure.toMeasure V

/-- Unscaled interaction integral with the product of two independent copies
of the same law, for an interaction on the squared-sum product. -/
noncomputable def interactionIntegral (K : WithLp 2 (Y × Y) → EReal) (μ : Wasserstein Y 2) : EReal :=
  erealIntegral (μ.toProbabilityMeasure.toMeasure.prod μ.toProbabilityMeasure.toMeasure)
    (fun p ↦ K (WithLp.toLp 2 p))

/-- The potential plus half of the two-particle interaction integral. -/
noncomputable def potentialInteractionEnergy (V : Y → EReal) (K : WithLp 2 (Y × Y) → EReal)
    (μ : Wasserstein Y 2) : EReal := potentialEnergy V μ + ((1/2:ℝ) : EReal)*interactionIntegral K μ

/-- Evaluation of the potential using any measurable representation of the law. -/
theorem potentialEnergy_of_map {V : Y → EReal} (hV : Measurable V) (m : ProbabilityMeasure Ω)
    {u : Ω → Y} (hu : Measurable u) {μ : Wasserstein Y 2} (hμ : m.map u = μ.toProbabilityMeasure) :
    potentialEnergy V μ = erealIntegral (m : Measure Ω) (fun x ↦ V (u x)) := by
  rw [potentialEnergy,← hμ,ProbabilityMeasure.toMeasure_map,erealIntegral_map hu hV]

/-- Evaluation of the interaction on the independent square of the particle space. -/
theorem interactionIntegral_of_map {K : WithLp 2 (Y × Y) → EReal}
    (hK : Measurable (fun p : Y × Y ↦ K (WithLp.toLp 2 p))) (m : ProbabilityMeasure Ω)
    {u : Ω → Y} (hu : Measurable u) {μ : Wasserstein Y 2} (hμ : m.map u = μ.toProbabilityMeasure) :
    interactionIntegral K μ = erealIntegral ((m : Measure Ω).prod (m : Measure Ω))
      (fun p ↦ K (WithLp.toLp 2 (u p.1,u p.2))) := by
  rw [interactionIntegral,← hμ,ProbabilityMeasure.toMeasure_map,Measure.map_prod_map _ _ hu hu,
    erealIntegral_map (hu.prodMap hu) hK]
  rfl

variable [BorelSpace Y] [SeparableSpace Y]

/-- The quadratic minorant of the potential pulls back to an integrable
minorant on every particle representation of a P₂ law. -/
theorem potential_minorant_of_map {V : Y → EReal} (o : Y) (c : ℝ)
    (hV : ∀ y, ((-(c*(1+dist y o^2)) : ℝ) : EReal) ≤ V y) (m : ProbabilityMeasure Ω)
    {u : Ω → Y} (hu : Measurable u)
    (hμ : HasFiniteMoment 2 ((m.map u : ProbabilityMeasure Y) : Measure Y)) :
    HasIntegrableMinorant (m : Measure Ω) (fun p ↦ V (u p)) := by
  have I := integrable_mapped_radius m hu hμ o
  exact ⟨_,(((integrable_const 1).add I).const_mul c).neg,ae_of_all _ fun p ↦ hV (u p)⟩

/-- The interaction minorant is integrable on two independent copies of
the particles. Both reference radii have finite second moments. -/
theorem interaction_minorant_of_map {K : WithLp 2 (Y × Y) → EReal} (o : Y) (c : ℝ)
    (hK : ∀ y z, ((-(c*(1+dist y o^2+dist z o^2)) : ℝ) : EReal) ≤ K (WithLp.toLp 2 (y,z)))
    (m : ProbabilityMeasure Ω) {u : Ω → Y} (hu : Measurable u)
    (hμ : HasFiniteMoment 2 ((m.map u : ProbabilityMeasure Y) : Measure Y)) :
    HasIntegrableMinorant ((m : Measure Ω).prod (m : Measure Ω))
      (fun p ↦ K (WithLp.toLp 2 (u p.1,u p.2))) := by
  have I := integrable_mapped_radius m hu hμ o
  have J := ((integrable_const 1).add (I.comp_fst (m : Measure Ω))).add (I.comp_snd (m : Measure Ω))
  exact ⟨_,(J.const_mul c).neg,ae_of_all _ fun p ↦ hK (u p.1) (u p.2)⟩

end CurvatureSign.Transport

