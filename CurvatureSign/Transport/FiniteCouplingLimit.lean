module

public import CurvatureSign.Transport.CouplingQuantization
public import CurvatureSign.Transport.EmpiricalPerturbation

/-!
# From finite couplings to all couplings

Passing to finite laws on the space of pairs preserves both the interpolated
laws and the actual cost in the limit. Weak displacement convexity on the
hyperbolic plane therefore gives the full-cost inequality for every coupling
under the geodesic CAT(0) structure of the base.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Filter MeasureTheory TopologicalSpace GradientFlows EVIPaper EVIPaper.Sec2 EVIPaper.Sec5
open scoped UpperHalfPlane Topology

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SeparableSpace Y]
  [GeodesicSpace Y] [CompleteSpace Y]

/-- On a complete separable geodesic CAT(0) base the full-cost inequality
for all finitely supported joint laws extends to every coupling of P₂ laws. -/
theorem coupling_energy_of_finite_labels (C : CAT0On (univ : Set Y)) {φ : Wasserstein Y 2 → ℝ}
    (hcont : Continuous φ) {lam : ℝ}
    (bound : ∀ (s : Finset (Y × Y)) (m : ProbabilityMeasure s) (t : unitInterval),
      φ (labelLaw m (fun i ↦ couplingPoint t i.val)) ≤
        (1 - (t:ℝ)) * φ (labelLaw m (fun i ↦ i.val.1)) + (t:ℝ) * φ (labelLaw m (fun i ↦ i.val.2)) -
          lam / 2 * (t:ℝ) * (1 - (t:ℝ)) * labelCost m (fun i ↦ i.val.1) (fun i ↦ i.val.2))
    {μ ν : Wasserstein Y 2} {π : ProbabilityMeasure (Y × Y)}
    (hπ : π ∈ transportPlans μ.toProbabilityMeasure ν.toProbabilityMeasure) (t : unitInterval) :
    φ (couplingChord C hπ t) ≤ (1 - (t:ℝ)) * φ μ + (t:ℝ) * φ ν -
      lam / 2 * (t:ℝ) * (1 - (t:ℝ)) * ∫ p, dist p.1 p.2 ^ 2 ∂(π : Measure (Y × Y)) := by
  obtain ⟨o⟩ := μ.toProbabilityMeasure.nonempty
  let q := finiteQuantizer (o,o)
  let w := fun n ↦ rangeWeights π (q n)
  have E (u : unitInterval) :
      Tendsto (fun n ↦ φ (labelLaw (w n) (fun i ↦ couplingPoint u i.val))) atTop
        (𝓝 (φ (couplingChord C hπ u))) := by
    simpa only [Function.comp_def] using (hcont.tendsto _).comp (tendsto_quantized_chords C hπ o u)
  have p₀ : couplingPoint (Y := Y) 0 = Prod.fst := funext fun p ↦ (baseChord_between p.1 p.2).2.1
  have p₁ : couplingPoint (Y := Y) 1 = Prod.snd := funext fun p ↦ (baseChord_between p.1 p.2).2.2
  have E₀ := E 0
  have E₁ := E 1
  rw [p₀, couplingChord_zero] at E₀
  rw [p₁, couplingChord_one] at E₁
  have Q := tendsto_quantized_coupling_cost hπ o
  apply le_of_tendsto_of_tendsto' (E t) (((tendsto_const_nhds.mul E₀).add
    (tendsto_const_nhds.mul E₁)).sub (tendsto_const_nhds.mul Q))
  exact fun n ↦ bound (q n).range (w n) t

/-- Weak displacement convexity of a continuous real energy implies the
manuscript inequality along every coupling on the hyperbolic plane, given
the geodesic structure and the global CAT(0) inequality on the base. -/
theorem energy_on_hyperbolic_coupling [GeodesicSpace ℍ] (C : CAT0On (univ : Set ℍ))
    {φ : Wasserstein ℍ 2 → ℝ} (hcont : Continuous φ) {lam : ℝ}
    (hφ : MSConvex (fun μ ↦ (φ μ : EReal)) lam) {μ ν : Wasserstein ℍ 2}
    {π : ProbabilityMeasure (ℍ × ℍ)} (hπ : π ∈ transportPlans μ.toProbabilityMeasure ν.toProbabilityMeasure)
    (t : unitInterval) :
    φ (couplingChord C hπ t) ≤ (1 - (t:ℝ)) * φ μ + (t:ℝ) * φ ν -
      lam / 2 * (t:ℝ) * (1 - (t:ℝ)) * ∫ p, dist p.1 p.2 ^ 2 ∂(π : Measure (ℍ × ℍ)) := by
  apply coupling_energy_of_finite_labels C hcont _ hπ t
  intro s m u
  simpa only [couplingChord_labelPlan, labelPlan_real_cost, couplingPoint] using
    energy_on_hyperbolic_labelPlan C m (fun i ↦ i.val.1) (fun i ↦ i.val.2) hcont hφ u

end CurvatureSign.Transport
