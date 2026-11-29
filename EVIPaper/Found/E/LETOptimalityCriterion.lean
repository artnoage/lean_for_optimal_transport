module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETDensitySufficiency
public import EVIPaper.Found.E.LETOptimalDensities

/-!
# The Borel density criterion for ordinary LET optimality

codex, 2026-11-22. This is the conull-support formulation of LMS23
Theorem 2.14(1). Optimality is tested against every finite competitor.
-/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ ν : FiniteMeasure X}

/-- An ordinary plan minimizes exactly when its finite densities on conull
endpoint sets obey the cosine product bound there and meet it along the plan. -/
theorem minimizes_iff_density_contact (γ : OrdinaryPlan μ ν) :
    (∀ π : FiniteMeasure (X × X), objective μ ν γ.1 ≤ objective μ ν π) ↔
      ∃ S T, IsEndpointDensitySet μ ν γ.1.toMeasure.fst S ∧
        IsEndpointDensitySet ν μ γ.1.toMeasure.snd T ∧
        (∀ x ∈ S, ∀ y ∈ T, ENNReal.ofReal (hopfLaxCos (dist x y) ^ 2) ≤
          γ.1.toMeasure.fst.rnDeriv μ x * γ.1.toMeasure.snd.rnDeriv ν y) ∧
        ∀ᵐ z ∂γ.1.toMeasure, z.1 ∈ S ∧ z.2 ∈ T ∧
          γ.1.toMeasure.fst.rnDeriv μ z.1 * γ.1.toMeasure.snd.rnDeriv ν z.2 =
            ENNReal.ofReal (hopfLaxCos (dist z.1 z.2) ^ 2) := by
  constructor
  · intro h
    exact exists_optimal_density_sets γ ((minimizes_on_ordinaryPlans_iff γ).mpr h)
  · rintro ⟨S, T, hS, hT, hprod, heq⟩
    exact minimizes_of_rnDeriv_contact γ hS.measurableSet hT.measurableSet hS.conull hT.conull
      hprod (heq.mono fun _ h ↦ h.2.2)

/-- For an arbitrary finite plan, optimality also forces absolute continuity
of its two marginals. This version needs no admissibility input. -/
theorem finitePlan_minimizes_iff_density_contact (η : FiniteMeasure (X × X)) :
    (∀ π : FiniteMeasure (X × X), objective μ ν η ≤ objective μ ν π) ↔
      η.toMeasure.fst ≪ μ.toMeasure ∧ η.toMeasure.snd ≪ ν.toMeasure ∧
      ∃ S T, IsEndpointDensitySet μ ν η.toMeasure.fst S ∧
        IsEndpointDensitySet ν μ η.toMeasure.snd T ∧
        (∀ x ∈ S, ∀ y ∈ T, ENNReal.ofReal (hopfLaxCos (dist x y) ^ 2) ≤
          η.toMeasure.fst.rnDeriv μ x * η.toMeasure.snd.rnDeriv ν y) ∧
        ∀ᵐ z ∂η.toMeasure, z.1 ∈ S ∧ z.2 ∈ T ∧
          η.toMeasure.fst.rnDeriv μ z.1 * η.toMeasure.snd.rnDeriv ν z.2 =
            ENNReal.ofReal (hopfLaxCos (dist z.1 z.2) ^ 2) := by
  constructor
  · intro h
    obtain ⟨hm, hn⟩ := marginals_ac_of_objective_ne_top (objective_ne_top_of_minimizes h)
    exact ⟨hm, hn, (minimizes_iff_density_contact (⟨η, hm, hn⟩ : OrdinaryPlan μ ν)).mp h⟩
  · rintro ⟨hm, hn, h⟩
    exact (minimizes_iff_density_contact (⟨η, hm, hn⟩ : OrdinaryPlan μ ν)).mpr h

end EVIPaper.LogEntropyTransport
