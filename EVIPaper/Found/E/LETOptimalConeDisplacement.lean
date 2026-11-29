module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETConeDilation

/-! Author: codex. Displacement bounds on the active pairs of an optimal cone plan. -/

@[expose] public section
namespace EVIPaper.LogEntropyTransport

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ ν : FiniteMeasure X}
  {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

/-- The matched-mass projection carries a displacement bound back to all short pairs
of the original cone plan, almost everywhere for that plan. -/
theorem ae_dist_le_on_shortPairs_of_planOfCone (o : X) (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α)
    {D : ℝ} (hD : ∀ᵐ q ∂(planOfCone o h : Measure (X × X)), dist q.1 q.2 ≤ D) :
    ∀ᵐ z ∂(α : Measure (PhysicalCone X × PhysicalCone X)), z ∈ ConePair.shortPairs X →
      dist (basePair o z).1 (basePair o z).2 ≤ D := by
  simp only [planOfCone] at hD
  have hp := (ae_withDensity_iff (μ := (α : Measure (PhysicalCone X × PhysicalCone X)))
    (p := fun z ↦ dist (basePair o z).1 (basePair o z).2 ≤ D)
    (measurable_coneMatch o).ennreal_ofReal).mp
      (ae_of_ae_map (p := fun q : X × X ↦ dist q.1 q.2 ≤ D)
        (measurable_basePair o).aemeasurable hD)
  filter_upwards [hp] with z hz hshort
  apply hz
  apply (ENNReal.ofReal_pos.mpr ?_).ne'
  rw [← matchFactor_sq_eq_coneMatch]
  exact sq_pos_of_pos ((matchFactor_pos_iff z).mpr hshort)

/-- A displacement bound shared by ordinary LET minimizers holds on the active pairs
of each exact optimal cone plan. The extended LET objective ranges over all finite plans. -/
theorem ae_dist_le_on_shortPairs_of_optimal (o : X) (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α)
    (hopt : conePlanCost α = hkCostInf ⟨μ⟩ ⟨ν⟩) {D : ℝ}
    (hD : ∀ γ : FiniteMeasure (X × X), (∀ π, objective μ ν γ ≤ objective μ ν π) →
      ∀ᵐ q ∂(γ : Measure (X × X)), dist q.1 q.2 ≤ D) :
    ∀ᵐ z ∂(α : Measure (PhysicalCone X × PhysicalCone X)), z ∈ ConePair.shortPairs X →
      dist (basePair o z).1 (basePair o z).2 ≤ D := by
  have hm := projection_dilatedActivePlan_optimal o h hopt
  rw [map_dilatedActivePlan_eq_planOfCone] at hm
  exact ae_dist_le_on_shortPairs_of_planOfCone o h (hD _ hm.2.2)

/-- The same transfer when the hypothesis quantifies over the ordinary admissible class
of Definition 2.3, with both marginal absolute-continuity constraints. -/
theorem ae_dist_le_on_shortPairs_of_ordinary_minimizers (o : X) (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α)
    (hopt : conePlanCost α = hkCostInf ⟨μ⟩ ⟨ν⟩) {D : ℝ}
    (hD : ∀ γ : OrdinaryPlan μ ν, (∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) →
      ∀ᵐ q ∂(γ.1 : Measure (X × X)), dist q.1 q.2 ≤ D) :
    ∀ᵐ z ∂(α : Measure (PhysicalCone X × PhysicalCone X)), z ∈ ConePair.shortPairs X →
      dist (basePair o z).1 (basePair o z).2 ≤ D := by
  apply ae_dist_le_on_shortPairs_of_optimal o h hopt
  intro γ hγ
  let π : OrdinaryPlan μ ν := ⟨γ, marginals_ac_of_objective_ne_top
    (objective_ne_top_of_minimizes hγ)⟩
  exact hD π (fun η ↦ hγ η.1)

end EVIPaper.LogEntropyTransport
