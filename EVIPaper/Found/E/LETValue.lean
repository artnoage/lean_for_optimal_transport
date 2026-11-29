module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETToCone

/-! codex. The ordinary logarithmic entropy–transport infimum equals the square of
the concrete cone distance. A supplied optimizer transfers across the two formulations.
The prescribed restrictions of an ordinary optimizer satisfy Lemma 2.22. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- Finite ordinary plans with the two absolute-continuity constraints of Definition 2.3. -/
abbrev OrdinaryPlan (μ ν : FiniteMeasure X) := {γ : FiniteMeasure (X × X) //
  (γ : Measure (X × X)).fst ≪ (μ : Measure X) ∧ (γ : Measure (X × X)).snd ≪ (ν : Measure X)}

theorem minimizes_on_ordinaryPlans_iff [Dist X] {μ ν : FiniteMeasure X} (γ : OrdinaryPlan μ ν) :
    (∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) ↔
      ∀ π : FiniteMeasure (X × X), objective μ ν γ.1 ≤ objective μ ν π := by
  constructor
  · intro h π
    by_cases ht : objective μ ν π = ⊤
    · rw [ht]
      exact le_top
    · exact h ⟨π, marginals_ac_of_objective_ne_top ht⟩
  · exact fun h π ↦ h π.1

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Every finite ordinary plan bounds squared HK from above. Singular marginals
have infinite objective and the comparison covers that case too. -/
theorem hkDistance_sq_le_objective (μ ν : FiniteMeasure X) (γ : FiniteMeasure (X × X)) :
    ENNReal.ofReal (hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2) ≤ objective μ ν γ := by
  by_cases ht : objective μ ν γ = ⊤
  · rw [ht]
    exact le_top
  obtain ⟨h₀, h₁⟩ := marginals_ac_of_objective_ne_top ht
  rw [hkDistance_sq]
  exact (hkCostInf_le_cost (conePlanOfOrdinary_admissible μ ν γ h₀ h₁)).trans
    (conePlanOfOrdinary_cost_le μ ν γ h₀ h₁)

/-- The infimum in the ordinary admissible class of Definition 2.3 equals squared HK. -/
theorem iInf_objective_ac_eq_hkDistance_sq (μ ν : FiniteMeasure X) :
    (⨅ γ : OrdinaryPlan μ ν, objective μ ν γ.1) = ENNReal.ofReal (hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2) :=
  le_antisymm (iInf_objective_ac_le_hkDistance_sq μ ν)
    (le_iInf fun γ ↦ hkDistance_sq_le_objective μ ν γ.1)

/-- The extended objective on every finite ordinary plan has the same value. -/
theorem iInf_objective_eq_hkDistance_sq (μ ν : FiniteMeasure X) :
    (⨅ γ, objective μ ν γ) = ENNReal.ofReal (hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2) :=
  le_antisymm (iInf_objective_le_hkDistance_sq μ ν) (le_iInf (hkDistance_sq_le_objective μ ν))

/-- Attainment on one side supplies attainment on the other for the given endpoints. -/
theorem ordinary_attains_iff_cone_attains (μ ν : FiniteMeasure X) :
    (∃ γ : OrdinaryPlan μ ν, objective μ ν γ.1 = ENNReal.ofReal (hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2)) ↔
      ∃ α, AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α ∧ conePlanCost α = hkCostInf ⟨μ⟩ ⟨ν⟩ := by
  constructor
  · rintro ⟨γ, hγ⟩
    have ha := conePlanOfOrdinary_admissible μ ν γ.1 γ.2.1 γ.2.2
    exact ⟨_, ha, le_antisymm ((conePlanOfOrdinary_cost_le μ ν γ.1 γ.2.1 γ.2.2).trans_eq
      (hγ.trans (hkDistance_sq _ _))) (hkCostInf_le_cost ha)⟩
  · rintro ⟨α, ha, hα⟩
    obtain ⟨γ, h₀, h₁, hγ⟩ := exists_objective_le_halfConePlanCost ha
    exact ⟨⟨γ, h₀, h₁⟩, le_antisymm (hγ.trans ((halfConePlanCost_le α).trans_eq
      (hα.trans (hkDistance_sq _ _).symm))) (hkDistance_sq_le_objective μ ν γ)⟩

/-- Equation (2.37) for the optimizer and the source-density choice in Lemma 2.22. -/
theorem hkDistance_sq_split_of_minimizes {μ ν : FiniteMeasure X} (γ : OrdinaryPlan μ ν)
    {F : Set X} (hF : MeasurableSet F) (hmin : ∀ π : OrdinaryPlan μ ν,
      objective μ ν γ.1 ≤ objective μ ν π.1) :
    hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 =
      hkDistance ⟨remainingSource μ γ.1 F⟩ ⟨ν.restrict Fᶜ⟩ ^ 2 +
      hkDistance ⟨selectedFiniteSource μ γ.1 F γ.2.1⟩ ⟨ν.restrict F⟩ ^ 2 :=
  hkDistance_sq_split_of_restricted_bounds hF ((minimizes_on_ordinaryPlans_iff γ).mp hmin)
    (iInf_objective_eq_hkDistance_sq _ _).ge (iInf_objective_eq_hkDistance_sq _ _).ge

/-- Corollary 2.23 with its concentration hypothesis expressed by the open π/2-neighborhood
of the deleted set. The identity includes an empty deleted set. -/
theorem hkDistance_sq_farTarget_of_thickening_null {F : Set X} (hF : MeasurableSet F)
    (μ ν : FiniteMeasure X) (hμ : (μ : Measure X) (Metric.thickening (Real.pi / 2) F) = 0) :
    hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 =
      hkDistance ⟨μ⟩ ⟨ν.restrict Fᶜ⟩ ^ 2 + ((ν : Measure X) F).toReal := by
  refine hkDistance_farTarget_sq (S := (Metric.thickening (Real.pi / 2) F)ᶜ)
    Metric.isOpen_thickening.measurableSet.compl hF ?_ ⟨μ⟩ ⟨ν⟩ ?_
  · intro x hx y hy
    exact le_of_not_gt fun hd ↦ hx (Metric.mem_thickening_iff.mpr ⟨y, hy, hd⟩)
  · simpa only [compl_compl] using hμ

end EVIPaper.LogEntropyTransport
