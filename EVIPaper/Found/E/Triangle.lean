module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.FiniteCost
public import EVIPaper.Found.M.HomogeneousGluing
public import EVIPaper.Found.M.SquareIntegral

/-! Author: codex. The concrete HK triangle inequality from finite homogeneous gluing
and approximate plans. No optimizer, LET equivalence, or abstract HK interface is used. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- For a finite three-plan, its outer square-root cost is bounded by the sum of its
adjacent square-root costs, provided those adjacent costs are finite. -/
theorem conePlanCost_outer_sqrt_le [MetricSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    (γ : FiniteMeasure ((PhysicalCone X × PhysicalCone X) × PhysicalCone X))
    (h₀₁ : conePlanCost (FinitePlan.first γ) ≠ ⊤)
    (h₁₂ : conePlanCost (γ.map (fun p ↦ (p.1.2, p.2))) ≠ ⊤) :
    Real.sqrt (conePlanCost (γ.map (fun p ↦ (p.1.1, p.2)))).toReal ≤
      Real.sqrt (conePlanCost (FinitePlan.first γ)).toReal +
        Real.sqrt (conePlanCost (γ.map (fun p ↦ (p.1.2, p.2)))).toReal := by
  have h₂ : Measurable (fun p : (PhysicalCone X × PhysicalCone X) × PhysicalCone X ↦
      (p.1.2, p.2)) := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have h₀ : Measurable (fun p : (PhysicalCone X × PhysicalCone X) × PhysicalCone X ↦
      (p.1.1, p.2)) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  simp only [FinitePlan.first, conePlanCost_map γ measurable_fst,
    conePlanCost_map γ h₂, conePlanCost_map γ h₀, cost, ← dist_sq] at h₀₁ h₁₂ ⊢
  exact sqrt_lintegral_sq_le_add
    ((measurable_fst.comp measurable_fst).dist
      (measurable_snd.comp measurable_fst)).aemeasurable
    ((measurable_snd.comp measurable_fst).dist measurable_snd).aemeasurable
    (fun _ ↦ dist_nonneg) (fun _ ↦ dist_nonneg) (fun _ ↦ dist_nonneg)
    (fun p ↦ dist_triangle p.1.1 p.1.2 p.2) h₀₁ h₁₂

/-- An admissible finite plan bounds the distance defined by the cone infimum. -/
theorem hkDistance_le_sqrt_cost [MetricSpace X] {μ ν : HKMeasure X}
    {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (hα : AdmissiblePlan μ ν α) :
    hkDistance μ ν ≤ Real.sqrt (conePlanCost α).toReal := by
  apply Real.sqrt_le_sqrt
  have hi : hkCostInf μ ν ≤ conePlanCost α := by
    exact iInf_le (fun a : {a : FiniteMeasure (PhysicalCone X × PhysicalCone X) //
      AdmissiblePlan μ ν a} ↦ conePlanCost a.1) ⟨α, hα⟩
  exact ENNReal.toReal_mono hα.cost_ne_top hi

/-- The infimum has arbitrarily close finite-plan competitors in square-root cost.
This uses no attainment or metric axiom. -/
theorem exists_admissiblePlan_sqrt_cost_lt [Dist X] (μ ν : HKMeasure X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ α : FiniteMeasure (PhysicalCone X × PhysicalCone X), AdmissiblePlan μ ν α ∧
      Real.sqrt (conePlanCost α).toReal < hkDistance μ ν + ε := by
  have hp : 0 < hkDistance μ ν + ε := add_pos_of_nonneg_of_pos (hkDistance_nonneg μ ν) hε
  have hsq : hkDistance μ ν ^ 2 < (hkDistance μ ν + ε) ^ 2 := by
    nlinarith [hkDistance_nonneg μ ν]
  have hlt : hkCostInf μ ν < ENNReal.ofReal ((hkDistance μ ν + ε) ^ 2) := by
    rw [← hkDistance_sq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hsq
  obtain ⟨α, hα⟩ := iInf_lt_iff.mp hlt
  have ht : conePlanCost α.1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hα.le
  refine ⟨α.1, α.2, (Real.sqrt_lt ENNReal.toReal_nonneg hp.le).mpr ?_⟩
  have hr := (ENNReal.toReal_lt_toReal ht ENNReal.ofReal_ne_top).mpr hα
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using hr

/-- Gluing gives an outer admissible finite plan with the sharp square-root cost bound. -/
theorem exists_admissiblePlan_triangle [MetricSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X] {μ₀ μ₁ μ₂ : HKMeasure X}
    {α β : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (hα : AdmissiblePlan μ₀ μ₁ α) (hβ : AdmissiblePlan μ₁ μ₂ β) :
    ∃ ζ : FiniteMeasure (PhysicalCone X × PhysicalCone X), AdmissiblePlan μ₀ μ₂ ζ ∧
      Real.sqrt (conePlanCost ζ).toReal ≤
        Real.sqrt (conePlanCost α).toReal + Real.sqrt (conePlanCost β).toReal := by
  obtain ⟨γ, h₀₁, h₁₂, hc₀₁, hc₁₂⟩ := exists_homogeneous_gluing hα hβ
  refine ⟨γ.map (fun p ↦ (p.1.1, p.2)),
    admissiblePlan_outer_of_adjacent h₀₁ h₁₂, ?_⟩
  simpa only [hc₀₁, hc₁₂] using
    conePlanCost_outer_sqrt_le γ h₀₁.cost_ne_top h₁₂.cost_ne_top

/-- The actual cone-infimum HK distance satisfies the triangle inequality, including
empty bases and zero measures, without assuming that any optimal plan exists. -/
theorem hkDistance_triangle [MetricSpace X] [BorelSpace X] [CompleteSpace X]
    [SecondCountableTopology X] (μ₀ μ₁ μ₂ : HKMeasure X) :
    hkDistance μ₀ μ₂ ≤ hkDistance μ₀ μ₁ + hkDistance μ₁ μ₂ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨α, hα, hcα⟩ := exists_admissiblePlan_sqrt_cost_lt μ₀ μ₁ (half_pos hε)
  obtain ⟨β, hβ, hcβ⟩ := exists_admissiblePlan_sqrt_cost_lt μ₁ μ₂ (half_pos hε)
  obtain ⟨ζ, hζ, hcζ⟩ := exists_admissiblePlan_triangle hα hβ
  have hdist := (hkDistance_le_sqrt_cost hζ).trans hcζ
  linarith

end EVIPaper
