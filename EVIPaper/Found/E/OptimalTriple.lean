module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.ConeAttainment
public import EVIPaper.Found.E.StrictAngularCutoff
public import EVIPaper.Found.E.Triangle
public import EVIPaper.Found.M.TargetCut

/-! Author: codex. Optimal cone plans over three points of an HK geodesic
and their outer endpoints under strict separation. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- A carrier whose complement has outer measure zero contains a measurable carrier.
Passing to a subset preserves a strict pairwise distance hypothesis. -/
theorem exists_measurable_carrier_subset (μ : Measure X) {S : Set X} (h : μ Sᶜ = 0) :
    ∃ T ⊆ S, MeasurableSet T ∧ μ Tᶜ = 0 := by
  obtain ⟨U, hU, hm, hz⟩ := exists_measurable_superset_of_null h
  exact ⟨Uᶜ, by simpa using compl_subset_compl.mpr hU, hm.compl, by simpa using hz⟩

private theorem ae_radiusOver_zero {S : Set X} (hS : MeasurableSet S) (i : Fin 2)
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) (h : homogeneousMarginalAt i α S = 0) :
    ∀ᵐ z ∂(α : Measure _), ENNReal.ofReal (radiusOver S (ConePair.coord i z) ^ 2) = 0 :=
  (lintegral_eq_zero_iff (((measurable_radiusOver hS).comp
    (ConePair.measurable_coord i)).pow_const 2).ennreal_ofReal).mp
    ((lintegral_coord_radiusOver_sq hS i α).trans h)

omit [MeasurableSpace X] in
private theorem mem_of_radiusOver_compl_zero {S : Set X} (p : X × Ioi (0 : ℝ))
    (h : ENNReal.ofReal (radiusOver Sᶜ (positive p) ^ 2) = 0) : p.1 ∈ S := by
  by_contra hn
  have hr : radiusOver Sᶜ (positive p) = p.2.1 := by
    simp [radiusOver, linearTest, positive, hn]
  rw [hr, ENNReal.ofReal_eq_zero] at h
  exact (not_lt_of_ge h) (sq_pos_of_pos p.2.2)

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- An optimal physical plan between strictly separated carriers almost surely has
an apex endpoint. The strict lower bound is pointwise and need not be uniform. -/
theorem AdmissiblePlan.ae_apex_of_strictly_separated {S F : Set X} {μ ν : HKMeasure X}
    {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (h : AdmissiblePlan μ ν α)
    (ho : conePlanCost α = hkCostInf μ ν) (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 < dist x y)
    (hμ : (μ.toFiniteMeasure : Measure X) Sᶜ = 0) (hν : (ν.toFiniteMeasure : Measure X) Fᶜ = 0) :
    ∀ᵐ z ∂(α : Measure (PhysicalCone X × PhysicalCone X)), z.1 = apex ∨ z.2 = apex := by
  obtain ⟨T, hTS, hT, hμT⟩ := exists_measurable_carrier_subset _ hμ
  obtain ⟨U, hUF, hU, hνU⟩ := exists_measurable_carrier_subset _ hν
  rw [← h.1] at hμT
  rw [← h.2] at hνU
  have hl := measure_eq_zero_iff_ae_notMem.mp ((h.optimal_iff_halfOptimal_and_longPairs_null.mp ho).2)
  filter_upwards [ae_radiusOver_zero hT.compl 0 α hμT, ae_radiusOver_zero hU.compl 1 α hνU, hl]
    with z hz₀ hz₁ hlong
  rcases z with ⟨⟨u | p⟩, ⟨v | q⟩⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (hlong ((ConePair.positive_mem_longPairs_iff p q).mpr
      (hsep _ (hTS (mem_of_radiusOver_compl_zero p hz₀)) _
        (hUF (mem_of_radiusOver_compl_zero q hz₁))))).elim

variable [CompleteSpace X]

/-- Equality in the HK triangle inequality gives one finite three-plan whose two
adjacent plans and outer plan simultaneously attain their defining cost infima. -/
theorem exists_optimal_coneTriple {μ η ν : HKMeasure X}
    (hd : hkDistance μ η + hkDistance η ν = hkDistance μ ν) :
    ∃ γ : FiniteMeasure ((PhysicalCone X × PhysicalCone X) × PhysicalCone X),
      AdmissiblePlan μ η (FinitePlan.first γ) ∧
      AdmissiblePlan η ν (γ.map (fun z ↦ (z.1.2, z.2))) ∧
      conePlanCost (FinitePlan.first γ) = hkCostInf μ η ∧
      conePlanCost (γ.map (fun z ↦ (z.1.2, z.2))) = hkCostInf η ν ∧
      conePlanCost (γ.map (fun z ↦ (z.1.1, z.2))) = hkCostInf μ ν := by
  obtain ⟨α, hα, cα⟩ := exists_sphericalPlan_attaining_hkCostInf μ η
  obtain ⟨β, hβ, cβ⟩ := exists_sphericalPlan_attaining_hkCostInf η ν
  obtain ⟨γ, h₀₁, h₁₂, hA, hB⟩ := exists_homogeneous_gluing hα.1 hβ.1
  have c₀₁ := hA.trans cα
  have c₁₂ := hB.trans cβ
  refine ⟨γ, h₀₁, h₁₂, c₀₁, c₁₂, ?_⟩
  have hout := admissiblePlan_outer_of_adjacent h₀₁ h₁₂
  have hu := conePlanCost_outer_sqrt_le γ h₀₁.cost_ne_top h₁₂.cost_ne_top
  rw [c₀₁, c₁₂] at hu
  have he := le_antisymm (hu.trans_eq hd) (hkDistance_le_sqrt_cost hout)
  have hs := congrArg (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2)) he
  simpa only [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hout.cost_ne_top,
    hkDistance_sq] using hs

end EVIPaper
