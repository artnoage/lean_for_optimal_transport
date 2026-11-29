module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETWeightedPlan
public import EVIPaper.Found.E.LETSelectedSplit
public import EVIPaper.Found.E.AngularCutoff
public import EVIPaper.Found.M.HomogeneousCalculus
public import EVIPaper.Found.M.RadialMoments

/-! codex. Every finite admissible cone plan gives an ordinary LET competitor
below its half-angle cost. Taking infima requires no minimizer. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory InformationTheory PhysicalCone Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

theorem measurable_baseWithDefault (o : X) : Measurable (baseWithDefault o) :=
  (measurable_const.sumElim measurable_fst).comp measurableEquiv.measurable

/-- The weighted pushforward at a base point is the homogeneous marginal.
The weight at the apex is zero for every choice of the default point. -/
theorem map_radial_weight_eq_homogeneous {Ω : Type*} [MeasurableSpace Ω]
    (α : Measure Ω) (o : X) {u : Ω → PhysicalCone X} (hu : Measurable u) :
    (α.withDensity (fun w ↦ ENNReal.ofReal (radius (u w) ^ 2))).map
      (fun w ↦ baseWithDefault o (u w)) = homogeneousMarginal (α.map u) := by
  have hb : Measurable (fun w ↦ baseWithDefault o (u w)) := (measurable_baseWithDefault o).comp hu
  apply Measure.ext_of_lintegral
  intro f hf
  have hg : Measurable (fun w ↦ f (baseWithDefault o (u w))) := hf.comp hb
  have hr : Measurable (fun w ↦ ENNReal.ofReal (radius (u w) ^ 2)) :=
    ((measurable_radius.comp hu).pow_const 2).ennreal_ofReal
  rw [lintegral_map hf hb, lintegral_withDensity_eq_lintegral_mul α hr hg,
    lintegral_homogeneousMarginal _ hf, lintegral_map (measurable_liftTest hf) hu]
  apply lintegral_congr
  intro w
  change ENNReal.ofReal (radius (u w) ^ 2) * f (baseWithDefault o (u w)) = liftTest f (u w)
  rcases u w with ⟨a | p⟩ <;> simp [radius, liftTest, baseWithDefault]

/-- The pair of base coordinates, with a specified value at the apex. -/
def basePair (o : X) (p : PhysicalCone X × PhysicalCone X) : X × X :=
  (baseWithDefault o p.1, baseWithDefault o p.2)

theorem measurable_basePair (o : X) : Measurable (basePair o) :=
  ((measurable_baseWithDefault o).comp measurable_fst).prodMk
    ((measurable_baseWithDefault o).comp measurable_snd)

variable [PseudoMetricSpace X]

/-- Matched mass on the parameter space of a cone plan. -/
noncomputable def coneMatch (o : X) (p : PhysicalCone X × PhysicalCone X) : ℝ :=
  matchedWeight (radius p.1) (radius p.2) (basePair o p)

omit [MeasurableSpace X] in
theorem halfCostSq_eq_sub_match (o : X) (p q : PhysicalCone X) :
    halfCostSq p q = radius p ^ 2 + radius q ^ 2 - 2 * coneMatch o (p, q) := by
  rcases p with ⟨a | p⟩ <;> rcases q with ⟨b | q⟩
  · simp [halfCostSq, costSq, radius, coneMatch, matchedWeight]
  · simp [halfCostSq, costSq, radius, coneMatch, matchedWeight]
  · simp [halfCostSq, costSq, radius, coneMatch, matchedWeight]
  · change halfCostSq (positive p) (positive q) = _
    rw [halfCostSq_positive]
    change _ = p.2.1 ^ 2 + q.2.1 ^ 2 -
      2 * (p.2.1 * q.2.1 * Real.cos (min (dist p.1 q.1) (Real.pi / 2)))
    ring

variable {μ ν : FiniteMeasure X} {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

omit [PseudoMetricSpace X] in
private theorem lintegral_radii_squared (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α) :
    ∫⁻ p, ENNReal.ofReal (radius p.1 ^ 2) + ENNReal.ofReal (radius p.2 ^ 2)
      ∂(α : Measure (PhysicalCone X × PhysicalCone X)) = (μ : Measure X) univ + (ν : Measure X) univ := by
  have hm : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ ENNReal.ofReal (radius p.1 ^ 2)) :=
    ((measurable_radius.comp measurable_fst).pow_const 2).ennreal_ofReal
  rw [lintegral_add_left hm, h.first_radial_moment, h.second_radial_moment]

omit [PseudoMetricSpace X] in
/-- The half-angle cost of every admissible plan is finite and bounded by the endpoint masses. -/
theorem halfConePlanCost_le_masses [Dist X] (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α) :
    halfConePlanCost α ≤ (μ : Measure X) univ + (ν : Measure X) univ := by
  rw [← lintegral_radii_squared h]
  apply lintegral_mono
  intro p
  dsimp only
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

theorem withDensity_coneMatch_finite (o : X) (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α) :
    IsFiniteMeasure ((α : Measure _).withDensity (fun p ↦ ENNReal.ofReal (coneMatch o p))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  apply lt_of_le_of_lt _ (ENNReal.add_lt_top.mpr ⟨measure_lt_top (μ : Measure X) univ,
    measure_lt_top (ν : Measure X) univ⟩)
  rw [← lintegral_radii_squared h]
  apply lintegral_mono
  intro p
  dsimp only
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (matchedWeight_le_sq_add_sq
    (radius_nonneg _) (radius_nonneg _) (basePair o p))

/-- The ordinary competitor obtained by projecting the matched mass of a cone plan. -/
noncomputable def planOfCone (o : X) (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α) : FiniteMeasure (X × X) :=
  FiniteMeasure.map
    (⟨(α : Measure (PhysicalCone X × PhysicalCone X)).withDensity (fun p ↦ ENNReal.ofReal (coneMatch o p)),
      withDensity_coneMatch_finite o h⟩ : FiniteMeasure (PhysicalCone X × PhysicalCone X)) (basePair o)

variable [BorelSpace X] [SecondCountableTopology X]

theorem measurable_coneMatch (o : X) : Measurable (coneMatch o) := by
  unfold coneMatch matchedWeight
  exact ((measurable_radius.comp measurable_fst).mul (measurable_radius.comp measurable_snd)).mul
    (Real.continuous_cos.measurable.comp ((measurable_dist.comp (measurable_basePair o)).min measurable_const))

private theorem projected_entropy_le (o : X) (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α)
    {u : PhysicalCone X × PhysicalCone X → PhysicalCone X} (hu : Measurable u)
    (hz : ∀ p, radius (u p) ^ 2 = 0 → coneMatch o p = 0)
    [IsFiniteMeasure ((α : Measure _).withDensity (fun p ↦ ENNReal.ofReal (radius (u p) ^ 2)))] :
    klDiv (((α : Measure _).withDensity (fun p ↦ ENNReal.ofReal (coneMatch o p))).map
        (fun p ↦ baseWithDefault o (u p))) (homogeneousMarginal ((α : Measure _).map u)) ≤
      ∫⁻ p, weightedEntropy (radius (u p) ^ 2) (coneMatch o p) ∂(α : Measure _) := by
  have := withDensity_coneMatch_finite o h
  rw [← map_radial_weight_eq_homogeneous (α : Measure _) o hu]
  apply (klDiv_map_le _ _ ((measurable_baseWithDefault o).comp hu)).trans_eq
  exact klDiv_withDensity_weights _ ((measurable_radius.comp hu).pow_const 2) (measurable_coneMatch o)
    (fun _ ↦ sq_nonneg _) (fun p ↦ matchedWeight_nonneg (radius_nonneg _) (radius_nonneg _) (basePair o p)) hz

/-- The two projected entropies and the ordinary transport cost are bounded
together by the half-angle cost of the original admissible finite cone plan. -/
theorem objective_planOfCone_le (o : X) (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α) :
    objective μ ν (planOfCone o h) ≤ halfConePlanCost α := by
  let r := fun p : PhysicalCone X × PhysicalCone X ↦ radius p.1 ^ 2
  let s := fun p : PhysicalCone X × PhysicalCone X ↦ radius p.2 ^ 2
  let t := coneMatch o
  have hr : Measurable r := (measurable_radius.comp measurable_fst).pow_const 2
  have hs : Measurable s := (measurable_radius.comp measurable_snd).pow_const 2
  have ht : Measurable t := measurable_coneMatch o
  have hx : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ baseWithDefault o p.1) :=
    (measurable_baseWithDefault o).comp measurable_fst
  have hy : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ baseWithDefault o p.2) :=
    (measurable_baseWithDefault o).comp measurable_snd
  have hμ : homogeneousMarginal ((α : Measure (PhysicalCone X × PhysicalCone X)).map Prod.fst) =
      (μ : Measure X) := by simpa only [homogeneousMarginalAt, ite_true] using h.1
  have hν : homogeneousMarginal ((α : Measure (PhysicalCone X × PhysicalCone X)).map Prod.snd) =
      (ν : Measure X) := by
    simpa only [homogeneousMarginalAt, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false] using h.2
  have hrf := h.withDensity_first_finite
  have hsf := h.withDensity_second_finite
  have hleft := projected_entropy_le (u := Prod.fst) o h measurable_fst (fun p hp ↦ by
    simp [coneMatch, matchedWeight, (sq_eq_zero_iff.mp hp)])
  have hright := projected_entropy_le (u := Prod.snd) o h measurable_snd (fun p hp ↦ by
    simp [coneMatch, matchedWeight, (sq_eq_zero_iff.mp hp)])
  have hcost : ∫⁻ z, cost z ∂(planOfCone o h : Measure (X × X)) =
      ∫⁻ p, ENNReal.ofReal (t p) * cost (basePair o p) ∂(α : Measure _) := by
    change ∫⁻ z, cost z ∂((α : Measure _).withDensity (fun p ↦ ENNReal.ofReal (t p))).map (basePair o) = _
    rw [lintegral_map measurable_cost (measurable_basePair o)]
    exact lintegral_withDensity_eq_lintegral_mul _ ht.ennreal_ofReal (measurable_cost.comp (measurable_basePair o))
  have hplan : (planOfCone o h : Measure (X × X)) =
      ((α : Measure _).withDensity (fun p ↦ ENNReal.ofReal (t p))).map
        (fun p ↦ (baseWithDefault o p.1, baseWithDefault o p.2)) := rfl
  rw [objective, hcost, hplan, Measure.fst_map_prodMk hx hy, Measure.snd_map_prodMk hx hy, ← hμ, ← hν]
  apply (add_le_add (add_le_add hleft hright) (le_refl _)).trans_eq
  calc
    _ = ∫⁻ p, weightedEntropy (r p) (t p) + weightedEntropy (s p) (t p) +
        ENNReal.ofReal (t p) * cost (basePair o p) ∂(α : Measure _) := by
      have he : Measurable (fun p ↦ weightedEntropy (r p) (t p) + weightedEntropy (s p) (t p)) :=
        (measurable_weightedEntropy hr ht).add (measurable_weightedEntropy hs ht)
      rw [lintegral_add_left he, lintegral_add_left (measurable_weightedEntropy hr ht)]
    _ = _ := by
      apply lintegral_congr
      intro p
      rw [halfCostSq_eq_sub_match o]
      exact weightedEntropy_add_cost (radius_nonneg p.1) (radius_nonneg p.2) (basePair o p)

/-- Per-plan comparison on every base, including the empty space. The two
marginals of the competitor satisfy Definition 2.3's absolute-continuity conditions. -/
theorem exists_objective_le_halfConePlanCost (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α) :
    ∃ γ : FiniteMeasure (X × X), (γ : Measure (X × X)).fst ≪ (μ : Measure X) ∧
      (γ : Measure (X × X)).snd ≪ (ν : Measure X) ∧ objective μ ν γ ≤ halfConePlanCost α := by
  suffices hγ : ∃ γ, objective μ ν γ ≤ halfConePlanCost α by
    obtain ⟨γ, hbound⟩ := hγ
    have hfinite := ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (hbound.trans (halfConePlanCost_le_masses h))
    obtain ⟨h₀, h₁⟩ := marginals_ac_of_objective_ne_top hfinite
    exact ⟨γ, h₀, h₁, hbound⟩
  cases isEmpty_or_nonempty X with
  | inl he =>
    exact ⟨0, by simp [objective_zero, Set.univ_eq_empty_iff.mpr he]⟩
  | inr hn =>
    obtain ⟨o⟩ := hn
    exact ⟨planOfCone o h, objective_planOfCone_le o h⟩

/-- The infimum over exactly the ordinary admissible plans of Definition 2.3
is bounded by squared HK for arbitrary finite endpoints. -/
theorem iInf_objective_ac_le_hkDistance_sq (μ ν : FiniteMeasure X) :
    (⨅ γ : {γ : FiniteMeasure (X × X) // (γ : Measure (X × X)).fst ≪ (μ : Measure X) ∧
      (γ : Measure (X × X)).snd ≪ (ν : Measure X)}, objective μ ν γ.1) ≤
      ENNReal.ofReal (hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2) := by
  rw [hkDistance_sq]
  apply le_iInf
  intro α
  obtain ⟨γ, h₀, h₁, hγ⟩ := exists_objective_le_halfConePlanCost α.2
  exact (iInf_le _ ⟨γ, h₀, h₁⟩).trans (hγ.trans (halfConePlanCost_le α.1))

/-- The extended objective on all finite ordinary plans satisfies the same bound. -/
theorem iInf_objective_le_hkDistance_sq (μ ν : FiniteMeasure X) :
    (⨅ γ, objective μ ν γ) ≤ ENNReal.ofReal (hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2) := by
  apply le_trans _ (iInf_objective_ac_le_hkDistance_sq μ ν)
  exact le_iInf fun γ ↦ iInf_le _ γ.1

/-- For the ordinary minimizer in Lemma 2.22, the two lower bounds on the
restricted infima suffice for equation (2.37). -/
theorem hkDistance_sq_split_of_restricted_bounds {γ : FiniteMeasure (X × X)} {F : Set X}
    (hF : MeasurableSet F) (hmin : ∀ π, objective μ ν γ ≤ objective μ ν π) :
    let h := (marginals_ac_of_objective_ne_top (objective_ne_top_of_minimizes hmin)).1
    let μ₁ := remainingSource μ γ F
    let μ₂ := selectedFiniteSource μ γ F h
    let ν₁ := ν.restrict Fᶜ
    let ν₂ := ν.restrict F
    ENNReal.ofReal (hkDistance ⟨μ₁⟩ ⟨ν₁⟩ ^ 2) ≤ (⨅ π, objective μ₁ ν₁ π) →
    ENNReal.ofReal (hkDistance ⟨μ₂⟩ ⟨ν₂⟩ ^ 2) ≤ (⨅ π, objective μ₂ ν₂ π) →
    hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 = hkDistance ⟨μ₁⟩ ⟨ν₁⟩ ^ 2 + hkDistance ⟨μ₂⟩ ⟨ν₂⟩ ^ 2 := by
  intro h μ₁ μ₂ ν₁ ν₂ h₁ h₂
  have hμ : μ₁ + μ₂ = μ := remaining_add_selected μ γ F h
  have hν : ν₁ + ν₂ = ν := FiniteMeasure.toMeasure_injective (Measure.restrict_compl_add_restrict hF)
  apply le_antisymm
  · simpa only [hμ, hν] using hkDistance_sq_add_le (⟨μ₁⟩ : HKMeasure X) ⟨ν₁⟩ ⟨μ₂⟩ ⟨ν₂⟩
  · apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
    rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact (add_le_add h₁ h₂).trans ((iInf_objective_split_of_minimizes hF hmin).symm.le.trans
      (iInf_objective_le_hkDistance_sq μ ν))

end EVIPaper.LogEntropyTransport
