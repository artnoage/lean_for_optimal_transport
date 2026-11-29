module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETActiveNormalization

/-! codex. The active restriction and matched-mass dilation in LMS18 Theorem 7.20(iv).
The dilation is defined even when the base is empty. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set
open scoped ENNReal

variable {X : Type*}

/-- Joint measurability of cone scaling using the apex and positive-radius charts. -/
theorem PhysicalCone.measurable_scale_chart [MeasurableSpace X] :
    Measurable (fun z : ℝ × PhysicalCone X ↦ scale z.1 z.2) := by
  apply ((MeasurableEquiv.refl ℝ).prodCongr measurableEquiv).symm.measurable_comp_iff.mp
  apply (MeasurableEquiv.prodSumDistrib ℝ PUnit (X × Ioi (0 : ℝ))).symm.measurable_comp_iff.mp
  apply measurable_fun_sum
  · change Measurable (fun z : ℝ × PUnit ↦ scale z.1 apex (X := X))
    simpa only [scale_apex] using
      (measurable_const : Measurable (fun _ : ℝ × PUnit ↦ (apex : PhysicalCone X)))
  · let S : Set (ℝ × (X × Ioi (0 : ℝ))) := {z | 0 < z.1}
    change Measurable (fun z : ℝ × (X × Ioi (0 : ℝ)) ↦ scale z.1 (positive z.2))
    apply measurable_of_restrict_of_restrict_compl (s := S) (measurableSet_lt measurable_const
      measurable_fst)
    · change Measurable (fun z : S ↦ scale z.1.1 (positive z.1.2))
      have he (z : S) := scale_positive (show 0 < z.1.1 from z.2) z.1.2
      simp only [he]
      apply measurable_positive.comp
      fun_prop
    · have he (z : (Sᶜ : Set _)) : scale z.1.1 (positive z.1.2) = apex :=
        scale_of_nonpos (le_of_not_gt z.2) _
      change Measurable (fun z : (Sᶜ : Set _) ↦ scale z.1.1 (positive z.1.2))
      simp only [he]
      exact measurable_const

namespace LogEntropyTransport

/-- Square root of the matched mass, expressed in cone coordinates without a base-point choice. -/
noncomputable def matchFactor [Dist X] (z : PhysicalCone X × PhysicalCone X) : ℝ :=
  √((radius z.1 ^ 2 + radius z.2 ^ 2 - halfCostSq z.1 z.2) / 2)

private theorem matchFactor_sq [Dist X] (z : PhysicalCone X × PhysicalCone X) :
    matchFactor z ^ 2 = (radius z.1 ^ 2 + radius z.2 ^ 2 - halfCostSq z.1 z.2) / 2 :=
  Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (min_le_right _ _)) (by norm_num))

theorem matchFactor_sq_eq_coneMatch [PseudoMetricSpace X] (o : X)
    (z : PhysicalCone X × PhysicalCone X) : matchFactor z ^ 2 = coneMatch o z := by
  rw [matchFactor_sq, halfCostSq_eq_sub_match o]
  ring

theorem matchFactor_pos_iff [Dist X] (z : PhysicalCone X × PhysicalCone X) :
    0 < matchFactor z ↔ z ∈ ConePair.shortPairs X := by
  simp [matchFactor, Real.sqrt_pos, halfCostSq, min_lt_iff, ConePair.shortPairs]

/-- Divide both radii by the same factor. Its value off the active set carries zero weight. -/
noncomputable def dilateMatchedPair [Dist X] (z : PhysicalCone X × PhysicalCone X) :
    PhysicalCone X × PhysicalCone X :=
  (scale (matchFactor z)⁻¹ z.1, scale (matchFactor z)⁻¹ z.2)

private theorem base_scale_pos (o : X) {t : ℝ} (ht : 0 < t) (p : PhysicalCone X) :
    baseWithDefault o (scale t p) = baseWithDefault o p := by
  rcases p with ⟨u | p⟩
  · cases u
    exact congrArg (baseWithDefault o) (scale_apex t)
  · change baseWithDefault o (scale t (positive p)) = _
    rw [scale_positive ht]
    rfl

theorem matchFactor_dilateMatchedPair [Dist X] {z : PhysicalCone X × PhysicalCone X}
    (hz : z ∈ ConePair.shortPairs X) : matchFactor (dilateMatchedPair z) = 1 := by
  let t := (matchFactor z)⁻¹
  have ht : 0 < t := inv_pos.mpr ((matchFactor_pos_iff z).mpr hz)
  have hs : matchFactor (dilateMatchedPair z) ^ 2 = t ^ 2 * matchFactor z ^ 2 := by
    rw [matchFactor_sq, matchFactor_sq]
    change ((radius (scale t z.1) ^ 2 + radius (scale t z.2) ^ 2 -
      min (costSq (scale t z.1) (scale t z.2))
        (radius (scale t z.1) ^ 2 + radius (scale t z.2) ^ 2)) / 2) = _
    simp only [radius_scale ht.le, costSq_scale ht.le, mul_pow, ← mul_add, halfCostSq,
      ← mul_min_of_nonneg _ _ (sq_nonneg t)]
    ring
  have hone : t ^ 2 * matchFactor z ^ 2 = 1 := by
    dsimp [t]
    field_simp [(matchFactor_pos_iff z).mpr hz |>.ne']
  have hn : 0 ≤ matchFactor (dilateMatchedPair z) := Real.sqrt_nonneg _
  nlinarith [hs.trans hone]

variable [MeasurableSpace X] {μ ν : FiniteMeasure X}
  {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

theorem withDensity_matchFactor_finite [Dist X] (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α) :
    IsFiniteMeasure ((α : Measure (PhysicalCone X × PhysicalCone X)).withDensity (fun z ↦ ENNReal.ofReal (matchFactor z ^ 2))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hm : Measurable (fun z : PhysicalCone X × PhysicalCone X ↦ radius z.1 ^ 2) :=
    (measurable_radius.comp measurable_fst).pow_const 2
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (radius z.1 ^ 2) + ENNReal.ofReal (radius z.2 ^ 2)
        ∂(α : Measure (PhysicalCone X × PhysicalCone X)) := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), matchFactor_sq]
      apply ENNReal.ofReal_le_ofReal
      have ha := add_nonneg (sq_nonneg (radius z.1)) (sq_nonneg (radius z.2))
      have hc : 0 ≤ halfCostSq z.1 z.2 := le_min (costSq_nonneg _ _) ha
      linarith
    _ = _ := by rw [lintegral_add_left hm.ennreal_ofReal, h.first_radial_moment,
      h.second_radial_moment]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨measure_lt_top (μ : Measure X) _, measure_lt_top (ν : Measure X) _⟩

/-- The active dilation of an admissible plan weights by the squared match factor and
divides both radii by that factor. Points with zero factor contribute zero mass. -/
noncomputable def dilatedActivePlan [Dist X] (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α) :
    FiniteMeasure (PhysicalCone X × PhysicalCone X) :=
  FiniteMeasure.map
    (⟨(α : Measure (PhysicalCone X × PhysicalCone X)).withDensity (fun z ↦ ENNReal.ofReal (matchFactor z ^ 2)),
      withDensity_matchFactor_finite h⟩ : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    dilateMatchedPair

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem measurable_matchFactor : Measurable (matchFactor (X := X)) := by
  have hr : Measurable (fun z : PhysicalCone X × PhysicalCone X ↦ radius z.1 ^ 2 + radius z.2 ^ 2) :=
    ((measurable_radius.comp measurable_fst).pow_const 2).add
      ((measurable_radius.comp measurable_snd).pow_const 2)
  exact ((hr.sub (measurable_costSq.min hr)).div_const 2).sqrt

theorem measurable_dilateMatchedPair : Measurable (dilateMatchedPair (X := X)) :=
  (measurable_scale_chart.comp (measurable_matchFactor.inv.prodMk measurable_fst)).prodMk
    (measurable_scale_chart.comp (measurable_matchFactor.inv.prodMk measurable_snd))

private theorem weighted_ae_short (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    ∀ᵐ z ∂(α : Measure (PhysicalCone X × PhysicalCone X)).withDensity
      (fun z ↦ ENNReal.ofReal (matchFactor z ^ 2)), z ∈ ConePair.shortPairs X := by
  apply (ae_withDensity_iff (measurable_matchFactor.pow_const 2).ennreal_ofReal).mpr
  refine ae_of_all _ fun z hz ↦ (matchFactor_pos_iff z).mp ?_
  exact lt_of_le_of_ne (Real.sqrt_nonneg _) (fun he ↦ hz (by simp [← he]))

/-- The dilation is concentrated on the unit matched-mass level, for every admissible plan. -/
theorem ae_dilatedActivePlan_matchFactor (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α) :
    ∀ᵐ z ∂(dilatedActivePlan h : Measure (PhysicalCone X × PhysicalCone X)), matchFactor z = 1 := by
  apply (ae_map_iff measurable_dilateMatchedPair.aemeasurable
    (measurableSet_eq_fun measurable_matchFactor measurable_const)).mpr
  exact (weighted_ae_short α).mono fun _ hz ↦ matchFactor_dilateMatchedPair hz

/-- In base coordinates the normalized mass has unit match and is carried by short pairs. -/
theorem ae_dilatedActivePlan_normalized (o : X) (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α) :
    ∀ᵐ z ∂(dilatedActivePlan h : Measure (PhysicalCone X × PhysicalCone X)),
      coneMatch o z = 1 ∧ z ∈ ConePair.shortPairs X := by
  filter_upwards [ae_dilatedActivePlan_matchFactor h] with z hz
  exact ⟨(matchFactor_sq_eq_coneMatch o z).symm.trans (by rw [hz, one_pow]),
    (matchFactor_pos_iff z).mp (by rw [hz]; exact zero_lt_one)⟩

private theorem lintegral_dilatedActivePlan (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α)
    {f g : PhysicalCone X × PhysicalCone X → ℝ≥0∞} (hf : Measurable f)
    (hcancel : ∀ z ∈ ConePair.shortPairs X,
      ENNReal.ofReal (matchFactor z ^ 2) * f (dilateMatchedPair z) = g z) :
    ∫⁻ z, f z ∂(dilatedActivePlan h : Measure _) =
      ∫⁻ z in ConePair.shortPairs X, g z ∂(α : Measure _) := by
  change (∫⁻ z, f z ∂((α : Measure (PhysicalCone X × PhysicalCone X)).withDensity
    (fun z ↦ ENNReal.ofReal (matchFactor z ^ 2))).map dilateMatchedPair) = _
  rw [lintegral_map hf measurable_dilateMatchedPair]
  have hm : Measurable (fun z ↦ f (dilateMatchedPair z)) := hf.comp measurable_dilateMatchedPair
  rw [lintegral_withDensity_eq_lintegral_mul (α : Measure _)
    (measurable_matchFactor.pow_const 2).ennreal_ofReal hm, ← lintegral_indicator ConePair.measurableSet_shortPairs]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ ConePair.shortPairs X
  · simpa only [Set.indicator_of_mem hz, Pi.mul_apply] using hcancel z hz
  · have hzero : matchFactor z = 0 := le_antisymm (le_of_not_gt (mt (matchFactor_pos_iff z).mp hz))
      (Real.sqrt_nonneg _)
    simp [hz, hzero]

/-- The dilation preserves the two homogeneous marginals of the active restriction. -/
theorem homogeneousMarginalAt_dilatedActivePlan (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α) (i : Fin 2) :
    homogeneousMarginalAt i (dilatedActivePlan h) =
      homogeneousMarginalAt i (α.restrict (ConePair.shortPairs X)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  let F := fun z : PhysicalCone X × PhysicalCone X ↦ liftTest f (ConePair.coord i z)
  have hm : Measurable F := (measurable_liftTest hf).comp (ConePair.measurable_coord i)
  change (∫⁻ x, f x ∂homogeneousMarginal
    ((dilatedActivePlan h : Measure _).map (ConePair.coord i))) =
    ∫⁻ x, f x ∂homogeneousMarginal
      ((α.restrict (ConePair.shortPairs X) : Measure _).map (ConePair.coord i))
  simp only [lintegral_homogeneousMarginal _ hf,
    lintegral_map (measurable_liftTest hf) (ConePair.measurable_coord i)]
  change (∫⁻ z, F z ∂(dilatedActivePlan h : Measure _)) = _
  apply lintegral_dilatedActivePlan (g := F) h hm
  intro z hz
  have ht := (matchFactor_pos_iff z).mpr hz
  have he : ConePair.coord i (dilateMatchedPair z) = scale (matchFactor z)⁻¹ (ConePair.coord i z) := by
    by_cases hi : i = 0 <;> simp [ConePair.coord, dilateMatchedPair, hi]
  change ENNReal.ofReal (matchFactor z ^ 2) * liftTest f (ConePair.coord i (dilateMatchedPair z)) = _
  rw [he]
  exact liftTest_scale_inv f ht (ConePair.coord i z)

/-- The physical cost of the dilation equals exactly the cost on the active set. -/
theorem conePlanCost_dilatedActivePlan (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α) :
    conePlanCost (dilatedActivePlan h) = conePlanCost (α.restrict (ConePair.shortPairs X)) := by
  apply lintegral_dilatedActivePlan h PhysicalCone.measurable_cost
  intro z hz
  have ht := (matchFactor_pos_iff z).mpr hz
  change ENNReal.ofReal (matchFactor z ^ 2) *
    PhysicalCone.cost (scale (matchFactor z)⁻¹ z.1) (scale (matchFactor z)⁻¹ z.2) = _
  rw [cost_scale (inv_pos.mpr ht).le, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← mul_pow, mul_inv_cancel₀ ht.ne']
  simp

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem marginal_restrict_balance {i : Fin 2} {η : FiniteMeasure X}
    (hi : homogeneousMarginalAt i α = (η : Measure X)) {S : Set (PhysicalCone X × PhysicalCone X)}
    (hS : MeasurableSet S) : homogeneousMarginalAt i (α.restrict S) ≤ (η : Measure X) ∧
      (η : Measure X) - homogeneousMarginalAt i (α.restrict S) =
        homogeneousMarginalAt i (α.restrict Sᶜ) := by
  have he : homogeneousMarginalAt i (α.restrict Sᶜ) + homogeneousMarginalAt i (α.restrict S) =
      (η : Measure X) := by
    rw [add_comm, ← homogeneousMarginalAt_add, FiniteMeasureOps.restrict_add_compl α hS, hi]
  have hle : homogeneousMarginalAt i (α.restrict S) ≤ (η : Measure X) := he ▸ Measure.le_add_left le_rfl
  let := isFiniteMeasure_of_le _ hle
  exact ⟨hle, (congrArg (· - homogeneousMarginalAt i (α.restrict S)) he.symm).trans
    Measure.add_sub_cancel⟩

/-- With both deficits included, the relaxed cost on the active restriction equals the
half-angle cone cost of the entire supplied plan, including exact right-angle pairs. -/
theorem relaxedConeCost_restrict_shortPairs (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α) :
    relaxedConeCost μ ν (α.restrict (ConePair.shortPairs X)) = halfConePlanCost α := by
  let S := ConePair.shortPairs X
  have hS : MeasurableSet S := ConePair.measurableSet_shortPairs
  rw [relaxedConeCost, (marginal_restrict_balance h.1 hS).2, (marginal_restrict_balance h.2 hS).2,
    homogeneousMarginalAt_mass, homogeneousMarginalAt_mass]
  simp only [ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false]
  have hr : Measurable (fun z : PhysicalCone X × PhysicalCone X ↦ ENNReal.ofReal (radius z.1 ^ 2)) :=
    ((measurable_radius.comp measurable_fst).pow_const 2).ennreal_ofReal
  rw [← lintegral_add_left hr]
  let f := fun z : PhysicalCone X × PhysicalCone X ↦ ENNReal.ofReal (halfCostSq z.1 z.2)
  change conePlanCost (α.restrict S) + _ = ∫⁻ z, f z ∂(α : Measure _)
  rw [← lintegral_add_compl f hS]
  congr 1
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (α : Measure _)) hS] with z hz
    exact congrArg ENNReal.ofReal (min_eq_left (le_of_lt hz)).symm
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (α : Measure _)) hS.compl] with z hz
    change ¬ costSq z.1 z.2 < radius z.1 ^ 2 + radius z.2 ^ 2 at hz
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact congrArg ENNReal.ofReal (min_eq_right (le_of_not_gt hz)).symm

/-- Both the active restriction and its normalized dilation minimize (7.31a) whenever
the supplied plan attains the physical HK infimum. -/
theorem activePlans_relaxed_optimal (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α)
    (hopt : conePlanCost α = hkCostInf ⟨μ⟩ ⟨ν⟩) :
    ∀ β ∈ ({α.restrict (ConePair.shortPairs X), dilatedActivePlan h} : Set _),
      homogeneousMarginalAt 0 β ≤ (μ : Measure X) ∧ homogeneousMarginalAt 1 β ≤ (ν : Measure X) ∧
        relaxedConeCost μ ν β = hkCostInf ⟨μ⟩ ⟨ν⟩ := by
  have h₀ := (marginal_restrict_balance h.1 ConePair.measurableSet_shortPairs).1
  have h₁ := (marginal_restrict_balance h.2 ConePair.measurableSet_shortPairs).1
  have he := le_antisymm ((relaxedConeCost_restrict_shortPairs h).le.trans
    ((halfConePlanCost_le α).trans hopt.le)) (hkCostInf_le_relaxedConeCost h₀ h₁)
  intro β hβ
  rcases hβ with rfl | hβ
  · exact ⟨h₀, h₁, he⟩
  · rcases Set.mem_singleton_iff.mp hβ with rfl
    simp only [homogeneousMarginalAt_dilatedActivePlan, relaxedConeCost,
      conePlanCost_dilatedActivePlan]
    exact ⟨h₀, h₁, he⟩

/-- Ordinary base projection after dilation equals matched-mass projection before dilation. -/
theorem map_dilatedActivePlan_eq_planOfCone (o : X) (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α) :
    (dilatedActivePlan h).map (basePair o) = planOfCone o h := by
  apply FiniteMeasure.toMeasure_injective
  change (((α : Measure (PhysicalCone X × PhysicalCone X)).withDensity
    (fun z ↦ ENNReal.ofReal (matchFactor z ^ 2))).map dilateMatchedPair).map (basePair o) =
    ((α : Measure _).withDensity (fun z ↦ ENNReal.ofReal (coneMatch o z))).map (basePair o)
  rw [Measure.map_map (measurable_basePair o) measurable_dilateMatchedPair]
  simp_rw [← matchFactor_sq_eq_coneMatch o]
  apply Measure.map_congr
  filter_upwards [weighted_ae_short α] with z hz
  have ht := inv_pos.mpr ((matchFactor_pos_iff z).mpr hz)
  exact Prod.ext (base_scale_pos o ht z.1) (base_scale_pos o ht z.2)

/-- For a supplied physical optimizer the ordinary projection of its normalized active
dilation attains squared HK and minimizes LET among all finite ordinary plans. -/
theorem projection_dilatedActivePlan_optimal (o : X) (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α)
    (hopt : conePlanCost α = hkCostInf ⟨μ⟩ ⟨ν⟩) :
    let γ := (dilatedActivePlan h).map (basePair o)
    ((γ : Measure (X × X)).fst ≪ (μ : Measure X) ∧ (γ : Measure (X × X)).snd ≪ (ν : Measure X)) ∧
      objective μ ν γ = ENNReal.ofReal (hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2) ∧
      ∀ π : FiniteMeasure (X × X), objective μ ν γ ≤ objective μ ν π := by
  rw [map_dilatedActivePlan_eq_planOfCone]
  let γ := planOfCone o h
  have hv : objective μ ν γ = ENNReal.ofReal (hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2) :=
    le_antisymm ((objective_planOfCone_le o h).trans ((halfConePlanCost_le α).trans_eq
      (hopt.trans (hkDistance_sq _ _).symm))) (hkDistance_sq_le_objective μ ν γ)
  exact ⟨marginals_ac_of_objective_ne_top (hv.trans_ne ENNReal.ofReal_ne_top), hv,
    fun π ↦ hv.le.trans (hkDistance_sq_le_objective μ ν π)⟩

end LogEntropyTransport
end EVIPaper
