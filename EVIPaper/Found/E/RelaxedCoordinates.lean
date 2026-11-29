module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.RelaxedCompletion
public import EVIPaper.Found.E.ConeCoordinates

/-! codex. The corrected form of published LMS18 Theorem 7.20(i) on coordinate
plans. The two endpoint bounds apply to the entire original cone plan. -/

@[expose] public section

namespace EVIPaper.ConeCoordinates

open MeasureTheory PhysicalCone LogEntropyTransport Set
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- Include strictly positive coordinates into the raw coordinate space. -/
def includePositive (y : X × Ioi (0 : ℝ)) : X × ℝ≥0 := (y.1, ⟨y.2.1, y.2.2.le⟩)

private theorem measurable_includePositive : Measurable (includePositive (X := X)) :=
  measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd).subtype_mk

/-- Pull a plan back along the positive sector of the cone, then include the
strictly positive radii into the coordinate space. This is defined on an empty base too. -/
noncomputable def positiveCoordinates (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    FiniteMeasure ((X × ℝ≥0) × (X × ℝ≥0)) :=
  (α.comap (Prod.map positive positive)).map (Prod.map includePositive includePositive)

theorem project_positiveCoordinates (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    (positiveCoordinates α).map projectPair = α.restrict (ConePair.positivePairs X) := by
  have hi (p : X × Ioi (0 : ℝ)) : project (includePositive p) = positive p := by
    change scale (p.2 : ℝ) (unitLift p.1) = positive p
    rw [unitLift, scale_positive p.2.2]
    exact congrArg positive (Prod.ext rfl (Subtype.ext (mul_one _)))
  have he : projectPair ∘ (Prod.map includePositive includePositive) =
      Prod.map (positive (X := X)) positive := funext fun z ↦ Prod.ext (hi z.1) (hi z.2)
  rw [positiveCoordinates, FiniteMeasureOps.map_map _ (measurable_includePositive.prodMap measurable_includePositive)
    measurable_projectPair, he]
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_comap,
    (embedding_positive.prodMap embedding_positive).map_comap, Set.range_prodMap, range_positive]
  rfl

/-- The literal relaxed half-angle objective in journal (6.33). -/
noncomputable def relaxedCost [Dist X] (μ ν : FiniteMeasure X)
    (π : FiniteMeasure ((X × ℝ≥0) × (X × ℝ≥0))) : ℝ≥0∞ :=
  halfCost π + (((μ : Measure X) - radialMarginal π.toMeasure.fst) univ +
    ((ν : Measure X) - radialMarginal π.toMeasure.snd) univ)

/-- Twice the cosine integrand maximized in journal (6.32). -/
noncomputable def halfInteraction [Dist X] (z : (X × ℝ≥0) × (X × ℝ≥0)) : ℝ :=
  2 * (z.1.2 : ℝ) * z.2.2 * Real.cos (min (dist z.1.1 z.2.1) (Real.pi / 2))

/-- Joint optimality for (6.33) and (6.32), over all finite coordinate plans
with both square-radius marginals dominated by the endpoints. -/
def IsRelaxedOptimal [Dist X] (μ ν : FiniteMeasure X)
    (π : FiniteMeasure ((X × ℝ≥0) × (X × ℝ≥0))) : Prop :=
  (radialMarginal π.toMeasure.fst ≤ (μ : Measure X) ∧ radialMarginal π.toMeasure.snd ≤ (ν : Measure X)) ∧
    ∀ η : FiniteMeasure ((X × ℝ≥0) × (X × ℝ≥0)),
      radialMarginal η.toMeasure.fst ≤ (μ : Measure X) → radialMarginal η.toMeasure.snd ≤ (ν : Measure X) →
      relaxedCost μ ν π ≤ relaxedCost μ ν η ∧
      (∫ z, halfInteraction z ∂η.toMeasure) ≤ ∫ z, halfInteraction z ∂π.toMeasure

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ ν : FiniteMeasure X} {π : FiniteMeasure ((X × ℝ≥0) × (X × ℝ≥0))}

theorem relaxedCost_eq_split (μ ν : FiniteMeasure X) (π : FiniteMeasure ((X × ℝ≥0) × (X × ℝ≥0))) :
    relaxedCost μ ν π = relaxedConeCost μ ν (splitLongPairs (π.map projectPair)) := by
  rw [relaxedCost, relaxedConeCost, conePlanCost_splitLongPairs, halfConePlanCost_project,
    homogeneousMarginalAt_splitLongPairs, homogeneousMarginalAt_splitLongPairs,
    (homogeneousMarginals_projectPair π).1, (homogeneousMarginals_projectPair π).2]

private theorem hkCostInf_le_relaxedCost
    (h₀ : radialMarginal π.toMeasure.fst ≤ (μ : Measure X))
    (h₁ : radialMarginal π.toMeasure.snd ≤ (ν : Measure X)) : hkCostInf ⟨μ⟩ ⟨ν⟩ ≤ relaxedCost μ ν π := by
  rw [relaxedCost_eq_split]
  apply hkCostInf_le_relaxedConeCost
  · rwa [homogeneousMarginalAt_splitLongPairs, (homogeneousMarginals_projectPair π).1]
  · rwa [homogeneousMarginalAt_splitLongPairs, (homogeneousMarginals_projectPair π).2]

include X in
omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem radialMarginal_mass {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (u : Ω → X × ℝ≥0) (hu : Measurable u) :
    radialMarginal (ρ.map u) univ = ∫⁻ z, ENNReal.ofReal (((u z).2 : ℝ) ^ 2) ∂ρ := by
  rw [radialMarginal, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_map (((NNReal.continuous_coe.measurable.comp measurable_snd).pow_const 2).ennreal_ofReal) hu

/-- For every feasible competitor, its relaxed cost plus twice its cosine
integral equals the prescribed total mass. Both terms are finite. -/
theorem relaxedCost_add_integral_halfInteraction
    (h₀ : radialMarginal π.toMeasure.fst ≤ (μ : Measure X))
    (h₁ : radialMarginal π.toMeasure.snd ≤ (ν : Measure X)) :
    Integrable halfInteraction π.toMeasure ∧ relaxedCost μ ν π ≠ ⊤ ∧
    (relaxedCost μ ν π).toReal + ∫ z, halfInteraction z ∂π.toMeasure =
      ((μ : Measure X) univ).toReal + ((ν : Measure X) univ).toReal := by
  let m := radialMarginal π.toMeasure.fst
  let n := radialMarginal π.toMeasure.snd
  let := isFiniteMeasure_of_le _ h₀
  let := isFiniteMeasure_of_le _ h₁
  have hi : Measurable (halfInteraction (X := X)) := by unfold halfInteraction; fun_prop
  have hn (z : (X × ℝ≥0) × (X × ℝ≥0)) : 0 ≤ halfInteraction z := by
    change 0 ≤ 2 * (z.1.2 : ℝ) * z.2.2 * _
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) z.1.2.coe_nonneg) z.2.2.coe_nonneg)
      (Real.cos_nonneg_of_mem_Icc
        ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans (le_min dist_nonneg Real.pi_div_two_pos.le), min_le_right _ _⟩)
  have hraw : halfCost π + (∫⁻ z, ENNReal.ofReal (halfInteraction z) ∂π.toMeasure) = m univ + n univ := by
    have hcoord : Measurable (fun z : (X × ℝ≥0) × (X × ℝ≥0) ↦ ENNReal.ofReal ((z.1.2 : ℝ) ^ 2)) := by fun_prop
    change _ = radialMarginal (π.toMeasure.map Prod.fst) univ + radialMarginal (π.toMeasure.map Prod.snd) univ
    rw [radialMarginal_mass _ _ measurable_fst, radialMarginal_mass _ _ measurable_snd, ← lintegral_add_left hcoord,
      halfCost, ← lintegral_add_right _ hi.ennreal_ofReal]
    apply lintegral_congr
    intro z
    have hc := mul_le_mul_of_nonneg_left (Real.cos_le_one (min (dist z.1.1 z.2.1) (Real.pi / 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) z.1.2.coe_nonneg) z.2.2.coe_nonneg)
    rw [← ENNReal.ofReal_add _ (hn z), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    · congr 1
      unfold halfInteraction
      ring
    · nlinarith [sq_nonneg ((z.1.2 : ℝ) - (z.2.2 : ℝ))]
  have total : relaxedCost μ ν π + (∫⁻ z, ENNReal.ofReal (halfInteraction z) ∂π.toMeasure) =
      (μ : Measure X) univ + (ν : Measure X) univ := by
    change (halfCost π + (((μ : Measure X) - m) univ + ((ν : Measure X) - n) univ)) + _ = _
    have hm : m univ + ((μ : Measure X) - m) univ = (μ : Measure X) univ := by
      rw [add_comm, ← Measure.add_apply, Measure.sub_add_cancel_of_le h₀]
    have hn' : n univ + ((ν : Measure X) - n) univ = (ν : Measure X) univ := by
      rw [add_comm, ← Measure.add_apply, Measure.sub_add_cancel_of_le h₁]
    rw [← hm, ← hn']
    calc
      _ = (halfCost π + (∫⁻ z, ENNReal.ofReal (halfInteraction z) ∂π.toMeasure)) +
            (((μ : Measure X) - m) univ + ((ν : Measure X) - n) univ) := by ac_rfl
      _ = _ := by rw [hraw]; ac_rfl
  obtain ⟨hcost, hint⟩ := ENNReal.add_ne_top.mp
    (total.trans_ne (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩))
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable (ae_of_all _ hn)).mp hint, hcost, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hi.aestronglyMeasurable,
    ← ENNReal.toReal_add hcost hint, total, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

/-- Either coordinate objective orders all feasible plans in the reverse order
of the other. In particular, their optimizer classes coincide. -/
theorem relaxedCost_le_iff_interaction_ge {η : FiniteMeasure ((X × ℝ≥0) × (X × ℝ≥0))}
    (h₀ : radialMarginal π.toMeasure.fst ≤ (μ : Measure X)) (h₁ : radialMarginal π.toMeasure.snd ≤ (ν : Measure X))
    (g₀ : radialMarginal η.toMeasure.fst ≤ (μ : Measure X)) (g₁ : radialMarginal η.toMeasure.snd ≤ (ν : Measure X)) :
    relaxedCost μ ν π ≤ relaxedCost μ ν η ↔
      (∫ z, halfInteraction z ∂η.toMeasure) ≤ ∫ z, halfInteraction z ∂π.toMeasure := by
  have hp := relaxedCost_add_integral_halfInteraction h₀ h₁
  have he := relaxedCost_add_integral_halfInteraction g₀ g₁
  rw [← ENNReal.toReal_le_toReal hp.2.1 he.2.1]
  constructor <;> intro h <;> linarith [hp.2.2, he.2.2]

/-- The coordinate minimum (and cosine maximum) attains the HK infimum
precisely at its feasible optimizers, without assuming existence of one. -/
theorem isRelaxedOptimal_iff_value
    (h₀ : radialMarginal π.toMeasure.fst ≤ (μ : Measure X))
    (h₁ : radialMarginal π.toMeasure.snd ≤ (ν : Measure X)) :
    IsRelaxedOptimal μ ν π ↔ relaxedCost μ ν π = hkCostInf ⟨μ⟩ ⟨ν⟩ := by
  constructor
  · intro h
    refine le_antisymm (le_iInf fun β ↦ ?_) (hkCostInf_le_relaxedCost h₀ h₁)
    cases isEmpty_or_nonempty X with
    | inl hX =>
      have hm : (μ : Measure X) = 0 := Subsingleton.elim _ _
      have hn : (ν : Measure X) = 0 := Subsingleton.elim _ _
      have hp : π.toMeasure = 0 := Subsingleton.elim _ _
      simp [relaxedCost, halfCost, hm, hn, hp, radialMarginal]
    | inr hX =>
      obtain ⟨o⟩ := hX
      obtain ⟨η, he⟩ := exists_projecting_plan o β.1
      have ha := (admissible_project_iff _ _ η).mp (he ▸ β.2)
      have hh := (h.2 η ha.1.le ha.2.le).1
      have hv : relaxedCost μ ν η = halfConePlanCost β.1 := by
        rw [relaxedCost, ha.1, ha.2, ← halfConePlanCost_project, he]
        simp
      exact hh.trans (hv.le.trans (halfConePlanCost_le β.1))
  · intro hv
    refine ⟨⟨h₀,h₁⟩, fun η he₀ he₁ ↦ ?_⟩
    have hle := hv.le.trans (hkCostInf_le_relaxedCost he₀ he₁)
    exact ⟨hle, (relaxedCost_le_iff_interaction_ge h₀ h₁ he₀ he₁).mp hle⟩

/-- Every relaxed physical minimizer gives zero mass to strictly long positive pairs. -/
theorem longPairs_null_of_relaxed_optimal {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (h₀ : homogeneousMarginalAt 0 α ≤ (μ : Measure X))
    (h₁ : homogeneousMarginalAt 1 α ≤ (ν : Measure X))
    (hv : relaxedConeCost μ ν α = hkCostInf ⟨μ⟩ ⟨ν⟩) :
    α.toMeasure (ConePair.longPairs X) = 0 := by
  have hsum := optimal_add_apexResidual h₀ h₁ hv
  have hz := (hsum.1.optimal_iff_halfOptimal_and_longPairs_null.mp hsum.2).2
  exact (add_eq_zero.mp hz).1

/-- Corrected journal Theorem 7.20(i). The original cone plan must itself obey
both endpoint inequalities. The two optimizer conditions quantify over their
respective full feasible classes, including apex and right-angle competitors. -/
theorem relaxed_optimal_iff_positive_coordinates (α : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    (h₀ : homogeneousMarginalAt 0 α ≤ (μ : Measure X))
    (h₁ : homogeneousMarginalAt 1 α ≤ (ν : Measure X)) :
    (∀ β : FiniteMeasure (PhysicalCone X × PhysicalCone X),
      homogeneousMarginalAt 0 β ≤ (μ : Measure X) → homogeneousMarginalAt 1 β ≤ (ν : Measure X) →
      relaxedConeCost μ ν α ≤ relaxedConeCost μ ν β ∧
      (∫ z, physicalInteraction z ∂β.toMeasure) ≤ ∫ z, physicalInteraction z ∂α.toMeasure) ↔
    α.toMeasure (ConePair.longPairs X) = 0 ∧ IsRelaxedOptimal μ ν (positiveCoordinates α) := by
  let β := α.restrict (ConePair.positivePairs X)
  let η := positiveCoordinates α
  have he : η.map projectPair = β := project_positiveCoordinates α
  have hm := homogeneousMarginals_projectPair η
  rw [he] at hm
  have hb₀ : homogeneousMarginalAt 0 β ≤ (μ : Measure X) :=
    (homogeneousMarginalAt_restrict_le 0 α ConePair.measurableSet_positivePairs).trans h₀
  have hb₁ : homogeneousMarginalAt 1 β ≤ (ν : Measure X) :=
    (homogeneousMarginalAt_restrict_le 1 α ConePair.measurableSet_positivePairs).trans h₁
  have hη := isRelaxedOptimal_iff_value (hm.1 ▸ hb₀) (hm.2 ▸ hb₁)
  have same (hz : α.toMeasure (ConePair.longPairs X) = 0) :
      relaxedCost μ ν η = relaxedConeCost μ ν α := by
    have hzβ : β.toMeasure (ConePair.longPairs X) = 0 := by
      change (α.toMeasure.restrict _) (ConePair.longPairs X) = 0
      rw [Measure.restrict_apply ConePair.measurableSet_longPairs]
      exact measure_mono_null inter_subset_left hz
    have hfin : conePlanCost β ≠ ⊤ := (ENNReal.add_ne_top.mp
      (relaxedConeCost_add_integral_physicalInteraction hb₀ hb₁).2.1).1
    rw [← relaxedConeCost_restrict_positivePairs h₀ h₁]
    change relaxedCost μ ν η = relaxedConeCost μ ν β
    rw [relaxedCost, relaxedConeCost, ← halfConePlanCost_project, he,
      (halfConePlanCost_eq_iff_longPairs_null β hfin).mpr hzβ, hm.1, hm.2]
  rw [← relaxedConeOptimal_iff h₀ h₁]
  constructor
  · intro hv
    have hz := longPairs_null_of_relaxed_optimal h₀ h₁ hv
    exact ⟨hz, hη.mpr ((same hz).trans hv)⟩
  · rintro ⟨hz, ho⟩
    exact (same hz).symm.trans (hη.mp ho)

end EVIPaper.ConeCoordinates
