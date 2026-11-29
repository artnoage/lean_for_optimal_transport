module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETConeDilation
public import EVIPaper.Found.E.NoUphillPlan

/-! codex. Target-radius variation on a measurable part of an arbitrary
half-angle optimizer, as in §132.1 of the growth proof. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone LogEntropyTransport Set
open scoped ENNReal NNReal

variable {X : Type*}

/-- The square of the match factor is the product of the two radii and the
clipped transport cosine. At either apex this product is zero. -/
theorem halfCostSq_add_twice_match [Dist X] (z : PhysicalCone X × PhysicalCone X) :
    halfCostSq z.1 z.2 + 2 * matchFactor z ^ 2 = radius z.1 ^ 2 + radius z.2 ^ 2 := by
  have h : halfCostSq z.1 z.2 ≤ radius z.1 ^ 2 + radius z.2 ^ 2 := min_le_right _ _
  rw [matchFactor, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr h) (by norm_num))]
  ring

/-- The gain in half-angle cost on one cone pair, including zero radii
and collapse of the entire target. -/
theorem halfCostSq_scale_target [Dist X] (t : ℝ≥0) (p q : PhysicalCone X) :
    halfCostSq p (scale t q) = halfCostSq p q -
      (1 - (t : ℝ)) * ((1 + t) * radius q ^ 2 - 2 * matchFactor (p, q) ^ 2) := by
  rw [show 2 * matchFactor (p, q) ^ 2 = radius p ^ 2 + radius q ^ 2 - halfCostSq p q by
    linarith only [halfCostSq_add_twice_match (p, q)]]
  have h := costSq_scale_two 1 t p q
  simp only [NNReal.coe_one, scale_one, one_mul, one_pow] at h
  unfold halfCostSq
  rw [radius_scale t.coe_nonneg]
  by_cases ha : costSq p q ≤ radius p ^ 2 + radius q ^ 2
  · have ht : costSq p (scale t q) ≤ radius p ^ 2 + ((t : ℝ) * radius q) ^ 2 := by
      nlinarith only [h, mul_le_mul_of_nonneg_left ha t.coe_nonneg]
    rw [min_eq_left ha, min_eq_left ht]
    nlinarith only [h]
  · have ht : radius p ^ 2 + ((t : ℝ) * radius q) ^ 2 ≤ costSq p (scale t q) := by
      nlinarith only [h, mul_le_mul_of_nonneg_left (le_of_not_ge ha) t.coe_nonneg]
    rw [min_eq_right (le_of_not_ge ha), min_eq_right ht]
    ring

variable [MeasurableSpace X]

/-- Keep the plan on the complement and multiply the second radius on the
selected part by the given factor. -/
noncomputable def targetRadiusPlan (P : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    (A : Set (PhysicalCone X × PhysicalCone X)) (t : ℝ≥0) :
    FiniteMeasure (PhysicalCone X × PhysicalCone X) :=
  P.restrict Aᶜ + (P.restrict A).map (fun z ↦ (z.1, scale (t : ℝ) z.2))

private theorem measurable_targetScale (t : ℝ≥0) :
    Measurable (fun z : PhysicalCone X × PhysicalCone X ↦ (z.1, scale (t : ℝ) z.2)) :=
  measurable_fst.prodMk (measurable_scale_chart.comp (measurable_const.prodMk measurable_snd))

private theorem AdmissiblePlan.targetScale {a b : FiniteMeasure X}
    {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (h : AdmissiblePlan ⟨a⟩ ⟨b⟩ P)
    (t : ℝ≥0) :
    AdmissiblePlan ⟨a⟩ ⟨t ^ 2 • b⟩ (P.map (fun z ↦ (z.1, scale (t : ℝ) z.2))) := by
  have hm := measurable_targetScale (X := X) t
  have hs : Measurable (scale (t : ℝ) (X := X)) :=
    measurable_scale_chart.comp (measurable_const.prodMk measurable_id)
  obtain ⟨h₀, h₁⟩ := h
  rw [homogeneousMarginalAt_first] at h₀
  rw [homogeneousMarginalAt_second] at h₁
  constructor
  · change homogeneousMarginal ((P.toMeasure.map _).map Prod.fst) = _
    rw [Measure.map_map measurable_fst hm]
    exact h₀
  · change homogeneousMarginal ((P.toMeasure.map _).map Prod.snd) = _
    rw [Measure.map_map measurable_snd hm]
    change homogeneousMarginal (P.toMeasure.map (scale (t : ℝ) ∘ Prod.snd)) = _
    rw [← Measure.map_map hs measurable_snd]
    apply Measure.ext_of_lintegral
    intro f hf
    rw [lintegral_homogeneousMarginal _ hf, lintegral_map (measurable_liftTest hf) hs]
    simp_rw [liftTest_scale f t.coe_nonneg]
    change homogeneousMarginal (P.toMeasure.map Prod.snd) = b.toMeasure at h₁
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_homogeneousMarginal _ hf, h₁]
    simp [lintegral_smul_measure, ENNReal.ofReal_pow t.coe_nonneg, ENNReal.smul_def, smul_eq_mul]

/-- The two squared radial moments are integrable and equal their respective
homogeneous marginal masses. This needs only the measurable cone. -/
theorem integrable_radiusSq_moment (P : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    (i : Fin 2) (m : FiniteMeasure X) (hm : homogeneousMarginalAt i P = m.toMeasure) :
    Integrable (fun z ↦ radius (ConePair.coord i z) ^ 2) P.toMeasure ∧
      (∫ z, radius (ConePair.coord i z) ^ 2 ∂P.toMeasure) = (m.mass : ℝ) := by
  have hmeas := (measurable_radius.comp (ConePair.measurable_coord (X := X) i)).pow_const 2
  have hpos : ∀ᵐ z ∂P.toMeasure, 0 ≤ radius (ConePair.coord i z) ^ 2 := ae_of_all _ fun _ ↦ sq_nonneg _
  have he := (homogeneousMarginalAt_mass i P).symm
  rw [hm] at he
  change (∫⁻ z, ENNReal.ofReal (radius (ConePair.coord i z) ^ 2) ∂P.toMeasure) = m.toMeasure univ at he
  constructor
  · exact (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hpos).mp
      (he.trans_ne (measure_ne_top _ _))
  · rw [integral_eq_lintegral_of_nonneg_ae hpos hmeas.aestronglyMeasurable, he]
    rfl

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ ν : FiniteMeasure X} {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

private theorem measurable_halfCost : Measurable
    (fun z : PhysicalCone X × PhysicalCone X ↦ halfCostSq z.1 z.2) :=
  measurable_costSq.min (((measurable_radius.comp measurable_fst).pow_const 2).add
    ((measurable_radius.comp measurable_snd).pow_const 2))

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem halfCost_nonneg (z : PhysicalCone X × PhysicalCone X) : 0 ≤ halfCostSq z.1 z.2 :=
  le_min (costSq_nonneg _ _) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Real-valued cost and cosine integrals of any admissible plan. No
optimality, metric separation, completeness, or base point is required. -/
theorem AdmissiblePlan.halfCost_integrals (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ P) :
    Integrable (fun z ↦ halfCostSq z.1 z.2) P.toMeasure ∧
    Integrable (fun z ↦ matchFactor z ^ 2) P.toMeasure ∧
    (∫ z, halfCostSq z.1 z.2 ∂P.toMeasure) = (halfConePlanCost P).toReal ∧
    (halfConePlanCost P).toReal + 2 * (∫ z, matchFactor z ^ 2 ∂P.toMeasure) =
      (μ.mass : ℝ) + ν.mass := by
  have h₀ := integrable_radiusSq_moment P 0 μ h.1
  have h₁ := integrable_radiusSq_moment P 1 ν h.2
  change Integrable (fun z ↦ radius z.1 ^ 2) P.toMeasure ∧ _ at h₀
  change Integrable (fun z ↦ radius z.2 ^ 2) P.toMeasure ∧ _ at h₁
  have hn := ae_of_all P.toMeasure (halfCost_nonneg (X := X))
  have hc := (lintegral_ofReal_ne_top_iff_integrable measurable_halfCost.aestronglyMeasurable hn).mp
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (halfConePlanCost_le_masses h))
  have hf : Integrable (fun z ↦ matchFactor z ^ 2) P.toMeasure := by
    apply ((h₀.1.add h₁.1).sub hc |>.div_const 2).congr
    exact ae_of_all _ fun z ↦ by
      change (radius z.1 ^ 2 + radius z.2 ^ 2 - halfCostSq z.1 z.2) / 2 = matchFactor z ^ 2
      linarith only [halfCostSq_add_twice_match z]
  have hi : (∫ z, halfCostSq z.1 z.2 ∂P.toMeasure) = (halfConePlanCost P).toReal :=
    integral_eq_lintegral_of_nonneg_ae hn measurable_halfCost.aestronglyMeasurable
  refine ⟨hc, hf, hi, ?_⟩
  rw [← hi, ← integral_const_mul, ← integral_add hc (hf.const_mul 2)]
  simp_rw [halfCostSq_add_twice_match]
  rw [integral_add h₀.1 h₁.1]
  exact congrArg₂ (· + ·) h₀.2 h₁.2

/-- The exact cost of scaling the second radius over the whole plan.
The cosine integral uses the original, unscaled plan. -/
theorem AdmissiblePlan.halfCost_scale_target (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ P) (t : ℝ≥0) :
    (halfConePlanCost (P.map (fun z ↦ (z.1, scale (t : ℝ) z.2)))).toReal =
      (halfConePlanCost P).toReal - (1 - (t : ℝ)) *
        ((1 + t) * (ν.mass : ℝ) - 2 * ∫ z, matchFactor z ^ 2 ∂P.toMeasure) := by
  have hr := integrable_radiusSq_moment P 1 ν h.2
  change Integrable (fun z ↦ radius z.2 ^ 2) P.toMeasure ∧
    (∫ z, radius z.2 ^ 2 ∂P.toMeasure) = (ν.mass : ℝ) at hr
  obtain ⟨hc, hj, hcost, _⟩ := h.halfCost_integrals
  rw [← (h.targetScale t).halfCost_integrals.2.2.1, FiniteMeasure.toMeasure_map,
    integral_map (measurable_targetScale t).aemeasurable measurable_halfCost.aestronglyMeasurable]
  simp_rw [halfCostSq_scale_target]
  have hdiff : Integrable (fun z ↦ (1 + (t : ℝ)) * radius z.2 ^ 2 - 2 * matchFactor z ^ 2)
      P.toMeasure := (hr.1.const_mul _).sub (hj.const_mul _)
  change (∫ z, halfCostSq z.1 z.2 - (1 - (t : ℝ)) *
    ((1 + t) * radius z.2 ^ 2 - 2 * matchFactor z ^ 2) ∂P.toMeasure) = _
  rw [integral_sub hc (hdiff.const_mul (1 - (t : ℝ))),
    integral_const_mul, integral_sub (hr.1.const_mul _) (hj.const_mul _), integral_const_mul,
    integral_const_mul, hcost, hr.2]

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem toReal_halfCost_add [Dist X] {a b c d : FiniteMeasure X}
    {U V : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (hU : AdmissiblePlan ⟨a⟩ ⟨b⟩ U) (hV : AdmissiblePlan ⟨c⟩ ⟨d⟩ V) :
    (halfConePlanCost (U + V)).toReal = (halfConePlanCost U).toReal + (halfConePlanCost V).toReal := by
  rw [halfConePlanCost_add, ENNReal.toReal_add]
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (halfConePlanCost_le_masses hU)
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (halfConePlanCost_le_masses hV)

/-- For any measurable part of an optimal half-angle plan, the scaled target
has an explicit admissible plan and removes exactly the specified measure.
The displayed gain is (132.3). Both endpoint factors 0 and 1 are allowed. -/
theorem AdmissiblePlan.targetRadius_competitor (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ P)
    (hopt : halfConePlanCost P = hkCostInf ⟨μ⟩ ⟨ν⟩)
    {A : Set (PhysicalCone X × PhysicalCone X)} (hA : MeasurableSet A) :
    ∃ b bR : FiniteMeasure X, bR + b = ν ∧ homogeneousMarginalAt 1 (P.restrict A) = b.toMeasure ∧
      (b.mass : ℝ) = (∫ z in A, radius z.2 ^ 2 ∂P.toMeasure) ∧
      ∀ t : ℝ≥0, t ≤ 1 →
        let raw := bR + t ^ 2 • b
        AdmissiblePlan ⟨μ⟩ ⟨raw⟩ (targetRadiusPlan P A t) ∧
        raw + (1 - t ^ 2) • b = ν ∧ raw.toMeasure ≤ ν.toMeasure ∧
        ν.toMeasure - raw.toMeasure = ((1 - t ^ 2) • b).toMeasure ∧
        (1 - (t : ℝ)) * ((1 + t) * b.mass - 2 * ∫ z in A, matchFactor z ^ 2 ∂P.toMeasure) ≤
          hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 - hkDistance ⟨μ⟩ ⟨raw⟩ ^ 2 := by
  obtain ⟨a, b, aR, bR, hμ, hν, hcut, hrest, _, _⟩ := h.split_restrict hA
  have hm := (integrable_radiusSq_moment (P.restrict A) 1 b hcut.2).2
  refine ⟨b, bR, hν, hcut.2, hm.symm, ?_⟩
  intro t ht raw
  have hscaled := hcut.targetScale t
  have hplan : AdmissiblePlan ⟨μ⟩ ⟨raw⟩ (targetRadiusPlan P A t) := by
    rw [← hμ]
    exact hrest.add hscaled
  have ht₂ : t ^ 2 ≤ 1 := pow_le_one₀ t.coe_nonneg ht
  have hadd : raw + (1 - t ^ 2) • b = ν := by
    change bR + t ^ 2 • b + (1 - t ^ 2) • b = ν
    rw [add_assoc, ← add_smul, add_tsub_cancel_of_le ht₂, one_smul, hν]
  have hle : raw.toMeasure ≤ ν.toMeasure := by
    rw [← hadd, FiniteMeasure.toMeasure_add]
    exact Measure.le_add_right le_rfl
  have hsub : ν.toMeasure - raw.toMeasure = ((1 - t ^ 2) • b).toMeasure := by
    rw [← hadd, FiniteMeasure.toMeasure_add, add_comm, Measure.add_sub_cancel]
  refine ⟨hplan, hadd, hle, hsub, ?_⟩
  have hsum : P.restrict Aᶜ + P.restrict A = P := by
    rw [add_comm, FiniteMeasureOps.restrict_add_compl P hA]
  have hbase := toReal_halfCost_add hrest hcut
  rw [hsum, hopt] at hbase
  have hpert := toReal_halfCost_add hrest hscaled
  rw [hcut.halfCost_scale_target] at hpert
  have hi : hkCostInf ⟨μ⟩ ⟨raw⟩ ≤ halfConePlanCost (targetRadiusPlan P A t) := by
    rw [hkCostInf_eq_hkHalfCostInf]
    exact iInf_le (fun Q : {Q : FiniteMeasure (PhysicalCone X × PhysicalCone X) //
      AdmissiblePlan ⟨μ⟩ ⟨raw⟩ Q} ↦ halfConePlanCost Q.1) ⟨_, hplan⟩
  have hfin := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    (halfConePlanCost_le_masses hplan)
  have hgain := ENNReal.toReal_mono hfin hi
  change (halfConePlanCost (targetRadiusPlan P A t)).toReal = _ at hpert
  simp only [hkDistance, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [hpert] at hgain
  change _ ≤ (hkCostInf ⟨μ⟩ ⟨ν⟩).toReal - (hkCostInf ⟨μ⟩ ⟨raw⟩).toReal
  rw [FiniteMeasure.restrict_measure_eq] at hgain
  linarith only [hbase, hgain]

end EVIPaper
