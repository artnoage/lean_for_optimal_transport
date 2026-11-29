module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec6.PlanLipschitzStep

public import EVIPaper.Found.E.MongeGrowth
public import EVIPaper.Found.E.TargetRadiusCompetitor
public import EVIPaper.Found.E.HKRayEnergy
public import EVIPaper.Found.E.ConeAttainment
public import EVIPaper.Found.R.EnergyDomination
public import EVIPaper.Sec2.MeasureGeometry
public import EVIPaper.Sec2.MS.Apriori
public import EVIPaper.Sec6.Growth

/-! codex. The HK minimizing-movement growth bound on actual optimal
half-angle cone plans, for every admissible real lower bound on the slope. -/

@[expose] public section

namespace EVIPaper.Sec6

open MeasureTheory PhysicalCone ConeCoordinates LogEntropyTransport Sec2 Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X]
  (m : Measure X) [SigmaFinite m] {E : ℝ → ℝ} (hE : IsEnergyDensity E)
  {e : ℝ} (he : (e : EReal) ≤ slopeZero E) {τ : ℝ} {μ ν : HKMeasure X}
  {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

local notation "Φ" => (fun η : HKMeasure X ↦ relaxedEnergy E hE m η
  (energyNegative_ne_top_of_le_slopeZero E hE.map_zero m η he))

/-- Comparing with zero controls the energy of a minimizing step even when
the starting energy is infinite. -/
theorem hk_step_mem_dom_of_lower_slope (hstep : IsMMStep Φ τ μ ν) (hτ : 0 < τ) : ν ∈ dom Φ := by
  have hzero : Φ (⟨0⟩ : HKMeasure X) = 0 := relaxedEnergy_zero m hE _
  have hh := hstep (⟨0⟩ : HKMeasure X)
  change Φ ν + ((dist μ ν ^ 2 / (2 * τ) : ℝ) : EReal) ≤
    Φ (⟨0⟩ : HKMeasure X) + ((dist μ ⟨0⟩ ^ 2 / (2 * τ) : ℝ) : EReal) at hh
  rw [hzero, zero_add] at hh
  exact lt_of_le_of_lt ((le_add_of_nonneg_right (EReal.coe_nonneg.mpr (by positivity))).trans hh)
    (EReal.coe_lt_top _)

/-- The optimal-plan first variation, before dividing by either radius.
It applies to every measurable set and hence also detects pure creation. -/
theorem hk_step_match_bound (hstep : IsMMStep Φ τ μ ν) (hτ : 0 < τ)
    (hP : AdmissiblePlan μ ν P) (hopt : halfConePlanCost P = hkCostInf μ ν) :
    ∀ᵐ z ∂P.toMeasure, (1 + 2 * τ * e) * radius z.2 ^ 2 ≤ matchFactor z ^ 2 := by
  have hν := hk_step_mem_dom_of_lower_slope m hE he hstep hτ
  have hbot : NeverBot Φ := fun η ↦ relaxedEnergy_ne_bot E hE m η _
  have hrad := (integrable_radiusSq_moment P 1 ν.toFiniteMeasure hP.2).1
  change Integrable (fun z ↦ radius z.2 ^ 2) P.toMeasure at hrad
  have hmatch := hP.halfCost_integrals.2.1
  let κ := 1 + 2 * τ * e
  have hint : Integrable (fun z ↦ matchFactor z ^ 2 - κ * radius z.2 ^ 2) P.toMeasure :=
    hmatch.sub (hrad.const_mul κ)
  have hae := ae_nonneg_of_forall_setIntegral_nonneg hint (fun A hA _ ↦ by
    obtain ⟨b, bR, _, _, hn, hvar⟩ := hP.targetRadius_competitor hopt hA
    have hbound : κ * (b.mass : ℝ) ≤ ∫ z in A, matchFactor z ^ 2 ∂P.toMeasure := by
      apply growth_scalar hτ
      intro s hs
      let t := s.toNNReal
      have ht : (t : ℝ) = s := Real.coe_toNNReal _ hs.1.le
      have ht₁ : t ≤ 1 := by exact_mod_cast ht.trans_le hs.2.le
      obtain ⟨_, _, hle, hsub, hgain⟩ := hvar t ht₁
      let raw : HKMeasure X := ⟨bR + t ^ 2 • b⟩
      have hdom : raw ∈ dom Φ := relaxedEnergy_lt_top_of_dominated hE m hle he hν
      have hen := relaxedEnergy_dominated hE m hle he
      change Φ raw + ((_ : ℝ) : EReal) ≤ Φ ν at hen
      have he' := EReal.toReal_le_toReal hen
        (EReal.add_ne_bot_iff.mpr ⟨hbot raw, EReal.coe_ne_bot _⟩) hν.ne
      rw [EReal.toReal_add (show Φ raw ≠ ⊤ from ne_of_lt hdom) (hbot raw)
        (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe] at he'
      have ht₂ : t ^ 2 ≤ 1 := pow_le_one₀ t.coe_nonneg ht₁
      have hmass : ((ν.toFiniteMeasure.toMeasure - raw.toFiniteMeasure.toMeasure) univ).toReal =
          (1 - s ^ 2) * (b.mass : ℝ) := by
        rw [hsub]
        change (((1 - t ^ 2) • b).mass : ℝ) = _
        simp only [FiniteMeasure.mass, FiniteMeasure.smul_apply, smul_eq_mul,
          NNReal.coe_mul, NNReal.coe_sub ht₂, NNReal.coe_one, NNReal.coe_pow, ht]
      change (Φ raw).toReal + e * ((ν.toFiniteMeasure.toMeasure - raw.toFiniteMeasure.toMeasure) univ).toReal
        ≤ (Φ ν).toReal at he'
      rw [hmass] at he'
      have hm := hstep.toReal_le hbot hν hdom
      change (Φ ν).toReal + hkDistance μ ν ^ 2 / (2 * τ) ≤
        (Φ raw).toReal + hkDistance μ raw ^ 2 / (2 * τ) at hm
      change (1 - (t : ℝ)) * ((1 + t) * b.mass - 2 * ∫ z in A, matchFactor z ^ 2 ∂P.toMeasure) ≤
        hkDistance μ ν ^ 2 - hkDistance μ raw ^ 2 at hgain
      rw [ht] at hgain
      have hq := div_le_div_of_nonneg_right hgain (by positivity : 0 ≤ 2 * τ)
      rw [sub_div] at hq
      linarith only [hq, hm, he']
    rw [integral_sub hmatch.integrableOn (hrad.const_mul κ).integrableOn, integral_const_mul, ← hn]
    exact sub_nonneg.mpr hbound)
  exact hae.mono fun _ hz ↦ sub_nonneg.mp hz

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] in
/-- A bound for the matched weight gives the clipped radius bound and excludes pure creation. -/
theorem radius_bound_of_match {κ : ℝ} (hκ : 0 < κ) (z : PhysicalCone X × PhysicalCone X)
    (hw : κ * radius z.2 ^ 2 ≤ matchFactor z ^ 2) :
    radius z.2 ≤ κ⁻¹ * radius z.1 ∧
    (0 < radius z.2 → z ∈ ConePair.shortPairs X) ∧
    ∀ o : X, radius z.2 ≤ κ⁻¹ * (radius z.1 *
      hopfLaxCos (dist (baseWithDefault o z.1) (baseWithDefault o z.2))) := by
  have hbase (o : X) : radius z.2 ≤ κ⁻¹ * (radius z.1 *
      hopfLaxCos (dist (baseWithDefault o z.1) (baseWithDefault o z.2))) := by
    have hj := matchFactor_sq_eq_coneMatch o z
    change matchFactor z ^ 2 = radius z.1 * radius z.2 *
      hopfLaxCos (dist (baseWithDefault o z.1) (baseWithDefault o z.2)) at hj
    by_cases hpos : 0 < radius z.2
    · rw [← div_eq_inv_mul, le_div_iff₀ hκ]
      have hx : (radius z.2 * κ) * radius z.2 ≤ (radius z.1 *
          hopfLaxCos (dist (baseWithDefault o z.1) (baseWithDefault o z.2))) * radius z.2 := by
        nlinarith only [hw, hj]
      exact le_of_mul_le_mul_right hx hpos
    · rw [le_antisymm (le_of_not_gt hpos) (radius_nonneg _)]
      exact mul_nonneg (inv_nonneg.mpr hκ.le) (mul_nonneg (radius_nonneg _) (hopfLaxCos_nonneg dist_nonneg))
  refine ⟨?_, ?_, hbase⟩
  · rcases z with ⟨p, ⟨u | q⟩⟩
    · exact mul_nonneg (inv_nonneg.mpr hκ.le) (radius_nonneg _)
    · exact (hbase q.1).trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (radius_nonneg _) (hopfLaxCos_le_one _)) (inv_nonneg.mpr hκ.le))
  · intro hpos
    have hm := (mul_pos hκ (sq_pos_of_pos hpos)).trans_le hw
    apply (matchFactor_pos_iff z).mp
    exact lt_of_le_of_ne (Real.sqrt_nonneg _) (fun heq ↦ (ne_of_gt hm) (by rw [← heq]; norm_num))

/-- Actual HK growth for every half-angle optimizer, including vanishing
source mass and arbitrary singular parts. The cosine bound holds with any
choice of base point at the apex. The second conclusion excludes positive
target radii on all pairs outside the strict half-angle region. -/
theorem hk_growth_optimal_plan (hstep : IsMMStep Φ τ μ ν) (hτ : 0 < τ)
    (hκ : 0 < 1 + 2 * τ * e) (hP : AdmissiblePlan μ ν P)
    (hopt : halfConePlanCost P = hkCostInf μ ν) :
    (∀ᵐ z ∂P.toMeasure, radius z.2 ≤ (1 + 2 * τ * e)⁻¹ * radius z.1 ∧
      (0 < radius z.2 → z ∈ ConePair.shortPairs X) ∧
      ∀ o : X, radius z.2 ≤ (1 + 2 * τ * e)⁻¹ *
        (radius z.1 * hopfLaxCos (dist (baseWithDefault o z.1) (baseWithDefault o z.2)))) ∧
    (ν.toFiniteMeasure.mass : ℝ) ≤ (1 + 2 * τ * e)⁻¹ ^ 2 * μ.toFiniteMeasure.mass := by
  let k := (1 + 2 * τ * e)⁻¹
  have hae := (hk_step_match_bound m hE he hstep hτ hP hopt).mono
    (fun z hz ↦ radius_bound_of_match hκ z hz)
  refine ⟨hae, ?_⟩
  have ha := integrable_radiusSq_moment P 0 μ.toFiniteMeasure hP.1
  have hb := integrable_radiusSq_moment P 1 ν.toFiniteMeasure hP.2
  change Integrable (fun z ↦ radius z.1 ^ 2) P.toMeasure ∧
    (∫ z, radius z.1 ^ 2 ∂P.toMeasure) = (μ.toFiniteMeasure.mass : ℝ) at ha
  change Integrable (fun z ↦ radius z.2 ^ 2) P.toMeasure ∧
    (∫ z, radius z.2 ^ 2 ∂P.toMeasure) = (ν.toFiniteMeasure.mass : ℝ) at hb
  have h := integral_mono_ae hb.1 (ha.1.const_mul (k ^ 2)) (hae.mono fun z hz ↦ by
    simpa only [mul_pow] using pow_le_pow_left₀ (radius_nonneg z.2) hz.1 2)
  rw [integral_const_mul, ha.2, hb.2] at h
  exact h

/-- The mass estimate for an arbitrary minimizing step needs no supplied
optimizer. Attainment supplies an optimal plan on the complete metric base. -/
theorem hk_growth_mass_of_step (hstep : IsMMStep Φ τ μ ν) (hτ : 0 < τ) (hκ : 0 < 1 + 2 * τ * e) :
    (ν.toFiniteMeasure.mass : ℝ) ≤ (1 + 2 * τ * e)⁻¹ ^ 2 * μ.toFiniteMeasure.mass := by
  obtain ⟨Q, hQ, hmin⟩ := exists_sphericalPlan_attaining_hkCostInf μ ν
  exact (hk_growth_optimal_plan m hE he hstep hτ hκ hQ.1 (hQ.1.halfCost_eq_of_optimal hmin)).2

/-- A minimizing step starting from the zero measure has zero target measure. -/
theorem hk_growth_zero_source (hstep : IsMMStep Φ τ (⟨0⟩ : HKMeasure X) ν)
    (hτ : 0 < τ) (hκ : 0 < 1 + 2 * τ * e) : ν = ⟨0⟩ := by
  have h := hk_growth_mass_of_step m hE he hstep hτ hκ
  have hm : ν.toFiniteMeasure.mass = 0 := by
    apply NNReal.coe_injective
    exact le_antisymm (by simpa using h) ν.toFiniteMeasure.mass.coe_nonneg
  apply HKMeasure.equiv.injective
  by_contra hne
  exact (ν.toFiniteMeasure.mass_nonzero_iff.mpr hne) hm

/-- Printed Lemma 6.2 for every supplied optimal transport–growth pair,
also when its representatives are only source-almost-everywhere measurable. -/
theorem hk_growth_monge_step (hstep : IsMMStep Φ τ μ ν) (hτ : 0 < τ) (hκ : 0 < 1 + 2 * τ * e)
    {T : X → X} {q : X → ℝ≥0} (hpair : IsOptimalMongePair μ.toFiniteMeasure ν.toFiniteMeasure T q) :
    ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure,
      ((q x : ℝ) ≤ (1 + 2 * τ * e)⁻¹ * hopfLaxCos (dist x (T x))) ∧
      ((1 + 2 * τ * e)⁻¹ * hopfLaxCos (dist x (T x)) ≤ (1 + 2 * τ * e)⁻¹) ∧
      (0 < q x → dist x (T x) < Real.pi / 2) := by
  obtain ⟨hP, hopt⟩ := hpair.halfConeGraph_optimal
  exact hpair.growth_of_halfConeGraph (inv_pos.mpr hκ).le
    (hk_growth_optimal_plan m hE he hstep hτ hκ hP hopt).1

end EVIPaper.Sec6

namespace EVIPaper

open MeasureTheory PhysicalCone LogEntropyTransport Sec2 Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X]
  (m : Measure X) [SigmaFinite m] {E : ℝ → ℝ} (hE : IsEnergyDensity E)
  {e : ℝ} (he : (e : EReal) ≤ slopeZero E)

namespace Sec6

local notation "Φ" => (fun η : HKMeasure X ↦ relaxedEnergy E hE m η
  (energyNegative_ne_top_of_le_slopeZero E hE.map_zero m η he))

/-- Printed HK one-step cutoff estimate, directly for an arbitrary minimizing step.
No optimal plan or transport map is an additional hypothesis. -/
theorem hk_eq_onestep_of_step {τ : ℝ} {μ ν : HKMeasure X}
    (hstep : IsMMStep Φ τ μ ν) (hτ : 0 < τ) (hκ : 0 < 1 + 2 * τ * e)
    {f : X → ℝ} {A : ℝ≥0} (hA : LipschitzWith A f) (hf : ∀ x, f x ∈ Icc 0 1) :
    let k := (1 + 2 * τ * e)⁻¹
    (∫ x, f x ∂ν.toFiniteMeasure.toMeasure) ≤
      k ^ 2 * (∫ x, f x ∂μ.toFiniteMeasure.toMeasure) +
        Real.pi / (2 * Real.sqrt 2) * A *
          Real.sqrt (k ^ 3 * (μ.toFiniteMeasure.mass : ℝ)) * dist μ ν := by
  obtain ⟨P, hP, ho⟩ := exists_sphericalPlan_attaining_hkCostInf μ ν
  have hopt := hP.1.halfCost_eq_of_optimal ho
  have hg := (hk_growth_optimal_plan m hE he hstep hτ hκ hP.1 hopt).1
  exact hk_eq_onestep_plan hP.1 hopt (inv_pos.mpr hκ).le
    (hg.mono fun _ hz ↦ ⟨hz.1, hz.2.1⟩) hA hf

end Sec6

end EVIPaper
