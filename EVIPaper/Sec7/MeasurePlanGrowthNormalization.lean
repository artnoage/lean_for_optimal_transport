module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec6.MeasurePlanGrowth
public import EVIPaper.Sec7.PlanGrowthVariation
public import EVIPaper.Sec7.BoundedGrowthEnergy

public import EVIPaper.Found.E.TargetRadiusCompetitor
public import EVIPaper.Sec2.MeasureGeometry
public import EVIPaper.Sec7.Growth

/-! codex. The normalized target-radius competitor on actual probabilities,
including the case where the selected part carries the whole target mass. -/

@[expose] public section

namespace EVIPaper.SHKMeasure

open MeasureTheory PhysicalCone LogEntropyTransport Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X]
  {μ ν : SHKMeasure X} {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

/-- The affinity of two probabilities is the integral of the matched cosine
weight over any optimal half-angle plan between them. -/
theorem cos_dist_eq_integral_match (h : AdmissiblePlan μ.toHKMeasure ν.toHKMeasure P)
    (hopt : halfConePlanCost P = hkCostInf μ.toHKMeasure ν.toHKMeasure) :
    Real.cos (dist μ ν) = ∫ z, matchFactor z ^ 2 ∂P.toMeasure := by
  have hbal := h.halfCost_integrals.2.2.2
  simp only [hopt, ProbabilityMeasure.mass_toFiniteMeasure, NNReal.coe_one] at hbal
  have hcos := sphere.cos_dist μ ν
  change Real.cos (dist μ ν) = 1 - hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 / 2 at hcos
  rw [hkDistance, Real.sq_sqrt ENNReal.toReal_nonneg] at hcos
  linarith only [hbal, hcos]

/-- The selected mass determines the mass of the varied measure exactly.
For every positive factor up to one we construct its normalized probability,
prove its domination, and obtain the mass formula in `shk:eq-comp` and the cosine
bound in `shk:eq-Gamma`. — codex -/
theorem targetRadius_normalization (h : AdmissiblePlan μ.toHKMeasure ν.toHKMeasure P)
    (hopt : halfConePlanCost P = hkCostInf μ.toHKMeasure ν.toHKMeasure)
    {A : Set (PhysicalCone X × PhysicalCone X)} (hA : MeasurableSet A) :
    ∃ b bR : FiniteMeasure X, bR + b = ν.toHKMeasure.toFiniteMeasure ∧
      homogeneousMarginalAt 1 (P.restrict A) = b.toMeasure ∧
      (b.mass : ℝ) = (∫ z in A, radius z.2 ^ 2 ∂P.toMeasure) ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ 1 →
        let raw := bR + t ^ 2 • b
        let M := 1 - (1 - (t : ℝ) ^ 2) * b.mass
        let J := ∫ z in A, matchFactor z ^ 2 ∂P.toMeasure
        (raw.mass : ℝ) = M ∧ (t : ℝ) ^ 2 ≤ M ∧ 0 < M ∧
        hkDistance μ.toHKMeasure ⟨raw⟩ ^ 2 ≤ 1 + M - 2 * (Real.cos (dist μ ν) - (1 - t) * J) ∧
        ∃ νt : SHKMeasure X, νt.toHKMeasure.toFiniteMeasure = raw.mass⁻¹ • raw ∧
          νt.toHKMeasure.toFiniteMeasure.toMeasure ≤ (raw.mass⁻¹ • ν.toHKMeasure.toFiniteMeasure).toMeasure ∧
          Sec7.Gam (Real.cos (dist μ ν)) J b.mass t ≤ Real.cos (dist μ νt) := by
  obtain ⟨b, bR, hsum, hb, hn, hvar⟩ := h.targetRadius_competitor hopt hA
  refine ⟨b, bR, hsum, hb, hn, ?_⟩
  intro t ht ht₁ raw M J
  obtain ⟨_, hadd, hle, _, hgain⟩ := hvar t ht₁
  have mass_add (a c : FiniteMeasure X) : ((a + c).mass : ℝ) = a.mass + (c.mass : ℝ) := by
    simp only [FiniteMeasure.mass, FiniteMeasure.coeFn_add, Pi.add_apply, NNReal.coe_add]
  have mass_smul (s : ℝ≥0) (a : FiniteMeasure X) : ((s • a).mass : ℝ) = (s : ℝ) * a.mass := by
    simp only [FiniteMeasure.mass, FiniteMeasure.smul_apply, smul_eq_mul, NNReal.coe_mul]
  have ht₂ : t ^ 2 ≤ 1 := pow_le_one₀ t.coe_nonneg ht₁
  have hparts := congrArg (fun a : FiniteMeasure X ↦ (a.mass : ℝ)) hsum
  have hmass := congrArg (fun a : FiniteMeasure X ↦ (a.mass : ℝ)) hadd
  change ((raw + (1 - t ^ 2) • b).mass : ℝ) = _ at hmass
  change ((bR + b).mass : ℝ) = _ at hparts
  rw [mass_add, ProbabilityMeasure.mass_toFiniteMeasure, NNReal.coe_one] at hparts
  rw [mass_add, mass_smul, NNReal.coe_sub ht₂, NNReal.coe_pow,
    ProbabilityMeasure.mass_toFiniteMeasure, NNReal.coe_one] at hmass
  have hm : (raw.mass : ℝ) = M := by dsimp [M]; linarith only [hmass]
  have hmassle : (b.mass : ℝ) ≤ 1 := by linarith only [hparts, bR.mass.coe_nonneg]
  have ht₂' : (t : ℝ) ^ 2 ≤ 1 := by exact_mod_cast ht₂
  have hM : (t : ℝ) ^ 2 ≤ M := by
    dsimp [M]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht₂') (sub_nonneg.mpr hmassle)]
  have hpos : 0 < M := (sq_pos_of_pos (show 0 < (t : ℝ) from ht)).trans_le hM
  have hcos : Real.cos (dist μ ν) = 1 - hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 / 2 :=
    sphere.cos_dist μ ν
  have hhk : hkDistance μ.toHKMeasure ⟨raw⟩ ^ 2 ≤
      1 + M - 2 * (Real.cos (dist μ ν) - (1 - t) * J) := by
    change (1 - (t : ℝ)) * ((1 + t) * b.mass - 2 * J) ≤
      hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 - hkDistance μ.toHKMeasure ⟨raw⟩ ^ 2 at hgain
    dsimp only [M]
    nlinarith only [hcos, hgain]
  let η : HKMeasure X := ⟨raw⟩
  have hη : HKMeasure.hkSpace.mass η = M := hm
  obtain ⟨νt, hνt⟩ := sphere.surj _ (HKMeasure.hkSpace.mass_normalise (hη.trans_gt hpos))
  have heq : νt.toHKMeasure.toFiniteMeasure = raw.mass⁻¹ • raw :=
    (congrArg HKMeasure.toFiniteMeasure hνt).trans η.normalise_toFiniteMeasure
  refine ⟨hm, hM, hpos, hhk, νt, heq, ?_, ?_⟩
  · rw [heq, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_smul]
    intro s
    exact mul_le_mul_of_nonneg_left (hle s) (show 0 ≤ ((raw.mass⁻¹ : ℝ≥0) : ℝ≥0∞) from bot_le)
  · exact Sec7.shk_eq_Gamma sphere μ νt hη hpos hhk hνt

end EVIPaper.SHKMeasure

/-! ### One-step spherical growth (codex) -/

namespace EVIPaper.Sec7

open MeasureTheory PhysicalCone ConeCoordinates LogEntropyTransport Sec2 Set Filter
open scoped Topology ENNReal NNReal

variable {X : Type*} [MeasurableSpace X]
  {ν : SHKMeasure X} {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
  {μ : SHKMeasure X} {φ : SHKMeasure X → EReal} {τ ω : ℝ}

private theorem exists_targetRadius_family
    (hP : AdmissiblePlan μ.toHKMeasure ν.toHKMeasure P)
    (hopt : halfConePlanCost P = hkCostInf μ.toHKMeasure ν.toHKMeasure)
    {A : Set (PhysicalCone X × PhysicalCone X)} (hA : MeasurableSet A) :
    ∃ b bR : FiniteMeasure X, bR + b = ν.toHKMeasure.toFiniteMeasure ∧
      homogeneousMarginalAt 1 (P.restrict A) = b.toMeasure ∧
      (b.mass : ℝ) = (∫ z in A, radius z.2 ^ 2 ∂P.toMeasure) ∧
      ∃ w : ℝ → SHKMeasure X, IsTargetRadiusFamily ν bR b w ∧
        ∀ᶠ t in 𝓝[<] (1 : ℝ), Gam (Real.cos (dist μ ν))
          (∫ z in A, matchFactor z ^ 2 ∂P.toMeasure) b.mass t ≤ Real.cos (dist μ (w t)) := by
  classical
  obtain ⟨b, bR, hsum, hpart, hn, hvar⟩ := SHKMeasure.targetRadius_normalization hP hopt hA
  let J := ∫ z in A, matchFactor z ^ 2 ∂P.toMeasure
  have ex (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ∃ z : SHKMeasure X,
        let raw := bR + t.toNNReal ^ 2 • b
        z.toHKMeasure.toFiniteMeasure = raw.mass⁻¹ • raw ∧
        z.toHKMeasure.toFiniteMeasure.toMeasure ≤ ENNReal.ofReal ((1 - (1 - t ^ 2) * (b.mass : ℝ))⁻¹) •
          ν.toHKMeasure.toFiniteMeasure.toMeasure ∧
        Gam (Real.cos (dist μ ν)) J b.mass t ≤ Real.cos (dist μ z) := by
    have ht' := Real.coe_toNNReal t ht.1.le
    have hpos : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht.1
    have hle : t.toNNReal ≤ 1 := by exact_mod_cast ht'.trans_le ht.2.le
    obtain ⟨hm, _, _, _, z, hz, hdom, hcos⟩ := hvar t.toNNReal hpos hle
    rw [ht'] at hm hcos
    refine ⟨z, hz, ?_, hcos⟩
    rw [← hm, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]
    exact hdom
  let w (t : ℝ) : SHKMeasure X := if ht : t ∈ Ioo (0 : ℝ) 1 then (ex t ht).choose else ν
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 :=
    ((lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  refine ⟨b, bR, hsum, hpart, hn, w, ?_, ?_⟩
  · filter_upwards [hev] with t ht
    simpa only [w, dite_eq_left ht] using
      And.intro (ex t ht).choose_spec.1 (ex t ht).choose_spec.2.1
  · filter_upwards [hev] with t ht
    simpa only [w, dite_eq_left ht, J] using (ex t ht).choose_spec.2.2

/-- First variation of the spherical step on every measurable subplan. Its
density inequality also holds on zero-mass restrictions and at either apex. -/
theorem shk_step_match_bound (hstep : IsMMStep φ τ μ ν) (hτ : 0 < τ) (hω : 0 ≤ ω)
    (hbot : NeverBot φ) (hμ : μ ∈ dom φ)
    (hG2 : HasPlanGrowthVariation φ ν P ω) (hP : AdmissiblePlan μ.toHKMeasure ν.toHKMeasure P)
    (hopt : halfConePlanCost P = hkCostInf μ.toHKMeasure ν.toHKMeasure) :
    ∀ᵐ z ∂P.toMeasure, (Real.cos (dist μ ν) - 2 * τ * ω) * radius z.2 ^ 2 ≤ matchFactor z ^ 2 := by
  let I := Real.cos (dist μ ν)
  let κ := I - 2 * τ * ω
  have hrad := (integrable_radiusSq_moment P 1 ν.toHKMeasure.toFiniteMeasure hP.2).1
  change Integrable (fun z ↦ radius z.2 ^ 2) P.toMeasure at hrad
  have hm := hP.halfCost_integrals.2.1
  have hi : Integrable (fun z ↦ matchFactor z ^ 2 - κ * radius z.2 ^ 2) P.toMeasure :=
    hm.sub (hrad.const_mul κ)
  have hν := hstep.mem_dom hτ hμ
  have hI : 0 ≤ I := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [dist_nonneg (x := μ) (y := ν), Real.pi_pos], SHKMeasure.sphere.dist_le_pi_div_two μ ν⟩
  apply (ae_nonneg_of_forall_setIntegral_nonneg hi ?_).mono
  · exact fun _ hz ↦ sub_nonneg.mp hz
  intro A hA _
  obtain ⟨b, bR, hsum, hpart, hn, w, hw, hc⟩ := exists_targetRadius_family hP hopt hA
  rw [integral_sub hm.integrableOn (hrad.const_mul κ).integrableOn, integral_const_mul, ← hn]
  apply sub_nonneg.mpr
  rcases eq_or_lt_of_le b.mass.coe_nonneg with hb | hb
  · rw [← hb, mul_zero]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hv := hG2 A hA b bR hsum hpart hb w hw
  have hear (v : SHKMeasure X) : Real.arccos (Real.cos (dist μ v)) = dist μ v :=
    Real.arccos_cos dist_nonneg ((SHKMeasure.sphere.dist_le_pi_div_two μ v).trans (by linarith [Real.pi_pos]))
  have hmin : ∀ᶠ t in 𝓝[<] (1 : ℝ), 1 / 2 * Real.arccos I ^ 2 ≤
      1 / 2 * Real.arccos (Real.cos (dist μ (w t))) ^ 2 +
        τ * ((φ (w t)).toReal - (φ ν).toReal) := by
    filter_upwards [hv 1 zero_lt_one] with t ht
    have h := hstep.toReal_le hbot hν ht.1
    rw [show Real.arccos I = dist μ ν from hear ν, hear]
    have htτ : 0 < 2 * τ := by positivity
    have hm' := mul_le_mul_of_nonneg_right h htτ.le
    rw [add_mul, add_mul, div_mul_cancel₀ _ htτ.ne', div_mul_cancel₀ _ htτ.ne'] at hm'
    linarith
  have h := shk_growth_first_order hτ hω hI b.mass.coe_nonneg
    (hc.mono fun t ht ↦ ⟨ht, Real.cos_le_one _⟩) hmin
    (fun ε hε ↦ (hv ε hε).mono fun _ ht ↦ ht.2)
  dsimp only [κ]
  linarith only [h]

/-- Plan form of the spherical one-step growth bound. The sharper factor
uses the actual angle; the uniform factor depends only on τ and ω. -/
theorem shk_growth_optimal_plan (hstep : IsMMStep φ τ μ ν) (hτ : 0 < τ) (hω : 0 ≤ ω)
    (h3 : 3 * τ * ω < 1) (hbot : NeverBot φ) (hμ : μ ∈ dom φ)
    (hG1 : (φ μ).toReal - (φ ν).toReal ≤ ω) (hG2 : HasPlanGrowthVariation φ ν P ω)
    (hP : AdmissiblePlan μ.toHKMeasure ν.toHKMeasure P)
    (hopt : halfConePlanCost P = hkCostInf μ.toHKMeasure ν.toHKMeasure) :
    let I := Real.cos (dist μ ν)
    1 - τ * ω ≤ I ∧ 1 - 3 * τ * ω ≤ I - 2 * τ * ω ∧
      ∀ᵐ z ∂P.toMeasure, (radius z.2 ≤ (I - 2 * τ * ω)⁻¹ * radius z.1 ∧
        (0 < radius z.2 → z ∈ ConePair.shortPairs X) ∧ ∀ o : X,
          radius z.2 ≤ (I - 2 * τ * ω)⁻¹ * (radius z.1 *
            hopfLaxCos (dist (baseWithDefault o z.1) (baseWithDefault o z.2)))) ∧
        radius z.2 ≤ (1 - 3 * τ * ω)⁻¹ * radius z.1 := by
  obtain ⟨_, hI, hκ⟩ := shk_step_short hstep hτ hμ (hbot ν) hG1
  have hpos := sub_pos.mpr h3
  refine ⟨hI, hκ, (shk_step_match_bound hstep hτ hω hbot hμ hG2 hP hopt).mono ?_⟩
  intro z hz
  have h := Sec6.radius_bound_of_match (hpos.trans_le hκ) z hz
  exact ⟨h, h.1.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hpos hκ) (radius_nonneg _))⟩

/-- The printed spherical radius and angular estimates for every supplied
optimal transport–growth pair, with (G2) on its graph subplans. -/
theorem shk_growth_monge_step (hstep : IsMMStep φ τ μ ν) (hτ : 0 < τ) (hω : 0 ≤ ω)
    (h3 : 3 * τ * ω < 1) (hbot : NeverBot φ) (hμ : μ ∈ dom φ)
    (hG1 : (φ μ).toReal - (φ ν).toReal ≤ ω) {T : X → X} {q : X → ℝ≥0}
    (hpair : IsOptimalMongePair μ.toHKMeasure.toFiniteMeasure ν.toHKMeasure.toFiniteMeasure T q)
    (hG2 : HasPlanGrowthVariation φ ν (halfConeGraph μ.toHKMeasure.toFiniteMeasure T q) ω) :
    ∀ᵐ x ∂μ.toHKMeasure.toFiniteMeasure.toMeasure,
      (q x : ℝ) ≤ (Real.cos (dist μ ν) - 2 * τ * ω)⁻¹ * hopfLaxCos (dist x (T x)) ∧
      (Real.cos (dist μ ν) - 2 * τ * ω)⁻¹ * hopfLaxCos (dist x (T x)) ≤ (1 - 3 * τ * ω)⁻¹ ∧
      (0 < q x → dist x (T x) < Real.pi / 2) := by
  obtain ⟨hP, hopt⟩ := hpair.halfConeGraph_optimal
  obtain ⟨_, hκ, hg⟩ := shk_growth_optimal_plan hstep hτ hω h3 hbot hμ hG1 hG2 hP hopt
  have hpos := sub_pos.mpr h3
  have h := hpair.growth_of_halfConeGraph (inv_pos.mpr (hpos.trans_le hκ)).le
    (hg.mono fun _ hz ↦ hz.1)
  exact h.mono fun _ hx ↦ ⟨hx.1, hx.2.1.trans (inv_anti₀ hpos hκ), hx.2.2⟩

end EVIPaper.Sec7

namespace EVIPaper.Sec7

open MeasureTheory PhysicalCone ConeCoordinates LogEntropyTransport Sec2 Set Filter
open scoped Topology NNReal

variable {X : Type*} [MeasurableSpace X]

variable {μ ν : SHKMeasure X} {φ : SHKMeasure X → EReal} {ω : ℝ}
  {T : X → X} {q : X → ℝ≥0}

/-- Lemma 7.3 with just the two printed energy assumptions on the source
and a supplied optimal transport–growth pair. -/
theorem shk_growth_monge_of_source_variation [MetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] {τ : ℝ}
    (hstep : IsMMStep φ τ μ ν) (hτ : 0 < τ) (hω : 0 ≤ ω) (h3 : 3 * τ * ω < 1)
    (hbot : NeverBot φ) (hμ : μ ∈ dom φ) (hG1 : (φ μ).toReal - (φ ν).toReal ≤ ω)
    (hpair : IsOptimalMongePair μ.toHKMeasure.toFiniteMeasure ν.toHKMeasure.toFiniteMeasure T q)
    (hG2 : HasSourceGrowthVariation φ μ ν T q ω) :
    ∀ᵐ x ∂μ.toHKMeasure.toFiniteMeasure.toMeasure,
      (q x : ℝ) ≤ (Real.cos (dist μ ν) - 2 * τ * ω)⁻¹ * hopfLaxCos (dist x (T x)) ∧
      (Real.cos (dist μ ν) - 2 * τ * ω)⁻¹ * hopfLaxCos (dist x (T x)) ≤ (1 - 3 * τ * ω)⁻¹ ∧
      (0 < q x → dist x (T x) < Real.pi / 2) :=
  shk_growth_monge_step hstep hτ hω h3 hbot hμ hG1 hpair
    (hasPlanGrowthVariation_of_source hpair hG2 hbot)

end EVIPaper.Sec7

/-! ### Bounded endpoint slopes (codex) -/

namespace EVIPaper.Sec7

open MeasureTheory PhysicalCone ConeCoordinates LogEntropyTransport Sec2
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] (m : Measure X) [SigmaFinite m]
  {E : ℝ → ℝ} (hE : IsEnergyDensity E) {e L : ℝ}
  (he : (e : EReal) ≤ slopeZero E) (hL : slopeInf E ≤ (L : EReal))
  {μ ν : SHKMeasure X} {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

include hL

/-- Finite lower and upper slope bounds give (G2) for every restricted plan.
The proof also covers nontrivial singular parts and selected mass one. -/
theorem shk_plan_variation_of_bounded_slopes :
    HasPlanGrowthVariation (boundedSlopeSHKEnergy hE m he) ν P (L - e) :=
  hasPlanGrowthVariation_of_domination fun w _ hn hn₁ hd _ hε ↦
    shk_G2_of_bounded_slopes hE m he hL ν w hn hn₁ hd hε

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] {τ : ℝ}

/-- The unconditional bounded-slope estimate of Lemma 7.3 on actual measures.
A positive target radius requires a positive source radius on a strictly short pair. -/
theorem shk_growth_plan_of_bounded_slopes (hτ : 0 < τ) (h3 : 3 * τ * (L - e) < 1)
    (hstep : IsMMStep (boundedSlopeSHKEnergy hE m he) τ μ ν)
    (hP : AdmissiblePlan μ.toHKMeasure ν.toHKMeasure P)
    (hopt : halfConePlanCost P = hkCostInf μ.toHKMeasure ν.toHKMeasure) :
    let I := Real.cos (dist μ ν)
    let ω := L - e
    1 - τ * ω ≤ I ∧ 1 - 3 * τ * ω ≤ I - 2 * τ * ω ∧
      ∀ᵐ z ∂P.toMeasure, (radius z.2 ≤ (I - 2 * τ * ω)⁻¹ * radius z.1 ∧
        (0 < radius z.2 → z ∈ ConePair.shortPairs X) ∧ ∀ o : X,
          radius z.2 ≤ (I - 2 * τ * ω)⁻¹ * (radius z.1 *
            hopfLaxCos (dist (baseWithDefault o z.1) (baseWithDefault o z.2)))) ∧
        radius z.2 ≤ (1 - 3 * τ * ω)⁻¹ * radius z.1 := by
  obtain ⟨hμ, _, hG1⟩ := shk_G1_of_bounded_slopes hE m he hL μ ν
  have hbounds := shk_energy_bounds_of_bounded_slopes hE m he hL ν
  have hω := sub_nonneg.mpr (EReal.coe_le_coe_iff.mp (hbounds.1.trans hbounds.2))
  have hbot : NeverBot (boundedSlopeSHKEnergy hE m he) := fun v ↦
    ((EReal.bot_lt_coe _).trans_le (shk_energy_bounds_of_bounded_slopes hE m he hL v).1).ne'
  exact shk_growth_optimal_plan hstep hτ hω h3 hbot hμ hG1
    (shk_plan_variation_of_bounded_slopes m hE he hL) hP hopt

/-- For every supplied optimal transport–growth pair, bounded slopes give
the two clipped-cosine inequalities of Lemma 7.3 and the strict transport cutoff. -/
theorem shk_growth_monge_of_bounded_slopes (hτ : 0 < τ) (h3 : 3 * τ * (L - e) < 1)
    (hstep : IsMMStep (boundedSlopeSHKEnergy hE m he) τ μ ν)
    {T : X → X} {q : X → ℝ≥0}
    (hpair : IsOptimalMongePair μ.toHKMeasure.toFiniteMeasure ν.toHKMeasure.toFiniteMeasure T q) :
    let k := (Real.cos (dist μ ν) - 2 * τ * (L - e))⁻¹
    ∀ᵐ x ∂μ.toHKMeasure.toFiniteMeasure.toMeasure, (q x : ℝ) ≤ k * hopfLaxCos (dist x (T x)) ∧
      k * hopfLaxCos (dist x (T x)) ≤ (1 - 3 * τ * (L - e))⁻¹ ∧
      (0 < q x → dist x (T x) < Real.pi / 2) := by
  obtain ⟨hP, hopt⟩ := hpair.halfConeGraph_optimal
  obtain ⟨_, hκ, hg⟩ := shk_growth_plan_of_bounded_slopes m hE he hL hτ h3 hstep hP hopt
  have hpos := sub_pos.mpr h3
  have hb := hpair.growth_of_halfConeGraph (inv_pos.mpr (hpos.trans_le hκ)).le (hg.mono fun _ h ↦ h.1)
  exact hb.mono fun _ h ↦ ⟨h.1, h.2.1.trans (inv_anti₀ hpos hκ), h.2.2⟩

end EVIPaper.Sec7

namespace EVIPaper

open MeasureTheory PhysicalCone LogEntropyTransport Sec2 Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X]
  (m : Measure X) [SigmaFinite m] {E : ℝ → ℝ} (hE : IsEnergyDensity E)
  {e : ℝ} (he : (e : EReal) ≤ slopeZero E)

namespace Sec7

variable {L : ℝ} (hL : slopeInf E ≤ (L : EReal))

include hL

/-- Bounded endpoint slopes yield the SHK cutoff estimate with the sharper
step-dependent denominator `cos(SHK)-2τ(L-e)`. -/
theorem shk_eq_onestep_of_bounded_slopes {τ : ℝ} {μ ν : SHKMeasure X}
    (hτ : 0 < τ) (h3 : 3 * τ * (L - e) < 1)
    (hstep : IsMMStep (boundedSlopeSHKEnergy hE m he) τ μ ν)
    {f : X → ℝ} {A : ℝ≥0} (hA : LipschitzWith A f) (hf : ∀ x, f x ∈ Icc 0 1) :
    let k := (Real.cos (dist μ ν) - 2 * τ * (L - e))⁻¹
    (∫ x, f x ∂(ν.toProbabilityMeasure : Measure X)) ≤
      k ^ 2 * (∫ x, f x ∂(μ.toProbabilityMeasure : Measure X)) +
        Real.pi / (2 * Real.sqrt 2) * A * Real.sqrt (k ^ 3) * dist μ ν := by
  obtain ⟨P, hP, ho⟩ := exists_sphericalPlan_attaining_hkCostInf μ.toHKMeasure ν.toHKMeasure
  have hopt := hP.1.halfCost_eq_of_optimal ho
  obtain ⟨_, hκ, hg⟩ := shk_growth_plan_of_bounded_slopes m hE he hL hτ h3 hstep hP.1 hopt
  have hpos : 0 < Real.cos (dist μ ν) - 2 * τ * (L - e) :=
    (sub_pos.mpr h3).trans_le hκ
  exact Sec6.shk_eq_onestep_plan hP.1 hopt (inv_pos.mpr hpos).le
    (hg.mono fun _ hz ↦ ⟨hz.1.1, hz.1.2.1⟩) hA hf

/-- Uniform version with `k=(1-3τ(L-e))⁻¹`, suited to iteration over minimizing steps. -/
theorem shk_eq_onestep_uniform_of_bounded_slopes {τ : ℝ} {μ ν : SHKMeasure X}
    (hτ : 0 < τ) (h3 : 3 * τ * (L - e) < 1)
    (hstep : IsMMStep (boundedSlopeSHKEnergy hE m he) τ μ ν)
    {f : X → ℝ} {A : ℝ≥0} (hA : LipschitzWith A f) (hf : ∀ x, f x ∈ Icc 0 1) :
    let k := (1 - 3 * τ * (L - e))⁻¹
    (∫ x, f x ∂(ν.toProbabilityMeasure : Measure X)) ≤
      k ^ 2 * (∫ x, f x ∂(μ.toProbabilityMeasure : Measure X)) +
        Real.pi / (2 * Real.sqrt 2) * A * Real.sqrt (k ^ 3) * dist μ ν := by
  obtain ⟨P, hP, ho⟩ := exists_sphericalPlan_attaining_hkCostInf μ.toHKMeasure ν.toHKMeasure
  have hopt := hP.1.halfCost_eq_of_optimal ho
  obtain ⟨_, _, hg⟩ := shk_growth_plan_of_bounded_slopes m hE he hL hτ h3 hstep hP.1 hopt
  exact Sec6.shk_eq_onestep_plan hP.1 hopt (inv_pos.mpr (sub_pos.mpr h3)).le
    (hg.mono fun _ hz ↦ ⟨hz.2, hz.1.2.1⟩) hA hf

end Sec7

end EVIPaper
