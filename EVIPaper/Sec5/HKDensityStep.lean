module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.DensityBoundBands
public import EVIPaper.Found.E.DensityBoundSplice
public import EVIPaper.Found.R.DensityBoundEnergy
public import EVIPaper.Sec2.EVI

/-! Author: codex. The two one-step bounds of Proposition 5.5 from the no-uphill
property of the optimal plan. The selected pieces may have zero mass at one endpoint. -/

@[expose] public section
namespace EVIPaper.Sec5

open MeasureTheory Filter Set PhysicalCone EVIPaper.Sec2
open scoped ENNReal NNReal Topology

variable {X : Type*} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m] {E : ℝ → ℝ}

private noncomputable abbrev stepEnergy (hE : IsEnergyDensity E) (z : HKMeasure X) : EReal :=
  relaxedEnergy E hE m z (energyNegative_ne_top_of_finite_reference hE m z)

/-- Almost-everywhere bounds on an absolutely continuous density imply measure domination. -/
theorem density_comparison (μ : HKMeasure X) (hac : μ.toFiniteMeasure.toMeasure ≪ m)
    (c : ℝ≥0) :
    ((∀ᵐ x ∂m, (c : ℝ) ≤ measureDensity μ m x) → c • m ≤ μ.toFiniteMeasure.toMeasure) ∧
    ((∀ᵐ x ∂m, measureDensity μ m x ≤ c) → μ.toFiniteMeasure.toMeasure ≤ c • m) := by
  have hμ := measureDensity_decomposition μ m
  rw [Measure.singularPart_eq_zero_of_ac hac, zero_add] at hμ
  have hc : c • m = m.withDensity (fun _ ↦ (c : ℝ≥0∞)) := (withDensity_const _).symm
  constructor <;> intro h <;> rw [hc, hμ] <;> apply withDensity_mono
  · filter_upwards [h] with x hx
    simpa only [← ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hx
  · filter_upwards [h] with x hx
    simpa only [← ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hx

omit [IsFiniteMeasure m] in
/-- Vanishing closed lower level sets below a threshold give an almost-everywhere lower bound. -/
theorem ae_lower_of_level_null {f : X → ℝ} {L : ℝ} (hf : ∀ x, 0 ≤ f x)
    (h : ∀ ξ : ℝ≥0, (ξ : ℝ) < L → m {x | f x ≤ ξ} = 0) : ∀ᵐ x ∂m, L ≤ f x := by
  have allq (q : ℚ) : ∀ᵐ x ∂m, 0 ≤ (q : ℝ) → (q : ℝ) < L → ¬ f x ≤ q := by
    by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) < L
    · exact (measure_eq_zero_iff_ae_notMem.mp (h ⟨q, hq.1⟩ hq.2)).mono fun _ hx _ _ ↦ hx
    · exact ae_of_all _ fun _ ha hb ↦ (hq ⟨ha, hb⟩).elim
  filter_upwards [ae_all_iff.mpr allq] with x hx
  by_contra! hbad
  obtain ⟨q, hxq, hqL⟩ := exists_rat_btwn hbad
  exact hx q ((hf x).trans hxq.le) hqL hxq.le

omit [IsFiniteMeasure m] in
/-- Vanishing closed upper level sets above a threshold give an almost-everywhere upper bound. -/
theorem ae_upper_of_level_null {f : X → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ ξ : ℝ≥0, L < (ξ : ℝ) → m {x | (ξ : ℝ) ≤ f x} = 0) : ∀ᵐ x ∂m, f x ≤ L := by
  have allq (q : ℚ) : ∀ᵐ x ∂m, L < (q : ℝ) → ¬ (q : ℝ) ≤ f x := by
    by_cases hq : L < (q : ℝ)
    · exact (measure_eq_zero_iff_ae_notMem.mp (h ⟨q, hL.trans hq.le⟩ hq)).mono fun _ hx _ ↦ hx
    · exact ae_of_all _ fun _ ha ↦ (hq ha).elim
  filter_upwards [ae_all_iff.mpr allq] with x hx
  by_contra! hbad
  obtain ⟨q, hLq, hqx⟩ := exists_rat_btwn hbad
  exact hx q hLq hqx.le

private theorem sqrt_lt_of_mass_ratio {u v k : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (hk : 0 ≤ k) (hratio : v < k ^ 2 * u) : Real.sqrt (u * v) < k * u := by
  have h := Real.sqrt_lt_sqrt (mul_nonneg hu.le hv) (mul_lt_mul_of_pos_left hratio hu)
  rwa [show u * (k ^ 2 * u) = (k * u) ^ 2 by ring, Real.sqrt_sq (mul_nonneg hk hu.le)] at h

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]

private theorem step_gain_le_energy_change (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ)
    {μ ν η : HKMeasure X} (hstep : IsMMStep (stepEnergy m hE) τ μ ν)
    (hν : stepEnergy m hE ν < ⊤) (hη : stepEnergy m hE η < ⊤) :
    hkDistance μ ν ^ 2 - hkDistance μ η ^ 2 ≤
      (2 * τ) * ((stepEnergy m hE η).toReal - (stepEnergy m hE ν).toReal) := by
  have h : (stepEnergy m hE ν).toReal + hkDistance μ ν ^ 2 / (2 * τ) ≤
      (stepEnergy m hE η).toReal + hkDistance μ η ^ 2 / (2 * τ) := by
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_add, EReal.coe_add, EReal.coe_toReal hν.ne (relaxedEnergy_ne_bot _ hE m ν _),
      EReal.coe_toReal hη.ne (relaxedEnergy_ne_bot _ hE m η _)]
    exact hstep η
  rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < 2 * τ), sub_div]
  linarith only [h]

private theorem lower_density_cut_null (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ)
    {μ ν : HKMeasure X} (hμac : μ.toFiniteMeasure.toMeasure ≪ m)
    (hνac : ν.toFiniteMeasure.toMeasure ≪ m) (hfin : stepEnergy m hE ν < ⊤)
    (hstep : IsMMStep (stepEnergy m hE) τ μ ν)
    {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (hP : AdmissiblePlan μ ν P)
    (hopt : halfConePlanCost P = hkCostInf μ ν) (o : X)
    (hdown : ∀ᵐ z ∂P.toMeasure, 0 < radius z.1 → 0 < radius z.2 →
      measureDensity ν m (baseWithDefault o z.2) ≤ measureDensity ν m (baseWithDefault o z.1))
    {c k ξ : ℝ≥0} {b e : ℝ} (hμc : c • m ≤ μ.toFiniteMeasure.toMeasure)
    (hξ : ξ < k ^ 2 * c) (hb : 0 ≤ b) (hξb : (ξ : ℝ) < b) (he : IsEnergySubgradient E b e)
    (hk : (1 + 2 * τ * e) * (k : ℝ) ^ 2 ≤ (k : ℝ)) :
    m {x | measureDensity ν m x ≤ (ξ : ℝ)} = 0 := by
  by_contra hpos
  obtain ⟨M, S, hS, hm, hratio, hα⟩ :=
    hP.exists_lower_density_cut m hμac hνac o hdown hμc hξ hpos
  obtain ⟨α, β, αR, βR, hsrc, htgt, hcut, _, _, _, _, _, hsplit⟩ := hP.split_halfOptimal hopt hS
  rw [hcut.1] at hm hratio hα
  rw [hcut.2] at hratio
  change 0 < (α.mass : ℝ) at hm
  change (β.mass : ℝ) < (k : ℝ) ^ 2 * α.mass at hratio
  have hroot := sqrt_lt_of_mass_ratio hm β.mass.coe_nonneg k.coe_nonneg hratio
  have hgap : Real.sqrt ((α.mass : ℝ) * β.mass) <
      (2 * (k : ℝ) - (1 + 2 * τ * e) * (k : ℝ) ^ 2) * α.mass :=
    hroot.trans_le (mul_le_mul_of_nonneg_right (by linarith only [hk]) hm.le)
  have hgain := eventually_price_lt_gain_add_source_of_split hsrc htgt hsplit k hgap
  have hcont : Continuous (fun t : ℝ≥0 ↦ (ξ : ℝ) + (1 - (t : ℝ) ^ 2) * (k : ℝ) ^ 2 * M) := by
    fun_prop
  have hsmall := ((hcont.tendsto 1).eventually_lt_const (show _ < b by simpa using hξb)).filter_mono
    (nhdsWithin_le_nhds (s := Iio (1 : ℝ≥0)))
  have : NeBot (𝓝[<] (1 : ℝ≥0)) := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have ht' : ∀ᶠ t : ℝ≥0 in 𝓝[<] 1, t < 1 := self_mem_nhdsWithin
  obtain ⟨t, ht, hg, hsm⟩ := (ht'.and (hgain.and hsmall)).exists
  let s := (1 - t ^ 2) * k ^ 2
  let η : HKMeasure X := ⟨ν.toFiniteMeasure + s • α⟩
  have hs : (s : ℝ) = (1 - (t : ℝ) ^ 2) * (k : ℝ) ^ 2 := by
    simp only [s, NNReal.coe_mul, NNReal.coe_sub (pow_le_one₀ zero_le ht.le), NNReal.coe_one,
      NNReal.coe_pow]
  obtain ⟨hη, hdE⟩ := relaxedEnergy_add_low_density_le (η := η) hE m hνac hfin α M s he
    hb hα (by rw [hs]; exact hsm.le) rfl
  have hcost := step_gain_le_energy_change m hE hτ hstep hfin hη
  apply hg.not_ge
  apply hcost.trans
  calc
    _ ≤ (2 * τ) * (e * (s : ℝ) * α.mass) := mul_le_mul_of_nonneg_left hdE (by positivity)
    _ = _ := by rw [hs]; ring

private theorem upper_density_cut_null (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ)
    {μ ν : HKMeasure X} (hνac : ν.toFiniteMeasure.toMeasure ≪ m)
    (hfin : stepEnergy m hE ν < ⊤) (hstep : IsMMStep (stepEnergy m hE) τ μ ν)
    {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (hP : AdmissiblePlan μ ν P)
    (hopt : halfConePlanCost P = hkCostInf μ ν) (o : X)
    (hdown : ∀ᵐ z ∂P.toMeasure, 0 < radius z.1 → 0 < radius z.2 →
      measureDensity ν m (baseWithDefault o z.2) ≤ measureDensity ν m (baseWithDefault o z.1))
    {c k ξ : ℝ≥0} {a e : ℝ} (hμc : μ.toFiniteMeasure.toMeasure ≤ c • m)
    (hξ : k ^ 2 * c < ξ) (ha : 0 ≤ a) (haξ : a < (ξ : ℝ))
    (he : IsEnergySubgradient E a e) (hkpos : 0 < (k : ℝ)) (hk : (k : ℝ)⁻¹ ≤ 1 + 2 * τ * e) :
    m {x | (ξ : ℝ) ≤ measureDensity ν m x} = 0 := by
  by_contra hpos
  obtain ⟨S, hS, hn, hratio, hβ⟩ := hP.exists_upper_density_cut m hνac o hdown hμc hξ hpos
  obtain ⟨α, β, αR, βR, hsrc, htgt, hcut, _, _, _, _, _, hsplit⟩ := hP.split_halfOptimal hopt hS
  rw [hcut.2] at hn hratio hβ
  rw [hcut.1] at hratio
  change 0 < (β.mass : ℝ) at hn
  change (k : ℝ) ^ 2 * α.mass < β.mass at hratio
  have hr := mul_lt_mul_of_pos_left hratio (sq_pos_of_pos (inv_pos.mpr hkpos))
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hkpos.ne', one_pow, one_mul] at hr
  have hroot := sqrt_lt_of_mass_ratio hn α.mass.coe_nonneg (inv_nonneg.mpr hkpos.le) hr
  rw [mul_comm (β.mass : ℝ)] at hroot
  have hgain := eventually_price_lt_gain_shrink_target_of_split hsrc hsplit
    (hroot.trans_le (mul_le_mul_of_nonneg_right hk hn.le))
  have hcont : Continuous (fun t : ℝ≥0 ↦ (t : ℝ) ^ 2 * (ξ : ℝ)) := by fun_prop
  have hsmall := ((hcont.tendsto 1).eventually_const_lt (show a < _ by simpa using haξ)).filter_mono
    (nhdsWithin_le_nhds (s := Iio (1 : ℝ≥0)))
  have : NeBot (𝓝[<] (1 : ℝ≥0)) := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have ht' : ∀ᶠ t : ℝ≥0 in 𝓝[<] 1, t < 1 := self_mem_nhdsWithin
  obtain ⟨t, ht, hg, hsm⟩ := (ht'.and (hgain.and hsmall)).exists
  let s := 1 - t ^ 2
  let η : HKMeasure X := ⟨βR + t ^ 2 • β⟩
  have ht₂ : t ^ 2 ≤ 1 := pow_le_one₀ zero_le ht.le
  have hs : (s : ℝ) = 1 - (t : ℝ) ^ 2 := by
    simp only [s, NNReal.coe_sub ht₂, NNReal.coe_one, NNReal.coe_pow]
  have hηsum : η.toFiniteMeasure + s • β = ν.toFiniteMeasure := by
    change βR + t ^ 2 • β + (1 - t ^ 2) • β = _
    rw [add_assoc, ← add_smul, add_comm (t ^ 2), tsub_add_cancel_of_le ht₂, one_smul, htgt]
  obtain ⟨hη, hdE⟩ := relaxedEnergy_remove_high_density_le (η := η) hE m hνac hfin β s he ha hβ
    (tsub_le_self) (by rw [hs, sub_sub_cancel]; exact hsm.le) hηsum
  have hcost := step_gain_le_energy_change m hE hτ hstep hfin hη
  have hprice : (stepEnergy m hE η).toReal - (stepEnergy m hE ν).toReal ≤ -(e * s * β.mass) := by
    linarith only [hdE]
  apply hg.not_ge
  apply hcost.trans
  calc
    _ ≤ (2 * τ) * -(e * s * β.mass) := mul_le_mul_of_nonneg_left hprice (by positivity)
    _ = _ := by rw [hs]; ring

/-- The lower one-step density estimate of Proposition 5.5 follows from absolute
continuity, finite energy of the target and no uphill transport on the half-angle optimizer. -/
theorem cp_density_hk_lower_of_noUphill (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ)
    {μ ν : HKMeasure X} (hμac : μ.toFiniteMeasure.toMeasure ≪ m)
    (hνac : ν.toFiniteMeasure.toMeasure ≪ m)
    (hfin : relaxedEnergy E hE m ν (energyNegative_ne_top_of_finite_reference hE m ν) < ⊤)
    (hstep : IsMMStep (fun z ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)) τ μ ν)
    (hdown : ∀ (P : FiniteMeasure (PhysicalCone X × PhysicalCone X)), AdmissiblePlan μ ν P →
      halfConePlanCost P = hkCostInf μ ν → ∀ o : X, ∀ᵐ z ∂P.toMeasure,
        0 < radius z.1 → 0 < radius z.2 →
        measureDensity ν m (baseWithDefault o z.2) ≤ measureDensity ν m (baseWithDefault o z.1))
    {c b e : ℝ} (hc : 0 < c) (hρ : ∀ᵐ x ∂m, c ≤ measureDensity μ m x)
    (hb : 0 < b) (he : IsEnergySubgradient E b e) :
    ∀ᵐ x ∂m, min b (c / (1 + 2 * τ * max e 0) ^ 2) ≤ measureDensity ν m x := by
  apply ae_lower_of_level_null m (measureDensity_nonneg ν m)
  intro ξ hξ
  by_contra hpos
  obtain ⟨o, _⟩ := nonempty_of_measure_ne_zero hpos
  obtain ⟨P, hP, hphys⟩ := exists_sphericalPlan_attaining_hkCostInf μ ν
  have hopt := hP.1.halfCost_eq_of_optimal hphys
  let d := 1 + 2 * τ * max e 0
  have hd : 0 < d := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by positivity) (le_max_right _ _))
  let k : ℝ≥0 := ⟨d⁻¹, (inv_pos.mpr hd).le⟩
  let c₀ : ℝ≥0 := ⟨c, hc.le⟩
  have hξr : (ξ : ℝ) < (k : ℝ) ^ 2 * (c₀ : ℝ) := by
    apply (hξ.trans_le (min_le_right _ _)).trans_eq
    change c / d ^ 2 = d⁻¹ ^ 2 * c
    rw [div_eq_mul_inv, inv_pow, mul_comm]
  have hscale : (1 + 2 * τ * e) * (k : ℝ) ^ 2 ≤ (k : ℝ) := by
    change _ ≤ d⁻¹
    calc
      _ ≤ d * d⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (add_le_add_right
        (mul_le_mul_of_nonneg_left (le_max_left e 0) (by positivity : 0 ≤ 2 * τ)) 1) (sq_nonneg _)
      _ = d⁻¹ := by field_simp
  exact hpos (lower_density_cut_null (k := k) m hE hτ hμac hνac hfin hstep hP.1 hopt o
    (hdown _ hP.1 hopt o) ((density_comparison m μ hμac c₀).1 hρ) (by exact_mod_cast hξr)
    hb.le (hξ.trans_le (min_le_left _ _)) he hscale)

/-- The upper one-step density estimate of Proposition 5.5 at an arbitrary positive
subgradient level where the signed denominator is positive. -/
theorem cp_density_hk_upper_of_noUphill (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ)
    {μ ν : HKMeasure X} (hμac : μ.toFiniteMeasure.toMeasure ≪ m)
    (hνac : ν.toFiniteMeasure.toMeasure ≪ m)
    (hfin : relaxedEnergy E hE m ν (energyNegative_ne_top_of_finite_reference hE m ν) < ⊤)
    (hstep : IsMMStep (fun z ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)) τ μ ν)
    (hdown : ∀ (P : FiniteMeasure (PhysicalCone X × PhysicalCone X)), AdmissiblePlan μ ν P →
      halfConePlanCost P = hkCostInf μ ν → ∀ o : X, ∀ᵐ z ∂P.toMeasure,
        0 < radius z.1 → 0 < radius z.2 →
        measureDensity ν m (baseWithDefault o z.2) ≤ measureDensity ν m (baseWithDefault o z.1))
    {c a e : ℝ} (hc : 0 ≤ c) (hρ : ∀ᵐ x ∂m, measureDensity μ m x ≤ c)
    (ha : 0 < a) (he : IsEnergySubgradient E a e) (hden : 0 < 1 + 2 * τ * e) :
    ∀ᵐ x ∂m, measureDensity ν m x ≤ max a (c / (1 + 2 * τ * min e 0) ^ 2) := by
  apply ae_upper_of_level_null m (ha.le.trans (le_max_left _ _))
  intro ξ hξ
  by_contra hpos
  obtain ⟨o, _⟩ := nonempty_of_measure_ne_zero hpos
  obtain ⟨P, hP, hphys⟩ := exists_sphericalPlan_attaining_hkCostInf μ ν
  have hopt := hP.1.halfCost_eq_of_optimal hphys
  let d := 1 + 2 * τ * min e 0
  have hd : 0 < d := by
    by_cases h : e ≤ 0
    · simpa only [d, min_eq_left h] using hden
    · simp [d, min_eq_right (le_of_not_ge h)]
  let k : ℝ≥0 := ⟨d⁻¹, (inv_pos.mpr hd).le⟩
  let c₀ : ℝ≥0 := ⟨c, hc⟩
  have hξr : (k : ℝ) ^ 2 * (c₀ : ℝ) < (ξ : ℝ) := by
    apply lt_of_eq_of_lt _ ((le_max_right _ _).trans_lt hξ)
    change d⁻¹ ^ 2 * c = c / d ^ 2
    rw [div_eq_mul_inv, inv_pow, mul_comm]
  have hk : (k : ℝ)⁻¹ ≤ 1 + 2 * τ * e := by
    change d⁻¹⁻¹ ≤ _
    rw [inv_inv]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left (min_le_left e 0) (by positivity : 0 ≤ 2 * τ)) 1
  exact hpos (upper_density_cut_null (k := k) m hE hτ hνac hfin hstep hP.1 hopt o
    (hdown _ hP.1 hopt o) ((density_comparison m μ hμac c₀).2 hρ)
    (by exact_mod_cast hξr) ha.le ((le_max_left _ _).trans_lt hξ) he (inv_pos.mpr hd) hk)

end EVIPaper.Sec5
