module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec3.ReactionProfile

/-! Author: codex. The separated SHK energy profile when the density has slope −∞ at zero. -/

@[expose] public section

namespace EVIPaper.Sec3

open Filter Set Topology

private theorem sin_sq_tendsto_pos :
    Tendsto (fun θ : ℝ ↦ Real.sin θ ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using ((Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds).pow 2
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)

private theorem sin_ratio_tendsto_one :
    Tendsto (fun θ : ℝ ↦ Real.sin θ / θ) (𝓝[>] 0) (𝓝 1) :=
  Real.tendsto_sin_div_nhdsNE_zero.mono_left
    (nhdsWithin_mono (0 : ℝ) (fun _ hx ↦ ne_of_gt hx))

/-- Removing mass from the initial block contributes minus the left derivative at its height
to the angular second-order quotient. This term is finite even for infinite slope at zero. -/
theorem fallingBlock_second_order {E : ℝ → ℝ} {h d : ℝ} (hh : 0 < h)
    (hd : HasDerivWithinAt E d (Iio h) h) :
    Tendsto (fun θ ↦ ((E (h * Real.cos θ ^ 2) - E h) / h) / θ ^ 2) (𝓝[>] 0) (𝓝 (-d)) := by
  have ha : HasDerivWithinAt (fun u : ℝ ↦ h * (1 - u)) (-h) (Ioi 0) 0 := by
    simpa using (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).const_mul h
      ).hasDerivWithinAt
  have hd' := hd.comp_of_eq 0 ha
    (fun u (hu : 0 < u) ↦ show h * (1 - u) < h by nlinarith [mul_pos hh hu]) (by simp)
  have hs := ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd').comp sin_sq_tendsto_pos
  have hp := (hs.div_const h).mul (sin_ratio_tendsto_one.pow 2)
  convert hp.congr' _ using 1
  · congr 1
    field_simp
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    have hc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    simp only [Function.comp_apply, slope_def_field, sub_zero, mul_one, hc]
    field_simp [hh.ne', hθ.1.ne', (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne']

/-- A profile with zero right derivative and second-order quotient tending to −∞ violates
every finite semiconvexity bound at this endpoint. -/
theorem not_convexOn_of_singular_second_order {g : ℝ → ℝ} {D : ℝ} (hD : 0 < D)
    (hfirst : Tendsto (fun θ ↦ (g θ - g 0) / θ) (𝓝[>] 0) (𝓝 0))
    (hsecond : Tendsto (fun θ ↦ (g θ - g 0) / θ ^ 2) (𝓝[>] 0) atBot) (lam : ℝ) :
    ¬ ConvexOn ℝ (Icc 0 D) (fun θ ↦ g θ - lam / 2 * θ ^ 2) := by
  intro hconv
  have hg : HasDerivWithinAt g 0 (Ioi 0) 0 := by
    apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).2
    change Tendsto (fun θ : ℝ ↦ slope g 0 θ) _ _
    simpa only [slope_def_field, sub_zero] using hfirst
  have hd : HasDerivWithinAt (fun θ ↦ g θ - lam / 2 * θ ^ 2) 0 (Ioi 0) 0 := by
    simpa [Pi.sub_def] using hg.sub (((hasDerivAt_pow 2 (0 : ℝ)).const_mul
      (lam / 2)).hasDerivWithinAt)
  have hpos : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Ioo 0 D := Ioo_mem_nhdsGT hD
  obtain ⟨θ, hθ, hlt⟩ := (hpos.and (hsecond.eventually (eventually_lt_atBot (lam / 2)))).exists
  have hs := hconv.le_slope_of_hasDerivWithinAt_Ioi
    (show (0 : ℝ) ∈ Icc 0 D from ⟨le_rfl, hD.le⟩) ⟨hθ.1.le, hθ.2.le⟩ hθ.1 hd
  simp only [slope_def_field, sub_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hs
  have hdiff := (le_div_iff₀ hθ.1).mp hs
  exact (not_lt_of_ge (by linarith : lam / 2 * θ ^ 2 ≤ g θ - g 0))
    ((div_lt_iff₀ (sq_pos_of_pos hθ.1)).mp hlt)

/-- If E(c)/√c tends to zero and E(c)/c tends to −∞ at zero, the separated profile has
zero angular right derivative and unbounded negative second-order quotient. -/
theorem reactionEnergyProfile_singular_slopes {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (hflat : Tendsto (fun c ↦ E c / Real.sqrt c) (𝓝[>] 0) (𝓝 0))
    (hsteep : Tendsto (fun c ↦ E c / c) (𝓝[>] 0) atBot) {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    let g := reactionEnergyProfile E h k
    Tendsto (fun θ ↦ (g θ - g 0) / θ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun θ ↦ (g θ - g 0) / θ ^ 2) (𝓝[>] 0) atBot := by
  let d := derivWithin E (Iio h) h
  let A (θ : ℝ) := (E (h * Real.cos θ ^ 2) - E h) / h
  let x (θ : ℝ) := k * Real.sin θ ^ 2
  have ha : Tendsto (fun θ ↦ A θ / θ ^ 2) (𝓝[>] 0) (𝓝 (-d)) :=
    fallingBlock_second_order hh (hE.convexOn.hasDerivWithinAt_leftDeriv_of_mem_interior
      (show h ∈ interior (Ici (0 : ℝ)) by simpa only [interior_Ici, mem_Ioi] using hh))
  have hx : Tendsto x (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [x] using (tendsto_nhdsWithin_iff.mp sin_sq_tendsto_pos).1.const_mul k
    · exact (tendsto_nhdsWithin_iff.mp sin_sq_tendsto_pos).2.mono fun θ hθ ↦ mul_pos hk hθ
  have hdiff (θ : ℝ) : reactionEnergyProfile E h k θ - reactionEnergyProfile E h k 0 =
      A θ + E (x θ) / k := by
    simp [reactionEnergyProfile, A, x, hE.map_zero]
    ring
  have ht : Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlinA := ha.mul ht
  have hlinB := (((hflat.comp hx).mul_const (Real.sqrt k / k)).mul sin_ratio_tendsto_one)
  constructor
  · apply (show Tendsto _ _ (𝓝 (0 : ℝ)) by
      simpa only [mul_zero, zero_mul, add_zero] using hlinA.add hlinB).congr'
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    simp only [Function.comp_apply, hdiff, x, Real.sqrt_mul hk.le, Real.sqrt_sq hs.le]
    field_simp [hθ.1.ne', hs.ne', hk.ne', (Real.sqrt_pos.2 hk).ne']
  · have hquad := (hsteep.comp hx).atBot_mul_pos (by norm_num : 0 < (1 : ℝ) ^ 2)
        (sin_ratio_tendsto_one.pow 2)
    apply tendsto_atBot.2
    intro b
    filter_upwards [ha.eventually (gt_mem_nhds (show -d < -d + 1 by linarith)),
      hquad.eventually (eventually_le_atBot (b - (-d + 1))),
      Ioo_mem_nhdsGT Real.pi_pos] with θ hsmall hlarge hθ
    have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    change A θ / θ ^ 2 < -d + 1 at hsmall
    change E (x θ) / x θ * (Real.sin θ / θ) ^ 2 ≤ b - (-d + 1) at hlarge
    have heq : E (x θ) / x θ * (Real.sin θ / θ) ^ 2 = E (x θ) / k / θ ^ 2 := by
      dsimp only [x]
      field_simp [hθ.1.ne', hs.ne', hk.ne']
    rw [heq] at hlarge
    simpa only [hdiff, add_div] using (by linarith :
      A θ / θ ^ 2 + E (x θ) / k / θ ^ 2 ≤ b)

/-- Positive powers with exponent greater than one are normalized convex densities. -/
theorem isEnergyDensity_rpow {p : ℝ} (hp : 1 < p) :
    Sec2.IsEnergyDensity (fun c : ℝ ↦ c ^ p) :=
  ⟨convexOn_rpow hp.le, Real.zero_rpow (by linarith),
    (Real.continuous_rpow_const (by linarith : 0 ≤ p)).continuousWithinAt⟩

/-- The slopes of c^p at zero and infinity for p > 1. -/
theorem rpow_endpoint_slopes {p : ℝ} (hp : 1 < p) :
    Sec2.slopeZero (fun c : ℝ ↦ c ^ p) = 0 ∧ Sec2.slopeInf (fun c : ℝ ↦ c ^ p) = ⊤ := by
  have h := sub_pos.mpr hp
  constructor
  · have H : Tendsto (fun c : ℝ ↦ c ^ p / c) (𝓝[>] 0) (𝓝 0) := by
      apply (show Tendsto (fun c : ℝ ↦ c ^ (p - 1)) (𝓝[>] 0) (𝓝 0) by
        simpa only [Real.zero_rpow h.ne'] using
          ((Real.continuous_rpow_const h.le).tendsto 0).mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c) using Real.rpow_sub_one hc.ne' p
    simpa using tendsto_nhds_unique (isEnergyDensity_rpow hp).tendsto_quotient_zero
      ((continuous_coe_real_ereal.tendsto _).comp H)
  · apply top_unique
    apply le_of_tendsto (EReal.tendsto_coe_nhds_top_iff.mpr (tendsto_rpow_atTop h))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    rw [Real.rpow_sub_one hc.ne']
    exact Sec2.quotient_le_slopeInf (fun c : ℝ ↦ c ^ p) hc

/-- The positive-power test has initial energy h^(p−1). Any convexity rate along this
profile is at most −2p times that energy. -/
theorem rpow_block_rate {p h k lam : ℝ} (hp : 1 < p) (hh : 0 < h) (hk : 0 < k)
    (hc : ConvexOn ℝ (Icc 0 (Real.pi / 2)) (fun θ ↦
      reactionEnergyProfile (fun c : ℝ ↦ c ^ p) h k θ - lam / 2 * θ ^ 2)) :
    reactionEnergyProfile (fun c : ℝ ↦ c ^ p) h k 0 = h ^ (p - 1) ∧
      lam ≤ -2 * p * h ^ (p - 1) := by
  have hzero := (rpow_endpoint_slopes hp).1
  constructor
  · simp [reactionEnergyProfile, Real.zero_rpow (by linarith : p ≠ 0), Real.rpow_sub_one hh.ne' p]
  · have H := lambda_le_of_profile_second_order (half_pos Real.pi_pos) hc
      (reactionEnergyProfile_second_order (isEnergyDensity_rpow hp)
        (hzero.trans_ne (by simp)) hh hk)
    have hd := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hh.ne')).hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Iio h)
    rw [hzero, hd] at H
    simpa [mul_assoc] using H

/-- The normalized convex density of the Boltzmann entropy, with 0 log 0 = 0. -/
theorem isEnergyDensity_mul_log : Sec2.IsEnergyDensity (fun c ↦ c * Real.log c) :=
  ⟨Real.convexOn_mul_log, by simp, Real.continuous_mul_log.continuousWithinAt⟩

/-- The two small-density limits entering the entropy obstruction. -/
theorem mul_log_zero_slopes :
    Tendsto (fun c ↦ c * Real.log c / Real.sqrt c) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun c ↦ c * Real.log c / c) (𝓝[>] 0) atBot := by
  constructor
  · apply (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)).congr'
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    rw [← Real.sqrt_eq_rpow, eq_div_iff (Real.sqrt_pos.2 hc).ne']
    linear_combination Real.log c * Real.sq_sqrt hc.le
  · apply Real.tendsto_log_nhdsGT_zero.congr'
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    field_simp

/-- Entropy has infinite recession slope, so singular mass has infinite cost. -/
theorem slopeInf_mul_log : Sec2.slopeInf (fun c ↦ c * Real.log c) = ⊤ := by
  apply top_unique
  apply le_of_tendsto (EReal.tendsto_coe_nhds_top_iff.mpr Real.tendsto_log_atTop)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  simpa only [mul_div_cancel_left₀ _ hc.ne'] using
    Sec2.quotient_le_slopeInf (fun c ↦ c * Real.log c) hc

/-- Negative powers are normalized convex densities for 0 < q ≤ 1. -/
theorem isEnergyDensity_neg_rpow {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    Sec2.IsEnergyDensity (fun c : ℝ ↦ -(c ^ q)) :=
  ⟨(Real.concaveOn_rpow hq.le hq₁).neg, by simp [hq.ne'],
    (Real.continuous_rpow_const hq.le).neg.continuousWithinAt⟩

/-- Sublinear negative powers have zero recession slope, including the square-root case. -/
theorem slopeInf_neg_rpow {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    Sec2.slopeInf (fun c : ℝ ↦ -(c ^ q)) = 0 := by
  have H : Tendsto (fun c : ℝ ↦ -(c ^ q) / c) atTop (𝓝 0) := by
    have hp := tendsto_rpow_neg_atTop (sub_pos.mpr hq₁)
    apply (show Tendsto _ _ (𝓝 (0 : ℝ)) by simpa only [neg_zero] using hp.neg).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    simp only [neg_sub, Real.rpow_sub_one hc.ne', neg_div]
  simpa using tendsto_nhds_unique (isEnergyDensity_neg_rpow hq hq₁.le).tendsto_quotient_atTop
    ((continuous_coe_real_ereal.tendsto _).comp H)

/-- For 1/2 < q < 1 the normalized negative power is o(√c) and has slope −∞ at zero. -/
theorem neg_rpow_zero_slopes {q : ℝ} (hq : 1 / 2 < q) (hq₁ : q < 1) :
    Tendsto (fun c : ℝ ↦ -(c ^ q) / Real.sqrt c) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun c : ℝ ↦ -(c ^ q) / c) (𝓝[>] 0) atBot := by
  have hp : 0 < q - 1 / 2 := sub_pos.mpr hq
  constructor
  · have H := ((Real.continuous_rpow_const hp.le).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    apply (show Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) by
      simpa only [Real.zero_rpow hp.ne', neg_zero] using H.neg).congr'
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    simp only [Real.rpow_sub hc, Real.sqrt_eq_rpow, neg_div]
  · apply (tendsto_neg_atTop_atBot.comp (tendsto_rpow_neg_nhdsGT_zero
      (sub_neg.mpr hq₁))).congr'
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    simp only [Function.comp_apply, Real.rpow_sub_one hc.ne', neg_div]

end EVIPaper.Sec3
