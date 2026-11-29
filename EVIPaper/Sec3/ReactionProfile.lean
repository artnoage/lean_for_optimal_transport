module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.Energy

/-! Author: codex. The second-order variation of the separated SHK energy profile. -/

@[expose] public section

namespace EVIPaper.Sec3

open Filter Set Topology

/-- Energy at angle θ for disjoint probability densities of heights h and k. -/
noncomputable def reactionEnergyProfile (E : ℝ → ℝ) (h k θ : ℝ) : ℝ :=
  E (h * Real.cos θ ^ 2) / h + E (k * Real.sin θ ^ 2) / k

/-- Equation (3.19). A finite slope at zero and the left derivative at h determine the
second-order coefficient without differentiability of the density at h. -/
theorem reactionEnergyProfile_second_order {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (hzero : Sec2.slopeZero E ≠ ⊥) {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    Tendsto (fun θ ↦ (reactionEnergyProfile E h k θ - reactionEnergyProfile E h k 0) / θ ^ 2)
      (𝓝[>] 0) (𝓝 ((Sec2.slopeZero E).toReal - derivWithin E (Iio h) h)) := by
  let F (u : ℝ) := E (h * (1 - u)) / h + E (k * u) / k
  have hleft := hE.convexOn.hasDerivWithinAt_leftDeriv_of_mem_interior
    (show h ∈ interior (Ici (0 : ℝ)) by simpa only [interior_Ici, mem_Ioi] using hh)
  have hright : HasDerivWithinAt E (Sec2.slopeZero E).toReal (Ioi 0) 0 := by
    apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).2
    change Tendsto (fun c : ℝ ↦ slope E 0 c) _ _
    simpa only [Function.comp_def, EReal.toReal_coe, slope_def_field, hE.map_zero, sub_zero] using
      (EReal.tendsto_toReal (Sec2.slopeZero_lt_top E).ne hzero).comp hE.tendsto_quotient_zero
  have hA : HasDerivWithinAt (fun u : ℝ ↦ h * (1 - u)) (-h) (Ioi 0) 0 := by
    simpa using (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).const_mul h).hasDerivWithinAt
  have hB : HasDerivWithinAt (fun u : ℝ ↦ k * u) k (Ioi 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul k).hasDerivWithinAt
  have hfall := hleft.comp_of_eq 0 hA
    (fun u (hu : 0 < u) ↦ show h * (1 - u) < h by nlinarith [mul_pos hh hu]) (by simp)
  have hrise := hright.comp_of_eq 0 hB (fun u (hu : 0 < u) ↦ mul_pos hk hu) (by simp)
  have hF : HasDerivWithinAt F ((Sec2.slopeZero E).toReal - derivWithin E (Iio h) h) (Ioi 0) 0 := by
    have d : derivWithin E (Iio h) h * (-h) / h + (Sec2.slopeZero E).toReal * k / k =
        (Sec2.slopeZero E).toReal - derivWithin E (Iio h) h := by field_simp; ring
    rw [← d]
    exact (hfall.div_const h).add (hrise.div_const k)
  have hs : Tendsto (fun θ : ℝ ↦ Real.sin θ ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Real.sin_zero, zero_pow (by decide : 2 ≠ 0)] using
        ((Real.continuous_sin.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).pow 2
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
      exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hr := Real.tendsto_sin_div_nhdsNE_zero.mono_left
    (nhdsWithin_mono (0 : ℝ) (fun _ hx ↦ ne_of_gt hx))
  have hprod := (((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hF).comp hs).mul (hr.pow 2)
  have hident (θ : ℝ) : reactionEnergyProfile E h k θ = F (Real.sin θ ^ 2) := by
    rw [reactionEnergyProfile, show Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 by
      linarith [Real.sin_sq_add_cos_sq θ]]
  apply (show Tendsto _ _ (𝓝 ((Sec2.slopeZero E).toReal - derivWithin E (Iio h) h)) by
    simpa only [one_pow, mul_one] using hprod).congr'
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
  simp only [Function.comp_apply, slope_def_field, sub_zero, hident, Real.sin_zero, zero_pow
    (by decide : 2 ≠ 0)]
  field_simp [ne_of_gt hθ.1, (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne']

/-- A λ-convex profile on an angular interval, with a finite second-order coefficient at
its left endpoint and no linear term, bounds λ by twice that coefficient. -/
theorem lambda_le_of_profile_second_order {g : ℝ → ℝ} {D lam c : ℝ} (hD : 0 < D)
    (hconv : ConvexOn ℝ (Icc 0 D) (fun θ ↦ g θ - lam / 2 * θ ^ 2))
    (hlim : Tendsto (fun θ ↦ (g θ - g 0) / θ ^ 2) (𝓝[>] 0) (𝓝 c)) :
    lam ≤ 2 * c := by
  let G (θ : ℝ) := g θ - lam / 2 * θ ^ 2
  have hG : Tendsto (fun θ ↦ (G θ - G 0) / θ ^ 2) (𝓝[>] 0) (𝓝 (c - lam / 2)) := by
    apply (hlim.sub_const (lam / 2)).congr'
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
    dsimp [G]
    field_simp [hθ.ne']
    ring
  have hd : HasDerivWithinAt G 0 (Ioi 0) 0 := by
    apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).2
    have ht : Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hp := hG.mul ht
    rw [mul_zero] at hp
    apply hp.congr'
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
    simp only [slope_def_field, sub_zero]
    field_simp [hθ.ne']
  have hc : 0 ≤ c - lam / 2 := by
    apply ge_of_tendsto hG
    filter_upwards [Ioo_mem_nhdsGT hD] with θ hθ
    have hsec := hconv.le_slope_of_hasDerivWithinAt_Ioi
      (show (0 : ℝ) ∈ Icc 0 D from ⟨le_rfl, hD.le⟩) ⟨hθ.1.le, hθ.2.le⟩ hθ.1 hd
    change 0 ≤ slope G 0 θ at hsec
    rw [slope_def_field, sub_zero] at hsec
    have hdiff : 0 ≤ G θ - G 0 := by simpa using (le_div_iff₀ hθ.1).mp hsec
    exact div_nonneg hdiff (sq_nonneg θ)
  linarith

end EVIPaper.Sec3
