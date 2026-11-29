module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec3.ReactionObstruction

/-! Author: codex. The two endpoint expansions and the threshold in Remark 3.15. -/

@[expose] public section

namespace EVIPaper.Sec3

open Asymptotics Filter Set Topology

private theorem sinc_weight {f w : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 1)
    (hw : Tendsto w (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun θ ↦ (f (Real.sinc θ) - f 1) / θ ^ 2 * w θ) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto Real.sinc (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_sinc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨C, hC, hbound⟩ := isBigO_iff'.mp (hf.isBigO_sub.comp_tendsto hs)
  apply squeeze_zero_norm' _ (show Tendsto (fun θ ↦ C * |w θ|) _ (𝓝 0) by
    simpa using hw.abs.const_mul C)
  filter_upwards [hbound, self_mem_nhdsWithin] with θ hθ (hpos : 0 < θ)
  have hlow : 1 - θ ^ 2 ≤ Real.sinc θ := by
    rw [Real.sinc_of_ne_zero hpos.ne', le_div_iff₀ hpos]
    nlinarith [Real.sin_gt_sub_cube hpos, pow_pos hpos 3]
  have herr : |Real.sinc θ - 1| ≤ θ ^ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.sinc_le_one θ))]
    linarith
  change ‖f (Real.sinc θ) - f 1‖ ≤ C * ‖Real.sinc θ - 1‖ at hθ
  simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (sq_nonneg θ)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
  exact hθ.trans (mul_le_mul_of_nonneg_left herr hC.le)

/-- Remark 3.15(b), in quotient form. After removing the logarithmic divergence, the
second-order quotient tends to log k − log h − 1. -/
theorem entropy_reaction_expansion {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    let g := reactionEnergyProfile (fun c ↦ c * Real.log c) h k
    Tendsto (fun θ ↦ (g θ - g 0) / θ ^ 2 - 2 * Real.log θ) (𝓝[>] 0)
      (𝓝 (Real.log k - Real.log h - 1)) := by
  have ha := fallingBlock_second_order hh (Real.hasDerivAt_mul_log hh.ne').hasDerivWithinAt
  have hs : Tendsto Real.sinc (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_sinc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hw : Tendsto (fun θ : ℝ ↦ θ ^ 2 * Real.log θ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_two, mul_comm] using
      (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 2))
  have herr := sinc_weight (hasDerivAt_pow 2 (1 : ℝ)) hw
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hs
  have H := ((ha.add ((hs.pow 2).mul_const (Real.log k))).add (herr.const_mul 2)).add
    (((hs.pow 2).mul hlog).const_mul 2)
  apply (show Tendsto _ _ (𝓝 (Real.log k - Real.log h - 1)) by
    convert H using 2
    simp
    ring).congr'
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hlogsin : Real.log (Real.sinc θ) = Real.log (Real.sin θ) - Real.log θ := by
    rw [Real.sinc_of_ne_zero hθ.1.ne', Real.log_div hsin.ne' hθ.1.ne']
  simp only [Function.comp_apply, hlogsin]
  simp only [reactionEnergyProfile, Real.cos_zero, Real.sin_zero, one_pow, mul_one,
    zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_div, add_zero,
    Real.log_mul hk.ne' (pow_ne_zero 2 hsin.ne'), Real.log_pow, Nat.cast_ofNat,
    Real.sinc_of_ne_zero hθ.1.ne']
  field_simp [hθ.1.ne', hk.ne', hh.ne']
  ring

private theorem power_block_term {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (q : ℝ) :
    (a * u ^ 2) ^ q / a = a ^ (q - 1) * u ^ (2 * q) := by
  rw [Real.mul_rpow ha.le (sq_nonneg u), Real.rpow_sub_one ha.ne', Real.rpow_mul hu,
    Real.rpow_two]
  ring

/-- Remark 3.15(c), in quotient form. The leading created-mass term is
−k^(q−1) θ^(2q), and the remaining quadratic coefficient is q h^(q−1). -/
theorem neg_rpow_reaction_expansion {h k q : ℝ} (hh : 0 < h) (hk : 0 < k) (hq : 0 < q) :
    let g := reactionEnergyProfile (fun c : ℝ ↦ -(c ^ q)) h k
    Tendsto (fun θ ↦ (g θ - g 0 + k ^ (q - 1) * θ ^ (2 * q)) / θ ^ 2) (𝓝[>] 0)
      (𝓝 (q * h ^ (q - 1))) := by
  have ha := fallingBlock_second_order hh
    (Real.hasDerivAt_rpow_const (p := q) (Or.inl hh.ne')).neg.hasDerivWithinAt
  have hp : 0 < 2 * q := mul_pos two_pos hq
  have hw : Tendsto (fun θ : ℝ ↦ θ ^ (2 * q)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne'] using
      ((Real.continuous_rpow_const hp.le).tendsto 0).mono_left nhdsWithin_le_nhds
  have herr := sinc_weight (Real.hasDerivAt_rpow_const (p := 2 * q) (Or.inl one_ne_zero)) hw
  apply (show Tendsto _ _ (𝓝 (q * h ^ (q - 1))) by
    simpa only [neg_neg, mul_zero, sub_zero] using ha.sub (herr.const_mul (k ^ (q - 1)))).congr'
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have heq : Real.sinc θ ^ (2 * q) * θ ^ (2 * q) = Real.sin θ ^ (2 * q) := by
    rw [← Real.mul_rpow (by rw [Real.sinc_of_ne_zero hθ.1.ne']; exact div_nonneg hsin.le hθ.1.le)
      hθ.1.le,
      Real.sinc_of_ne_zero hθ.1.ne', div_mul_cancel₀ _ hθ.1.ne']
  simp only [reactionEnergyProfile, Pi.neg_apply, Real.cos_zero, Real.sin_zero, one_pow, mul_one,
    zero_pow (by decide : 2 ≠ 0), mul_zero, Real.zero_rpow hq.ne', neg_zero, zero_div, add_zero,
    Real.one_rpow, neg_div, power_block_term hk hsin.le q]
  rw [← heq]
  field_simp [hh.ne', hθ.1.ne']
  ring

/-- For 0 < q ≤ 1/2 the entire pure-reaction profile is convex, including both endpoints. -/
theorem convexOn_neg_rpow_reaction {h k q : ℝ} (hh : 0 < h) (hk : 0 < k) (hq : 0 < q)
    (hq₁ : q ≤ 1 / 2) :
    ConvexOn ℝ (Icc 0 (Real.pi / 2)) (reactionEnergyProfile (fun c : ℝ ↦ -(c ^ q)) h k) := by
  let S := Icc 0 (Real.pi / 2)
  have hsin {θ : ℝ} (hθ : θ ∈ S) : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (half_le_self Real.pi_pos.le))
  have hcos {θ : ℝ} (hθ : θ ∈ S) : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hθ.1, hθ.2⟩
  have hpow {f : ℝ → ℝ} (hf : ConcaveOn ℝ S f) (hpos : ∀ x ∈ S, 0 ≤ f x) :
      ConcaveOn ℝ S (fun θ ↦ (f θ) ^ (2 * q)) := by
    refine ⟨hf.1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hp : 0 ≤ 2 * q := by positivity
    exact ((Real.concaveOn_rpow hp (by linarith : 2 * q ≤ 1)).2
      (hpos x hx) (hpos y hy) ha hb hab).trans (Real.rpow_le_rpow
        (add_nonneg (mul_nonneg ha (hpos x hx)) (mul_nonneg hb (hpos y hy)))
        (hf.2 hx hy ha hb hab) hp)
  have hc := hpow (strictConcaveOn_cos_Icc.concaveOn.subset
    (Icc_subset_Icc (neg_nonpos.mpr Real.pi_div_two_pos.le) le_rfl) (convex_Icc _ _))
    (fun _ hθ ↦ hcos hθ)
  have hs := hpow (strictConcaveOn_sin_Icc.concaveOn.subset
    (Icc_subset_Icc le_rfl (half_le_self Real.pi_pos.le)) (convex_Icc _ _)) (fun _ hθ ↦ hsin hθ)
  apply ((hc.smul (Real.rpow_nonneg hh.le (q - 1))).add
    (hs.smul (Real.rpow_nonneg hk.le (q - 1)))).neg.congr
  intro θ hθ
  simp only [reactionEnergyProfile, Pi.neg_apply, Pi.add_apply, smul_eq_mul,
    neg_div, power_block_term hh (hcos hθ) q, power_block_term hk (hsin hθ) q]
  ring

end EVIPaper.Sec3
