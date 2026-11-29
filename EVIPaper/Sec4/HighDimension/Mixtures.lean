module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.Energy
public import EVIPaper.Sec4.Reduced
public import EVIPaper.Sec4.ReducedConverse
public import EVIPaper.Sec4.Slopes
public import EVIPaper.Sec4.Mixture
public import EVIPaper.Sec4.ShiftedPowers
public import Mathlib.Tactic
public import EVIPaper.Sec4.CriticalShiftedPowers
public import EVIPaper.Sec4.HighDimension.Duality
public import EVIPaper.Sec4.HighDimension.Shifted

/-! Positive scale mixtures, the interval of sharp shifted powers and dual scaling.
Proofs by antigravity. Canonical integration by codex. -/

@[expose] public section

namespace EVIPaper.Sec4.HighDimension

open Set Filter Topology MeasureTheory EVIPaper.Sec2 EVIPaper.Sec4

/-! ### Helper lemmas for `LMSCondition` -/

theorem LMSCondition_const_mul {d : ℕ} {l w : ℝ} {E : ℝ → ℝ} (hw : 0 ≤ w)
    (hE : LMSCondition d l E) : LMSCondition d (w * l) (fun c => w * E c) := by
  simpa using lmsCondition_finset_weighted ({()} : Finset Unit) (α := fun _ ↦ w)
    (Λ := fun _ ↦ l) (E := fun _ ↦ E) (fun _ _ ↦ hw) (fun _ _ ↦ hE)

theorem LMSCondition_congr_pos {d : ℕ} {l : ℝ} {E₁ E₂ : ℝ → ℝ}
    (h : ∀ c > 0, E₁ c = E₂ c) (hE : LMSCondition d l E₁) : LMSCondition d l E₂ := by
  have hN : ∀ z ∈ positiveQuadrant, Nfun d l E₁ z = Nfun d l E₂ z := by
    intro z hz
    simp only [Nfun]
    rw [h _ (div_pos (pow_pos hz.2 _) (pow_pos hz.1 _))]
  refine ⟨hE.1.congr hN, ?_⟩
  intro γ hγ ρ hρ σ hσ hρσ
  change ((d : ℝ) - 1) * Nfun d l E₂ (σ, γ) ≤ ((d : ℝ) - 1) * Nfun d l E₂ (ρ, γ)
  rw [← hN (σ, γ) ⟨hσ, hγ⟩, ← hN (ρ, γ) ⟨hρ, hγ⟩]
  exact hE.2 γ hγ hρ hσ hρσ

theorem LMSCondition_add_linear {d : ℕ} {l a : ℝ} {E : ℝ → ℝ}
    (hE : LMSCondition d l E) : LMSCondition d (l + 2 * a) (fun c => E c + a * c) := by
  have hN : ∀ z ∈ positiveQuadrant, Nfun d (l + 2 * a) (fun c => E c + a * c) z = Nfun d l E z := by
    intro z hz
    simp only [Nfun]
    have hρ : z.1 ≠ 0 := hz.1.ne'
    have hγ : z.2 ≠ 0 := hz.2.ne'
    have hd : (z.1 / z.2) ^ d * (z.2 ^ (d + 2) / z.1 ^ d) = z.2 ^ 2 := by
      rw [div_pow, pow_add]
      field_simp
    calc
      (z.1 / z.2) ^ d * (E (z.2 ^ (d + 2) / z.1 ^ d) + a * (z.2 ^ (d + 2) / z.1 ^ d)) -
          (l + 2 * a) / 2 * z.2 ^ 2
          = (z.1 / z.2) ^ d * E (z.2 ^ (d + 2) / z.1 ^ d) +
              a * ((z.1 / z.2) ^ d * (z.2 ^ (d + 2) / z.1 ^ d)) - (l + 2 * a) / 2 * z.2 ^ 2 := by ring
      _ = (z.1 / z.2) ^ d * E (z.2 ^ (d + 2) / z.1 ^ d) + a * z.2 ^ 2 -
            (l + 2 * a) / 2 * z.2 ^ 2 := by rw [hd]
      _ = (z.1 / z.2) ^ d * E (z.2 ^ (d + 2) / z.1 ^ d) - l / 2 * z.2 ^ 2 := by ring
  refine ⟨hE.1.congr (fun z hz => (hN z hz).symm), ?_⟩
  intro γ hγ ρ hρ σ hσ hρσ
  change ((d : ℝ) - 1) * Nfun d (l + 2 * a) (fun c => E c + a * c) (σ, γ) ≤
    ((d : ℝ) - 1) * Nfun d (l + 2 * a) (fun c => E c + a * c) (ρ, γ)
  rw [hN (σ, γ) ⟨hσ, hγ⟩, hN (ρ, γ) ⟨hρ, hγ⟩]
  exact hE.2 γ hγ hρ hσ hρσ

/-! ### Part 1: Theorem A.3 — Beta Dilation-Mixture Semigroup & Sharp Interval `[q_d*, 1)` -/

/-- Unnormalized Beta weight `t^(-q₂) * (1 - t)^(q₂ - q₁ - 1)` on `(0, 1)`. -/
noncomputable def betaWeight (q₁ q₂ t : ℝ) : ℝ :=
  t ^ (-q₂) * (1 - t) ^ (q₂ - q₁ - 1)

/-- Normalized Beta probability density on `(0, 1)`. -/
noncomputable def betaPdf (q₁ q₂ t : ℝ) : ℝ :=
  betaWeight q₁ q₂ t / ∫ u in Ioo (0 : ℝ) 1, betaWeight q₁ q₂ u

private lemma integrableOn_Ioo_one_sub_rpow {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun t : ℝ => (1 - t) ^ r) (Ioo (0 : ℝ) 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ r) volume (1 - 1) (1 - 0) :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have h2 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ r) volume 1 0 := by
    simpa only [sub_self, sub_zero] using h1.comp_sub_left (1 : ℝ)
  exact h2.symm

theorem integrableOn_betaWeight {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₁₂ : q₁ < q₂) (hq₂ : q₂ < 1) :
    IntegrableOn (betaWeight q₁ q₂) (Ioo (0 : ℝ) 1) := by
  have hInt1 : IntegrableOn (fun t : ℝ => t ^ (-q₂)) (Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
  have hInt2 : IntegrableOn (fun t : ℝ => (1 - t) ^ (q₂ - q₁ - 1)) (Ioo (0 : ℝ) 1) :=
    integrableOn_Ioo_one_sub_rpow (by linarith)
  have hDom : IntegrableOn
      (fun t : ℝ => (1 / 2 : ℝ) ^ (q₂ - q₁ - 1) * t ^ (-q₂) +
        (1 / 2 : ℝ) ^ (-q₂) * (1 - t) ^ (q₂ - q₁ - 1)) (Ioo (0 : ℝ) 1) :=
    (hInt1.const_mul _).add (hInt2.const_mul _)
  have hMeas : AEStronglyMeasurable (betaWeight q₁ q₂) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have h1t : 1 - t ≠ 0 := sub_ne_zero.2 ht.2.ne'
    exact ((continuousAt_id.rpow_const (Or.inl ht0)).mul
      ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl h1t))).continuousWithinAt
  refine hDom.mono' hMeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 : 0 < t := ht.1
  have h1t : 0 < 1 - t := sub_pos.2 ht.2
  have hbw_nn : 0 ≤ betaWeight q₁ q₂ t :=
    mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg h1t.le _)
  rw [Real.norm_eq_abs, abs_of_nonneg hbw_nn]
  rcases le_total t (1 / 2 : ℝ) with hle | hge
  · have h1 : (1 - t) ^ (q₂ - q₁ - 1) ≤ (1 / 2 : ℝ) ^ (q₂ - q₁ - 1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)
    have h2 : betaWeight q₁ q₂ t ≤ (1 / 2 : ℝ) ^ (q₂ - q₁ - 1) * t ^ (-q₂) := by
      unfold betaWeight
      calc t ^ (-q₂) * (1 - t) ^ (q₂ - q₁ - 1)
          ≤ t ^ (-q₂) * (1 / 2 : ℝ) ^ (q₂ - q₁ - 1) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht0.le _)
        _ = (1 / 2 : ℝ) ^ (q₂ - q₁ - 1) * t ^ (-q₂) := mul_comm _ _
    have h3 : 0 ≤ (1 / 2 : ℝ) ^ (-q₂) * (1 - t) ^ (q₂ - q₁ - 1) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg h1t.le _)
    linarith
  · have h1 : t ^ (-q₂) ≤ (1 / 2 : ℝ) ^ (-q₂) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hge (by linarith)
    have h2 : betaWeight q₁ q₂ t ≤ (1 / 2 : ℝ) ^ (-q₂) * (1 - t) ^ (q₂ - q₁ - 1) := by
      unfold betaWeight
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h1t.le _)
    have h3 : 0 ≤ (1 / 2 : ℝ) ^ (q₂ - q₁ - 1) * t ^ (-q₂) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg ht0.le _)
    linarith

theorem integral_betaWeight_pos {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₁₂ : q₁ < q₂) (hq₂ : q₂ < 1) :
    0 < ∫ u in Ioo (0 : ℝ) 1, betaWeight q₁ q₂ u := by
  have hInt := integrableOn_betaWeight hq₁ hq₁₂ hq₂
  have hsub : Ioo (1 / 4 : ℝ) (3 / 4) ⊆ Ioo (0 : ℝ) 1 :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc_pos : 0 < (3 / 4 : ℝ) ^ (-q₂) * (3 / 4 : ℝ) ^ (q₂ - q₁ - 1) := by positivity
  have hbound : ∀ x ∈ Ioo (1 / 4 : ℝ) (3 / 4),
      (3 / 4 : ℝ) ^ (-q₂) * (3 / 4 : ℝ) ^ (q₂ - q₁ - 1) ≤ betaWeight q₁ q₂ x := by
    intro x hx
    unfold betaWeight
    have h1 : (3 / 4 : ℝ) ^ (-q₂) ≤ x ^ (-q₂) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2.le (by linarith)
    have h2 : (3 / 4 : ℝ) ^ (q₂ - q₁ - 1) ≤ (1 - x) ^ (q₂ - q₁ - 1) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hx.2]) (by linarith [hx.1]) (by linarith)
    exact mul_le_mul h1 h2 (by positivity) (Real.rpow_nonneg (by linarith [hx.1]) _)
  have hge1 : ∫ _x in Ioo (1 / 4 : ℝ) (3 / 4),
        ((3 / 4 : ℝ) ^ (-q₂) * (3 / 4 : ℝ) ^ (q₂ - q₁ - 1)) ≤
      ∫ x in Ioo (1 / 4 : ℝ) (3 / 4), betaWeight q₁ q₂ x := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hInt.mono_set hsub)
      measurableSet_Ioo hbound
  have hge2 : ∫ x in Ioo (1 / 4 : ℝ) (3 / 4), betaWeight q₁ q₂ x ≤
      ∫ x in Ioo (0 : ℝ) 1, betaWeight q₁ q₂ x := by
    refine setIntegral_mono_set hInt ?_ (Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_pos.2 hx.2).le _)
  have hconst : ∫ _x in Ioo (1 / 4 : ℝ) (3 / 4),
        ((3 / 4 : ℝ) ^ (-q₂) * (3 / 4 : ℝ) ^ (q₂ - q₁ - 1)) =
      (1 / 2 : ℝ) * ((3 / 4 : ℝ) ^ (-q₂) * (3 / 4 : ℝ) ^ (q₂ - q₁ - 1)) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]
    norm_num
  linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hc_pos]

theorem integral_betaPdf {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₁₂ : q₁ < q₂) (hq₂ : q₂ < 1) :
    ∫ t in Ioo (0 : ℝ) 1, betaPdf q₁ q₂ t = 1 := by
  have hpos := integral_betaWeight_pos hq₁ hq₁₂ hq₂
  simp only [betaPdf]
  rw [integral_div, div_self hpos.ne']

theorem integrableOn_betaPdf {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₁₂ : q₁ < q₂) (hq₂ : q₂ < 1) :
    IntegrableOn (betaPdf q₁ q₂) (Ioo (0 : ℝ) 1) :=
  (integrableOn_betaWeight hq₁ hq₁₂ hq₂).div_const _

/-- Möbius transformation identity: for `T ~ Beta(1 - q₂, q₂ - q₁)`,
`E[(1 + s T)^(q₁ - 1)] = (1 + s)^(q₂ - 1)` for every `s ≥ 0`. -/
theorem betaPdf_mobius_integral {q₁ q₂ s : ℝ} (hq₁ : 0 < q₁) (hq₁₂ : q₁ < q₂) (hq₂ : q₂ < 1)
    (hs : 0 ≤ s) :
    ∫ t in Ioo (0 : ℝ) 1, betaPdf q₁ q₂ t * (1 + s * t) ^ (q₁ - 1) = (1 + s) ^ (q₂ - 1) := by
  have hZ : 0 < ∫ u in Ioo (0 : ℝ) 1, betaWeight q₁ q₂ u := integral_betaWeight_pos hq₁ hq₁₂ hq₂
  have h1s : 0 < 1 + s := by linarith
  let f : ℝ → ℝ := fun t => (1 + s) * t / (1 + s * t)
  let f' : ℝ → ℝ := fun t => (1 + s) / (1 + s * t) ^ 2
  have hden : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < 1 + s * t := fun t ht => by nlinarith [ht.1]
  have hf_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Ioo 0 1) t := by
    intro t ht
    have hd : (1 + s * t) ≠ 0 := (hden t ht).ne'
    have h1 : HasDerivAt (fun x => (1 + s) * x) (1 + s) t := by
      simpa using (hasDerivAt_id t).const_mul (1 + s)
    have h2 : HasDerivAt (fun x => 1 + s * x) s t := by
      simpa using ((hasDerivAt_id t).const_mul s).const_add 1
    have hq := h1.div h2 hd
    refine hq.hasDerivWithinAt.congr_deriv ?_
    simp only [f']
    field_simp
    ring
  have hf_inj : InjOn f (Ioo 0 1) := by
    intro x hx y hy hxy
    have hdx : 0 < 1 + s * x := hden x hx
    have hdy : 0 < 1 + s * y := hden y hy
    simp only [f] at hxy
    rw [div_eq_div_iff hdx.ne' hdy.ne'] at hxy
    nlinarith
  have hf_img : f '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hd := hden t ht
      refine ⟨div_pos (mul_pos h1s ht.1) hd, (div_lt_one hd).2 ?_⟩
      nlinarith [ht.2]
    · intro hu
      have hD : 0 < 1 + s - s * u := by nlinarith [hu.1, hu.2]
      refine ⟨u / (1 + s - s * u), ⟨div_pos hu.1 hD, (div_lt_one hD).2 (by nlinarith [hu.2])⟩, ?_⟩
      simp only [f]
      have hden' : 1 + s * (u / (1 + s - s * u)) ≠ 0 := by
        have : 0 < 1 + s * (u / (1 + s - s * u)) :=
          add_pos_of_pos_of_nonneg one_pos (mul_nonneg hs (div_nonneg hu.1.le hD.le))
        exact this.ne'
      field_simp [hD.ne', hden', h1s.ne']
      ring
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hf_deriv hf_inj
    (betaWeight q₁ q₂)
  rw [hf_img] at hchg
  have hpoint : EqOn (fun t => |f' t| • betaWeight q₁ q₂ (f t))
      (fun t => (1 + s) ^ (1 - q₂) * (betaWeight q₁ q₂ t * (1 + s * t) ^ (q₁ - 1))) (Ioo 0 1) := by
    intro t ht
    have hd : 0 < 1 + s * t := hden t ht
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.2 ht.2
    have hf'pos : 0 < f' t := div_pos h1s (sq_pos_of_pos hd)
    have h1mf : 1 - f t = (1 - t) / (1 + s * t) := by
      simp only [f]; field_simp; ring
    simp only [smul_eq_mul, abs_of_pos hf'pos, betaWeight, f', h1mf]
    have hft : f t = (1 + s) * t / (1 + s * t) := rfl
    rw [hft, Real.div_rpow (mul_nonneg h1s.le ht0.le) hd.le,
      Real.mul_rpow h1s.le ht0.le, Real.div_rpow h1t.le hd.le]
    have hpow_1s : (1 + s) * (1 + s) ^ (-q₂) = (1 + s) ^ (1 - q₂) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (1 + s)]
      rw [← Real.rpow_add h1s, sub_eq_add_neg]
    have hpow_den : ((1 + s * t) ^ 2 * (1 + s * t) ^ (-q₂) * (1 + s * t) ^ (q₂ - q₁ - 1))⁻¹ =
        (1 + s * t) ^ (q₁ - 1) := by
      rw [← Real.rpow_natCast (1 + s * t) 2, Nat.cast_ofNat,
        ← Real.rpow_add hd, ← Real.rpow_add hd, ← Real.rpow_neg hd.le]
      congr 1; ring
    calc
      (1 + s) / (1 + s * t) ^ 2 *
          ((1 + s) ^ (-q₂) * t ^ (-q₂) / (1 + s * t) ^ (-q₂) *
            ((1 - t) ^ (q₂ - q₁ - 1) / (1 + s * t) ^ (q₂ - q₁ - 1)))
          = ((1 + s) * (1 + s) ^ (-q₂)) *
            (t ^ (-q₂) * (1 - t) ^ (q₂ - q₁ - 1) *
              ((1 + s * t) ^ 2 * (1 + s * t) ^ (-q₂) * (1 + s * t) ^ (q₂ - q₁ - 1))⁻¹) := by
            field_simp
      _ = (1 + s) ^ (1 - q₂) * (t ^ (-q₂) * (1 - t) ^ (q₂ - q₁ - 1) * (1 + s * t) ^ (q₁ - 1)) := by
            rw [hpow_1s, hpow_den]
  rw [setIntegral_congr_fun measurableSet_Ioo hpoint, integral_const_mul] at hchg
  have h1s_pow_pos : 0 < (1 + s) ^ (1 - q₂) := Real.rpow_pos_of_pos h1s _
  have hkey : ∫ t in Ioo (0 : ℝ) 1, betaWeight q₁ q₂ t * (1 + s * t) ^ (q₁ - 1) =
      (1 + s) ^ (q₂ - 1) * ∫ u in Ioo (0 : ℝ) 1, betaWeight q₁ q₂ u := by
    have hinv : ((1 + s) ^ (1 - q₂))⁻¹ = (1 + s) ^ (q₂ - 1) := by
      rw [← Real.rpow_neg h1s.le]; congr 1; ring
    rw [← hinv, hchg]
    field_simp
  simp only [betaPdf, div_mul_eq_mul_div]
  rw [integral_div, hkey, mul_div_cancel_right₀ _ hZ.ne']

/-- **Theorem A.3(a) (Exact Beta dilation-mixture identity for shifted powers).**
For `0 < q₁ < q₂ < 1` and `c ≥ 0`, `E_{q₂}` is an exact positive dilation mixture of `E_{q₁}`
with total mass `q₂ / q₁`. -/
theorem shifted_beta_mixture {q₁ q₂ c : ℝ} (hq₁ : 0 < q₁) (hq₁₂ : q₁ < q₂) (hq₂ : q₂ < 1)
    (hc : 0 ≤ c) :
    ∫ t in Ioo (0 : ℝ) 1,
      (q₂ / q₁ * betaPdf q₁ q₂ t) * dilation (1 / t) (shifted q₁) c = shifted q₂ c := by
  have hq₂_pos : 0 < q₂ := lt_trans hq₁ hq₁₂
  let μ₁ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let μ₂ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) c)
  have hF_int : Integrable (Function.uncurry fun t s : ℝ => betaPdf q₁ q₂ t * (1 + s * t) ^ (q₁ - 1))
      (μ₁.prod μ₂) := by
    have hdom : Integrable (fun p : ℝ × ℝ => betaPdf q₁ q₂ p.1 * (1 : ℝ)) (μ₁.prod μ₂) :=
      MeasureTheory.Integrable.mul_prod (integrableOn_betaPdf hq₁ hq₁₂ hq₂)
        (integrableOn_const (by simp))
    have hprod_eq : μ₁.prod μ₂ = (volume.prod volume).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) c) :=
      Measure.prod_restrict (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) c)
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun t s : ℝ => betaPdf q₁ q₂ t * (1 + s * t) ^ (q₁ - 1)) (μ₁.prod μ₂) := by
      rw [hprod_eq]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioo.prod measurableSet_Ioo)
      intro p hp
      have ht0 : p.1 ≠ 0 := hp.1.1.ne'
      have h1t : 1 - p.1 ≠ 0 := (sub_pos.2 hp.1.2).ne'
      have hpos : 0 < 1 + p.2 * p.1 := by nlinarith [hp.1.1, hp.2.1]
      have hpdf : ContinuousAt (fun q : ℝ × ℝ => betaPdf q₁ q₂ q.1) p :=
        (((continuousAt_fst.rpow_const (Or.inl ht0)).mul
          ((continuousAt_const.sub continuousAt_fst).rpow_const (Or.inl h1t))).div_const _)
      exact (hpdf.mul ((continuousAt_const.add (continuousAt_snd.mul continuousAt_fst)).rpow_const
        (Or.inl hpos.ne'))).continuousWithinAt
    refine hdom.mono' hmeas ?_
    rw [hprod_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    have ht0 : 0 < p.1 := hp.1.1
    have h1t : 0 < 1 - p.1 := sub_pos.2 hp.1.2
    have hs0 : 0 < p.2 := hp.2.1
    have hZ := integral_betaWeight_pos hq₁ hq₁₂ hq₂
    have hpdf_nn : 0 ≤ betaPdf q₁ q₂ p.1 :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg h1t.le _)) hZ.le
    have hge1 : (1 : ℝ) ≤ 1 + p.2 * p.1 := by nlinarith
    have hpow_le : (1 + p.2 * p.1) ^ (q₁ - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith)
    have hpow_nn : 0 ≤ (1 + p.2 * p.1) ^ (q₁ - 1) := Real.rpow_nonneg (by linarith) _
    simp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpdf_nn hpow_nn), mul_one]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow_le hpdf_nn
  have hswap := MeasureTheory.integral_integral_swap hF_int
  -- Evaluate RHS: ∫ s in Ioo 0 c, (1 + s)^(q₂ - 1) = -shifted q₂ c / q₂
  have hRHS_in : ∀ s ∈ Ioo (0 : ℝ) c,
      ∫ t in Ioo (0 : ℝ) 1, betaPdf q₁ q₂ t * (1 + s * t) ^ (q₁ - 1) = (1 + s) ^ (q₂ - 1) :=
    fun s hs => betaPdf_mobius_integral hq₁ hq₁₂ hq₂ hs.1.le
  have hRHS : ∫ s in Ioo (0 : ℝ) c,
        (∫ t in Ioo (0 : ℝ) 1, betaPdf q₁ q₂ t * (1 + s * t) ^ (q₁ - 1)) =
      -shifted q₂ c / q₂ := by
    rw [setIntegral_congr_fun measurableSet_Ioo hRHS_in,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc
      (f := fun s => (1 + s) ^ q₂ / q₂) (f' := fun s => (1 + s) ^ (q₂ - 1))
      (by
        intro s hs
        have hpos : 0 < 1 + s := by linarith [hs.1]
        exact (((continuousAt_const.add continuousAt_id).rpow_const
          (Or.inl hpos.ne')).div_const q₂).continuousWithinAt)
      (by
        intro s hs
        have hpos : 0 < 1 + s := by linarith [hs.1]
        have hd : HasDerivAt (fun x => (1 + x) ^ q₂) (q₂ * (1 + s) ^ (q₂ - 1)) s := by
          simpa using ((hasDerivAt_id s).const_add (1 : ℝ)).rpow_const (Or.inl hpos.ne')
        convert hd.div_const q₂ using 1
        field_simp)
      (by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hc]
        intro s hs
        have hpos : 0 < 1 + s := by linarith [hs.1]
        exact ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl hpos.ne')).continuousWithinAt)
    rw [hFTC]
    simp only [shifted, add_zero, Real.one_rpow]
    ring
  -- Evaluate LHS inner integral for each t ∈ (0, 1)
  have hLHS_in : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∫ s in Ioo (0 : ℝ) c, betaPdf q₁ q₂ t * (1 + s * t) ^ (q₁ - 1) =
        betaPdf q₁ q₂ t * (-dilation (1 / t) (shifted q₁) c / q₁) := by
    intro t ht
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc]
    congr 1
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc
      (f := fun s => (1 + s * t) ^ q₁ / (q₁ * t)) (f' := fun s => (1 + s * t) ^ (q₁ - 1))
      (by
        intro s hs
        have hpos : 0 < 1 + s * t := by nlinarith [hs.1, ht.1]
        exact (((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).rpow_const
          (Or.inl hpos.ne')).div_const (q₁ * t)).continuousWithinAt)
      (by
        intro s hs
        have hpos : 0 < 1 + s * t := by nlinarith [hs.1, ht.1]
        have hd1 : HasDerivAt (fun x => 1 + x * t) t s := by
          simpa using ((hasDerivAt_id s).mul_const t).const_add (1 : ℝ)
        have hd2 := hd1.rpow_const (p := q₁) (Or.inl hpos.ne')
        convert hd2.div_const (q₁ * t) using 1
        have htne : t ≠ 0 := ht.1.ne'
        field_simp)
      (by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hc]
        intro s hs
        have hpos : 0 < 1 + s * t := by nlinarith [hs.1, ht.1]
        exact ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).rpow_const
          (Or.inl hpos.ne')).continuousWithinAt)
    rw [hFTC]
    have hct : c / (1 / t) = c * t := by field_simp [ht.1.ne']
    simp only [dilation, shifted, hct, zero_mul, add_zero, Real.one_rpow]
    have htne : t ≠ 0 := ht.1.ne'
    field_simp
    ring
  have hLHS : ∫ t in Ioo (0 : ℝ) 1,
        (∫ s in Ioo (0 : ℝ) c, betaPdf q₁ q₂ t * (1 + s * t) ^ (q₁ - 1)) =
      ∫ t in Ioo (0 : ℝ) 1, betaPdf q₁ q₂ t * (-dilation (1 / t) (shifted q₁) c / q₁) :=
    setIntegral_congr_fun measurableSet_Ioo hLHS_in
  have hcomb : ∫ t in Ioo (0 : ℝ) 1,
      betaPdf q₁ q₂ t * (-dilation (1 / t) (shifted q₁) c / q₁) = -shifted q₂ c / q₂ := by
    rw [← hLHS, hswap, hRHS]
  have hscaled := congrArg (fun x => (-q₂) * x) hcomb
  rw [← integral_const_mul] at hscaled
  have hrew : (fun t => (-q₂) * (betaPdf q₁ q₂ t * (-dilation (1 / t) (shifted q₁) c / q₁))) =
      (fun t => (q₂ / q₁ * betaPdf q₁ q₂ t) * dilation (1 / t) (shifted q₁) c) := by
    ext t; ring
  rw [hrew] at hscaled
  calc
    ∫ t in Ioo (0 : ℝ) 1, (q₂ / q₁ * betaPdf q₁ q₂ t) * dilation (1 / t) (shifted q₁) c
        = (-q₂) * (-shifted q₂ c / q₂) := hscaled
    _ = shifted q₂ c := by field_simp

private lemma shifted_abs_le {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    |shifted q x| ≤ q * x := by
  have h1 : (1 : ℝ) ≤ (1 + x) ^ q := Real.one_le_rpow (by linarith) hq0.le
  have h2 : (1 + x) ^ q ≤ 1 + q * x := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted hq0.le (by linarith : 0 ≤ 1 - q)
      (by linarith : 0 ≤ 1 + x) zero_le_one (by ring : q + (1 - q) = 1)
    simp only [Real.one_rpow, mul_one] at hgm
    linarith
  simp only [shifted]
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- **Theorem A.3(b) (Exact monotonicity of `Λ_max(d, q) / q` in every `d ≥ 1`).**
For every `d ≥ 1`, `0 < q₁ < q₂ < 1`, and `lam : ℝ`, if `E_{q₁}` satisfies `LMSCondition d lam`,
then `E_{q₂}` satisfies `LMSCondition d ((q₂ / q₁) * lam)`. -/
theorem shifted_lms_mono_q {d : ℕ} (hd : 1 ≤ d) {q₁ q₂ lam : ℝ}
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ < q₂) (hq₂ : q₂ < 1)
    (hcrit : LMSCondition d lam (shifted q₁)) :
    LMSCondition d ((q₂ / q₁) * lam) (shifted q₂) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let w : ℝ → ℝ := fun t => q₂ / q₁ * betaPdf q₁ q₂ t
  have hq₂_pos : 0 < q₂ := lt_trans hq₁ hq₁₂
  have hw_int : Integrable w μ := (integrableOn_betaPdf hq₁ hq₁₂ hq₂).const_mul (q₂ / q₁)
  have hw_mean : ∫ t, w t ∂μ = q₂ / q₁ := by
    simp only [w, μ]
    rw [integral_const_mul, integral_betaPdf hq₁ hq₁₂ hq₂, mul_one]
  have hl_int : Integrable (fun t => w t * lam) μ := hw_int.mul_const lam
  have hl_mean : ∫ t, w t * lam ∂μ = (q₂ / q₁) * lam := by
    rw [integral_mul_const, hw_mean]
  have hw_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ w t := by
    intro t ht
    have hZ := integral_betaWeight_pos hq₁ hq₁₂ hq₂
    exact mul_nonneg (div_nonneg hq₂_pos.le hq₁.le)
      (div_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
        (Real.rpow_nonneg (sub_pos.2 ht.2).le _)) hZ.le)
  have hE_int : ∀ c > 0, Integrable (fun t => w t * dilation (1 / t) (shifted q₁) c) μ := by
    intro c hc
    have hmeas : AEStronglyMeasurable (fun t => w t * dilation (1 / t) (shifted q₁) c) μ := by
      refine hw_int.aestronglyMeasurable.mul ?_
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      intro t ht
      have hpos : 0 < 1 + c / (1 / t) := by
        have : c / (1 / t) = c * t := by field_simp [ht.1.ne']
        nlinarith [ht.1]
      have hdiv_cont : ContinuousAt (fun x : ℝ => c / (1 / x)) t :=
        continuousAt_const.div (continuousAt_const.div continuousAt_id ht.1.ne')
          (div_pos one_pos ht.1).ne'
      show ContinuousWithinAt (fun x => (1 / x) * (1 - (1 + c / (1 / x)) ^ q₁)) (Ioo 0 1) t
      exact ((continuousAt_const.div continuousAt_id ht.1.ne').mul
        (continuousAt_const.sub ((continuousAt_const.add hdiv_cont).rpow_const
          (Or.inl hpos.ne')))).continuousWithinAt
    refine (hw_int.mul_const (q₁ * c)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hwt := hw_nn t ht
    have hdil : |dilation (1 / t) (shifted q₁) c| ≤ q₁ * c := by
      have hct : c / (1 / t) = c * t := by field_simp [ht.1.ne']
      simp only [dilation, hct]
      rw [abs_mul, abs_of_pos (div_pos one_pos ht.1)]
      have hle := shifted_abs_le hq₁ (lt_trans hq₁₂ hq₂) (mul_nonneg hc.le ht.1.le)
      calc
        1 / t * |shifted q₁ (c * t)| ≤ 1 / t * (q₁ * (c * t)) :=
          mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_one ht.1.le)
        _ = q₁ * c := by field_simp [ht.1.ne']
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwt]
    exact mul_le_mul_of_nonneg_left hdil hwt
  have hcrit_ae : ∀ᵐ t ∂μ, LMSCondition d (w t * lam) (fun c => w t * dilation (1 / t) (shifted q₁) c) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact LMSCondition_const_mul (hw_nn t ht) (hcrit.dilation hd (div_pos one_pos ht.1))
  have hmix := EVIPaper.Sec4.criterion_mixture hl_int hE_int hcrit_ae
  rw [hl_mean] at hmix
  exact LMSCondition_congr_pos (fun c hc => shifted_beta_mixture hq₁ hq₁₂ hq₂ hc.le) hmix

/-- **Theorem A.3(c) (Infinite-mass dilation-mixture identity for shifted Boltzmann entropy).**
For every `0 < q < 1` and `c ≥ 0`:
`E_ent(c) = ∫ t in (0, 1), ((1 - t)^(-q) / (q * t)) * dilation (1/t) (E_q + q·id) c dt`. -/
theorem shiftedEntropy_mixture {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 ≤ c) :
    ∫ t in Ioo (0 : ℝ) 1,
      ((1 - t) ^ (-q) / (q * t)) * dilation (1 / t) (fun x => shifted q x + q * x) c =
      shiftedEntropy c := by
  -- Step 1: Elementary FTC for inner t-integral
  have hInnerT : ∀ s : ℝ, 0 ≤ s →
      ∫ t in Ioo (0 : ℝ) 1, (1 - q) * (1 - t) ^ (-q) * (1 + s * t) ^ (q - 2) = (1 + s)⁻¹ := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    let G : ℝ → ℝ := fun t => -(1 + s)⁻¹ * ((1 - t) / (1 + s * t)) ^ (1 - q)
    have hcont : ContinuousOn G (Icc 0 1) := by
      intro t ht
      have hden : 0 < 1 + s * t := by nlinarith [ht.1]
      have hrat : ContinuousAt (fun x => (1 - x) / (1 + s * x)) t :=
        (continuousAt_const.sub continuousAt_id).div
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hden.ne'
      exact ((hrat.rpow_const (Or.inr (by linarith : 0 ≤ 1 - q))).const_mul (-(1 + s)⁻¹)).continuousWithinAt
    have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt G ((1 - q) * (1 - t) ^ (-q) * (1 + s * t) ^ (q - 2)) t := by
      intro t ht
      have hden : 0 < 1 + s * t := by nlinarith [ht.1]
      have h1t : 0 < 1 - t := sub_pos.2 ht.2
      have hrat_pos : 0 < (1 - t) / (1 + s * t) := div_pos h1t hden
      have hd_rat : HasDerivAt (fun x => (1 - x) / (1 + s * x)) (-(1 + s) / (1 + s * t) ^ 2) t := by
        have h1 : HasDerivAt (fun x => (1 : ℝ) - x) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        have h2 : HasDerivAt (fun x => 1 + s * x) s t := by
          simpa using ((hasDerivAt_id t).const_mul s).const_add (1 : ℝ)
        convert h1.div h2 hden.ne' using 1
        field_simp; ring
      have hd_pow := hd_rat.rpow_const (p := 1 - q) (Or.inl hrat_pos.ne')
      convert hd_pow.const_mul (-(1 + s)⁻¹) using 1
      have hexp : (1 - q) - 1 = -q := by ring
      rw [hexp, Real.div_rpow h1t.le hden.le]
      have hpow_den : ((1 + s * t) ^ (-q) * (1 + s * t) ^ 2)⁻¹ = (1 + s * t) ^ (q - 2) := by
        rw [← Real.rpow_natCast (1 + s * t) 2, Nat.cast_ofNat,
          ← Real.rpow_add hden, ← Real.rpow_neg hden.le]
        congr 1; ring
      symm
      calc
        -(1 + s)⁻¹ * (-(1 + s) / (1 + s * t) ^ 2 * (1 - q) * ((1 - t) ^ (-q) / (1 + s * t) ^ (-q)))
            = (1 - q) * (1 - t) ^ (-q) * ((1 + s * t) ^ (-q) * (1 + s * t) ^ 2)⁻¹ := by
              field_simp [h1s.ne', hden.ne']
        _ = (1 - q) * (1 - t) ^ (-q) * (1 + s * t) ^ (q - 2) := by rw [hpow_den]
    have hint : IntervalIntegrable (fun t => (1 - q) * (1 - t) ^ (-q) * (1 + s * t) ^ (q - 2))
        volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      have hdom : IntegrableOn (fun t : ℝ => (1 - q) * (1 - t) ^ (-q)) (Ioo 0 1) :=
        (integrableOn_Ioo_one_sub_rpow (by linarith)).const_mul (1 - q)
      have hmeas : AEStronglyMeasurable
          (fun t => (1 - q) * (1 - t) ^ (-q) * (1 + s * t) ^ (q - 2))
          (volume.restrict (Ioo (0 : ℝ) 1)) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        intro t ht
        have hden : 0 < 1 + s * t := by nlinarith [ht.1]
        have h1t : 0 < 1 - t := sub_pos.2 ht.2
        exact ((((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl h1t.ne')).const_mul (1 - q)).mul
          ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow_const
            (Or.inl hden.ne'))).continuousWithinAt
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h1t : 0 < 1 - t := sub_pos.2 ht.2
      have hge1 : (1 : ℝ) ≤ 1 + s * t := by nlinarith [ht.1]
      have hpow_le : (1 + s * t) ^ (q - 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith)
      have hnn : 0 ≤ (1 - q) * (1 - t) ^ (-q) * (1 + s * t) ^ (q - 2) :=
        mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg h1t.le _))
          (Real.rpow_nonneg (by linarith) _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc (1 - q) * (1 - t) ^ (-q) * (1 + s * t) ^ (q - 2)
          ≤ (1 - q) * (1 - t) ^ (-q) * 1 :=
            mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (by linarith) (Real.rpow_nonneg h1t.le _))
        _ = (1 - q) * (1 - t) ^ (-q) := mul_one _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
    simp only [G, sub_self, zero_div, Real.zero_rpow (by linarith : (1 - q) ≠ 0), mul_zero,
      sub_zero, add_zero, div_one, Real.one_rpow, mul_one, zero_sub, neg_neg]
  -- Step 2: Fubini on (Ioo 0 1) × (Ioo 0 c)
  let μ₁ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let μ₂ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) c)
  let F : ℝ → ℝ → ℝ := fun t s => (c - s) * ((1 - q) * (1 - t) ^ (-q) * (1 + s * t) ^ (q - 2))
  have hprod_eq : μ₁.prod μ₂ = (volume.prod volume).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) c) :=
    Measure.prod_restrict (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) c)
  have hF_int : Integrable (Function.uncurry F) (μ₁.prod μ₂) := by
    have hdom : Integrable (fun p : ℝ × ℝ => ((1 - q) * (1 - p.1) ^ (-q)) * c) (μ₁.prod μ₂) :=
      MeasureTheory.Integrable.mul_prod
        ((integrableOn_Ioo_one_sub_rpow (by linarith)).const_mul (1 - q))
        (integrableOn_const (by simp))
    have hmeas : AEStronglyMeasurable (Function.uncurry F) (μ₁.prod μ₂) := by
      rw [hprod_eq]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioo.prod measurableSet_Ioo)
      intro p hp
      have h1t : 0 < 1 - p.1 := sub_pos.2 hp.1.2
      have hden : 0 < 1 + p.2 * p.1 := by nlinarith [hp.1.1, hp.2.1]
      exact ((continuousAt_const.sub continuousAt_snd).mul
        ((((continuousAt_const.sub continuousAt_fst).rpow_const (Or.inl h1t.ne')).const_mul (1 - q)).mul
          ((continuousAt_const.add (continuousAt_snd.mul continuousAt_fst)).rpow_const
            (Or.inl hden.ne')))).continuousWithinAt
    refine hdom.mono' hmeas ?_
    rw [hprod_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    have h1t : 0 < 1 - p.1 := sub_pos.2 hp.1.2
    have hcs : 0 ≤ c - p.2 := sub_nonneg.2 hp.2.2.le
    have hcs_le : c - p.2 ≤ c := by linarith [hp.2.1]
    have hge1 : (1 : ℝ) ≤ 1 + p.2 * p.1 := by nlinarith [hp.1.1, hp.2.1]
    have hpow_le : (1 + p.2 * p.1) ^ (q - 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith)
    have hnn : 0 ≤ F p.1 p.2 :=
      mul_nonneg hcs (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg h1t.le _))
        (Real.rpow_nonneg (by linarith) _))
    simp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc
      (c - p.2) * ((1 - q) * (1 - p.1) ^ (-q) * (1 + p.2 * p.1) ^ (q - 2))
          ≤ c * ((1 - q) * (1 - p.1) ^ (-q) * 1) := by
            have hstep : (1 - q) * (1 - p.1) ^ (-q) * (1 + p.2 * p.1) ^ (q - 2) ≤
                (1 - q) * (1 - p.1) ^ (-q) * 1 :=
              mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (by linarith) (Real.rpow_nonneg h1t.le _))
            exact mul_le_mul hcs_le hstep
              (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg h1t.le _))
                (Real.rpow_nonneg (by linarith) _)) hc
      _ = (1 - q) * (1 - p.1) ^ (-q) * c := by ring
  have hswap := MeasureTheory.integral_integral_swap hF_int
  -- RHS: ∫ s in Ioo 0 c, (c - s) * (1 + s)⁻¹ = shiftedEntropy c
  have hRHS_in : ∀ s ∈ Ioo (0 : ℝ) c,
      ∫ t in Ioo (0 : ℝ) 1, F t s = (c - s) * (1 + s)⁻¹ := by
    intro s hs
    simp only [F]
    rw [integral_const_mul, hInnerT s hs.1.le]
  have hRHS : ∫ s in Ioo (0 : ℝ) c, (∫ t in Ioo (0 : ℝ) 1, F t s) = shiftedEntropy c := by
    rw [setIntegral_congr_fun measurableSet_Ioo hRHS_in,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc
      (f := fun s => (1 + c) * Real.log (1 + s) - s) (f' := fun s => (c - s) * (1 + s)⁻¹)
      (by
        intro s hs
        have hpos : 0 < 1 + s := by linarith [hs.1]
        exact ((((continuousAt_const.add continuousAt_id).log hpos.ne').const_mul (1 + c)).sub
          continuousAt_id).continuousWithinAt)
      (by
        intro s hs
        have hpos : 0 < 1 + s := by linarith [hs.1]
        have hd : HasDerivAt (fun x => (1 + c) * Real.log (1 + x) - x)
            ((1 + c) * (1 / (1 + s)) - 1) s := by
          have h1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + s)) s := by
            simpa [one_div] using ((hasDerivAt_id s).const_add (1 : ℝ)).log hpos.ne'
          exact (h1.const_mul (1 + c)).sub (hasDerivAt_id s)
        convert hd using 1
        field_simp [hpos.ne']
        ring)
      (by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hc]
        intro s hs
        have hpos : 0 < 1 + s := by linarith [hs.1]
        exact ((continuousAt_const.sub continuousAt_id).mul
          ((continuousAt_const.add continuousAt_id).inv₀ hpos.ne')).continuousWithinAt)
    rw [hFTC]
    simp only [shiftedEntropy, add_zero, Real.log_one, mul_zero, sub_zero]
  -- LHS inner integral in s for each t ∈ (0, 1)
  have hLHS_in : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∫ s in Ioo (0 : ℝ) c, F t s =
        ((1 - t) ^ (-q) / (q * t)) * dilation (1 / t) (fun x => shifted q x + q * x) c := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hrew : (fun s => F t s) =
        fun s => (1 - t) ^ (-q) * ((c - s) * (1 - q) * (1 + s * t) ^ (q - 2)) := by
      ext s; simp only [F]; ring
    rw [hrew, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hc]
    let H : ℝ → ℝ := fun s =>
      -((c - s) * (1 + s * t) ^ (q - 1) / t) - (1 + s * t) ^ q / (q * t ^ 2)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc
      (f := H) (f' := fun s => (c - s) * (1 - q) * (1 + s * t) ^ (q - 2))
      (by
        intro s hs
        have hpos : 0 < 1 + s * t := by nlinarith [hs.1]
        exact ((((continuousAt_const.sub continuousAt_id).mul
          ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).rpow_const
            (Or.inl hpos.ne'))).div_const t).neg.sub
          (((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).rpow_const
            (Or.inl hpos.ne')).div_const (q * t ^ 2))).continuousWithinAt)
      (by
        intro s hs
        have hpos : 0 < 1 + s * t := by nlinarith [hs.1]
        have hd_lin : HasDerivAt (fun x => 1 + x * t) t s := by
          simpa using ((hasDerivAt_id s).mul_const t).const_add (1 : ℝ)
        have hd_p1 := hd_lin.rpow_const (p := q - 1) (Or.inl hpos.ne')
        have hd_p2 := hd_lin.rpow_const (p := q) (Or.inl hpos.ne')
        have hd_cs : HasDerivAt (fun x => c - x) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub c
        have hd_H := ((hd_cs.mul hd_p1).div_const t).neg.sub (hd_p2.div_const (q * t ^ 2))
        convert hd_H using 1
        have hexp : q - 1 - 1 = q - 2 := by ring
        rw [hexp]
        field_simp [hq0.ne', ht0.ne']
        ring)
      (by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hc]
        intro s hs
        have hpos : 0 < 1 + s * t := by nlinarith [hs.1]
        exact (((continuousAt_const.sub continuousAt_id).mul continuousAt_const).mul
          ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).rpow_const
            (Or.inl hpos.ne'))).continuousWithinAt)
    rw [hFTC]
    have hct : c / (1 / t) = c * t := by field_simp [ht0.ne']
    simp only [H, dilation, shifted, hct, sub_self, zero_mul, zero_div, neg_zero, zero_sub,
      add_zero, Real.one_rpow]
    field_simp [hq0.ne', ht0.ne']
    ring
  rw [← setIntegral_congr_fun measurableSet_Ioo hLHS_in, hswap, hRHS]

/-- **Theorem A.3(d) (Conceptual mixture proof: `E_q ∈ LMS_{-2q} ⇒ E_ent ∈ LMS_0`).**
In EVERY dimension `d ≥ 1` and for EVERY `q ∈ (0, 1)`, if `E_q` attains the sharp constant `-2q`,
then the shifted Boltzmann entropy `E_ent(c) = (1 + c) log(1 + c) - c` satisfies `LMS_0`. -/
theorem shifted_sharp_implies_shiftedEntropy {d : ℕ} (hd : 1 ≤ d) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hcrit : LMSCondition d (-2 * q) (shifted q)) :
    LMSCondition d 0 shiftedEntropy := by
  have htilde : LMSCondition d 0 (fun x => shifted q x + q * x) := by
    simpa [show (-2 * q) + 2 * q = 0 by ring] using LMSCondition_add_linear (a := q) hcrit
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let w : ℝ → ℝ := fun t => (1 - t) ^ (-q) / (q * t)
  have hw_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ w t := fun t ht =>
    div_nonneg (Real.rpow_nonneg (sub_pos.2 ht.2).le _) (mul_nonneg hq0.le ht.1.le)
  have hE_int : ∀ c > 0,
      Integrable (fun t => w t * dilation (1 / t) (fun x => shifted q x + q * x) c) μ := by
    intro c hc
    have hmeas : AEStronglyMeasurable
        (fun t => w t * dilation (1 / t) (fun x => shifted q x + q * x) c) μ := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      intro t ht
      have h1t : 0 < 1 - t := sub_pos.2 ht.2
      have hpos : 0 < 1 + c / (1 / t) := by
        have : c / (1 / t) = c * t := by field_simp [ht.1.ne']
        nlinarith [ht.1]
      have hdiv_cont : ContinuousAt (fun x : ℝ => c / (1 / x)) t :=
        continuousAt_const.div (continuousAt_const.div continuousAt_id ht.1.ne')
          (div_pos one_pos ht.1).ne'
      show ContinuousWithinAt (fun x => ((1 - x) ^ (-q) / (q * x)) *
        ((1 / x) * (1 - (1 + c / (1 / x)) ^ q + q * (c / (1 / x))))) (Ioo 0 1) t
      exact ((((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl h1t.ne')).div
        (continuousAt_const.mul continuousAt_id) (mul_pos hq0 ht.1).ne').mul
        ((continuousAt_const.div continuousAt_id ht.1.ne').mul
          ((continuousAt_const.sub ((continuousAt_const.add hdiv_cont).rpow_const
            (Or.inl hpos.ne'))).add (continuousAt_const.mul hdiv_cont)))).continuousWithinAt
    have hquad : ∀ x : ℝ, 0 ≤ x → 0 ≤ shifted q x + q * x ∧ shifted q x + q * x ≤ q * x ^ 2 := by
      intro x hx
      constructor
      · have hgm := Real.geom_mean_le_arith_mean2_weighted hq0.le (by linarith : 0 ≤ 1 - q)
          (by linarith : 0 ≤ 1 + x) zero_le_one (by ring : q + (1 - q) = 1)
        simp only [shifted, Real.one_rpow, mul_one] at hgm ⊢
        linarith
      · have hpos : 0 < 1 + x := by linarith
        have hgm2 := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - q) hq0.le
          hpos.le zero_le_one (by ring : (1 - q) + q = 1)
        have h1mq_le : (1 + x) ^ (1 - q) ≤ 1 + (1 - q) * x := by
          simp only [Real.one_rpow, mul_one] at hgm2
          linarith
        have hden_pos : 0 < 1 + (1 - q) * x := by nlinarith
        have hprod : (1 + x) ^ q * (1 + x) ^ (1 - q) = 1 + x := by
          rw [← Real.rpow_add hpos]; simp
        have hlow : (1 + x) / (1 + (1 - q) * x) ≤ (1 + x) ^ q := by
          rw [div_le_iff₀ hden_pos]
          calc
            1 + x = (1 + x) ^ q * (1 + x) ^ (1 - q) := hprod.symm
            _ ≤ (1 + x) ^ q * (1 + (1 - q) * x) :=
              mul_le_mul_of_nonneg_left h1mq_le (Real.rpow_nonneg hpos.le _)
        have halg : 1 + q * x - (1 + x) / (1 + (1 - q) * x) ≤ q * x ^ 2 := by
          have hmul : (1 + q * x - q * x ^ 2) * (1 + (1 - q) * x) ≤ 1 + x := by
            have hdiff : (1 + x) - (1 + q * x - q * x ^ 2) * (1 + (1 - q) * x) =
                q * x ^ 2 * (q + (1 - q) * x) := by ring
            have hnn : 0 ≤ q * x ^ 2 * (q + (1 - q) * x) := by positivity
            linarith
          have hdiv : 1 + q * x - q * x ^ 2 ≤ (1 + x) / (1 + (1 - q) * x) :=
            (le_div_iff₀ hden_pos).2 hmul
          linarith
        simp only [shifted]
        linarith
    have hdom : Integrable (fun t : ℝ => c ^ 2 * (1 - t) ^ (-q)) μ :=
      (integrableOn_Ioo_one_sub_rpow (by linarith)).const_mul (c ^ 2)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have hct : c / (1 / t) = c * t := by field_simp [ht0.ne']
    have hqb := hquad (c * t) (mul_nonneg hc.le ht0.le)
    have hnn : 0 ≤ w t * dilation (1 / t) (fun x => shifted q x + q * x) c := by
      simp only [dilation, hct]
      exact mul_nonneg (hw_nn t ht) (mul_nonneg (div_nonneg zero_le_one ht0.le) hqb.1)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    simp only [w, dilation, hct]
    calc
      (1 - t) ^ (-q) / (q * t) * (1 / t * (shifted q (c * t) + q * (c * t)))
          ≤ (1 - t) ^ (-q) / (q * t) * (1 / t * (q * (c * t) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hqb.2 (div_nonneg zero_le_one ht0.le)) (hw_nn t ht)
      _ = c ^ 2 * (1 - t) ^ (-q) := by field_simp [hq0.ne', ht0.ne']
  have hcrit_ae : ∀ᵐ t ∂μ,
      LMSCondition d (0 : ℝ) (fun c => w t * dilation (1 / t) (fun x => shifted q x + q * x) c) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa [mul_zero] using LMSCondition_const_mul (hw_nn t ht) (htilde.dilation hd (div_pos one_pos ht.1))
  have hmix := EVIPaper.Sec4.criterion_mixture (l := fun _ => (0 : ℝ))
    (integrable_zero ℝ ℝ μ) hE_int hcrit_ae
  have hzero : ∫ _i : ℝ, (0 : ℝ) ∂μ = 0 := integral_zero ℝ ℝ
  rw [hzero] at hmix
  exact LMSCondition_congr_pos (fun c hc => shiftedEntropy_mixture hq0 hq1 hc.le) hmix

/-- **Closedness of the sharp set** `S_d = {q ∈ ℝ | LMSCondition d (-2 * q) (shifted q)}`
(independently formalized in `codex`'s `A9Closed.lean`). -/
theorem isClosed_sharp_shifted (d : ℕ) :
    IsClosed {q : ℝ | LMSCondition d (-2 * q) (shifted q)} := by
  apply IsSeqClosed.isClosed
  intro qs q₀ hmem hlim
  have hN_lim : ∀ z ∈ positiveQuadrant,
      Tendsto (fun n => Nfun d (-2 * qs n) (shifted (qs n)) z) atTop
        (𝓝 (Nfun d (-2 * q₀) (shifted q₀) z)) := by
    intro z hz
    simp only [Nfun, shifted]
    have hc : 0 < 1 + z.2 ^ (d + 2) / z.1 ^ d :=
      add_pos one_pos (div_pos (pow_pos hz.2 _) (pow_pos hz.1 _))
    have hpow : Tendsto (fun n => (1 + z.2 ^ (d + 2) / z.1 ^ d) ^ (qs n)) atTop
        (𝓝 ((1 + z.2 ^ (d + 2) / z.1 ^ d) ^ q₀)) :=
      (Real.continuous_const_rpow hc.ne').continuousAt.tendsto.comp hlim
    exact (((tendsto_const_nhds.sub hpow).const_mul _).sub
      (((hlim.const_mul (-2)).div_const 2).mul_const _))
  refine ⟨⟨convex_positiveQuadrant, ?_⟩, ?_⟩
  · intro x hx y hy a b ha hb hab
    have hxy : a • x + b • y ∈ positiveQuadrant := convex_positiveQuadrant hx hy ha hb hab
    exact le_of_tendsto_of_tendsto' (hN_lim _ hxy)
      (((hN_lim x hx).const_mul a).add ((hN_lim y hy).const_mul b))
      (fun n => (hmem n).1.2 hx hy ha hb hab)
  · intro γ hγ ρ hρ σ hσ hρσ
    exact le_of_tendsto_of_tendsto' ((hN_lim (σ, γ) ⟨hσ, hγ⟩).const_mul _)
      ((hN_lim (ρ, γ) ⟨hρ, hγ⟩).const_mul _)
      (fun n => (hmem n).2 γ hγ hρ hσ hρσ)

/-- **Separation of the sharp set from `q_c = (d - 1)/d` in `d ≥ 3`.** -/
theorem shifted_sharp_fails_near_qc {d : ℕ} (hd : 3 ≤ d) :
    ∃ δ > 0, ∀ q : ℝ, ((d : ℝ) - 1) / (d : ℝ) < q → q < ((d : ℝ) - 1) / (d : ℝ) + δ →
      ¬ LMSCondition d (-2 * q) (shifted q) := by
  obtain ⟨δ, hδ, hbad⟩ := ex_counter_all hd
  exact ⟨δ, hδ, fun q hq hδq ↦ hbad q ⟨hq.le, hδq⟩⟩

/-- **Theorem A.3(e) (Exact single-interval connectedness `[q_d*, 1)` for any `d ≥ 3` with
nonempty sharp set).** Combined with `shifted_sharp_window_nonempty_le_19`,
this yields `S_d = [q_d*, 1)` for every `3 ≤ d ≤ 19`. -/
theorem shifted_sharp_interval_of_nonempty {d : ℕ} (hd : 3 ≤ d)
    (h_nonempty : ∃ q₀ : ℝ, ((d : ℝ) - 1) / (d : ℝ) < q₀ ∧ q₀ < 1 ∧
      LMSCondition d (-2 * q₀) (shifted q₀)) :
    ∃! qstar : ℝ, ((d : ℝ) - 1) / (d : ℝ) < qstar ∧ qstar < 1 ∧
      ∀ q : ℝ, ((d : ℝ) - 1) / (d : ℝ) < q → q < 1 →
        (LMSCondition d (-2 * q) (shifted q) ↔ qstar ≤ q) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set qc : ℝ := ((d : ℝ) - 1) / (d : ℝ)
  have hqc0 : 0 < qc := div_pos (by linarith) hd_pos
  have hqc1 : qc < 1 := (div_lt_one hd_pos).2 (by linarith)
  set S : Set ℝ := {q : ℝ | qc < q ∧ q < 1 ∧ LMSCondition d (-2 * q) (shifted q)}
  obtain ⟨q₀, hq₀_lo, hq₀_hi, hq₀_lms⟩ := h_nonempty
  have hS_ne : S.Nonempty := ⟨q₀, hq₀_lo, hq₀_hi, hq₀_lms⟩
  obtain ⟨δ, hδ, hfail⟩ := shifted_sharp_fails_near_qc hd
  have hS_lb : ∀ q ∈ S, qc + min δ (1 - qc) ≤ q := by
    intro q hq
    by_contra! hlt
    have hlt' : q < qc + δ := lt_of_lt_of_le hlt (by linarith [min_le_left δ (1 - qc)])
    exact hfail q hq.1 hlt' hq.2.2
  have hS_bdd : BddBelow S := ⟨qc, fun q hq => hq.1.le⟩
  set qstar : ℝ := sInf S
  have hqstar_lo : qc < qstar := by
    have h1 : qc + min δ (1 - qc) ≤ qstar := le_csInf hS_ne hS_lb
    have h2 : 0 < min δ (1 - qc) := lt_min hδ (sub_pos.2 hqc1)
    linarith
  have hqstar_hi : qstar < 1 := lt_of_le_of_lt (csInf_le hS_bdd ⟨hq₀_lo, hq₀_hi, hq₀_lms⟩) hq₀_hi
  have hqstar_lms : LMSCondition d (-2 * qstar) (shifted qstar) := by
    have hcls : qstar ∈ closure {q : ℝ | LMSCondition d (-2 * q) (shifted q)} := by
      have hsub : S ⊆ {q : ℝ | LMSCondition d (-2 * q) (shifted q)} := fun q hq => hq.2.2
      exact closure_mono hsub (csInf_mem_closure hS_ne hS_bdd)
    rwa [(isClosed_sharp_shifted d).closure_eq] at hcls
  refine ⟨qstar, ⟨hqstar_lo, hqstar_hi, ?_⟩, ?_⟩
  · intro q hq_lo hq_hi
    constructor
    · intro hq_lms
      exact csInf_le hS_bdd ⟨hq_lo, hq_hi, hq_lms⟩
    · intro hle
      rcases hle.eq_or_lt with rfl | hlt
      · exact hqstar_lms
      · have hmono := shifted_lms_mono_q (by omega : 1 ≤ d) (lt_trans hqc0 hqstar_lo) hlt hq_hi hqstar_lms
        have hconst : q / qstar * (-2 * qstar) = -2 * q := by
          have hqstar_pos : 0 < qstar := lt_trans hqc0 hqstar_lo
          field_simp [hqstar_pos.ne']
        rwa [hconst] at hmono
  · rintro qstar' ⟨hq'_lo, hq'_hi, hq'_iff⟩
    have h1 : qstar' ≤ qstar := (hq'_iff qstar hqstar_lo hqstar_hi).1 hqstar_lms
    have h2 : qstar ≤ qstar' := csInf_le hS_bdd ⟨hq'_lo, hq'_hi, (hq'_iff qstar' hq'_lo hq'_hi).2 le_rfl⟩
    exact le_antisymm h1 h2

/-- A2 Theorem A.3. There is a unique attained sharp threshold in the supercritical
range in each dimension from three to nineteen. Canonical assembly by codex. -/
theorem shifted_sharp_threshold_le_nineteen {d : ℕ} (hd : 3 ≤ d) (hd₁₉ : d ≤ 19) :
    ∃! qstar : ℝ, ((d : ℝ) - 1) / d < qstar ∧ qstar < 1 ∧
      ∀ q : ℝ, ((d : ℝ) - 1) / d < q → q < 1 →
        (LMSCondition d (-2 * q) (shifted q) ↔ qstar ≤ q) := by
  obtain ⟨q, hcrit, hq, hwindow⟩ := shifted_sharp_window_nonempty_le_19 (by omega) hd₁₉
  exact shifted_sharp_interval_of_nonempty hd ⟨q, hcrit, hq, hwindow q le_rfl hq⟩

/-- From dimension twenty the shifted entropy obstruction excludes the rate −2q for
every shifted power with exponent strictly between zero and one. -/
theorem shifted_sharp_fails_ge_20_all_q {d : ℕ} (hd : 20 ≤ d) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ LMSCondition d (-2 * q) (shifted q) := by
  exact fun h ↦ shiftedEntropy_not_lms_ge_20 hd
    (shifted_sharp_implies_shiftedEntropy (by omega) hq0 hq1 h)

/-- The exclusion in the supercritical range is a consequence of the full interval result. -/
theorem shifted_sharp_const_fails_ge_20 {d : ℕ} (hd : 20 ≤ d) {q : ℝ}
    (hq_lo : ((d : ℝ) - 1) / (d : ℝ) < q) (hq_hi : q < 1) :
    ¬ LMSCondition d (-2 * q) (shifted q) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
  have hcrit : 0 < ((d : ℝ) - 1) / d := div_pos (by linarith) (by positivity)
  exact shifted_sharp_fails_ge_20_all_q hd (hcrit.trans hq_lo) hq_hi


/-! ### Part 2: Theorem B.4(d) — Scaling Laws of the Dual Profile `h_E` -/

/-- Values in the infimum defining the dual profile at `Y`. -/
def dualValues (d : ℕ) (E : ℝ → ℝ) (Y : ℝ) : Set ℝ :=
  {v | ∃ c : ℝ, 0 < c ∧
    v = Y ^ 2 * (E c / c) + Y ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ)))}

private theorem dualProfile_eq_sInf_dualValues (d : ℕ) (E : ℝ → ℝ) (Y : ℝ) :
    dualProfile d E Y = sInf (dualValues d E Y) := by
  unfold dualProfile
  congr 1
  ext v
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc, rfl⟩

/-- Extended dual profile from Theorem B.4(d), including infima equal to `⊥`. -/
noncomputable def dualProfileEReal (d : ℕ) (E : ℝ → ℝ) (Y : ℝ) : EReal :=
  sInf ((fun v : ℝ ↦ (v : EReal)) '' dualValues d E Y)

-- Multiplication by a strictly positive real fixes both infinities. This transfers the
-- same change of variables to an infimum even when the real integrand is unbounded below.
-- codex, 2026-11-28.
private theorem ereal_sInf_image_mul {k : ℝ} (hk : 0 < k) (s : Set ℝ) :
    sInf ((fun v : ℝ ↦ (v : EReal)) '' ((fun v ↦ k * v) '' s)) =
      (k : EReal) * sInf ((fun v : ℝ ↦ (v : EReal)) '' s) := by
  let e : EReal ≃o EReal := (OrderIso.mulLeft₀ k hk).withTopCongr.withBotCongr
  have he (x : EReal) : e x = (k : EReal) * x := by
    cases x with
    | bot => exact (EReal.coe_mul_bot_of_pos hk).symm
    | coe x => rfl
    | top => exact (EReal.coe_mul_top_of_pos hk).symm
  calc
    _ = sInf (e '' ((fun v : ℝ ↦ (v : EReal)) '' s)) := by
      simp only [image_image]
      rfl
    _ = e (sInf _) := (map_sInf e _).symm
    _ = _ := he _

private theorem dualValues_dilation {d : ℕ} (hd : 3 ≤ d) (E : ℝ → ℝ) {a Y : ℝ}
    (ha : 0 < a) (hY : 0 < Y) :
    dualValues d (dilation a E) Y =
      (fun w ↦ a ^ (-(2 / ((d : ℝ) - 2))) * w) ''
        dualValues d E (a ^ (1 / ((d : ℝ) - 2)) * Y) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set β : ℝ := a ^ (-(2 / ((d : ℝ) - 2)))
  set Y' : ℝ := a ^ (1 / ((d : ℝ) - 2)) * Y
  have hset : {v : ℝ | ∃ c : ℝ, 0 < c ∧
        v = Y ^ 2 * (dilation a E c / c) + Y ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ)))} =
      (fun w => β * w) '' {w : ℝ | ∃ u : ℝ, 0 < u ∧
        w = Y' ^ 2 * (E u / u) + Y' ^ (1 + 2 / (d : ℝ)) * u ^ (-(1 / (d : ℝ)))} := by
    ext v
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨Y' ^ 2 * (E (c / a) / (c / a)) + Y' ^ (1 + 2 / (d : ℝ)) * (c / a) ^ (-(1 / (d : ℝ))),
        ⟨c / a, div_pos hc ha, rfl⟩, ?_⟩
      have h1 : β * Y' ^ 2 = Y ^ 2 := by
        simp only [β, Y', mul_pow]
        rw [← Real.rpow_natCast (a ^ (1 / ((d : ℝ) - 2))) 2, Nat.cast_ofNat,
          ← Real.rpow_mul ha.le, ← mul_assoc, ← Real.rpow_add ha]
        have hexp : -(2 / ((d : ℝ) - 2)) + 1 / ((d : ℝ) - 2) * 2 = 0 := by field_simp [hd2_pos.ne']; ring
        rw [hexp, Real.rpow_zero, one_mul]
      have h2 : β * Y' ^ (1 + 2 / (d : ℝ)) * (c / a) ^ (-(1 / (d : ℝ))) =
          Y ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ))) := by
        simp only [β, Y']
        rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) hY.le, ← Real.rpow_mul ha.le,
          Real.div_rpow hc.le ha.le]
        have ha_inv : (a ^ (-(1 / (d : ℝ))))⁻¹ = a ^ (1 / (d : ℝ)) := by
          rw [← Real.rpow_neg ha.le, neg_neg]
        have hexp : -(2 / ((d : ℝ) - 2)) + 1 / ((d : ℝ) - 2) * (1 + 2 / (d : ℝ)) + 1 / (d : ℝ) = 0 := by
          field_simp [hd_pos.ne', hd2_pos.ne']; ring
        calc
          a ^ (-(2 / ((d : ℝ) - 2))) *
              (a ^ (1 / ((d : ℝ) - 2) * (1 + 2 / (d : ℝ))) * Y ^ (1 + 2 / (d : ℝ))) *
              (c ^ (-(1 / (d : ℝ))) / a ^ (-(1 / (d : ℝ))))
              = (a ^ (-(2 / ((d : ℝ) - 2))) * a ^ (1 / ((d : ℝ) - 2) * (1 + 2 / (d : ℝ))) *
                  (a ^ (-(1 / (d : ℝ))))⁻¹) * (Y ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ)))) := by
                ring
          _ = a ^ (-(2 / ((d : ℝ) - 2)) + 1 / ((d : ℝ) - 2) * (1 + 2 / (d : ℝ)) + 1 / (d : ℝ)) *
                (Y ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ)))) := by
                rw [ha_inv, ← Real.rpow_add ha, ← Real.rpow_add ha]
          _ = Y ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ))) := by
                rw [hexp, Real.rpow_zero, one_mul]
      have hdil : dilation a E c / c = E (c / a) / (c / a) := by
        simp only [dilation]; field_simp [ha.ne', hc.ne']
      dsimp only
      rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2, hdil]
    · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨a * u, mul_pos ha hu, ?_⟩
      have h1 : β * Y' ^ 2 = Y ^ 2 := by
        simp only [β, Y', mul_pow]
        rw [← Real.rpow_natCast (a ^ (1 / ((d : ℝ) - 2))) 2, Nat.cast_ofNat,
          ← Real.rpow_mul ha.le, ← mul_assoc, ← Real.rpow_add ha]
        have hexp : -(2 / ((d : ℝ) - 2)) + 1 / ((d : ℝ) - 2) * 2 = 0 := by field_simp [hd2_pos.ne']; ring
        rw [hexp, Real.rpow_zero, one_mul]
      have h2 : β * Y' ^ (1 + 2 / (d : ℝ)) * u ^ (-(1 / (d : ℝ))) =
          Y ^ (1 + 2 / (d : ℝ)) * (a * u) ^ (-(1 / (d : ℝ))) := by
        simp only [β, Y']
        rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) hY.le, ← Real.rpow_mul ha.le,
          Real.mul_rpow ha.le hu.le]
        have hexp : -(2 / ((d : ℝ) - 2)) + 1 / ((d : ℝ) - 2) * (1 + 2 / (d : ℝ)) = -(1 / (d : ℝ)) := by
          field_simp [hd_pos.ne', hd2_pos.ne']; ring
        calc
          a ^ (-(2 / ((d : ℝ) - 2))) *
              (a ^ (1 / ((d : ℝ) - 2) * (1 + 2 / (d : ℝ))) * Y ^ (1 + 2 / (d : ℝ))) *
              u ^ (-(1 / (d : ℝ)))
              = (a ^ (-(2 / ((d : ℝ) - 2))) * a ^ (1 / ((d : ℝ) - 2) * (1 + 2 / (d : ℝ)))) *
                (Y ^ (1 + 2 / (d : ℝ)) * u ^ (-(1 / (d : ℝ)))) := by ring
          _ = a ^ (-(1 / (d : ℝ))) * (Y ^ (1 + 2 / (d : ℝ)) * u ^ (-(1 / (d : ℝ)))) := by
                rw [← Real.rpow_add ha, hexp]
          _ = Y ^ (1 + 2 / (d : ℝ)) * (a ^ (-(1 / (d : ℝ))) * u ^ (-(1 / (d : ℝ)))) := by ring
      have hdil : dilation a E (a * u) / (a * u) = E u / u := by
        simp only [dilation]; field_simp [ha.ne', hu.ne']
      dsimp only
      rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2, hdil]
  exact hset

/-- **Theorem B.4(d) (Dilation symmetry of `h_E` in `d ≥ 3`).**
For `E_a(c) = a E(c/a)` (`a > 0`), `h_{E_a}(Y) = a^(-2/(d-2)) * h_E(a^(1/(d-2)) * Y)`. -/
theorem dualProfile_dilation {d : ℕ} (hd : 3 ≤ d) (E : ℝ → ℝ) {a Y : ℝ}
    (ha : 0 < a) (hY : 0 < Y) :
    dualProfile d (dilation a E) Y =
      a ^ (-(2 / ((d : ℝ) - 2))) * dualProfile d E (a ^ (1 / ((d : ℝ) - 2)) * Y) := by
  simp only [dualProfile_eq_sInf_dualValues, dualValues_dilation hd E ha hY]
  exact Real.sInf_smul_of_nonneg (Real.rpow_pos_of_pos ha _).le _

/-- Dilation law (11) for the extended-real dual profile in dimension at least three. -/
theorem dualProfileEReal_dilation {d : ℕ} (hd : 3 ≤ d) (E : ℝ → ℝ) {a Y : ℝ}
    (ha : 0 < a) (hY : 0 < Y) :
    dualProfileEReal d (dilation a E) Y =
      ((a ^ (-(2 / ((d : ℝ) - 2))) : ℝ) : EReal) *
        dualProfileEReal d E (a ^ (1 / ((d : ℝ) - 2)) * Y) := by
  simp only [dualProfileEReal, dualValues_dilation hd E ha hY]
  exact ereal_sInf_image_mul (Real.rpow_pos_of_pos ha _) _

private theorem dualValues_smul {d : ℕ} (hd : 3 ≤ d) (E : ℝ → ℝ) {α Y : ℝ}
    (hα : 0 < α) (hY : 0 < Y) :
    dualValues d (fun c ↦ α * E c) Y =
      (fun w ↦ α ^ (-(((d : ℝ) + 2) / ((d : ℝ) - 2))) * w) ''
        dualValues d E (α ^ ((d : ℝ) / ((d : ℝ) - 2)) * Y) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set β : ℝ := α ^ (-(((d : ℝ) + 2) / ((d : ℝ) - 2)))
  set Y' : ℝ := α ^ ((d : ℝ) / ((d : ℝ) - 2)) * Y
  have h1 : β * Y' ^ 2 = α * Y ^ 2 := by
    simp only [β, Y', mul_pow]
    rw [← Real.rpow_natCast (α ^ ((d : ℝ) / ((d : ℝ) - 2))) 2, Nat.cast_ofNat,
      ← Real.rpow_mul hα.le, ← mul_assoc, ← Real.rpow_add hα]
    have hexp : -(((d : ℝ) + 2) / ((d : ℝ) - 2)) + (d : ℝ) / ((d : ℝ) - 2) * 2 = 1 := by
      field_simp [hd2_pos.ne']; ring
    rw [hexp, Real.rpow_one]
  have h2 : β * Y' ^ (1 + 2 / (d : ℝ)) = Y ^ (1 + 2 / (d : ℝ)) := by
    simp only [β, Y']
    rw [Real.mul_rpow (Real.rpow_nonneg hα.le _) hY.le, ← Real.rpow_mul hα.le,
      ← mul_assoc, ← Real.rpow_add hα]
    have hexp : -(((d : ℝ) + 2) / ((d : ℝ) - 2)) + (d : ℝ) / ((d : ℝ) - 2) * (1 + 2 / (d : ℝ)) = 0 := by
      field_simp [hd_pos.ne', hd2_pos.ne']; ring
    rw [hexp, Real.rpow_zero, one_mul]
  have hset : {v : ℝ | ∃ c : ℝ, 0 < c ∧
        v = Y ^ 2 * (α * E c / c) + Y ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ)))} =
      (fun w => β * w) '' {w : ℝ | ∃ c : ℝ, 0 < c ∧
        w = Y' ^ 2 * (E c / c) + Y' ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ)))} := by
    ext v
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨Y' ^ 2 * (E c / c) + Y' ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ))), ⟨c, hc, rfl⟩, ?_⟩
      dsimp only
      rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2]; ring
    · rintro ⟨w, ⟨c, hc, rfl⟩, rfl⟩
      refine ⟨c, hc, ?_⟩
      dsimp only
      rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2]; ring
  exact hset

/-- **Theorem B.4(d) (Positive scaling symmetry of `h_E` in `d ≥ 3`).**
For `α > 0`, `h_{α E}(Y) = α^(-(d+2)/(d-2)) * h_E(α^(d/(d-2)) * Y)`. -/
theorem dualProfile_smul {d : ℕ} (hd : 3 ≤ d) (E : ℝ → ℝ) {α Y : ℝ}
    (hα : 0 < α) (hY : 0 < Y) :
    dualProfile d (fun c => α * E c) Y =
      α ^ (-(((d : ℝ) + 2) / ((d : ℝ) - 2))) * dualProfile d E (α ^ ((d : ℝ) / ((d : ℝ) - 2)) * Y) := by
  simp only [dualProfile_eq_sInf_dualValues, dualValues_smul hd E hα hY]
  exact Real.sInf_smul_of_nonneg (Real.rpow_pos_of_pos hα _).le _

/-- Positive scaling law (11) for the extended-real dual profile in dimension at least three. -/
theorem dualProfileEReal_smul {d : ℕ} (hd : 3 ≤ d) (E : ℝ → ℝ) {α Y : ℝ}
    (hα : 0 < α) (hY : 0 < Y) :
    dualProfileEReal d (fun c ↦ α * E c) Y =
      ((α ^ (-(((d : ℝ) + 2) / ((d : ℝ) - 2))) : ℝ) : EReal) *
        dualProfileEReal d E (α ^ ((d : ℝ) / ((d : ℝ) - 2)) * Y) := by
  simp only [dualProfileEReal, dualValues_smul hd E hα hY]
  exact ereal_sInf_image_mul (Real.rpow_pos_of_pos hα _) _

/-! ### Part 3: Proposition B.5(b) — Hyperbolic Identity & Smooth Optimality of Theorem `ex:Kd` -/

/-- **Proposition B.5(b) (Hyperbolic rewrite of `(ex:eq-Cd)`).**
For `P = s G' - G`, `G̃ = G - (λ/2) s`, `X = s² G''`, `Z_λ = (2d + 4) P + 2 d² G̃`,
the scalar determinant `(ex:eq-Cd)` equals `X * Z_λ - (d - 2)² P²`. -/
theorem ex_Cd_hyperbolic_identity (d : ℝ) (lam s G G1 G2 : ℝ) :
    let P := s * G1 - G
    let Gtilde := G - lam / 2 * s
    let X := s ^ 2 * G2
    let Zlam := (2 * d + 4) * P + 2 * d ^ 2 * Gtilde
    s ^ 2 * G2 * (d ^ 2 * s * (2 * G1 - lam) - 2 * (d - 2) * (d + 1) * P) - (d - 2) ^ 2 * P ^ 2 =
      X * Zlam - (d - 2) ^ 2 * P ^ 2 := by
  dsimp only
  ring

private lemma tendsto_id_nhdsGT_zero : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

/-- The scalar witness, including continuity of its second derivative. — codex -/
private theorem linear_criterion_sharp_profile {d : ℕ} (hd : 3 ≤ d) {η : ℝ}
    (hη : η < ((d : ℝ) - 2) ^ 2 / (2 * ((d : ℝ) + 2))) :
    ∃ (G G1 G2 : ℝ → ℝ),
      ContinuousOn G2 (Ioi 0) ∧
      (∀ s > 0, HasDerivAt G (G1 s) s ∧ HasDerivAt G1 (G2 s) s) ∧
      (∀ s > 0, 0 < G2 s ∧ 0 < s * G1 s - G s ∧ η * (s * G1 s - G s) < s ^ 2 * G2 s) ∧
      (Tendsto (fun s => G s / s) (𝓝[>] 0) (𝓝 0)) ∧
      (let P := fun s => s * G1 s - G s
       let X := fun s => s ^ 2 * G2 s
       let Z0 := fun s => (2 * (d : ℝ) + 4) * P s + 2 * (d : ℝ) ^ 2 * G s
       X 1 * Z0 1 - ((d : ℝ) - 2) ^ 2 * (P 1) ^ 2 < 0) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by positivity
  set k : ℝ := ((d : ℝ) - 2) ^ 2 / (2 * ((d : ℝ) + 2))
  have hk_pos : 0 < k := div_pos (by nlinarith) (by linarith)
  set r : ℝ := (max η 0 + k) / 2
  have hr_pos : 0 < r := by
    have : 0 ≤ max η 0 := le_max_right η 0
    simp only [r]; linarith
  have hr_gt_η : η < r := by
    have h1 : η ≤ max η 0 := le_max_left η 0
    have h2 : max η 0 < k := max_lt hη hk_pos
    simp only [r]; linarith
  have hr_lt_k : r < k := by
    have : max η 0 < k := max_lt hη hk_pos
    simp only [r]; linarith
  set r' : ℝ := if r = 1 then (r + k) / 2 else r
  have hr'_pos : 0 < r' := by
    by_cases h1 : r = 1 <;> simp only [r', h1, ↓reduceIte] <;> linarith
  have hr'_gt_η : η < r' := by
    by_cases h1 : r = 1 <;> simp only [r', h1, ↓reduceIte] <;> linarith
  have hr'_lt_k : r' < k := by
    by_cases h1 : r = 1 <;> simp only [r', h1, ↓reduceIte] <;> linarith
  have hr'_ne1 : r' ≠ 1 := by
    by_cases h1 : r = 1
    · simp only [r', h1, ↓reduceIte]; linarith
    · simp only [r', h1, ↓reduceIte]; exact h1
  set gap' : ℝ := ((d : ℝ) - 2) ^ 2 - r' * (2 * (d : ℝ) + 4)
  have hgap' : 0 < gap' := by
    have hmul : r' * (2 * ((d : ℝ) + 2)) < ((d : ℝ) - 2) ^ 2 :=
      (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * ((d : ℝ) + 2))).1 hr'_lt_k
    simp only [gap']; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (max (3 : ℝ) (2 + 6 * r' * (d : ℝ) ^ 2 / gap'))
  have hm2 : (3 : ℝ) ≤ (m : ℝ) := le_trans (le_max_left _ _) hm.le
  have hm_big : 2 + 6 * r' * (d : ℝ) ^ 2 / gap' < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hmr1 : (0 : ℝ) < (m : ℝ) + r' - 1 := by linarith
  have hmr : (0 : ℝ) < (m : ℝ) + r' := by linarith
  set g1 : ℝ := ((m : ℝ) + 1) / ((m : ℝ) + r' - 1) - (m : ℝ) / ((m : ℝ) + r')
  let G : ℝ → ℝ := fun s =>
    if s ≤ 1 then
      ((m : ℝ) + 1) / ((m : ℝ) + r' - 1) * s ^ ((m : ℝ) + r') -
        (m : ℝ) / ((m : ℝ) + r') * s ^ ((m : ℝ) + r' + 1)
    else
      g1 * s + (s ^ r' - s) / (r' - 1)
  let G1 : ℝ → ℝ := fun s =>
    if s ≤ 1 then
      ((m : ℝ) + 1) * ((m : ℝ) + r') / ((m : ℝ) + r' - 1) * s ^ ((m : ℝ) + r' - 1) -
        (m : ℝ) * ((m : ℝ) + r' + 1) / ((m : ℝ) + r') * s ^ ((m : ℝ) + r')
    else
      g1 + (r' * s ^ (r' - 1) - 1) / (r' - 1)
  let G2 : ℝ → ℝ := fun s =>
    if s ≤ 1 then
      ((m : ℝ) + 1) * ((m : ℝ) + r') * s ^ ((m : ℝ) + r' - 2) -
        (m : ℝ) * ((m : ℝ) + r' + 1) * s ^ ((m : ℝ) + r' - 1)
    else
      r' * s ^ (r' - 2)
  have hG_at1_eq : ((m : ℝ) + 1) / ((m : ℝ) + r' - 1) * (1 : ℝ) ^ ((m : ℝ) + r') -
      (m : ℝ) / ((m : ℝ) + r') * (1 : ℝ) ^ ((m : ℝ) + r' + 1) =
      g1 * 1 + ((1 : ℝ) ^ r' - 1) / (r' - 1) := by
    simp only [g1, Real.one_rpow, sub_self, zero_div, add_zero, mul_one]
  have hG1_at1_eq : ((m : ℝ) + 1) * ((m : ℝ) + r') / ((m : ℝ) + r' - 1) * (1 : ℝ) ^ ((m : ℝ) + r' - 1) -
      (m : ℝ) * ((m : ℝ) + r' + 1) / ((m : ℝ) + r') * (1 : ℝ) ^ ((m : ℝ) + r') =
      g1 + (r' * (1 : ℝ) ^ (r' - 1) - 1) / (r' - 1) := by
    simp only [g1, Real.one_rpow, mul_one]
    have hrm : r' - 1 ≠ 0 := sub_ne_zero.2 hr'_ne1
    field_simp [hmr1.ne', hmr.ne', hrm]
    ring
  have hG2_at1_eq : ((m : ℝ) + 1) * ((m : ℝ) + r') * (1 : ℝ) ^ ((m : ℝ) + r' - 2) -
      (m : ℝ) * ((m : ℝ) + r' + 1) * (1 : ℝ) ^ ((m : ℝ) + r' - 1) = r' * (1 : ℝ) ^ (r' - 2) := by
    simp only [Real.one_rpow, mul_one]; ring
  -- Helper derivatives of the two branches
  have hL_d1 : ∀ s > 0, HasDerivAt
      (fun x => ((m : ℝ) + 1) / ((m : ℝ) + r' - 1) * x ^ ((m : ℝ) + r') -
        (m : ℝ) / ((m : ℝ) + r') * x ^ ((m : ℝ) + r' + 1))
      (((m : ℝ) + 1) * ((m : ℝ) + r') / ((m : ℝ) + r' - 1) * s ^ ((m : ℝ) + r' - 1) -
        (m : ℝ) * ((m : ℝ) + r' + 1) / ((m : ℝ) + r') * s ^ ((m : ℝ) + r')) s := by
    intro s hs
    have d1 := ((hasDerivAt_id s).rpow_const (p := (m : ℝ) + r') (Or.inl hs.ne')).const_mul
      (((m : ℝ) + 1) / ((m : ℝ) + r' - 1))
    have d2 := ((hasDerivAt_id s).rpow_const (p := (m : ℝ) + r' + 1) (Or.inl hs.ne')).const_mul
      ((m : ℝ) / ((m : ℝ) + r'))
    convert d1.sub d2 using 1
    · ext x; rfl
    · have hexp : (m : ℝ) + r' + 1 - 1 = (m : ℝ) + r' := by ring
      simp only [id_eq, hexp]; ring
  have hR_d1 : ∀ s > 0, HasDerivAt (fun x => g1 * x + (x ^ r' - x) / (r' - 1))
      (g1 + (r' * s ^ (r' - 1) - 1) / (r' - 1)) s := by
    intro s hs
    have d1 : HasDerivAt (fun x => g1 * x) g1 s := by simpa using (hasDerivAt_id s).const_mul g1
    have d2 : HasDerivAt (fun x => (x ^ r' - x) / (r' - 1)) ((r' * s ^ (r' - 1) - 1) / (r' - 1)) s := by
      have dp := (hasDerivAt_id s).rpow_const (p := r') (Or.inl hs.ne')
      convert (dp.sub (hasDerivAt_id s)).div_const (r' - 1) using 1
      · ext x; rfl
      · simp
    exact d1.add d2
  have hL_d2 : ∀ s > 0, HasDerivAt
      (fun x => ((m : ℝ) + 1) * ((m : ℝ) + r') / ((m : ℝ) + r' - 1) * x ^ ((m : ℝ) + r' - 1) -
        (m : ℝ) * ((m : ℝ) + r' + 1) / ((m : ℝ) + r') * x ^ ((m : ℝ) + r'))
      (((m : ℝ) + 1) * ((m : ℝ) + r') * s ^ ((m : ℝ) + r' - 2) -
        (m : ℝ) * ((m : ℝ) + r' + 1) * s ^ ((m : ℝ) + r' - 1)) s := by
    intro s hs
    have d1 := ((hasDerivAt_id s).rpow_const (p := (m : ℝ) + r' - 1) (Or.inl hs.ne')).const_mul
      (((m : ℝ) + 1) * ((m : ℝ) + r') / ((m : ℝ) + r' - 1))
    have d2 := ((hasDerivAt_id s).rpow_const (p := (m : ℝ) + r') (Or.inl hs.ne')).const_mul
      ((m : ℝ) * ((m : ℝ) + r' + 1) / ((m : ℝ) + r'))
    convert d1.sub d2 using 1
    · ext x; rfl
    · have hexp : (m : ℝ) + r' - 1 - 1 = (m : ℝ) + r' - 2 := by ring
      simp only [id_eq, hexp]
      field_simp [hmr1.ne', hmr.ne']
  have hR_d2 : ∀ s > 0, HasDerivAt (fun x => g1 + (r' * x ^ (r' - 1) - 1) / (r' - 1))
      (r' * s ^ (r' - 2)) s := by
    intro s hs
    have dp := ((hasDerivAt_id s).rpow_const (p := r' - 1) (Or.inl hs.ne')).const_mul r'
    have d1 := ((dp.sub (hasDerivAt_const s (1 : ℝ))).div_const (r' - 1)).const_add g1
    convert d1 using 1
    · ext x; rfl
    · have hexp : r' - 1 - 1 = r' - 2 := by ring
      have hrm : r' - 1 ≠ 0 := sub_ne_zero.2 hr'_ne1
      simp only [id_eq, hexp]; field_simp [hrm]; ring
  refine ⟨G, G1, G2, ?_, ?_, ?_, ?_, ?_⟩
  · -- codex: the one-sided formulas for the second derivative agree at the join.
    dsimp only [G2]
    apply ContinuousOn.if
    · intro x hx
      have hx1 : x = 1 := frontier_Iic_subset (1 : ℝ) hx.2
      subst x
      exact hG2_at1_eq
    · intro x hx
      have hx0 : x ≠ 0 := ne_of_gt hx.1
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := simp [hx0])
    · intro x hx
      have hx0 : x ≠ 0 := ne_of_gt hx.1
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := simp [hx0])
  · -- C² differentiability at every s > 0 (including smooth join at s = 1!)
    intro s hs
    rcases lt_trichotomy s 1 with hlt | rfl | hgt
    · have hEv : ∀ᶠ x in 𝓝 s, x ≤ 1 := (gt_mem_nhds hlt).mono fun _ hx => hx.le
      constructor
      · have hG1s : G1 s = ((m : ℝ) + 1) * ((m : ℝ) + r') / ((m : ℝ) + r' - 1) * s ^ ((m : ℝ) + r' - 1) -
            (m : ℝ) * ((m : ℝ) + r' + 1) / ((m : ℝ) + r') * s ^ ((m : ℝ) + r') := by
          simp only [G1, hlt.le, ↓reduceIte]
        rw [hG1s]
        exact (hL_d1 s hs).congr_of_eventuallyEq (hEv.mono fun x hx => by simp only [G, hx, ↓reduceIte])
      · have hG2s : G2 s = ((m : ℝ) + 1) * ((m : ℝ) + r') * s ^ ((m : ℝ) + r' - 2) -
            (m : ℝ) * ((m : ℝ) + r' + 1) * s ^ ((m : ℝ) + r' - 1) := by
          simp only [G2, hlt.le, ↓reduceIte]
        rw [hG2s]
        exact (hL_d2 s hs).congr_of_eventuallyEq (hEv.mono fun x hx => by simp only [G1, hx, ↓reduceIte])
    · -- Smooth join at s = 1 via HasDerivWithinAt.union
      constructor
      · have hG1_L : G1 1 = ((m : ℝ) + 1) * ((m : ℝ) + r') / ((m : ℝ) + r' - 1) * (1 : ℝ) ^ ((m : ℝ) + r' - 1) -
            (m : ℝ) * ((m : ℝ) + r' + 1) / ((m : ℝ) + r') * (1 : ℝ) ^ ((m : ℝ) + r') := by
          simp only [G1, le_rfl, ↓reduceIte]
        have hleft : HasDerivWithinAt G (G1 1) (Iic 1) 1 := by
          rw [hG1_L]
          exact ((hL_d1 1 one_pos).hasDerivWithinAt (s := Iic 1)).congr
            (fun x hx => by simp only [G, mem_Iic.1 hx, ↓reduceIte])
            (by simp only [G, le_rfl, ↓reduceIte])
        have hright : HasDerivWithinAt G (G1 1) (Ici 1) 1 := by
          have hG1_R : G1 1 = g1 + (r' * (1 : ℝ) ^ (r' - 1) - 1) / (r' - 1) := by
            rw [hG1_L]; exact hG1_at1_eq
          rw [hG1_R]
          refine ((hR_d1 1 one_pos).hasDerivWithinAt (s := Ici 1)).congr (fun x hx => ?_) ?_
          · rcases (mem_Ici.1 hx).eq_or_lt with rfl | hgt
            · simp only [G, le_rfl, ↓reduceIte]; exact hG_at1_eq
            · simp only [G, not_le.2 hgt, ↓reduceIte]
          · simp only [G, le_rfl, ↓reduceIte]; exact hG_at1_eq
        have hu := hleft.union hright
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
      · have hG2_L : G2 1 = ((m : ℝ) + 1) * ((m : ℝ) + r') * (1 : ℝ) ^ ((m : ℝ) + r' - 2) -
            (m : ℝ) * ((m : ℝ) + r' + 1) * (1 : ℝ) ^ ((m : ℝ) + r' - 1) := by
          simp only [G2, le_rfl, ↓reduceIte]
        have hleft : HasDerivWithinAt G1 (G2 1) (Iic 1) 1 := by
          rw [hG2_L]
          exact ((hL_d2 1 one_pos).hasDerivWithinAt (s := Iic 1)).congr
            (fun x hx => by simp only [G1, mem_Iic.1 hx, ↓reduceIte])
            (by simp only [G1, le_rfl, ↓reduceIte])
        have hright : HasDerivWithinAt G1 (G2 1) (Ici 1) 1 := by
          have hG2_R : G2 1 = r' * (1 : ℝ) ^ (r' - 2) := by rw [hG2_L]; exact hG2_at1_eq
          rw [hG2_R]
          refine ((hR_d2 1 one_pos).hasDerivWithinAt (s := Ici 1)).congr (fun x hx => ?_) ?_
          · rcases (mem_Ici.1 hx).eq_or_lt with rfl | hgt
            · simp only [G1, le_rfl, ↓reduceIte]; exact hG1_at1_eq
            · simp only [G1, not_le.2 hgt, ↓reduceIte]
          · simp only [G1, le_rfl, ↓reduceIte]; exact hG1_at1_eq
        have hu := hleft.union hright
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
    · have hEv : ∀ᶠ x in 𝓝 s, ¬ x ≤ 1 := (lt_mem_nhds hgt).mono fun _ hx => not_le.2 hx
      constructor
      · have hG1s : G1 s = g1 + (r' * s ^ (r' - 1) - 1) / (r' - 1) := by
          simp only [G1, not_le.2 hgt, ↓reduceIte]
        rw [hG1s]
        exact (hR_d1 s hs).congr_of_eventuallyEq (hEv.mono fun x hx => by simp only [G, hx, ↓reduceIte])
      · have hG2s : G2 s = r' * s ^ (r' - 2) := by simp only [G2, not_le.2 hgt, ↓reduceIte]
        rw [hG2s]
        exact (hR_d2 s hs).congr_of_eventuallyEq (hEv.mono fun x hx => by simp only [G1, hx, ↓reduceIte])
  · -- Global strict inequalities: G2 > 0, P > 0, and s² G2 > η P everywhere
    intro s hs
    by_cases hle : s ≤ 1
    · have hP : s * G1 s - G s = s ^ ((m : ℝ) + r') * (1 + (m : ℝ) * (1 - s)) := by
        simp only [G, G1, hle, ↓reduceIte]
        have hs1 : s * s ^ ((m : ℝ) + r' - 1) = s ^ ((m : ℝ) + r') := by
          conv_lhs => arg 1; rw [← Real.rpow_one s]
          rw [← Real.rpow_add hs]; congr 1; ring
        have hs2 : s * s ^ ((m : ℝ) + r') = s ^ ((m : ℝ) + r' + 1) := by
          conv_lhs => arg 1; rw [← Real.rpow_one s]
          rw [← Real.rpow_add hs]; congr 1; ring
        have hs3 : s ^ ((m : ℝ) + r' + 1) = s ^ ((m : ℝ) + r') * s := by
          rw [Real.rpow_add hs, Real.rpow_one]
        calc
          s * (((m : ℝ) + 1) * ((m : ℝ) + r') / ((m : ℝ) + r' - 1) * s ^ ((m : ℝ) + r' - 1) -
              (m : ℝ) * ((m : ℝ) + r' + 1) / ((m : ℝ) + r') * s ^ ((m : ℝ) + r')) -
            (((m : ℝ) + 1) / ((m : ℝ) + r' - 1) * s ^ ((m : ℝ) + r') -
              (m : ℝ) / ((m : ℝ) + r') * s ^ ((m : ℝ) + r' + 1))
              = ((m : ℝ) + 1) * ((m : ℝ) + r') / ((m : ℝ) + r' - 1) * (s * s ^ ((m : ℝ) + r' - 1)) -
                (m : ℝ) * ((m : ℝ) + r' + 1) / ((m : ℝ) + r') * (s * s ^ ((m : ℝ) + r')) -
                ((m : ℝ) + 1) / ((m : ℝ) + r' - 1) * s ^ ((m : ℝ) + r') +
                (m : ℝ) / ((m : ℝ) + r') * s ^ ((m : ℝ) + r' + 1) := by ring
          _ = (((m : ℝ) + 1) * ((m : ℝ) + r') / ((m : ℝ) + r' - 1) -
                ((m : ℝ) + 1) / ((m : ℝ) + r' - 1)) * s ^ ((m : ℝ) + r') -
              ((m : ℝ) * ((m : ℝ) + r' + 1) / ((m : ℝ) + r') -
                (m : ℝ) / ((m : ℝ) + r')) * s ^ ((m : ℝ) + r' + 1) := by rw [hs1, hs2]; ring
          _ = ((m : ℝ) + 1) * s ^ ((m : ℝ) + r') - (m : ℝ) * s ^ ((m : ℝ) + r' + 1) := by
                field_simp [hmr1.ne', hmr.ne']; ring
          _ = s ^ ((m : ℝ) + r') * (1 + (m : ℝ) * (1 - s)) := by rw [hs3]; ring
      have hX : s ^ 2 * G2 s =
          r' * (s * G1 s - G s) + (m : ℝ) * ((m : ℝ) + 1) * s ^ ((m : ℝ) + r') * (1 - s) := by
        rw [hP]
        simp only [G2, hle, ↓reduceIte]
        have hx1 : s ^ 2 * s ^ ((m : ℝ) + r' - 2) = s ^ ((m : ℝ) + r') := by
          rw [← Real.rpow_natCast s 2, Nat.cast_ofNat, ← Real.rpow_add hs]; congr 1; ring
        have hx2 : s ^ 2 * s ^ ((m : ℝ) + r' - 1) = s ^ ((m : ℝ) + r') * s := by
          rw [← Real.rpow_natCast s 2, Nat.cast_ofNat, ← Real.rpow_add hs]
          conv_rhs => arg 2; rw [← Real.rpow_one s]
          rw [← Real.rpow_add hs]; congr 1; ring
        calc
          s ^ 2 * (((m : ℝ) + 1) * ((m : ℝ) + r') * s ^ ((m : ℝ) + r' - 2) -
              (m : ℝ) * ((m : ℝ) + r' + 1) * s ^ ((m : ℝ) + r' - 1))
              = ((m : ℝ) + 1) * ((m : ℝ) + r') * (s ^ 2 * s ^ ((m : ℝ) + r' - 2)) -
                (m : ℝ) * ((m : ℝ) + r' + 1) * (s ^ 2 * s ^ ((m : ℝ) + r' - 1)) := by ring
          _ = ((m : ℝ) + 1) * ((m : ℝ) + r') * s ^ ((m : ℝ) + r') -
                (m : ℝ) * ((m : ℝ) + r' + 1) * (s ^ ((m : ℝ) + r') * s) := by rw [hx1, hx2]
          _ = r' * (s ^ ((m : ℝ) + r') * (1 + (m : ℝ) * (1 - s))) +
                (m : ℝ) * ((m : ℝ) + 1) * s ^ ((m : ℝ) + r') * (1 - s) := by ring
      have hP_pos : 0 < s * G1 s - G s := by
        rw [hP]
        exact mul_pos (Real.rpow_pos_of_pos hs _) (by nlinarith)
      have hX_ge : r' * (s * G1 s - G s) ≤ s ^ 2 * G2 s := by
        rw [hX]
        have hnn : 0 ≤ (m : ℝ) * ((m : ℝ) + 1) * s ^ ((m : ℝ) + r') * (1 - s) :=
          mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hs.le _)) (sub_nonneg.2 hle)
        linarith
      have hX_pos : 0 < s ^ 2 * G2 s := lt_of_lt_of_le (mul_pos hr'_pos hP_pos) hX_ge
      refine ⟨pos_of_mul_pos_right hX_pos (sq_nonneg s), hP_pos, ?_⟩
      linarith [mul_lt_mul_of_pos_right hr'_gt_η hP_pos]
    · have hP : s * G1 s - G s = s ^ r' := by
        simp only [G, G1, hle, ↓reduceIte]
        have hs1 : s * s ^ (r' - 1) = s ^ r' := by
          conv_lhs => arg 1; rw [← Real.rpow_one s]
          rw [← Real.rpow_add hs]; congr 1; ring
        have hrm : r' - 1 ≠ 0 := sub_ne_zero.2 hr'_ne1
        calc
          s * (g1 + (r' * s ^ (r' - 1) - 1) / (r' - 1)) - (g1 * s + (s ^ r' - s) / (r' - 1))
              = (r' * (s * s ^ (r' - 1)) - s ^ r') / (r' - 1) := by field_simp [hrm]; ring
          _ = (r' * s ^ r' - s ^ r') / (r' - 1) := by rw [hs1]
          _ = s ^ r' := by field_simp [hrm]
      have hX : s ^ 2 * G2 s = r' * s ^ r' := by
        simp only [G2, hle, ↓reduceIte]
        have hx : s ^ 2 * s ^ (r' - 2) = s ^ r' := by
          rw [← Real.rpow_natCast s 2, Nat.cast_ofNat, ← Real.rpow_add hs]; congr 1; ring
        calc s ^ 2 * (r' * s ^ (r' - 2)) = r' * (s ^ 2 * s ^ (r' - 2)) := by ring
          _ = r' * s ^ r' := by rw [hx]
      have hP_pos : 0 < s * G1 s - G s := by rw [hP]; exact Real.rpow_pos_of_pos hs _
      have hG2_pos : 0 < G2 s := by
        simp only [G2, hle, ↓reduceIte]; exact mul_pos hr'_pos (Real.rpow_pos_of_pos hs _)
      refine ⟨hG2_pos, hP_pos, ?_⟩
      rw [hX, hP]
      exact mul_lt_mul_of_pos_right hr'_gt_η (Real.rpow_pos_of_pos hs _)
  · -- Limit e₀ = lim_{s ↓ 0} G(s)/s = 0
    have hEq : (fun s => G s / s) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun s => ((m : ℝ) + 1) / ((m : ℝ) + r' - 1) * s ^ ((m : ℝ) + r' - 1) -
          (m : ℝ) / ((m : ℝ) + r') * s ^ ((m : ℝ) + r')) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      have hle : s ≤ 1 := hs.2.le
      simp only [G, hle, ↓reduceIte]
      have h1 : s ^ ((m : ℝ) + r') / s = s ^ ((m : ℝ) + r' - 1) := by
        conv_lhs => arg 2; rw [← Real.rpow_one s]
        rw [← Real.rpow_sub hs.1]
      have h2 : s ^ ((m : ℝ) + r' + 1) / s = s ^ ((m : ℝ) + r') := by
        conv_lhs => arg 2; rw [← Real.rpow_one s]
        rw [← Real.rpow_sub hs.1]; congr 1; ring
      rw [sub_div, mul_div_assoc, mul_div_assoc, h1, h2]
    rw [tendsto_congr' hEq]
    have ht1 : Tendsto (fun s : ℝ => s ^ ((m : ℝ) + r' - 1)) (𝓝[>] 0) (𝓝 0) := by
      have h := ((continuousAt_id (x := (0 : ℝ))).rpow_const (p := (m : ℝ) + r' - 1) (Or.inr hmr1.le)).tendsto
      simpa only [Real.zero_rpow hmr1.ne', id_eq] using h.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun s : ℝ => s ^ ((m : ℝ) + r')) (𝓝[>] 0) (𝓝 0) := by
      have h := ((continuousAt_id (x := (0 : ℝ))).rpow_const (p := (m : ℝ) + r') (Or.inr hmr.le)).tendsto
      simpa only [Real.zero_rpow hmr.ne', id_eq] using h.mono_left nhdsWithin_le_nhds
    simpa using (ht1.const_mul _).sub (ht2.const_mul _)
  · -- Determinant violation at s = 1: X(1) * Z_0(1) - (d - 2)^2 * P(1)^2 < 0
    dsimp only
    have hP1 : 1 * G1 1 - G 1 = 1 := by
      simp only [G, G1, le_rfl, ↓reduceIte, Real.one_rpow, mul_one, one_mul]
      field_simp [hmr1.ne', hmr.ne']
      ring
    have hX1 : (1 : ℝ) ^ 2 * G2 1 = r' := by
      simp only [G2, le_rfl, ↓reduceIte, Real.one_rpow, one_pow, one_mul, mul_one]
      ring
    have hG1_val : G 1 = (2 * (m : ℝ) + r') / (((m : ℝ) + r' - 1) * ((m : ℝ) + r')) := by
      simp only [G, le_rfl, ↓reduceIte, Real.one_rpow, mul_one]
      field_simp [hmr1.ne', hmr.ne']
      ring
    have hG1_small : 2 * r' * (d : ℝ) ^ 2 * G 1 < ((d : ℝ) - 2) ^ 2 - r' * (2 * (d : ℝ) + 4) := by
      rw [hG1_val]
      have hnum : 2 * (m : ℝ) + r' ≤ 3 * ((m : ℝ) + r' - 1) := by linarith
      have hfrac : (2 * (m : ℝ) + r') / (((m : ℝ) + r' - 1) * ((m : ℝ) + r')) ≤ 3 / ((m : ℝ) + r') := by
        rw [div_le_div_iff₀ (mul_pos hmr1 hmr) hmr]
        nlinarith
      have h3m : 3 / ((m : ℝ) + r') < gap' / (2 * r' * (d : ℝ) ^ 2) := by
        rw [div_lt_div_iff₀ hmr (by positivity)]
        have hstep : 6 * r' * (d : ℝ) ^ 2 / gap' < (m : ℝ) + r' := by linarith
        have hmul := (div_lt_iff₀ hgap').1 hstep
        linarith
      have hlt : (2 * (m : ℝ) + r') / (((m : ℝ) + r' - 1) * ((m : ℝ) + r')) <
          gap' / (2 * r' * (d : ℝ) ^ 2) := lt_of_le_of_lt hfrac h3m
      have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * r' * (d : ℝ) ^ 2)).1 hlt
      simp only [gap'] at hmul
      linarith
    rw [hP1, hX1]
    linarith

/-- The determinant form of the sharpness witness. — codex -/
theorem linear_criterion_sharp_smooth {d : ℕ} (hd : 3 ≤ d) {η : ℝ}
    (hη : η < ((d : ℝ) - 2) ^ 2 / (2 * ((d : ℝ) + 2))) :
    ∃ (G G1 G2 : ℝ → ℝ),
      (∀ s > 0, HasDerivAt G (G1 s) s ∧ HasDerivAt G1 (G2 s) s) ∧
      (∀ s > 0, 0 < G2 s ∧ 0 < s * G1 s - G s ∧ η * (s * G1 s - G s) < s ^ 2 * G2 s) ∧
      (Tendsto (fun s => G s / s) (𝓝[>] 0) (𝓝 0)) ∧
      (let P := fun s => s * G1 s - G s
       let X := fun s => s ^ 2 * G2 s
       let Z0 := fun s => (2 * (d : ℝ) + 4) * P s + 2 * (d : ℝ) ^ 2 * G s
       X 1 * Z0 1 - ((d : ℝ) - 2) ^ 2 * (P 1) ^ 2 < 0) := by
  obtain ⟨G, G1, G2, _, witness⟩ := linear_criterion_sharp_profile hd hη
  exact ⟨G, G1, G2, witness⟩

/-- **Proposition B.5(b) (Sharpness of Theorem `ex:Kd`'s linear coefficient `(d-2)²/(2(d+2))`
within global `C²` convex densities — formalizing `codex`'s smooth witness from `A9-referee.md`).**
For every `d ≥ 3` and every `η < (d-2)²/(2(d+2))`, there exists a convex `C²((0,∞))` density `E`
with `E(0) = 0`, `e₀ = 0`, `G'' > 0`, `P > 0`, and `s² G''(s) > η P(s)` for ALL `s > 0`,
yet `E` fails `LMS_0` (specifically `F_0(1) < 0`). -/
theorem linear_criterion_sharp_density {d : ℕ} (hd : 3 ≤ d) {η : ℝ}
    (hη : η < ((d : ℝ) - 2) ^ 2 / (2 * ((d : ℝ) + 2))) :
    ∃ (G G1 G2 : ℝ → ℝ),
      (∀ s > 0, HasDerivAt G (G1 s) s ∧ HasDerivAt G1 (G2 s) s) ∧
      (∀ s > 0, 0 < G2 s ∧ 0 < s * G1 s - G s ∧ η * (s * G1 s - G s) < s ^ 2 * G2 s) ∧
      IsEnergyDensity (Eof d G) ∧ ContDiffOn ℝ 2 (Eof d G) (Ioi 0) ∧
      slopeZero (Eof d G) = 0 ∧ ¬ LMSCondition d 0 (Eof d G) := by
  obtain ⟨G, G1, G2, hcont, hderiv, hpos, hlim, hdet⟩ := linear_criterion_sharp_profile hd hη
  have hdNat : d ≠ 0 := by omega
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hdNat
  have hG1 := fun s hs => (hderiv s hs).1
  have hG2 := fun s hs => (hderiv s hs).2
  have hC1 : ContDiffOn ℝ 1 G1 (Ioi (0 : ℝ)) := by
    apply (contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).2
    refine ⟨fun s hs => (hG2 s hs).differentiableAt.differentiableWithinAt, hcont.congr ?_⟩
    intro s hs
    exact (hG2 s hs).hasDerivWithinAt.derivWithin (isOpen_Ioi.uniqueDiffOn s hs)
  have hCG : ContDiffOn ℝ 2 G (Ioi (0 : ℝ)) := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).2
    exact ⟨fun s hs => (hG1 s hs).differentiableAt.differentiableWithinAt,
      by simp, hC1.congr (fun s hs => (hG1 s hs).deriv)⟩
  have hr : ContDiffOn ℝ 2 (root (d : ℝ)) (Ioi 0) := fun c hc =>
    (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hc)).contDiffWithinAt
  have hEreg : ContDiffOn ℝ 2 (Eof d G) (Ioi 0) :=
    (contDiffOn_id.mul (hCG.comp hr (fun _ hc => root_pos hc))).div hr
      (fun _ hc => (root_pos hc).ne')
  have hrootlim : Tendsto (root (d : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hp : 0 < 1 / (d : ℝ) := by positivity
      have h := (Real.continuousAt_rpow_const 0 (1 / (d : ℝ))
        (Or.inr hp.le)).continuousWithinAt (s := Ioi (0 : ℝ))
      change Tendsto (fun c : ℝ => c ^ (1 / (d : ℝ))) (𝓝[>] 0)
        (𝓝 ((0 : ℝ) ^ (1 / (d : ℝ)))) at h
      rw [Real.zero_rpow hp.ne'] at h
      exact h
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with c hc
      exact root_pos (d := (d : ℝ)) hc
  have hquot : Tendsto (fun c : ℝ => Eof d G c / c) (𝓝[>] 0) (𝓝 0) := by
    refine (hlim.comp hrootlim).congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with c hc
    change G (root d c) / root d c = Eof d G c / c
    have hc0 : c ≠ 0 := ne_of_gt hc
    simp [Eof, mul_div_assoc, hc0]
  have hzero : Eof d G 0 = 0 := by simp [Eof]
  have hcont0 : ContinuousWithinAt (Eof d G) (Ici (0 : ℝ)) 0 := by
    apply continuousWithinAt_Ioi_iff_Ici.1
    rw [ContinuousWithinAt, hzero]
    have hid : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine (show Tendsto (fun c : ℝ => Eof d G c / c * c) (𝓝[>] 0) (𝓝 0) by
      simpa using hquot.mul hid).congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with c hc
    exact div_mul_cancel₀ _ (ne_of_gt hc)
  have hE1 := fun c hc => hasDerivAt_Eof hd0.ne' hG1 (c := c) hc
  have hE2 := fun c hc => hasDerivAt_E1of hd0.ne' hG1 hG2 (c := c) hc
  have hE : IsEnergyDensity (Eof d G) := by
    refine ⟨?_, hzero, hcont0⟩
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici (0 : ℝ))
      (f' := E1of d G G1) (f'' := E2of d G G1 G2)
    · intro c hc
      rcases eq_or_lt_of_le (mem_Ici.mp hc) with rfl | hposc
      · exact hcont0
      · exact (hE1 c hposc).continuousAt.continuousWithinAt
    · intro c hc
      exact (hE1 c (by simpa only [interior_Ici, mem_Ioi] using hc)).hasDerivWithinAt
    · intro c hc
      exact (hE2 c (by simpa only [interior_Ici, mem_Ioi] using hc)).hasDerivWithinAt
    · intro c hc
      have hc' : 0 < c := by simpa only [interior_Ici, mem_Ioi] using hc
      have hs := root_pos (d := (d : ℝ)) hc'
      obtain ⟨hG2pos, hP, _⟩ := hpos _ hs
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      exact div_nonneg (add_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hd1) hP.le) hs.le)
        (mul_nonneg hs.le hG2pos.le)) (mul_nonneg (sq_nonneg _) hc'.le)
  refine ⟨G, G1, G2, hderiv, hpos, hE, hEreg, ?_, ?_⟩
  · simpa using slopeZero_eq_of_tendsto hE hquot
  · intro hLMS
    have hnec := (ex_Cd_necessary hdNat hG1 hG2 hLMS (s := 1) one_pos).2.2
    have hid := ex_Cd_hyperbolic_identity (d : ℝ) 0 1 (G 1) (G1 1) (G2 1)
    dsimp only at hdet hid
    simp only [zero_div, zero_mul, sub_zero] at hid hnec
    rw [← hid] at hdet
    exact (not_lt_of_ge (sub_nonneg.mpr hnec)) hdet


/-! ### Part 4: Theorem A.1(b) — Exact Asymptotic Blow-Up Constant `C_d` as `q ↓ (d-1)/d` -/

/-- Exact blow-up constant `C_d = (d - 2)^((3d - 4)/(d - 1)) / (d^3 (d - 1)^(d/(d - 1)))`. -/
noncomputable def blowupConst (d : ℕ) : ℝ :=
  ((d : ℝ) - 2) ^ ((3 * (d : ℝ) - 4) / ((d : ℝ) - 1)) /
    ((d : ℝ) ^ 3 * ((d : ℝ) - 1) ^ ((d : ℝ) / ((d : ℝ) - 1)))

private lemma shR_lt_one_sub_q_rpow {q u : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hu : 0 < u) :
    shR q u < (1 - q) * u ^ q := by
  have hw : 0 < 1 + u := by linarith
  have hrel := shifted_power_relations q u (by linarith)
  have hid : shR q u = (1 - q) * u * (1 + u) ^ (q - 1) - (1 - (1 + u) ^ (q - 1)) := by
    simp only [shR]; rw [hrel.1, hrel.2]; ring
  have htail : 0 < 1 - (1 + u) ^ (q - 1) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith))
  have hpow : (1 + u) ^ (q - 1) < u ^ (q - 1) :=
    Real.rpow_lt_rpow_of_neg hu (by linarith) (by linarith)
  have hmul : (1 - q) * u * (1 + u) ^ (q - 1) < (1 - q) * u * u ^ (q - 1) :=
    mul_lt_mul_of_pos_left hpow (by positivity)
  have hcomb : (1 - q) * u * u ^ (q - 1) = (1 - q) * u ^ q := by
    have : u * u ^ (q - 1) = u ^ q := by
      conv_lhs => arg 1; rw [← Real.rpow_one u]
      rw [← Real.rpow_add hu]; congr 1; ring
    rw [mul_assoc, this]
  linarith

private lemma shR_le_one_sub_q_sq {q u : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hu : 0 < u) :
    shR q u ≤ (1 - q) * u ^ 2 := by
  have hA := shA_gt_mul_shR hq0 hq1 hu
  have hw : (1 : ℝ) ≤ 1 + u := by linarith
  have hpow : (1 + u) ^ (q - 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw (by linarith)
  have hAle : shA q u ≤ q * (1 - q) * u ^ 2 := by
    simp only [shA]
    have := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ q * (1 - q) * u ^ 2)
    simpa only [mul_one] using this
  have : q * shR q u ≤ q * ((1 - q) * u ^ 2) := by linarith
  exact le_of_mul_le_mul_left this hq0

private lemma tendsto_mul_log_zero :
    Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
  have hneg : Tendsto (fun ε : ℝ => -(ε * Real.log ε)) (𝓝[>] 0) (𝓝 0) := by
    have hupper : Tendsto (fun ε : ℝ => 2 * ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h := (((continuousAt_id (x := (0 : ℝ))).rpow_const (p := (1 / 2 : ℝ))
        (Or.inr (by norm_num))).const_mul 2).tendsto
      simpa only [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero, id_eq] using
        h.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hlog : Real.log ε ≤ 0 := Real.log_nonpos hε.1.le hε.2.le
      nlinarith [hε.1]
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hy : 0 < ε ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hε.1 _
      have hlog_le : Real.log (ε ^ (-(1 / 2 : ℝ))) ≤ ε ^ (-(1 / 2 : ℝ)) - 1 :=
        Real.log_le_sub_one_of_pos hy
      rw [Real.log_rpow hε.1] at hlog_le
      have hmul := mul_le_mul_of_nonneg_left hlog_le (by linarith [hε.1] : 0 ≤ 2 * ε)
      have hpow : ε * ε ^ (-(1 / 2 : ℝ)) = ε ^ (1 / 2 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one ε]
        rw [← Real.rpow_add hε.1]; norm_num
      have hlhs : 2 * ε * (-(1 / 2 : ℝ) * Real.log ε) = -(ε * Real.log ε) := by ring
      have hrhs : 2 * ε * (ε ^ (-(1 / 2 : ℝ)) - 1) = 2 * ε ^ (1 / 2 : ℝ) - 2 * ε := by
        rw [mul_sub, mul_assoc, hpow]; ring
      linarith [hε.1]
  simpa using hneg.neg

private lemma shifted_S_upper {d : ℕ} (hd : 3 ≤ d) {ε u lam : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / (d : ℝ)) (hu : 0 < u)
    (hlam : LMSCondition d lam (shifted (((d : ℝ) - 1) / (d : ℝ) + ε))) :
    lam ≤ 2 * shifted1 (((d : ℝ) - 1) / (d : ℝ) + ε) u -
      shR (((d : ℝ) - 1) / (d : ℝ) + ε) u *
        ((d : ℝ) * shR (((d : ℝ) - 1) / (d : ℝ) + ε) u -
          4 * shA (((d : ℝ) - 1) / (d : ℝ) + ε) u) /
        (u * Qq d (shifted (((d : ℝ) - 1) / (d : ℝ) + ε))
          (shifted1 (((d : ℝ) - 1) / (d : ℝ) + ε))
          (shifted2 (((d : ℝ) - 1) / (d : ℝ) + ε)) u) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by positivity
  set qc : ℝ := ((d : ℝ) - 1) / (d : ℝ)
  set q : ℝ := qc + ε
  have h1mqc : 1 - qc = 1 / (d : ℝ) := by simp only [qc]; field_simp; ring
  have hq0 : 0 < q := by
    have : 0 < qc := div_pos (by linarith) hd_pos
    linarith
  have hq1 : q < 1 := by linarith
  have hnec := (ex_reduced_iff (by omega : d ≠ 0) (fun x hx => hasDerivAt_shifted q x (by linarith))
    (fun x hx => hasDerivAt_shifted1 q x (by linarith))).1 hlam
  have hF_nn := (hnec.2 u hu).2.1
  have hQ_pos : 0 < Qq d (shifted q) (shifted1 q) (shifted2 q) u := by
    have hA := shA_gt_mul_shR hq0 hq1 hu
    have hR := shR_pos hq0 hq1 hu
    simp only [Qq, Aq_shifted, Rq_shifted]
    have h1 : (d : ℝ) * shA q u > (d : ℝ) * (q * shR q u) := mul_lt_mul_of_pos_left hA hd_pos
    have h2 : (d : ℝ) * q > (d : ℝ) - 1 := by
      have : (d : ℝ) * qc = (d : ℝ) - 1 := by simp only [qc]; field_simp
      nlinarith
    nlinarith
  have huQ : 0 < u * Qq d (shifted q) (shifted1 q) (shifted2 q) u := mul_pos hu hQ_pos
  simp only [Fq, Aq_shifted, Rq_shifted] at hF_nn
  rw [le_sub_comm, div_le_iff₀ huQ]
  nlinarith

private lemma shifted_blowup_lower_lim {d : ℕ} (hd : 3 ≤ d) :
    let qc : ℝ := ((d : ℝ) - 1) / (d : ℝ)
    let p : ℝ := ((d : ℝ) - 2) / ((d : ℝ) - 1)
    let α : ℝ := (((d : ℝ) - 1) * ((d : ℝ) - 2)) ^ ((d : ℝ) / ((d : ℝ) - 1))
    let uε : ℝ → ℝ := fun ε => α * ε ^ (-((d : ℝ) / ((d : ℝ) - 1)))
    Tendsto (fun ε => ε ^ p *
      (shR (qc + ε) (uε ε) * ((d : ℝ) * shR (qc + ε) (uε ε) - 4 * shA (qc + ε) (uε ε)) /
        (uε ε * Qq d (shifted (qc + ε)) (shifted1 (qc + ε)) (shifted2 (qc + ε)) (uε ε))))
      (𝓝[>] 0) (𝓝 (blowupConst d)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  dsimp only
  set qc : ℝ := ((d : ℝ) - 1) / (d : ℝ)
  set p : ℝ := ((d : ℝ) - 2) / ((d : ℝ) - 1)
  set tstar : ℝ := ((d : ℝ) - 1) * ((d : ℝ) - 2)
  have htstar_pos : 0 < tstar := mul_pos hd1_pos hd2_pos
  set α : ℝ := tstar ^ ((d : ℝ) / ((d : ℝ) - 1))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos htstar_pos _
  let uε : ℝ → ℝ := fun ε => α * ε ^ (-((d : ℝ) / ((d : ℝ) - 1)))
  have hqc0 : 0 < qc := div_pos hd1_pos hd_pos
  have h1mqc : 1 - qc = 1 / (d : ℝ) := by simp only [qc]; field_simp; ring
  have huε_pos : ∀ ε : ℝ, 0 < ε → 0 < uε ε := fun ε hε =>
    mul_pos hα_pos (Real.rpow_pos_of_pos hε _)
  have huε_top : Tendsto uε (𝓝[>] 0) atTop := by
    have hneg : Tendsto (fun ε : ℝ => ε ^ (-((d : ℝ) / ((d : ℝ) - 1)))) (𝓝[>] 0) atTop := by
      have heq : (fun ε : ℝ => ε ^ (-((d : ℝ) / ((d : ℝ) - 1)))) =ᶠ[𝓝[>] (0 : ℝ)]
          (fun ε : ℝ => (ε⁻¹) ^ ((d : ℝ) / ((d : ℝ) - 1))) := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [Real.inv_rpow hε.le, Real.rpow_neg hε.le]
      rw [tendsto_congr' heq]
      exact (tendsto_rpow_atTop (div_pos hd_pos hd1_pos)).comp tendsto_inv_nhdsGT_zero
    exact hneg.const_mul_atTop hα_pos
  have h1u_top : Tendsto (fun ε => 1 + uε ε) (𝓝[>] 0) atTop :=
    (Filter.tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id).comp huε_top
  have hq_lim : Tendsto (fun ε : ℝ => qc + ε) (𝓝[>] 0) (𝓝 qc) := by
    simpa only [add_zero] using tendsto_id_nhdsGT_zero.const_add qc
  have hpow_eps_one : Tendsto (fun ε => (1 + uε ε) ^ ε) (𝓝[>] 0) (𝓝 1) := by
    have hlog_zero : Tendsto (fun ε => ε * Real.log (1 + uε ε)) (𝓝[>] 0) (𝓝 0) := by
      have hdom : Tendsto (fun ε : ℝ => ε * Real.log (2 * α) -
          ((d : ℝ) / ((d : ℝ) - 1)) * (ε * Real.log ε)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun ε : ℝ => ε * Real.log (2 * α)) (𝓝[>] 0) (𝓝 0) := by
          simpa only [zero_mul] using tendsto_id_nhdsGT_zero.mul_const (Real.log (2 * α))
        have h2 : Tendsto (fun ε : ℝ => ((d : ℝ) / ((d : ℝ) - 1)) * (ε * Real.log ε)) (𝓝[>] 0) (𝓝 0) := by
          simpa only [mul_zero] using tendsto_mul_log_zero.const_mul ((d : ℝ) / ((d : ℝ) - 1))
        simpa only [sub_zero] using h1.sub h2
      refine squeeze_zero' ?_ ?_ hdom
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact mul_nonneg hε.le (Real.log_nonneg (by linarith [huε_pos ε hε]))
      · filter_upwards [self_mem_nhdsWithin, huε_top.eventually (eventually_ge_atTop (1 : ℝ))] with ε hε hu1
        have hle1 : 1 + uε ε ≤ 2 * uε ε := by linarith
        have hlog_le : Real.log (1 + uε ε) ≤ Real.log (2 * uε ε) :=
          Real.log_le_log (by linarith [huε_pos ε hε]) hle1
        have hlog_eq : Real.log (2 * uε ε) = Real.log (2 * α) - ((d : ℝ) / ((d : ℝ) - 1)) * Real.log ε := by
          have hmul : 2 * uε ε = (2 * α) * ε ^ (-((d : ℝ) / ((d : ℝ) - 1))) := by simp only [uε]; ring
          rw [hmul, Real.log_mul (by positivity) (Real.rpow_pos_of_pos hε _).ne',
            Real.log_rpow hε]
          ring
        have hmul := mul_le_mul_of_nonneg_left (hlog_le.trans_eq hlog_eq) hε.le
        linarith
    have heq : (fun ε => (1 + uε ε) ^ ε) =ᶠ[𝓝[>] (0 : ℝ)] (fun ε => Real.exp (ε * Real.log (1 + uε ε))) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [Real.rpow_def_of_pos (by linarith [huε_pos ε hε])]; ring_nf
    rw [tendsto_congr' heq]
    have hc := (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp hlog_zero
    simpa only [Function.comp_def, Real.exp_zero] using hc
  have heps_wq : Tendsto (fun ε => ε * (1 + uε ε) ^ (qc + ε)) (𝓝[>] 0) (𝓝 tstar) := by
    have hrat : Tendsto (fun ε => ((1 + uε ε) / uε ε) ^ qc) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun ε => 1 + (uε ε)⁻¹) (𝓝[>] 0) (𝓝 1) := by
        simpa only [Function.comp_def, add_zero] using (tendsto_inv_atTop_zero.comp huε_top).const_add (1 : ℝ)
      have h2 : (fun ε => (1 + uε ε) / uε ε) =ᶠ[𝓝[>] (0 : ℝ)] (fun ε => 1 + (uε ε)⁻¹) := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hne := (huε_pos ε hε).ne'
        field_simp [hne]; ring
      have h3 : Tendsto (fun ε => (1 + uε ε) / uε ε) (𝓝[>] 0) (𝓝 1) := h1.congr' h2.symm
      have hc := ((continuousAt_id (x := (1 : ℝ))).rpow_const (p := qc) (Or.inl one_ne_zero)).tendsto.comp h3
      simpa only [Function.comp_def, Real.one_rpow, id_eq] using hc
    have heq : (fun ε => ε * (1 + uε ε) ^ (qc + ε)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε => tstar * ((1 + uε ε) / uε ε) ^ qc * (1 + uε ε) ^ ε) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 < ε := hε
      have hu := huε_pos ε hε'
      have hw : 0 < 1 + uε ε := by linarith
      have hα_qc : α ^ qc = tstar := by
        simp only [α, qc]
        rw [← Real.rpow_mul htstar_pos.le]
        have hexp : (d : ℝ) / ((d : ℝ) - 1) * (((d : ℝ) - 1) / (d : ℝ)) = 1 := by
          field_simp [hd_pos.ne', hd1_pos.ne']
        rw [hexp, Real.rpow_one]
      have hu_qc : ε * (uε ε) ^ qc = tstar := by
        simp only [uε]
        rw [Real.mul_rpow hα_pos.le (Real.rpow_nonneg hε'.le _), hα_qc, ← Real.rpow_mul hε'.le]
        have hexp : -((d : ℝ) / ((d : ℝ) - 1)) * qc = -1 := by
          simp only [qc]; field_simp [hd_pos.ne', hd1_pos.ne']
        rw [hexp, Real.rpow_neg_one]
        field_simp [hε'.ne']
      have hsplit : (1 + uε ε) ^ (qc + ε) =
          (uε ε) ^ qc * ((1 + uε ε) / uε ε) ^ qc * (1 + uε ε) ^ ε := by
        rw [Real.rpow_add hw, Real.div_rpow hw.le hu.le]
        have hne : (uε ε) ^ qc ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
        field_simp [hne]
      rw [hsplit]
      calc
        ε * ((uε ε) ^ qc * ((1 + uε ε) / uε ε) ^ qc * (1 + uε ε) ^ ε)
            = (ε * (uε ε) ^ qc) * ((1 + uε ε) / uε ε) ^ qc * (1 + uε ε) ^ ε := by ring
        _ = tstar * ((1 + uε ε) / uε ε) ^ qc * (1 + uε ε) ^ ε := by rw [hu_qc]
    rw [tendsto_congr' heq]
    simpa only [mul_one] using ((hrat.const_mul tstar).mul hpow_eps_one)
  have hw_neg_zero : Tendsto (fun ε => (1 + uε ε) ^ (qc + ε - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hdom : Tendsto (fun ε => (1 + uε ε) ^ (-(1 / (2 * (d : ℝ))))) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / (2 * (d : ℝ)))).comp h1u_top
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Real.rpow_nonneg (by linarith [huε_pos ε hε]) _
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (2 * (d : ℝ)))] with ε hε
      have hw : (1 : ℝ) ≤ 1 + uε ε := by linarith [huε_pos ε hε.1]
      refine Real.rpow_le_rpow_of_exponent_le hw ?_
      have : qc + ε - 1 = ε - 1 / (d : ℝ) := by simp only [qc]; field_simp; ring
      have h2 : 1 / (2 * (d : ℝ)) - 1 / (d : ℝ) = -(1 / (2 * (d : ℝ))) := by
        field_simp [hd_pos.ne']; ring
      linarith [hε.2]
  have htheta_one : Tendsto (fun ε => thetaQ (qc + ε) (uε ε)) (𝓝[>] 0) (𝓝 1) := by
    have hw_neg2 : Tendsto (fun ε => (1 + uε ε) ^ (qc + ε - 2)) (𝓝[>] 0) (𝓝 0) := by
      have hinv : Tendsto (fun ε => (1 + uε ε)⁻¹) (𝓝[>] 0) (𝓝 0) :=
        tendsto_inv_atTop_zero.comp h1u_top
      have heq : (fun ε => (1 + uε ε) ^ (qc + ε - 2)) =ᶠ[𝓝[>] (0 : ℝ)]
          (fun ε => (1 + uε ε) ^ (qc + ε - 1) * (1 + uε ε)⁻¹) := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hw : 0 < 1 + uε ε := by linarith [huε_pos ε hε]
        rw [← Real.rpow_neg_one (1 + uε ε), ← Real.rpow_add hw]; congr 1; ring
      rw [tendsto_congr' heq]
      simpa only [mul_zero] using hw_neg_zero.mul hinv
    have hA1 : Tendsto (fun ε => (2 - (qc + ε)) * (1 + uε ε) ^ (qc + ε - 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ)).sub hq_lim).mul hw_neg_zero
    have hA2 : Tendsto (fun ε => (1 - (qc + ε)) * (1 + uε ε) ^ (qc + ε - 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (1 : ℝ)).sub hq_lim).mul hw_neg2
    simpa only [thetaQ, sub_zero, add_zero] using (tendsto_const_nhds (x := (1 : ℝ)).sub hA1).add hA2
  have heps_R : Tendsto (fun ε => ε * shR (qc + ε) (uε ε)) (𝓝[>] 0) (𝓝 (tstar / d)) := by
    have heq : (fun ε => ε * shR (qc + ε) (uε ε)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε => (1 - (qc + ε)) * (ε * (1 + uε ε) ^ (qc + ε)) +
          ε * ((qc + ε) * (1 + uε ε) ^ (qc + ε - 1) - 1)) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hw : 0 < 1 + uε ε := by linarith [huε_pos ε hε]
      have hrel := shifted_power_relations (qc + ε) (uε ε) (by linarith)
      have hR : shR (qc + ε) (uε ε) = (1 - (qc + ε)) * (1 + uε ε) ^ (qc + ε) +
          (qc + ε) * (1 + uε ε) ^ (qc + ε - 1) - 1 := by
        simp only [shR]; rw [hrel.1, hrel.2]; ring
      rw [hR]; ring
    rw [tendsto_congr' heq]
    have h1 : Tendsto (fun ε => (1 - (qc + ε)) * (ε * (1 + uε ε) ^ (qc + ε))) (𝓝[>] 0)
        (𝓝 ((1 - qc) * tstar)) :=
      (tendsto_const_nhds.sub hq_lim).mul heps_wq
    have h2 : Tendsto (fun ε => ε * ((qc + ε) * (1 + uε ε) ^ (qc + ε - 1) - 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using tendsto_id_nhdsGT_zero.mul ((hq_lim.mul hw_neg_zero).sub tendsto_const_nhds)
    have hval : (1 - qc) * tstar + 0 = tstar / d := by rw [h1mqc]; ring
    simpa only [hval] using h1.add h2
  have hQ_lim : Tendsto (fun ε => Qq d (shifted (qc + ε)) (shifted1 (qc + ε)) (shifted2 (qc + ε)) (uε ε))
      (𝓝[>] 0) (𝓝 (((d : ℝ) - 1) ^ 2)) := by
    have heq : (fun ε => Qq d (shifted (qc + ε)) (shifted1 (qc + ε)) (shifted2 (qc + ε)) (uε ε)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε => (d : ℝ) * ((qc + ε) * thetaQ (qc + ε) (uε ε) + ε * shR (qc + ε) (uε ε))) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hsub := shA_sub_q_shR_eq (qc + ε) (uε ε) (huε_pos ε hε)
      simp only [Qq, Aq_shifted, Rq_shifted]
      have hdqc : (d : ℝ) * qc = (d : ℝ) - 1 := by simp only [qc]; field_simp
      linear_combination (d : ℝ) * hsub + (shR (qc + ε) (uε ε)) * hdqc
    rw [tendsto_congr' heq]
    have hlim := ((hq_lim.mul htheta_one).add heps_R).const_mul (d : ℝ)
    have hval : (d : ℝ) * (qc * 1 + tstar / d) = ((d : ℝ) - 1) ^ 2 := by
      simp only [qc, tstar]; field_simp [hd_pos.ne']; ring
    rwa [hval] at hlim
  have heq : (fun ε => ε ^ p *
      (shR (qc + ε) (uε ε) * ((d : ℝ) * shR (qc + ε) (uε ε) - 4 * shA (qc + ε) (uε ε)) /
        (uε ε * Qq d (shifted (qc + ε)) (shifted1 (qc + ε)) (shifted2 (qc + ε)) (uε ε)))) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => (ε * shR (qc + ε) (uε ε)) *
        (((d : ℝ) - 4 * (qc + ε)) * (ε * shR (qc + ε) (uε ε)) -
          4 * ε * ((qc + ε) * thetaQ (qc + ε) (uε ε))) /
        (α * Qq d (shifted (qc + ε)) (shifted1 (qc + ε)) (shifted2 (qc + ε)) (uε ε))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    have hsub := shA_sub_q_shR_eq (qc + ε) (uε ε) (huε_pos ε hε')
    have h4 : (d : ℝ) * shR (qc + ε) (uε ε) - 4 * shA (qc + ε) (uε ε) =
        ((d : ℝ) - 4 * (qc + ε)) * shR (qc + ε) (uε ε) - 4 * ((qc + ε) * thetaQ (qc + ε) (uε ε)) := by
      linarith
    have hpow_cancel : ε ^ p / ε ^ (-((d : ℝ) / ((d : ℝ) - 1))) = ε ^ 2 := by
      rw [← Real.rpow_sub hε']
      have hexp : p - -((d : ℝ) / ((d : ℝ) - 1)) = 2 := by
        simp only [p]; field_simp [hd1_pos.ne']; ring
      rw [hexp, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp only [uε]
    rw [h4]
    have hεp_ne : ε ^ (-((d : ℝ) / ((d : ℝ) - 1))) ≠ 0 := (Real.rpow_pos_of_pos hε' _).ne'
    calc
      ε ^ p * (shR (qc + ε) (uε ε) *
          (((d : ℝ) - 4 * (qc + ε)) * shR (qc + ε) (uε ε) - 4 * ((qc + ε) * thetaQ (qc + ε) (uε ε))) /
          (α * ε ^ (-((d : ℝ) / ((d : ℝ) - 1))) *
            Qq d (shifted (qc + ε)) (shifted1 (qc + ε)) (shifted2 (qc + ε)) (α * ε ^ (-((d : ℝ) / ((d : ℝ) - 1))))))
          = (ε ^ p / ε ^ (-((d : ℝ) / ((d : ℝ) - 1)))) *
            (shR (qc + ε) (uε ε) *
              (((d : ℝ) - 4 * (qc + ε)) * shR (qc + ε) (uε ε) - 4 * ((qc + ε) * thetaQ (qc + ε) (uε ε)))) /
            (α * Qq d (shifted (qc + ε)) (shifted1 (qc + ε)) (shifted2 (qc + ε)) (α * ε ^ (-((d : ℝ) / ((d : ℝ) - 1))))) := by
            field_simp [hεp_ne]
      _ = (ε * shR (qc + ε) (uε ε)) *
            (((d : ℝ) - 4 * (qc + ε)) * (ε * shR (qc + ε) (uε ε)) -
              4 * ε * ((qc + ε) * thetaQ (qc + ε) (uε ε))) /
            (α * Qq d (shifted (qc + ε)) (shifted1 (qc + ε)) (shifted2 (qc + ε)) (α * ε ^ (-((d : ℝ) / ((d : ℝ) - 1))))) := by
            rw [hpow_cancel]; ring
  rw [tendsto_congr' heq]
  have hnum : Tendsto (fun ε => (ε * shR (qc + ε) (uε ε)) *
      (((d : ℝ) - 4 * (qc + ε)) * (ε * shR (qc + ε) (uε ε)) -
        4 * ε * ((qc + ε) * thetaQ (qc + ε) (uε ε)))) (𝓝[>] 0)
      (𝓝 ((tstar / d) * (((d : ℝ) - 4 * qc) * (tstar / d) - 0))) :=
    heps_R.mul (((tendsto_const_nhds.sub (hq_lim.const_mul 4)).mul heps_R).sub
      (by simpa only [mul_zero, zero_mul] using (tendsto_id_nhdsGT_zero.const_mul 4).mul (hq_lim.mul htheta_one)))
  have hden : Tendsto (fun ε => α * Qq d (shifted (qc + ε)) (shifted1 (qc + ε)) (shifted2 (qc + ε)) (uε ε))
      (𝓝[>] 0) (𝓝 (α * ((d : ℝ) - 1) ^ 2)) := hQ_lim.const_mul α
  have hdiv := hnum.div hden (mul_ne_zero hα_pos.ne' (pow_ne_zero 2 hd1_pos.ne'))
  have hval : (tstar / d) * (((d : ℝ) - 4 * qc) * (tstar / d) - 0) / (α * ((d : ℝ) - 1) ^ 2) =
      blowupConst d := by
    have hd4 : (d : ℝ) - 4 * qc = ((d : ℝ) - 2) ^ 2 / d := by simp only [qc]; field_simp; ring
    have hα_split : α = ((d : ℝ) - 1) ^ ((d : ℝ) / ((d : ℝ) - 1)) *
        ((d : ℝ) - 2) ^ ((d : ℝ) / ((d : ℝ) - 1)) :=
      Real.mul_rpow hd1_pos.le hd2_pos.le
    rw [sub_zero, hd4, hα_split]
    simp only [tstar, blowupConst]
    have hd2_pow : ((d : ℝ) - 2) ^ 4 / ((d : ℝ) - 2) ^ ((d : ℝ) / ((d : ℝ) - 1)) =
        ((d : ℝ) - 2) ^ ((3 * (d : ℝ) - 4) / ((d : ℝ) - 1)) := by
      rw [← Real.rpow_natCast ((d : ℝ) - 2) 4, Nat.cast_ofNat, ← Real.rpow_sub hd2_pos]
      congr 1; field_simp [hd1_pos.ne']; ring
    have h1ne : ((d : ℝ) - 1) ^ ((d : ℝ) / ((d : ℝ) - 1)) ≠ 0 := (Real.rpow_pos_of_pos hd1_pos _).ne'
    have h2ne : ((d : ℝ) - 2) ^ ((d : ℝ) / ((d : ℝ) - 1)) ≠ 0 := (Real.rpow_pos_of_pos hd2_pos _).ne'
    calc
      ((d : ℝ) - 1) * ((d : ℝ) - 2) / d * (((d : ℝ) - 2) ^ 2 / d * (((d : ℝ) - 1) * ((d : ℝ) - 2) / d)) /
          (((d : ℝ) - 1) ^ ((d : ℝ) / ((d : ℝ) - 1)) * ((d : ℝ) - 2) ^ ((d : ℝ) / ((d : ℝ) - 1)) * ((d : ℝ) - 1) ^ 2)
          = (((d : ℝ) - 2) ^ 4 / ((d : ℝ) - 2) ^ ((d : ℝ) / ((d : ℝ) - 1))) /
            ((d : ℝ) ^ 3 * ((d : ℝ) - 1) ^ ((d : ℝ) / ((d : ℝ) - 1))) := by
            field_simp [hd_pos.ne', hd1_pos.ne', h1ne, h2ne]
      _ = ((d : ℝ) - 2) ^ ((3 * (d : ℝ) - 4) / ((d : ℝ) - 1)) /
            ((d : ℝ) ^ 3 * ((d : ℝ) - 1) ^ ((d : ℝ) / ((d : ℝ) - 1))) := by rw [hd2_pow]
  rwa [hval] at hdiv

private noncomputable def blowupU (d : ℕ) (θ ε : ℝ) : ℝ :=
  let qc := ((d : ℝ) - 1) / (d : ℝ)
  let q := qc + ε
  let pq := (2 * q - 1) / q
  max ((d : ℝ) - 4 * q) 0 * (1 - q) ^ (1 / q) / (d : ℝ) *
    ((1 - pq) / (q * (1 - θ))) ^ (1 - pq) * (pq / ε) ^ pq

private lemma shifted_blowup_upper_lms {d : ℕ} (hd : 3 ≤ d) {θ M ε : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hM_pos : 0 < M)
    (hM_big : 2 * (1 + M) ^ (-(1 / (2 * (d : ℝ)))) ≤ θ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / (2 * (d : ℝ))) :
    LMSCondition d (-2 * (((d : ℝ) - 1) / (d : ℝ) + ε) -
      max (M * (1 + M) ^ 2 / (((d : ℝ) - 1) / (d : ℝ))) (blowupU d θ ε))
      (shifted (((d : ℝ) - 1) / (d : ℝ) + ε)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by positivity
  set qc : ℝ := ((d : ℝ) - 1) / (d : ℝ)
  have hqc0 : 0 < qc := div_pos (by linarith) hd_pos
  have h1mqc : 1 - qc = 1 / (d : ℝ) := by simp only [qc]; field_simp; ring
  have h1mθ : 0 < 1 - θ := sub_pos.2 hθ1
  set q : ℝ := qc + ε
  have hq_half : 1 / 2 < q := by
    have : (1 / 2 : ℝ) < qc := by simp only [qc]; rw [div_lt_div_iff₀ (by norm_num) hd_pos]; linarith
    linarith
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by
    have : 1 / (2 * (d : ℝ)) < 1 / (d : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hd_pos]; linarith
    linarith
  have h1mq : 0 < 1 - q := by linarith
  set C_small : ℝ := M * (1 + M) ^ 2 / qc
  set lam : ℝ := -2 * q - max C_small (blowupU d θ ε)
  have hP_nn : 0 ≤ max C_small (blowupU d θ ε) := le_trans (by positivity : 0 ≤ C_small) (le_max_left _ _)
  change LMSCondition d lam (shifted q)
  refine ex_reduced_sufficient (by omega : d ≠ 0)
    (fun u hu => hasDerivAt_shifted q u (by linarith))
    (fun u hu => hasDerivAt_shifted1 q u (by linarith))
    (fun u hu => by rw [Rq_shifted]; exact mul_nonneg (by linarith) (shR_pos hq0 hq1 hu).le)
    (fun u hu => ?_)
  have hR_pos : 0 < shR q u := shR_pos hq0 hq1 hu
  have hsub := shA_sub_q_shR_eq q u hu
  have hth_sq := thetaQ_ge_sq hq0 hq1 hu
  have hth_pos : 0 < thetaQ q u := lt_of_lt_of_le (by positivity) hth_sq
  have hQ_eq : Qq d (shifted q) (shifted1 q) (shifted2 q) u =
      (d : ℝ) * (q * thetaQ q u + ε * shR q u) := by
    simp only [Qq, Aq_shifted, Rq_shifted]
    have hdqc : (d : ℝ) * qc = (d : ℝ) - 1 := by simp only [qc]; field_simp
    linear_combination (d : ℝ) * hsub + (shR q u) * hdqc
  have hQ_pos : 0 < Qq d (shifted q) (shifted1 q) (shifted2 q) u := by
    rw [hQ_eq]; positivity
  have h2E : max C_small (blowupU d θ ε) ≤ 2 * shifted1 q u - lam := by
    have h1 : -q ≤ shifted1 q u := by
      simp only [shifted1]
      have : (1 + u) ^ (q - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      nlinarith
    simp only [lam]; linarith
  have hT_nn : 0 ≤ Tq lam (shifted1 q) (shifted2 q) u := by
    simp only [Tq, Aq_shifted]
    have hA_nn : 0 ≤ shA q u := by simp only [shA]; positivity
    have : 0 ≤ u * (2 * shifted1 q u - lam) := mul_nonneg hu.le (le_trans hP_nn h2E)
    linarith
  refine ⟨hQ_pos.le, ?_, hT_nn⟩
  have h4 : shR q u * ((d : ℝ) * shR q u - 4 * shA q u) ≤ max ((d : ℝ) - 4 * q) 0 * shR q u ^ 2 := by
    have hdiff : (d : ℝ) * shR q u - 4 * shA q u = ((d : ℝ) - 4 * q) * shR q u - 4 * q * thetaQ q u := by
      linarith
    rw [hdiff]
    have hle : ((d : ℝ) - 4 * q) * shR q u - 4 * q * thetaQ q u ≤ max ((d : ℝ) - 4 * q) 0 * shR q u := by
      have h1 : ((d : ℝ) - 4 * q) * shR q u ≤ max ((d : ℝ) - 4 * q) 0 * shR q u :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hR_pos.le
      have h2 : 0 ≤ 4 * q * thetaQ q u := by positivity
      linarith
    calc
      shR q u * (((d : ℝ) - 4 * q) * shR q u - 4 * q * thetaQ q u)
          ≤ shR q u * (max ((d : ℝ) - 4 * q) 0 * shR q u) :=
            mul_le_mul_of_nonneg_left hle hR_pos.le
      _ = max ((d : ℝ) - 4 * q) 0 * shR q u ^ 2 := by ring
  suffices hpen : shR q u * ((d : ℝ) * shR q u - 4 * shA q u) ≤
      max C_small (blowupU d θ ε) * (u * Qq d (shifted q) (shifted1 q) (shifted2 q) u) by
    simp only [Fq, Aq_shifted, Rq_shifted]
    have hmul := mul_le_mul_of_nonneg_right h2E (mul_pos hu hQ_pos).le
    linarith
  rcases le_or_gt u M with huM | huM
  · have hR_le : shR q u ≤ (1 - q) * u ^ 2 := shR_le_one_sub_q_sq hq0 hq1 hu
    have hQ_ge : (d : ℝ) * qc * ((1 - q) ^ 2 * (u / (1 + u)) ^ 2) ≤
        Qq d (shifted q) (shifted1 q) (shifted2 q) u := by
      rw [hQ_eq]
      have h1 : qc * ((1 - q) ^ 2 * (u / (1 + u)) ^ 2) ≤ q * thetaQ q u :=
        mul_le_mul (by linarith) hth_sq (by positivity) hq0.le
      have h2 : 0 ≤ ε * shR q u := by positivity
      nlinarith
    have hstep1 : shR q u * ((d : ℝ) * shR q u - 4 * shA q u) ≤ (d : ℝ) * ((1 - q) * u ^ 2) ^ 2 := by
      have hA_nn : 0 ≤ shA q u := by simp only [shA]; positivity
      have h1 : shR q u * ((d : ℝ) * shR q u - 4 * shA q u) ≤ (d : ℝ) * shR q u ^ 2 := by nlinarith
      have h2 : shR q u ^ 2 ≤ ((1 - q) * u ^ 2) ^ 2 := pow_le_pow_left₀ hR_pos.le hR_le 2
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hd_pos.le)
    have hstep2 : (d : ℝ) * ((1 - q) * u ^ 2) ^ 2 ≤
        C_small * (u * ((d : ℝ) * qc * ((1 - q) ^ 2 * (u / (1 + u)) ^ 2))) := by
      have h1u : 1 + u ≤ 1 + M := by linarith
      have h1u_sq : (1 + u) ^ 2 ≤ (1 + M) ^ 2 := pow_le_pow_left₀ (by linarith) h1u 2
      have halg : u * (1 + u) ^ 2 ≤ M * (1 + M) ^ 2 :=
        mul_le_mul huM h1u_sq (sq_nonneg _) hM_pos.le
      have hCeq : C_small * (u * ((d : ℝ) * qc * ((1 - q) ^ 2 * (u / (1 + u)) ^ 2))) =
          (M * (1 + M) ^ 2) * (d : ℝ) * (1 - q) ^ 2 * u ^ 3 / (1 + u) ^ 2 := by
        simp only [C_small]; field_simp [hqc0.ne', (show (0 : ℝ) < 1 + u by linarith).ne']
      rw [hCeq, le_div_iff₀ (sq_pos_of_pos (show (0 : ℝ) < 1 + u by linarith))]
      have hlhs : (d : ℝ) * ((1 - q) * u ^ 2) ^ 2 * (1 + u) ^ 2 =
          (u * (1 + u) ^ 2) * ((d : ℝ) * (1 - q) ^ 2 * u ^ 3) := by ring
      have hrhs : M * (1 + M) ^ 2 * (d : ℝ) * (1 - q) ^ 2 * u ^ 3 =
          (M * (1 + M) ^ 2) * ((d : ℝ) * (1 - q) ^ 2 * u ^ 3) := by ring
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_right halg (by positivity)
    have hstep3 : C_small * (u * ((d : ℝ) * qc * ((1 - q) ^ 2 * (u / (1 + u)) ^ 2))) ≤
        max C_small (blowupU d θ ε) * (u * Qq d (shifted q) (shifted1 q) (shifted2 q) u) :=
      mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_left hQ_ge hu.le) (by positivity) hP_nn
    linarith
  · have hth_ge : 1 - θ ≤ thetaQ q u := by
      have h1u : 1 + M < 1 + u := by linarith
      have hq_exp : q - 1 ≤ -(1 / (2 * (d : ℝ))) := by
        have : q - 1 = ε - 1 / (d : ℝ) := by simp only [q, qc]; field_simp; ring
        have h2 : 1 / (2 * (d : ℝ)) - 1 / (d : ℝ) = -(1 / (2 * (d : ℝ))) := by
          field_simp [hd_pos.ne']; ring
        linarith
      have hpow1 : (1 + u) ^ (q - 1) ≤ (1 + M) ^ (-(1 / (2 * (d : ℝ)))) :=
        (Real.rpow_le_rpow_of_nonpos (by linarith) h1u.le (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hq_exp)
      have hpow2_nn : 0 ≤ (1 - q) * (1 + u) ^ (q - 2) :=
        mul_nonneg h1mq.le (Real.rpow_nonneg (by linarith) _)
      have h2mq : (2 - q) * (1 + u) ^ (q - 1) ≤ 2 * (1 + M) ^ (-(1 / (2 * (d : ℝ)))) :=
        mul_le_mul (by linarith) hpow1 (Real.rpow_nonneg (by linarith) _) (by norm_num)
      simp only [thetaQ]
      linarith
    have hR_lt := shR_lt_one_sub_q_rpow hq0 hq1 hu
    set r : ℝ := shR q u
    set pq : ℝ := (2 * q - 1) / q
    have hpq0 : 0 < pq := div_pos (by linarith) hq0
    have hpq1 : pq < 1 := (div_lt_one hq0).2 (by linarith)
    have hu_low : (r / (1 - q)) ^ (1 / q) ≤ u := by
      have hdiv : r / (1 - q) ≤ u ^ q := (div_le_iff₀ h1mq).2 (by linarith)
      have hrpow := Real.rpow_le_rpow (div_nonneg hR_pos.le h1mq.le) hdiv (div_nonneg zero_le_one hq0.le)
      rw [← Real.rpow_mul hu.le, mul_one_div_cancel hq0.ne', Real.rpow_one] at hrpow
      exact hrpow
    have hamgm : (q * (1 - θ) / (1 - pq)) ^ (1 - pq) * (ε * r / pq) ^ pq ≤
        q * (1 - θ) + ε * r := by
      have hgm := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ 1 - pq by linarith) hpq0.le
        (show 0 ≤ q * (1 - θ) / (1 - pq) by positivity) (show 0 ≤ ε * r / pq by positivity)
        (by ring : (1 - pq) + pq = 1)
      have h1 : (1 - pq) * (q * (1 - θ) / (1 - pq)) = q * (1 - θ) :=
        mul_div_cancel₀ _ (sub_ne_zero.2 hpq1.ne')
      have h2 : pq * (ε * r / pq) = ε * r := mul_div_cancel₀ _ hpq0.ne'
      linarith
    have hQ_ge : (d : ℝ) * ((q * (1 - θ) / (1 - pq)) ^ (1 - pq) * (ε * r / pq) ^ pq) ≤
        Qq d (shifted q) (shifted1 q) (shifted2 q) u := by
      rw [hQ_eq]
      have h1 : q * (1 - θ) ≤ q * thetaQ q u := mul_le_mul_of_nonneg_left hth_ge hq0.le
      exact mul_le_mul_of_nonneg_left (by linarith) hd_pos.le
    have huQ_ge : (r / (1 - q)) ^ (1 / q) *
        ((d : ℝ) * ((q * (1 - θ) / (1 - pq)) ^ (1 - pq) * (ε * r / pq) ^ pq)) ≤
        u * Qq d (shifted q) (shifted1 q) (shifted2 q) u :=
      mul_le_mul hu_low hQ_ge (by positivity) hu.le
    have hU_eq : blowupU d θ ε * ((r / (1 - q)) ^ (1 / q) *
        ((d : ℝ) * ((q * (1 - θ) / (1 - pq)) ^ (1 - pq) * (ε * r / pq) ^ pq))) =
        max ((d : ℝ) - 4 * q) 0 * r ^ 2 := by
      change max ((d : ℝ) - 4 * q) 0 * (1 - q) ^ (1 / q) / (d : ℝ) *
          ((1 - pq) / (q * (1 - θ))) ^ (1 - pq) * (pq / ε) ^ pq *
          ((r / (1 - q)) ^ (1 / q) *
            ((d : ℝ) * ((q * (1 - θ) / (1 - pq)) ^ (1 - pq) * (ε * r / pq) ^ pq))) =
          max ((d : ℝ) - 4 * q) 0 * r ^ 2
      have hinv1 : ((1 - pq) / (q * (1 - θ))) ^ (1 - pq) * (q * (1 - θ) / (1 - pq)) ^ (1 - pq) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        have h1 : (1 - pq) / (q * (1 - θ)) * (q * (1 - θ) / (1 - pq)) = 1 := by
          field_simp [(sub_pos.2 hpq1).ne', hq0.ne', h1mθ.ne']
        rw [h1, Real.one_rpow]
      have hinv2 : (pq / ε) ^ pq * (ε * r / pq) ^ pq = r ^ pq := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        have h1 : pq / ε * (ε * r / pq) = r := by field_simp [hpq0.ne', hε0.ne']
        rw [h1]
      have hr_pow : (1 - q) ^ (1 / q) * (r / (1 - q)) ^ (1 / q) * r ^ pq = r ^ 2 := by
        rw [Real.div_rpow hR_pos.le h1mq.le,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos h1mq _).ne', ← Real.rpow_add hR_pos]
        have hexp : 1 / q + pq = 2 := by simp only [pq]; field_simp [hq0.ne']; ring
        rw [hexp, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc
        max ((d : ℝ) - 4 * q) 0 * (1 - q) ^ (1 / q) / (d : ℝ) *
            ((1 - pq) / (q * (1 - θ))) ^ (1 - pq) * (pq / ε) ^ pq *
            ((r / (1 - q)) ^ (1 / q) *
              ((d : ℝ) * ((q * (1 - θ) / (1 - pq)) ^ (1 - pq) * (ε * r / pq) ^ pq)))
            = max ((d : ℝ) - 4 * q) 0 * ((d : ℝ) / (d : ℝ)) *
              (((1 - pq) / (q * (1 - θ))) ^ (1 - pq) * (q * (1 - θ) / (1 - pq)) ^ (1 - pq)) *
              ((1 - q) ^ (1 / q) * (r / (1 - q)) ^ (1 / q) * ((pq / ε) ^ pq * (ε * r / pq) ^ pq)) := by
              ring
        _ = max ((d : ℝ) - 4 * q) 0 * r ^ 2 := by
              rw [div_self hd_pos.ne', hinv1, hinv2, hr_pow, mul_one, mul_one]
    have hstep : max ((d : ℝ) - 4 * q) 0 * r ^ 2 ≤
        max C_small (blowupU d θ ε) * (u * Qq d (shifted q) (shifted1 q) (shifted2 q) u) := by
      rw [← hU_eq]
      exact mul_le_mul (le_max_right _ _) huQ_ge (by positivity) hP_nn
    exact le_trans h4 hstep

private lemma shifted_blowup_upper_lim {d : ℕ} (hd : 3 ≤ d) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Tendsto (fun ε : ℝ => ε ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) * blowupU d θ ε) (𝓝[>] 0)
      (𝓝 ((1 - θ) ^ (-(1 / ((d : ℝ) - 1))) * blowupConst d)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  set qc : ℝ := ((d : ℝ) - 1) / (d : ℝ)
  set p : ℝ := ((d : ℝ) - 2) / ((d : ℝ) - 1)
  have hqc0 : 0 < qc := div_pos hd1_pos hd_pos
  have hqc1 : qc < 1 := (div_lt_one hd_pos).2 (by linarith)
  have hp0 : 0 < p := div_pos hd2_pos hd1_pos
  have hp1 : p < 1 := (div_lt_one hd1_pos).2 (by linarith)
  have h1mqc : 1 - qc = 1 / (d : ℝ) := by simp only [qc]; field_simp; ring
  have h1mθ : 0 < 1 - θ := sub_pos.2 hθ1
  let A : ℝ → ℝ := fun ε =>
    let q := qc + ε
    let pq := (2 * q - 1) / q
    max ((d : ℝ) - 4 * q) 0 * (1 - q) ^ (1 / q) / (d : ℝ) *
      ((1 - pq) / (q * (1 - θ))) ^ (1 - pq) * pq ^ pq
  have heq : (fun ε => ε ^ p * blowupU d θ ε) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => ε ^ (p - (2 * (qc + ε) - 1) / (qc + ε)) * A ε) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (2 * (d : ℝ)))] with ε hε
    set q := qc + ε
    have hq_half : 1 / 2 < q := by
      have : (1 / 2 : ℝ) < qc := by simp only [qc]; rw [div_lt_div_iff₀ (by norm_num) hd_pos]; linarith
      linarith [hε.1]
    have hpq_pos : 0 < (2 * q - 1) / q := div_pos (by linarith) (by linarith)
    simp only [blowupU, A]
    rw [Real.div_rpow hpq_pos.le hε.1.le, Real.rpow_sub hε.1]
    ring
  rw [tendsto_congr' heq]
  have hpow_one : Tendsto (fun ε => ε ^ (p - (2 * (qc + ε) - 1) / (qc + ε))) (𝓝[>] 0) (𝓝 1) := by
    have hlog0 : Tendsto (fun ε => (p - (2 * (qc + ε) - 1) / (qc + ε)) * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
      have heq' : (fun ε => (p - (2 * (qc + ε) - 1) / (qc + ε)) * Real.log ε) =ᶠ[𝓝[>] (0 : ℝ)]
          (fun ε => -((d : ℝ) / (((d : ℝ) - 1) * (qc + ε))) * (ε * Real.log ε)) := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε' : 0 < ε := hε
        have hq_pos : 0 < qc + ε := by linarith
        have hd_add : (d : ℝ) - 1 + (d : ℝ) * ε ≠ 0 := by nlinarith
        have hdiff : p - (2 * (qc + ε) - 1) / (qc + ε) =
            -((d : ℝ) / (((d : ℝ) - 1) * (qc + ε))) * ε := by
          simp only [p, qc]; field_simp [hd_pos.ne', hd1_pos.ne', hq_pos.ne', hd_add]; ring
        rw [hdiff]; ring
      rw [tendsto_congr' heq']
      have hq_lim : Tendsto (fun ε : ℝ => qc + ε) (𝓝[>] 0) (𝓝 qc) := by
        simpa only [add_zero] using tendsto_id_nhdsGT_zero.const_add qc
      have hcoef : Tendsto (fun ε : ℝ => -((d : ℝ) / (((d : ℝ) - 1) * (qc + ε)))) (𝓝[>] 0)
          (𝓝 (-((d : ℝ) / (((d : ℝ) - 1) * qc)))) :=
        ((tendsto_const_nhds.div (hq_lim.const_mul ((d : ℝ) - 1))
          (mul_ne_zero hd1_pos.ne' hqc0.ne')).neg)
      simpa only [mul_zero] using hcoef.mul tendsto_mul_log_zero
    have heq' : (fun ε => ε ^ (p - (2 * (qc + ε) - 1) / (qc + ε))) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε => Real.exp ((p - (2 * (qc + ε) - 1) / (qc + ε)) * Real.log ε)) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [Real.rpow_def_of_pos hε]; ring_nf
    rw [tendsto_congr' heq']
    have hc := (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp hlog0
    simpa only [Function.comp_def, Real.exp_zero] using hc
  have hA_cont : ContinuousAt A 0 := by
    have hq0_at : qc + (0 : ℝ) = qc := add_zero qc
    have hpq0_at : (2 * qc - 1) / qc = p := by
      simp only [qc, p]; field_simp [hd_pos.ne', hd1_pos.ne']; ring
    have hq_c : ContinuousAt (fun ε : ℝ => qc + ε) 0 := continuousAt_const.add continuousAt_id
    have hpq_c : ContinuousAt (fun ε : ℝ => (2 * (qc + ε) - 1) / (qc + ε)) 0 :=
      ((hq_c.const_mul 2).sub continuousAt_const).div hq_c (by rw [hq0_at]; exact hqc0.ne')
    have h1_c : ContinuousAt (fun ε : ℝ => max ((d : ℝ) - 4 * (qc + ε)) 0) 0 :=
      (continuousAt_const.sub (hq_c.const_mul 4)).max continuousAt_const
    have h2_c : ContinuousAt (fun ε : ℝ => (1 - (qc + ε)) ^ (1 / (qc + ε))) 0 :=
      (continuousAt_const.sub hq_c).rpow (continuousAt_const.div hq_c (by rw [hq0_at]; exact hqc0.ne'))
        (Or.inl (by simp only [Pi.sub_apply, hq0_at]; exact (sub_pos.2 hqc1).ne'))
    have h3_c : ContinuousAt (fun ε : ℝ =>
        ((1 - (2 * (qc + ε) - 1) / (qc + ε)) / ((qc + ε) * (1 - θ))) ^
          (1 - (2 * (qc + ε) - 1) / (qc + ε))) 0 := by
      refine ((continuousAt_const.sub hpq_c).div (hq_c.mul continuousAt_const)
        (by simp only [Pi.mul_apply, hq0_at]; exact (mul_pos hqc0 h1mθ).ne')).rpow
        (continuousAt_const.sub hpq_c) (Or.inl ?_)
      simp only [Pi.div_apply, Pi.sub_apply, Pi.mul_apply, hq0_at, hpq0_at]
      exact (div_pos (sub_pos.2 hp1) (mul_pos hqc0 h1mθ)).ne'
    have h4_c : ContinuousAt (fun ε : ℝ =>
        ((2 * (qc + ε) - 1) / (qc + ε)) ^ ((2 * (qc + ε) - 1) / (qc + ε))) 0 := by
      refine hpq_c.rpow hpq_c (Or.inl ?_)
      rw [hq0_at, hpq0_at]; exact hp0.ne'
    exact (((h1_c.mul h2_c).div_const (d : ℝ)).mul h3_c).mul h4_c
  have hA_val : A 0 = (1 - θ) ^ (-(1 / ((d : ℝ) - 1))) * blowupConst d := by
    simp only [A, add_zero]
    have hpq_eq : (2 * qc - 1) / qc = p := by
      simp only [qc, p]; field_simp [hd_pos.ne', hd1_pos.ne']; ring
    have h1mp : 1 - p = 1 / ((d : ℝ) - 1) := by
      simp only [p]; field_simp [hd1_pos.ne']; ring
    have h1qc : 1 / qc = (d : ℝ) / ((d : ℝ) - 1) := by
      simp only [qc]; field_simp [hd_pos.ne', hd1_pos.ne']
    have hd4 : (d : ℝ) - 4 * qc = ((d : ℝ) - 2) ^ 2 / d := by
      simp only [qc]; field_simp [hd_pos.ne']; ring
    have hd4_nn : 0 ≤ (d : ℝ) - 4 * qc := by rw [hd4]; positivity
    rw [hpq_eq, max_eq_left hd4_nn, hd4, h1mqc, h1qc, h1mp]
    have hfac1 : (1 / (d : ℝ)) ^ ((d : ℝ) / ((d : ℝ) - 1)) =
        ((d : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)))⁻¹ := by
      rw [one_div, Real.inv_rpow hd_pos.le]
    have hfac2 : (1 / ((d : ℝ) - 1) / (qc * (1 - θ))) ^ (1 / ((d : ℝ) - 1)) =
        (d : ℝ) ^ (1 / ((d : ℝ) - 1)) /
          (((d : ℝ) - 1) ^ (2 / ((d : ℝ) - 1)) * (1 - θ) ^ (1 / ((d : ℝ) - 1))) := by
      have harg : 1 / ((d : ℝ) - 1) / (qc * (1 - θ)) = (d : ℝ) / (((d : ℝ) - 1) ^ 2 * (1 - θ)) := by
        simp only [qc]; field_simp [hd_pos.ne', hd1_pos.ne', h1mθ.ne']
      rw [harg, Real.div_rpow hd_pos.le (by positivity),
        Real.mul_rpow (sq_nonneg _) h1mθ.le,
        ← Real.rpow_natCast ((d : ℝ) - 1) 2, Nat.cast_ofNat, ← Real.rpow_mul hd1_pos.le,
        show (2 : ℝ) * (1 / ((d : ℝ) - 1)) = 2 / ((d : ℝ) - 1) by ring]
    have hfac3 : p ^ p = ((d : ℝ) - 2) ^ p / ((d : ℝ) - 1) ^ p :=
      Real.div_rpow hd2_pos.le hd1_pos.le p
    rw [hfac1, hfac2, hfac3]
    have hd_comb : (d : ℝ) ^ (1 / ((d : ℝ) - 1)) / (d : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) = (d : ℝ)⁻¹ := by
      rw [← Real.rpow_sub hd_pos]
      have : 1 / ((d : ℝ) - 1) - (d : ℝ) / ((d : ℝ) - 1) = -1 := by field_simp [hd1_pos.ne']; ring
      rw [this, Real.rpow_neg_one]
    have hd1_comb : ((d : ℝ) - 1) ^ (2 / ((d : ℝ) - 1)) * ((d : ℝ) - 1) ^ p =
        ((d : ℝ) - 1) ^ ((d : ℝ) / ((d : ℝ) - 1)) := by
      rw [← Real.rpow_add hd1_pos]
      congr 1; simp only [p]; field_simp [hd1_pos.ne']; ring
    have hd2_comb : ((d : ℝ) - 2) ^ 2 * ((d : ℝ) - 2) ^ p =
        ((d : ℝ) - 2) ^ ((3 * (d : ℝ) - 4) / ((d : ℝ) - 1)) := by
      rw [← Real.rpow_natCast ((d : ℝ) - 2) 2, Nat.cast_ofNat, ← Real.rpow_add hd2_pos]
      congr 1; simp only [p]; field_simp [hd1_pos.ne']; ring
    have hθ_inv : ((1 - θ) ^ (1 / ((d : ℝ) - 1)))⁻¹ = (1 - θ) ^ (-(1 / ((d : ℝ) - 1))) :=
      (Real.rpow_neg h1mθ.le _).symm
    simp only [blowupConst]
    have hd_pow_ne : (d : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
    have hd1_p1 : ((d : ℝ) - 1) ^ (2 / ((d : ℝ) - 1)) ≠ 0 := (Real.rpow_pos_of_pos hd1_pos _).ne'
    have hd1_p2 : ((d : ℝ) - 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hd1_pos _).ne'
    have hθ_p : (1 - θ) ^ (1 / ((d : ℝ) - 1)) ≠ 0 := (Real.rpow_pos_of_pos h1mθ _).ne'
    calc
      ((d : ℝ) - 2) ^ 2 / (d : ℝ) * ((d : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)))⁻¹ / (d : ℝ) *
          ((d : ℝ) ^ (1 / ((d : ℝ) - 1)) /
            (((d : ℝ) - 1) ^ (2 / ((d : ℝ) - 1)) * (1 - θ) ^ (1 / ((d : ℝ) - 1)))) *
          (((d : ℝ) - 2) ^ p / ((d : ℝ) - 1) ^ p)
          = ((1 - θ) ^ (1 / ((d : ℝ) - 1)))⁻¹ *
            ((((d : ℝ) - 2) ^ 2 * ((d : ℝ) - 2) ^ p) *
              ((d : ℝ) ^ (1 / ((d : ℝ) - 1)) / (d : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1))) /
              ((d : ℝ) ^ 2 * (((d : ℝ) - 1) ^ (2 / ((d : ℝ) - 1)) * ((d : ℝ) - 1) ^ p))) := by
            field_simp [hd_pos.ne', hd_pow_ne, hd1_p1, hd1_p2, hθ_p]
      _ = (1 - θ) ^ (-(1 / ((d : ℝ) - 1))) *
            (((d : ℝ) - 2) ^ ((3 * (d : ℝ) - 4) / ((d : ℝ) - 1)) /
              ((d : ℝ) ^ 3 * ((d : ℝ) - 1) ^ ((d : ℝ) / ((d : ℝ) - 1)))) := by
            rw [hθ_inv, hd2_comb, hd_comb, hd1_comb]
            field_simp [hd_pos.ne', (Real.rpow_pos_of_pos hd1_pos _).ne']
  have hA_lim : Tendsto A (𝓝[>] 0) (𝓝 ((1 - θ) ^ (-(1 / ((d : ℝ) - 1))) * blowupConst d)) := by
    rw [← hA_val]; exact hA_cont.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [one_mul] using hpow_one.mul hA_lim

/-- **Theorem A.1(b) (Exact Asymptotic Blow-Up Law as `q ↓ (d - 1)/d` in `d ≥ 3`).**
For every `d ≥ 3`, writing `Λ_max(d, q) = sSup {λ : ℝ | LMSCondition d λ (shifted q)}`:
`lim_{ε ↓ 0} ε^((d-2)/(d-1)) * (-Λ_max(d, (d-1)/d + ε)) = C_d`. -/
theorem shifted_blowup_asymptotic {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun ε : ℝ =>
      ε ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) *
        (-sSup {lam : ℝ | LMSCondition d lam (shifted (((d : ℝ) - 1) / (d : ℝ) + ε))}))
      (𝓝[>] 0) (𝓝 (blowupConst d)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  set qc : ℝ := ((d : ℝ) - 1) / (d : ℝ)
  set p : ℝ := ((d : ℝ) - 2) / ((d : ℝ) - 1)
  have hqc0 : 0 < qc := div_pos hd1_pos hd_pos
  have hp0 : 0 < p := div_pos hd2_pos hd1_pos
  have h1mqc : 1 - qc = 1 / (d : ℝ) := by simp only [qc]; field_simp; ring
  have hCd_pos : 0 < blowupConst d := by unfold blowupConst; positivity
  let S : ℝ → Set ℝ := fun ε => {lam : ℝ | LMSCondition d lam (shifted (qc + ε))}
  have hS_bdd : ∀ ε : ℝ, 0 < ε → ε < 1 / (d : ℝ) → BddAbove (S ε) := fun ε hε0 hε1 =>
    ⟨_, fun _ hlam => shifted_S_upper hd hε0 hε1 one_pos hlam⟩
  have hS_ne : ∀ ε : ℝ, 0 < ε → ε < 1 / (d : ℝ) → (S ε).Nonempty := by
    intro ε hε0 hε1
    have hq_lo : ((d : ℝ) - 1) / (d : ℝ) < qc + ε := by simp only [qc]; linarith
    have hq_hi : qc + ε < 1 := by linarith
    exact ⟨_, ex_shifted_a (by omega : d ≠ 0) hq_lo hq_hi⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    set α : ℝ := (((d : ℝ) - 1) * ((d : ℝ) - 2)) ^ ((d : ℝ) / ((d : ℝ) - 1))
    let uε : ℝ → ℝ := fun ε => α * ε ^ (-((d : ℝ) / ((d : ℝ) - 1)))
    have hJ_lim := shifted_blowup_lower_lim hd
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (d : ℝ)),
      hJ_lim.eventually (lt_mem_nhds ha)] with ε hε hJgt
    have hu_pos : 0 < uε ε := mul_pos (Real.rpow_pos_of_pos (mul_pos hd1_pos hd2_pos) _)
      (Real.rpow_pos_of_pos hε.1 _)
    have hsup_le := csSup_le (hS_ne ε hε.1 hε.2)
      (fun lam hlam => shifted_S_upper hd hε.1 hε.2 hu_pos hlam)
    have hsh1_neg : shifted1 (qc + ε) (uε ε) ≤ 0 := by
      simp only [shifted1]
      have h1 : 0 ≤ (qc + ε) * (1 + uε ε) ^ (qc + ε - 1) :=
        mul_nonneg (by linarith [hε.1]) (Real.rpow_nonneg (by linarith) _)
      linarith
    have hneg_ge : shR (qc + ε) (uε ε) * ((d : ℝ) * shR (qc + ε) (uε ε) - 4 * shA (qc + ε) (uε ε)) /
        (uε ε * Qq d (shifted (qc + ε)) (shifted1 (qc + ε)) (shifted2 (qc + ε)) (uε ε)) ≤ -sSup (S ε) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hneg_ge (Real.rpow_nonneg hε.1.le p)
    linarith
  · intro b hb
    have hθ_lim : Tendsto (fun θ : ℝ => (1 - θ) ^ (-(1 / ((d : ℝ) - 1))) * blowupConst d)
        (𝓝[>] 0) (𝓝 (blowupConst d)) := by
      have h1 : Tendsto (fun θ : ℝ => 1 - θ) (𝓝[>] 0) (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ)).sub tendsto_id_nhdsGT_zero)
      have h2 := ((continuousAt_id (x := (1 : ℝ))).rpow_const
        (p := -(1 / ((d : ℝ) - 1))) (Or.inl one_ne_zero)).tendsto.comp h1
      have h3 : Tendsto (fun θ : ℝ => (1 - θ) ^ (-(1 / ((d : ℝ) - 1)))) (𝓝[>] 0) (𝓝 1) := by
        simpa only [Function.comp_def, Real.one_rpow, id_eq] using h2
      simpa only [one_mul] using h3.mul_const (blowupConst d)
    obtain ⟨θ, hθ0, hθ1, hθ_lt⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
        (1 - θ) ^ (-(1 / ((d : ℝ) - 1))) * blowupConst d < b := by
      have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Ioo (0 : ℝ) 1 ∧
          (1 - θ) ^ (-(1 / ((d : ℝ) - 1))) * blowupConst d < b :=
        Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one) (hθ_lim.eventually (gt_mem_nhds hb))
      obtain ⟨θ, ⟨h1, h2⟩, h3⟩ := hev.exists
      exact ⟨θ, h1, h2, h3⟩
    obtain ⟨M, hM_pos, hM_big⟩ : ∃ M : ℝ, 0 < M ∧ 2 * (1 + M) ^ (-(1 / (2 * (d : ℝ)))) ≤ θ := by
      have hlim : Tendsto (fun M : ℝ => 2 * (1 + M) ^ (-(1 / (2 * (d : ℝ))))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun M : ℝ => 1 + M) atTop atTop :=
          Filter.tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id
        simpa only [Function.comp_def, mul_zero] using
          ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / (2 * (d : ℝ)))).comp h1).const_mul 2
      obtain ⟨M, hM1, hM2⟩ := ((eventually_gt_atTop (0 : ℝ)).and
        (hlim.eventually (gt_mem_nhds hθ0))).exists
      exact ⟨M, hM1, hM2.le⟩
    set C_small : ℝ := M * (1 + M) ^ 2 / qc
    have hU_lim := shifted_blowup_upper_lim hd hθ0 hθ1
    have htot_lim : Tendsto (fun ε => ε ^ p * (2 * (qc + ε) + max C_small (blowupU d θ ε))) (𝓝[>] 0)
        (𝓝 ((1 - θ) ^ (-(1 / ((d : ℝ) - 1))) * blowupConst d)) := by
      have hεp0 : Tendsto (fun ε : ℝ => ε ^ p) (𝓝[>] 0) (𝓝 0) := by
        have h := ((continuousAt_id (x := (0 : ℝ))).rpow_const (p := p) (Or.inr hp0.le)).tendsto
        simpa only [Real.zero_rpow hp0.ne', id_eq] using h.mono_left nhdsWithin_le_nhds
      have hq_lim : Tendsto (fun ε : ℝ => 2 * (qc + ε)) (𝓝[>] 0) (𝓝 (2 * qc)) := by
        simpa only [add_zero] using (tendsto_id_nhdsGT_zero.const_add qc).const_mul 2
      have h1 : Tendsto (fun ε => ε ^ p * (2 * (qc + ε))) (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_mul] using hεp0.mul hq_lim
      have h2 : Tendsto (fun ε => ε ^ p * C_small) (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_mul] using hεp0.mul_const C_small
      have hmax : Tendsto (fun ε => max (ε ^ p * C_small) (ε ^ p * blowupU d θ ε)) (𝓝[>] 0)
          (𝓝 ((1 - θ) ^ (-(1 / ((d : ℝ) - 1))) * blowupConst d)) := by
        have hpos_tgt : 0 ≤ (1 - θ) ^ (-(1 / ((d : ℝ) - 1))) * blowupConst d :=
          mul_nonneg (Real.rpow_nonneg (sub_pos.2 hθ1).le _) hCd_pos.le
        simpa only [max_eq_right hpos_tgt] using h2.max hU_lim
      have heq : (fun ε => ε ^ p * (2 * (qc + ε) + max C_small (blowupU d θ ε))) =ᶠ[𝓝[>] (0 : ℝ)]
          (fun ε => ε ^ p * (2 * (qc + ε)) + max (ε ^ p * C_small) (ε ^ p * blowupU d θ ε)) := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε' : 0 < ε := hε
        rw [mul_add, mul_max_of_nonneg _ _ (Real.rpow_nonneg hε'.le p)]
      rw [tendsto_congr' heq]
      simpa only [zero_add] using h1.add hmax
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (2 * (d : ℝ))),
      htot_lim.eventually (gt_mem_nhds hθ_lt)] with ε hε hlt
    have hε1' : ε < 1 / (d : ℝ) := lt_trans hε.2 (by rw [div_lt_div_iff₀ (by positivity) hd_pos]; linarith)
    have hmem : (-2 * (qc + ε) - max C_small (blowupU d θ ε)) ∈ S ε :=
      shifted_blowup_upper_lms hd hθ0 hθ1 hM_pos hM_big hε.1 hε.2
    have hle_sup : -2 * (qc + ε) - max C_small (blowupU d θ ε) ≤ sSup (S ε) :=
      le_csSup (hS_bdd ε hε.1 hε1') hmem
    have hneg_le : -sSup (S ε) ≤ 2 * (qc + ε) + max C_small (blowupU d θ ε) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hneg_le (Real.rpow_nonneg hε.1.le p)
    linarith


end EVIPaper.Sec4.HighDimension
