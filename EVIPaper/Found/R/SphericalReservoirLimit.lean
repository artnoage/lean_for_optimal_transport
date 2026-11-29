module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib

/-! codex. Antigravity’s one-sided shrinking-ball reservoir limit, including zero limiting cost. -/

@[expose] public section

namespace EVIPaper.Sec3.SHKCharacterisation

open Set Filter Topology Real

/-! ### 3. Shrinking-ball reservoir asymptotic theorem (including `D2bar = 0`) -/

/-- The shrinking-ball reservoir limit: from the SHK `λ`-convexity inequality at
the uniquely lifted midpoint `σ(t(r)) = ν_{1/2}(r)` as `r ↓ 0`, we recover the
exact cone center defect with effective constant `λ + 2 E'_-(ρ_V)`. Works uniformly
both for `D2bar > 0` (`α ≠ 0`) and `D2bar = 0` (`α = 0, M ≠ 0`). -/
theorem shrinking_ball_reservoir_limit
    {E v1 m0 m1 m12 D2 δ A0 A1 A12 : ℝ → ℝ}
    {m0bar m1bar m12bar D2bar a0 a1 a12 ρV L lam : ℝ}
    (hρV : 0 < ρV)
    (hE_left : HasDerivWithinAt E L (Iic ρV) ρV)
    (hv1_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < v1 r)
    (hv1_zero : Tendsto v1 (𝓝[>] 0) (𝓝 0))
    (hm_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < m0 r ∧ 0 < m1 r ∧ 0 < m12 r)
    (hm0_lim : Tendsto (fun r => m0 r / v1 r) (𝓝[>] 0) (𝓝 m0bar))
    (hm1_lim : Tendsto (fun r => m1 r / v1 r) (𝓝[>] 0) (𝓝 m1bar))
    (hm12_lim : Tendsto (fun r => m12 r / v1 r) (𝓝[>] 0) (𝓝 m12bar))
    (hD2_lim : Tendsto (fun r => D2 r / v1 r) (𝓝[>] 0) (𝓝 D2bar))
    (hm_ident : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (1 / 2 : ℝ) * m0 r + (1 / 2 : ℝ) * m1 r - m12 r = D2 r / 4)
    (hδ_range : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < δ r ∧ δ r ≤ Real.pi / 2)
    (hHK : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (1 + m0 r) + (1 + m1 r) - 2 * √(1 + m0 r) * √(1 + m1 r) * Real.cos (δ r) = D2 r)
    (hA0_lim : Tendsto (fun r => A0 r / v1 r) (𝓝[>] 0) (𝓝 a0))
    (hA1_lim : Tendsto (fun r => A1 r / v1 r) (𝓝[>] 0) (𝓝 a1))
    (hA12_lim : Tendsto (fun r => A12 r / v1 r) (𝓝[>] 0) (𝓝 a12))
    (hineq : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      let t := Real.arctan (√(1 + m1 r) * Real.sin (δ r) /
        (√(1 + m0 r) + √(1 + m1 r) * Real.cos (δ r))) / δ r
      0 ≤ (1 - t) * (E (ρV / (1 + m0 r)) / ρV + A0 r)
          + t * (E (ρV / (1 + m1 r)) / ρV + A1 r)
          - (E (ρV / (1 + m12 r)) / ρV + A12 r)
          - lam / 2 * t * (1 - t) * (δ r) ^ 2) :
    0 ≤ (1 / 2 : ℝ) * a0 + (1 / 2 : ℝ) * a1 - a12 - (lam + 2 * L) / 8 * D2bar := by
  have hm0_zero : Tendsto m0 (𝓝[>] 0) (𝓝 0) := by
    have h := hv1_zero.mul hm0_lim
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hv1_pos] with r hr; field_simp [hr.ne']
  have hm1_zero : Tendsto m1 (𝓝[>] 0) (𝓝 0) := by
    have h := hv1_zero.mul hm1_lim
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hv1_pos] with r hr; field_simp [hr.ne']
  have hm12_zero : Tendsto m12 (𝓝[>] 0) (𝓝 0) := by
    have h := hv1_zero.mul hm12_lim
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hv1_pos] with r hr; field_simp [hr.ne']
  have ha : Tendsto (fun r => √(1 + m0 r)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun r => 1 + m0 r) (𝓝[>] 0) (𝓝 (1 + 0)) := tendsto_const_nhds.add hm0_zero
    rw [add_zero] at h1
    have h2 : Tendsto (fun r => √(1 + m0 r)) (𝓝[>] 0) (𝓝 √1) :=
      (Real.continuous_sqrt.tendsto 1).comp h1
    rwa [Real.sqrt_one] at h2
  have hb : Tendsto (fun r => √(1 + m1 r)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun r => 1 + m1 r) (𝓝[>] 0) (𝓝 (1 + 0)) := tendsto_const_nhds.add hm1_zero
    rw [add_zero] at h1
    have h2 : Tendsto (fun r => √(1 + m1 r)) (𝓝[>] 0) (𝓝 √1) :=
      (Real.continuous_sqrt.tendsto 1).comp h1
    rwa [Real.sqrt_one] at h2
  have hdiff_sq : Tendsto (fun r => (√(1 + m0 r) - √(1 + m1 r)) ^ 2 / v1 r) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun r =>
        v1 r * (m0 r / v1 r - m1 r / v1 r) ^ 2 / (√(1 + m0 r) + √(1 + m1 r)) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      have hnum : Tendsto (fun r => v1 r * (m0 r / v1 r - m1 r / v1 r) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa [zero_mul] using hv1_zero.mul ((hm0_lim.sub hm1_lim).pow 2)
      have hden : Tendsto (fun r => (√(1 + m0 r) + √(1 + m1 r)) ^ 2) (𝓝[>] 0) (𝓝 4) := by
        have h := (ha.add hb).pow 2
        rwa [show (1 + 1 : ℝ) ^ 2 = 4 by norm_num] at h
      have hq := hnum.div hden (by norm_num)
      rwa [zero_div] at hq
    refine hlim.congr' ?_
    filter_upwards [hv1_pos, hm_pos] with r hv1 hm
    have h0 : 0 < 1 + m0 r := by linarith [hm.1]
    have h1 : 0 < 1 + m1 r := by linarith [hm.2.1]
    have hsum_ne : √(1 + m0 r) + √(1 + m1 r) ≠ 0 := by positivity
    have hmul : (√(1 + m0 r) - √(1 + m1 r)) * (√(1 + m0 r) + √(1 + m1 r)) = m0 r - m1 r := by
      have := Real.sq_sqrt h0.le; have := Real.sq_sqrt h1.le; nlinarith
    field_simp [hv1.ne', hsum_ne]; nlinarith
  have hsin_sq_div : Tendsto (fun r => 4 * Real.sin (δ r / 2) ^ 2 / v1 r) (𝓝[>] 0) (𝓝 D2bar) := by
    have hlim : Tendsto (fun r =>
        (D2 r / v1 r - (√(1 + m0 r) - √(1 + m1 r)) ^ 2 / v1 r) /
          (√(1 + m0 r) * √(1 + m1 r))) (𝓝[>] 0) (𝓝 D2bar) := by
      have hnum := hD2_lim.sub hdiff_sq
      rw [sub_zero] at hnum
      have hden := ha.mul hb
      rw [mul_one] at hden
      have hq := hnum.div hden one_ne_zero
      rwa [div_one] at hq
    refine hlim.congr' ?_
    filter_upwards [hv1_pos, hm_pos, hHK] with r hv1 hm hhk
    have h0 : 0 < 1 + m0 r := by linarith [hm.1]
    have h1 : 0 < 1 + m1 r := by linarith [hm.2.1]
    have hcos : 1 - Real.cos (δ r) = 2 * Real.sin (δ r / 2) ^ 2 := by
      have h := Real.cos_two_mul' (δ r / 2)
      have hsc := Real.sin_sq_add_cos_sq (δ r / 2)
      rw [show 2 * (δ r / 2) = δ r by ring] at h; linarith
    have hsq0 := Real.sq_sqrt h0.le
    have hsq1 := Real.sq_sqrt h1.le
    have hprod_ne : √(1 + m0 r) * √(1 + m1 r) ≠ 0 := by positivity
    have hident : (√(1 + m0 r) - √(1 + m1 r)) ^ 2 +
        4 * √(1 + m0 r) * √(1 + m1 r) * Real.sin (δ r / 2) ^ 2 = D2 r := by nlinarith
    field_simp [hv1.ne', hprod_ne]; linarith
  have hδ_zero : Tendsto δ (𝓝[>] 0) (𝓝 0) := by
    have hsin_sq0 : Tendsto (fun r => 4 * Real.sin (δ r / 2) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hmul := hv1_zero.mul hsin_sq_div
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [hv1_pos] with r hr; field_simp [hr.ne']
    rw [Metric.tendsto_nhds]
    intro eps heps
    have hev := hsin_sq0.eventually (Metric.ball_mem_nhds 0
      (show 0 < 4 * (eps / Real.pi) ^ 2 by positivity))
    filter_upwards [hev, hδ_range] with r hball hrange
    rw [Real.dist_eq, sub_zero, abs_of_pos hrange.1]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hball
    have hjord : 2 / Real.pi * (δ r / 2) ≤ Real.sin (δ r / 2) :=
      Real.mul_le_sin (by linarith [hrange.1]) (by linarith [hrange.2, Real.pi_pos])
    have h1 : δ r / Real.pi ≤ Real.sin (δ r / 2) := by
      rwa [show 2 / Real.pi * (δ r / 2) = δ r / Real.pi by ring] at hjord
    have h2 : (δ r / Real.pi) ^ 2 ≤ Real.sin (δ r / 2) ^ 2 :=
      sq_le_sq' (by linarith [div_pos hrange.1 Real.pi_pos]) h1
    have hsq : (δ r / Real.pi) ^ 2 < (eps / Real.pi) ^ 2 := by linarith
    have hlt : δ r / Real.pi < eps / Real.pi := by
      nlinarith [div_pos hrange.1 Real.pi_pos, div_pos heps Real.pi_pos]
    exact (div_lt_div_iff_of_pos_right Real.pi_pos).mp hlt
  have hsin_over : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
    have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    rw [Real.cos_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp [Real.sin_zero, smul_eq_mul, inv_mul_eq_div]
  have hδ_sq_lim : Tendsto (fun r => δ r ^ 2 / v1 r) (𝓝[>] 0) (𝓝 D2bar) := by
    have hδ_ne0 : Tendsto (fun r => δ r / 2) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [zero_div] using hδ_zero.div_const 2) (hδ_range.mono fun _ h => (half_pos h.1).ne')
    have hratio := hsin_over.comp hδ_ne0
    have h := hsin_sq_div.div (hratio.pow 2) (by norm_num)
    simp only [one_pow, div_one] at h
    refine h.congr' ?_
    filter_upwards [hδ_range, hv1_pos] with r hrange hv1
    have hs : Real.sin (δ r / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (half_pos hrange.1) (by linarith [hrange.2, Real.pi_pos])).ne'
    have hdiv : (Real.sin (δ r / 2) / (δ r / 2)) ^ 2 = 4 * Real.sin (δ r / 2) ^ 2 / δ r ^ 2 := by
      field_simp [hrange.1.ne']; ring
    simp only [Pi.div_apply, Function.comp_apply]
    rw [hdiv]
    field_simp [hv1.ne', hrange.1.ne', hs]
  let tfn : ℝ → ℝ := fun r =>
    Real.arctan (√(1 + m1 r) * Real.sin (δ r) /
      (√(1 + m0 r) + √(1 + m1 r) * Real.cos (δ r))) / δ r
  have ht_lim : Tendsto tfn (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
    let y : ℝ → ℝ := fun r =>
      √(1 + m1 r) * Real.sin (δ r) / (√(1 + m0 r) + √(1 + m1 r) * Real.cos (δ r))
    have hδ_ne0' : Tendsto δ (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_zero
        (hδ_range.mono fun _ h => h.1.ne')
    have hsin_δ := hsin_over.comp hδ_ne0'
    have hcos_δ : Tendsto (fun r => Real.cos (δ r)) (𝓝[>] 0) (𝓝 1) := by
      have h := (Real.continuous_cos.tendsto 0).comp hδ_zero
      rwa [Real.cos_zero] at h
    have hy_div_δ : Tendsto (fun r => y r / δ r) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
      have hfrac : Tendsto (fun r =>
          √(1 + m1 r) * (Real.sin (δ r) / δ r) / (√(1 + m0 r) + √(1 + m1 r) * Real.cos (δ r)))
          (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
        have h := (hb.mul hsin_δ).div (ha.add (hb.mul hcos_δ)) (by norm_num)
        rwa [show (1 * 1) / (1 + 1 * 1 : ℝ) = 1 / 2 by norm_num] at h
      refine hfrac.congr' ?_
      filter_upwards [hδ_range] with r hrange
      dsimp only [y]; field_simp [hrange.1.ne']
    have hy_zero : Tendsto y (𝓝[>] 0) (𝓝 0) := by
      have h := hy_div_δ.mul hδ_zero
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [hδ_range] with r hrange; field_simp [hrange.1.ne']
    have hy_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < y r := by
      filter_upwards [hδ_range, hm_pos] with r hrange hm
      dsimp only [y]
      have hs0 : 0 < √(1 + m0 r) := Real.sqrt_pos.mpr (by linarith [hm.1])
      have hs1 : 0 < √(1 + m1 r) := Real.sqrt_pos.mpr (by linarith [hm.2.1])
      have hsin : 0 < Real.sin (δ r) :=
        Real.sin_pos_of_pos_of_lt_pi hrange.1 (by linarith [hrange.2, Real.pi_pos])
      have hcos : 0 ≤ Real.cos (δ r) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hrange.1, Real.pi_pos], hrange.2⟩
      exact div_pos (mul_pos hs1 hsin) (by nlinarith)
    have harctan_over : Tendsto (fun x : ℝ => Real.arctan x / x) (𝓝[≠] 0) (𝓝 1) := by
      have h := (Real.hasDerivAt_arctan 0).tendsto_slope_zero
      norm_num at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      simp only [inv_mul_eq_div]
    have hy_ne0 : Tendsto y (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_zero
        (hy_pos.mono fun _ h => h.ne')
    have hprod := (harctan_over.comp hy_ne0).mul hy_div_δ
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hy_pos, hδ_range] with r hy hrange
    change Real.arctan (y r) / y r * (y r / δ r) = Real.arctan (y r) / δ r
    field_simp [hy.ne', hrange.1.ne']
  let gV : ℝ → ℝ := fun m => E (ρV / (1 + m)) / ρV
  have hgV_deriv : HasDerivWithinAt gV (-L) (Ici 0) 0 := by
    have hf : HasDerivWithinAt (fun m : ℝ => ρV / (1 + m)) (-ρV) (Ici 0) 0 := by
      have h1 : HasDerivAt (fun m : ℝ => ρV * (1 + m)⁻¹) (-ρV) 0 := by
        have h0 := (((hasDerivAt_id (0 : ℝ)).const_add 1).inv (by norm_num)).const_mul ρV
        convert h0 using 1
        · ext m; simp
        · simp only [id_eq]; ring
      have h2 : HasDerivAt (fun m : ℝ => ρV / (1 + m)) (-ρV) 0 :=
        h1.congr_of_eventuallyEq (Eventually.of_forall fun m => by dsimp only; rw [div_eq_mul_inv])
      exact h2.hasDerivWithinAt
    have hmap : MapsTo (fun m : ℝ => ρV / (1 + m)) (Ici 0) (Iic ρV) := by
      intro m hm
      have hm0 : 0 ≤ m := mem_Ici.mp hm
      exact mem_Iic.mpr ((div_le_iff₀ (by linarith)).2 (by nlinarith))
    have hf0 : ρV / (1 + (0 : ℝ)) = ρV := by norm_num
    have hcomp : HasDerivWithinAt (fun m : ℝ => E (ρV / (1 + m))) (L * (-ρV)) (Ici 0) 0 := by
      have hE' : HasDerivWithinAt E L (Iic ρV) (ρV / (1 + (0 : ℝ))) := by rwa [hf0]
      exact hE'.comp 0 hf hmap
    have hdiv := hcomp.div_const ρV
    convert hdiv using 1
    field_simp [hρV.ne']
  have hslope_gV : Tendsto (fun m : ℝ => (gV m - gV 0) / m) (𝓝[>] 0) (𝓝 (-L)) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp hgV_deriv
    have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext x; simp [lt_iff_le_and_ne, ne_comm]
    rw [hset] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with m _
    simp only [slope_def_field, sub_zero]
  have hgV_term : ∀ (mf : ℝ → ℝ) (mbar : ℝ),
      (∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < mf r) →
      Tendsto (fun r => mf r / v1 r) (𝓝[>] 0) (𝓝 mbar) →
      Tendsto mf (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun r => (gV (mf r) - gV 0) / v1 r - (-L) * (mf r / v1 r)) (𝓝[>] 0) (𝓝 0) := by
    intro mf mbar hmf_pos hmf_div hmf_zero
    have hmf_gt : Tendsto mf (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hmf_zero hmf_pos
    have hcomp := (hslope_gV.comp hmf_gt).sub (tendsto_const_nhds (x := -L))
    have hmul := hmf_div.mul hcomp
    simp only [sub_self, mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hmf_pos, hv1_pos] with r hm hv1
    simp only [Function.comp_apply]
    field_simp [hm.ne', hv1.ne']
  have hres_lim : Tendsto (fun r =>
      ((1 - tfn r) * gV (m0 r) + tfn r * gV (m1 r) - gV (m12 r)) / v1 r)
      (𝓝[>] 0) (𝓝 (-L / 4 * D2bar)) := by
    have hrem0 := hgV_term m0 m0bar (hm_pos.mono fun _ h => h.1) hm0_lim hm0_zero
    have hrem1 := hgV_term m1 m1bar (hm_pos.mono fun _ h => h.2.1) hm1_lim hm1_zero
    have hrem12 := hgV_term m12 m12bar (hm_pos.mono fun _ h => h.2.2) hm12_lim hm12_zero
    have hlin : Tendsto (fun r =>
        (-L) * ((1 - tfn r) * (m0 r / v1 r) + tfn r * (m1 r / v1 r) - m12 r / v1 r))
        (𝓝[>] 0) (𝓝 (-L / 4 * D2bar)) := by
      have hcomb : Tendsto (fun r =>
          D2 r / v1 r / 4 + (tfn r - 1 / 2) * (m1 r / v1 r - m0 r / v1 r))
          (𝓝[>] 0) (𝓝 (D2bar / 4)) := by
        have h1 := hD2_lim.div_const 4
        have h2 := (ht_lim.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))).mul (hm1_lim.sub hm0_lim)
        rw [sub_self, zero_mul] at h2
        have h3 := h1.add h2
        rwa [add_zero] at h3
      have hmul := (tendsto_const_nhds (x := -L)).mul hcomb
      rw [show -L * (D2bar / 4) = -L / 4 * D2bar by ring] at hmul
      refine hmul.congr' ?_
      filter_upwards [hv1_pos, hm_ident] with r hv1 hid
      have hmid : D2 r / v1 r / 4 + (tfn r - 1 / 2) * (m1 r / v1 r - m0 r / v1 r) =
          (1 - tfn r) * (m0 r / v1 r) + tfn r * (m1 r / v1 r) - m12 r / v1 r := by
        field_simp [hv1.ne']
        linarith
      rw [hmid]
    have htot := (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim).mul hrem0).add
      (ht_lim.mul hrem1) |>.sub hrem12
    simp only [mul_zero, add_zero, sub_zero] at htot
    have hsum := htot.add hlin
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hv1_pos] with r hv1
    field_simp [hv1.ne']; ring
  have hball_lim : Tendsto (fun r =>
      ((1 - tfn r) * A0 r + tfn r * A1 r - A12 r) / v1 r)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * a0 + (1 / 2 : ℝ) * a1 - a12)) := by
    have h := ((((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim).mul hA0_lim).add
      (ht_lim.mul hA1_lim)).sub hA12_lim
    rw [show (1 - (1 / 2 : ℝ)) * a0 + (1 / 2 : ℝ) * a1 - a12 =
        (1 / 2 : ℝ) * a0 + (1 / 2 : ℝ) * a1 - a12 by ring] at h
    refine h.congr' ?_
    filter_upwards [hv1_pos] with r hv1; field_simp [hv1.ne']
  have hlam_lim : Tendsto (fun r =>
      lam / 2 * tfn r * (1 - tfn r) * (δ r ^ 2 / v1 r))
      (𝓝[>] 0) (𝓝 (lam / 8 * D2bar)) := by
    have h := (((tendsto_const_nhds (x := lam / 2)).mul ht_lim).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim)).mul hδ_sq_lim
    rwa [show lam / 2 * (1 / 2 : ℝ) * (1 - 1 / 2) * D2bar = lam / 8 * D2bar by ring] at h
  have htotal_lim : Tendsto (fun r =>
      ((1 - tfn r) * (gV (m0 r) + A0 r) + tfn r * (gV (m1 r) + A1 r)
          - (gV (m12 r) + A12 r) - lam / 2 * tfn r * (1 - tfn r) * δ r ^ 2) / v1 r)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * a0 + (1 / 2 : ℝ) * a1 - a12 - (lam + 2 * L) / 8 * D2bar)) := by
    have h := (hres_lim.add hball_lim).sub hlam_lim
    rw [show -L / 4 * D2bar + ((1 / 2 : ℝ) * a0 + (1 / 2 : ℝ) * a1 - a12) - lam / 8 * D2bar =
        (1 / 2 : ℝ) * a0 + (1 / 2 : ℝ) * a1 - a12 - (lam + 2 * L) / 8 * D2bar by ring] at h
    refine h.congr' ?_
    filter_upwards [hv1_pos] with r hv1
    field_simp [hv1.ne']; ring
  have hnonneg : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 ≤ ((1 - tfn r) * (gV (m0 r) + A0 r) + tfn r * (gV (m1 r) + A1 r)
          - (gV (m12 r) + A12 r) - lam / 2 * tfn r * (1 - tfn r) * δ r ^ 2) / v1 r := by
    filter_upwards [hv1_pos, hineq] with r hv1 hi
    exact div_nonneg hi hv1.le
  exact ge_of_tendsto htotal_lim hnonneg

end EVIPaper.Sec3.SHKCharacterisation
