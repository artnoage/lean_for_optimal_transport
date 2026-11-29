module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib

/-!
SHK midpoint angle and dilution limits in the proof of Theorem 3.16.
The convexity contradiction takes the energy values at the two endpoints and the midpoint.

Proofs by antigravity. Canonical integration and verification by codex.
-/

@[expose] public section

namespace EVIPaper.Sec3.RigidityDilution

open Set Filter Topology Real

/-- From `HK²(Γ₀^ε, Γ₁^ε) = ε D²` with `a_ε = √(1 + ε m₀)`, `b_ε = √(1 + ε m₁)`,
we obtain `δ_ε² / ε → D²` and `t_ε = (seg (polar 0 a_ε) (polar δ_ε b_ε) (1/2)).arg / δ_ε → 1/2`. -/
theorem shk_midpoint_asymptotics {m0 m1 D : ℝ} (δ : ℝ → ℝ)
    (hδ_range : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < δ ε ∧ δ ε ≤ Real.pi / 2)
    (hHK : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (1 + ε * m0) + (1 + ε * m1) - 2 * √(1 + ε * m0) * √(1 + ε * m1) * cos (δ ε) = ε * D ^ 2) :
    Tendsto (fun ε ↦ δ ε ^ 2 / ε) (𝓝[>] 0) (𝓝 (D ^ 2)) ∧
    Tendsto (fun ε ↦
      arctan (√(1 + ε * m1) * sin (δ ε) / (√(1 + ε * m0) + √(1 + ε * m1) * cos (δ ε))) / δ ε)
      (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
  have ha : Tendsto (fun ε : ℝ ↦ √(1 + ε * m0)) (𝓝[>] 0) (𝓝 1) := by
    have h : ContinuousAt (fun ε : ℝ ↦ √(1 + ε * m0)) 0 := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hb : Tendsto (fun ε : ℝ ↦ √(1 + ε * m1)) (𝓝[>] 0) (𝓝 1) := by
    have h : ContinuousAt (fun ε : ℝ ↦ √(1 + ε * m1)) 0 := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hpos0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 + ε * m0 :=
    ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).tendsto.mono_left
      nhdsWithin_le_nhds).eventually (Ioi_mem_nhds (by norm_num))
  have hpos1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 + ε * m1 :=
    ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).tendsto.mono_left
      nhdsWithin_le_nhds).eventually (Ioi_mem_nhds (by norm_num))
  have hdiff_sq : Tendsto (fun ε : ℝ ↦ (√(1 + ε * m0) - √(1 + ε * m1)) ^ 2 / ε)
      (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun ε : ℝ ↦
        ε * (m0 - m1) ^ 2 / (√(1 + ε * m0) + √(1 + ε * m1)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hnum : Tendsto (fun ε : ℝ ↦ ε * (m0 - m1) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using hid.mul_const ((m0 - m1) ^ 2)
      have hden : Tendsto (fun ε : ℝ ↦ (√(1 + ε * m0) + √(1 + ε * m1)) ^ 2) (𝓝[>] 0) (𝓝 4) := by
        simpa [show (1 + 1 : ℝ) ^ 2 = 4 by norm_num] using (ha.add hb).pow 2
      have hq : Tendsto (fun ε : ℝ ↦
          ε * (m0 - m1) ^ 2 / (√(1 + ε * m0) + √(1 + ε * m1)) ^ 2) (𝓝[>] 0) (𝓝 (0 / 4)) :=
        hnum.div hden (by norm_num)
      simpa using hq
    refine hlim.congr' ?_
    filter_upwards [hpos0, hpos1, self_mem_nhdsWithin] with ε h0 h1 (hε : 0 < ε)
    have hs0 : 0 < √(1 + ε * m0) := sqrt_pos.mpr h0
    have hs1 : 0 < √(1 + ε * m1) := sqrt_pos.mpr h1
    have hsum_ne : √(1 + ε * m0) + √(1 + ε * m1) ≠ 0 := by positivity
    have hmul : (√(1 + ε * m0) - √(1 + ε * m1)) * (√(1 + ε * m0) + √(1 + ε * m1)) =
        ε * (m0 - m1) := by
      have := sq_sqrt h0.le; have := sq_sqrt h1.le; nlinarith
    field_simp [hε.ne', hsum_ne]
    nlinarith
  have hsin_sq_div : Tendsto (fun ε : ℝ ↦ 4 * sin (δ ε / 2) ^ 2 / ε) (𝓝[>] 0) (𝓝 (D ^ 2)) := by
    have hlim : Tendsto (fun ε : ℝ ↦
        (D ^ 2 - (√(1 + ε * m0) - √(1 + ε * m1)) ^ 2 / ε) /
          (√(1 + ε * m0) * √(1 + ε * m1))) (𝓝[>] 0) (𝓝 (D ^ 2)) := by
      have hnum : Tendsto (fun ε : ℝ ↦ D ^ 2 - (√(1 + ε * m0) - √(1 + ε * m1)) ^ 2 / ε)
          (𝓝[>] 0) (𝓝 (D ^ 2 - 0)) := tendsto_const_nhds.sub hdiff_sq
      have hden := ha.mul hb
      have hq : Tendsto (fun ε : ℝ ↦
          (D ^ 2 - (√(1 + ε * m0) - √(1 + ε * m1)) ^ 2 / ε) /
            (√(1 + ε * m0) * √(1 + ε * m1))) (𝓝[>] 0) (𝓝 ((D ^ 2 - 0) / (1 * 1))) :=
        hnum.div hden (by norm_num)
      simpa using hq
    refine hlim.congr' ?_
    filter_upwards [hpos0, hpos1, hHK, self_mem_nhdsWithin] with ε h0 h1 hhk (hε : 0 < ε)
    have hcos : 1 - cos (δ ε) = 2 * sin (δ ε / 2) ^ 2 := by
      have h := Real.cos_two_mul' (δ ε / 2)
      have hsc := Real.sin_sq_add_cos_sq (δ ε / 2)
      rw [show 2 * (δ ε / 2) = δ ε by ring] at h
      linarith
    have hsq0 := sq_sqrt h0.le
    have hsq1 := sq_sqrt h1.le
    have hprod_ne : √(1 + ε * m0) * √(1 + ε * m1) ≠ 0 :=
      mul_ne_zero (sqrt_pos.mpr h0).ne' (sqrt_pos.mpr h1).ne'
    have hident : (√(1 + ε * m0) - √(1 + ε * m1)) ^ 2 +
        4 * √(1 + ε * m0) * √(1 + ε * m1) * sin (δ ε / 2) ^ 2 = ε * D ^ 2 := by
      nlinarith
    field_simp [hε.ne', hprod_ne]
    linarith
  -- The endpoint distance tends to zero, hence so does the spherical angle.
  have hδ_zero : Tendsto δ (𝓝[>] 0) (𝓝 0) := by
    have hsin_sq0 : Tendsto (fun ε : ℝ ↦ 4 * sin (δ ε / 2) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hmul := hid.mul hsin_sq_div
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      field_simp [hε.ne']
    rw [Metric.tendsto_nhds]
    intro r hr
    have hev := hsin_sq0.eventually (Metric.ball_mem_nhds 0
      (show 0 < 4 * (r / Real.pi) ^ 2 by positivity))
    filter_upwards [hev, hδ_range] with ε hball hrange
    rw [Real.dist_eq, sub_zero, abs_of_pos hrange.1]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hball
    -- Jordan inequality: `2 / π * x ≤ sin x` on `[0, π / 2]`.
    have hjord : 2 / Real.pi * (δ ε / 2) ≤ sin (δ ε / 2) :=
      Real.mul_le_sin (by linarith [hrange.1]) (by linarith [hrange.2, Real.pi_pos])
    have h1 : δ ε / Real.pi ≤ sin (δ ε / 2) := by
      rwa [show 2 / Real.pi * (δ ε / 2) = δ ε / Real.pi by ring] at hjord
    have hdp : 0 ≤ δ ε / Real.pi := div_nonneg hrange.1.le Real.pi_pos.le
    have h2 : (δ ε / Real.pi) ^ 2 ≤ sin (δ ε / 2) ^ 2 :=
      sq_le_sq' (by linarith) h1
    have hsq : (δ ε / Real.pi) ^ 2 < (r / Real.pi) ^ 2 := by linarith
    have hlt : δ ε / Real.pi < r / Real.pi := by
      nlinarith [div_pos hrange.1 Real.pi_pos, div_pos hr Real.pi_pos]
    exact (div_lt_div_iff_of_pos_right Real.pi_pos).mp hlt
  -- `sin x / x → 1` as `x → 0` (via `hasDerivAt_sin 0`).
  have hsin_over : Tendsto (fun x : ℝ ↦ sin x / x) (𝓝[≠] 0) (𝓝 1) := by
    have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    rw [cos_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp [smul_eq_mul, inv_mul_eq_div]
  have hδ_ne0 : Tendsto (fun ε ↦ δ ε / 2) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using hδ_zero.div_const 2) ?_
    filter_upwards [hδ_range] with ε hrange
    exact (half_pos hrange.1).ne'
  have hratio_half : Tendsto (fun ε ↦ sin (δ ε / 2) / (δ ε / 2)) (𝓝[>] 0) (𝓝 1) :=
    hsin_over.comp hδ_ne0
  have hδ_sq_lim : Tendsto (fun ε ↦ δ ε ^ 2 / ε) (𝓝[>] 0) (𝓝 (D ^ 2)) := by
    have h : Tendsto (fun ε ↦ (4 * sin (δ ε / 2) ^ 2 / ε) / (sin (δ ε / 2) / (δ ε / 2)) ^ 2)
        (𝓝[>] 0) (𝓝 (D ^ 2 / 1 ^ 2)) := hsin_sq_div.div (hratio_half.pow 2) (by norm_num)
    simp only [one_pow, div_one] at h
    refine h.congr' ?_
    filter_upwards [hδ_range, self_mem_nhdsWithin] with ε hrange (hε : 0 < ε)
    have hs : sin (δ ε / 2) ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi (half_pos hrange.1) (by linarith [hrange.2, Real.pi_pos])).ne'
    field_simp [hε.ne', hrange.1.ne', hs]
    ring
  refine ⟨hδ_sq_lim, ?_⟩
  -- Second limit: `t_ε = arctan(y_ε) / δ_ε → 1/2`.
  let y (ε : ℝ) : ℝ := √(1 + ε * m1) * sin (δ ε) / (√(1 + ε * m0) + √(1 + ε * m1) * cos (δ ε))
  have hy_div_δ : Tendsto (fun ε ↦ y ε / δ ε) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
    have hδ_ne0' : Tendsto δ (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_zero
        (hδ_range.mono fun _ h ↦ h.1.ne')
    have hsin_δ : Tendsto (fun ε ↦ sin (δ ε) / δ ε) (𝓝[>] 0) (𝓝 1) := hsin_over.comp hδ_ne0'
    have hcos_δ : Tendsto (fun ε ↦ cos (δ ε)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Tendsto (cos ∘ δ) (𝓝[>] 0) (𝓝 (cos 0)) := (Real.continuous_cos.tendsto 0).comp hδ_zero
      rw [cos_zero] at hc
      exact hc
    have hfrac : Tendsto (fun ε ↦
        √(1 + ε * m1) * (sin (δ ε) / δ ε) / (√(1 + ε * m0) + √(1 + ε * m1) * cos (δ ε)))
        (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
      have hnum := hb.mul hsin_δ
      have hden := ha.add (hb.mul hcos_δ)
      have hq : Tendsto (fun ε ↦
          √(1 + ε * m1) * (sin (δ ε) / δ ε) / (√(1 + ε * m0) + √(1 + ε * m1) * cos (δ ε)))
          (𝓝[>] 0) (𝓝 ((1 * 1) / (1 + 1 * 1))) := hnum.div hden (by norm_num)
      rwa [show (1 * 1 : ℝ) / (1 + 1 * 1) = 1 / 2 by norm_num] at hq
    refine hfrac.congr' ?_
    filter_upwards [hδ_range] with ε hrange
    dsimp [y]
    ring
  have hy_zero : Tendsto y (𝓝[>] 0) (𝓝 0) := by
    have h := hy_div_δ.mul hδ_zero
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hδ_range] with ε hrange
    field_simp [hrange.1.ne']
  have hy_ne0 : Tendsto y (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_zero ?_
    filter_upwards [hpos0, hpos1, hδ_range] with ε h0 h1 hrange
    have hsinp : 0 < sin (δ ε) :=
      sin_pos_of_pos_of_lt_pi hrange.1 (by linarith [hrange.2, Real.pi_pos])
    have hcosp : 0 ≤ cos (δ ε) := cos_nonneg_of_mem_Icc ⟨by linarith [hrange.1, Real.pi_pos], hrange.2⟩
    have hs0 : 0 < √(1 + ε * m0) := sqrt_pos.mpr h0
    have hs1 : 0 < √(1 + ε * m1) := sqrt_pos.mpr h1
    dsimp [y]
    exact (div_pos (mul_pos hs1 hsinp) (by nlinarith)).ne'
  have harctan_over : Tendsto (fun x : ℝ ↦ arctan x / x) (𝓝[≠] 0) (𝓝 1) := by
    have h := (Real.hasDerivAt_arctan 0).tendsto_slope_zero
    norm_num at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp [inv_mul_eq_div]
  have hprod := (harctan_over.comp hy_ne0).mul hy_div_δ
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hpos0, hpos1, hδ_range] with ε h0 h1 hrange
  have hsinp : 0 < sin (δ ε) :=
    sin_pos_of_pos_of_lt_pi hrange.1 (by linarith [hrange.2, Real.pi_pos])
  have hcosp : 0 ≤ cos (δ ε) := cos_nonneg_of_mem_Icc ⟨by linarith [hrange.1, Real.pi_pos], hrange.2⟩
  have hs0 : 0 < √(1 + ε * m0) := sqrt_pos.mpr h0
  have hs1 : 0 < √(1 + ε * m1) := sqrt_pos.mpr h1
  have hyne : y ε ≠ 0 := (div_pos (mul_pos hs1 hsinp) (by nlinarith)).ne'
  dsimp [y] at hyne ⊢
  field_simp [hyne, hrange.1.ne']

/-! ### Dilution of the midpoint inequality -/

/-- Pointwise SHK midpoint dilution contradiction (zero derivatives in `t` or `ε`). -/
theorem dilution_contradiction {q A0 A1 Am b0 m0 m1 mm D lam : ℝ}
    (hq1 : q < 1)
    (hneg : (1 / 2 : ℝ) * A0 + (1 / 2 : ℝ) * A1 - Am < 0)
    (t δ : ℝ → ℝ)
    (ht : Tendsto t (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)))
    (hδ : Tendsto (fun ε ↦ δ ε ^ 2 / ε) (𝓝[>] 0) (𝓝 (D ^ 2)))
    (hineq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let M0 := 1 + ε * m0
      let M1 := 1 + ε * m1
      let Mm := 1 + ε * mm
      let G0 := M0 ^ (-q) * (ε ^ q * A0 + b0)
      let G1 := M1 ^ (-q) * (ε ^ q * A1 + b0)
      let Gm := Mm ^ (-q) * (ε ^ q * Am + b0)
      0 ≤ (1 - t ε) * G0 + t ε * G1 - Gm - lam / 2 * t ε * (1 - t ε) * δ ε ^ 2) :
    False := by
  have h1mq : 0 < 1 - q := by linarith
  have h1mt : Tendsto (fun ε : ℝ ↦ 1 - t ε) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
    have h : Tendsto (fun ε : ℝ ↦ 1 - t ε) (𝓝[>] 0) (𝓝 (1 - 1 / 2)) :=
      tendsto_const_nhds.sub ht
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  have hM (m : ℝ) : Tendsto (fun ε : ℝ ↦ (1 + ε * m) ^ (-q)) (𝓝[>] 0) (𝓝 1) := by
    have h0 : ContinuousAt (fun ε : ℝ ↦ (1 + ε * m) ^ (-q)) 0 := by
      fun_prop (disch := norm_num)
    simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
  have hMdiff (m : ℝ) : Tendsto (fun ε : ℝ ↦ ((1 + ε * m) ^ (-q) - 1) / ε ^ q) (𝓝[>] 0) (𝓝 0) := by
    have hd : HasDerivAt (fun ε : ℝ ↦ (1 + ε * m) ^ (-q)) (-q * m) 0 := by
      have h1 : HasDerivAt (fun ε : ℝ ↦ 1 + ε * m) m 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const m).const_add 1
      have hne : (1 + (0 : ℝ) * m) ≠ 0 := by norm_num
      have h2 : HasDerivAt (fun ε : ℝ ↦ (1 + ε * m) ^ (-q))
          (-q * (1 + (0 : ℝ) * m) ^ (-q - 1) * m) 0 := by
        have h := (Real.hasDerivAt_rpow_const (p := -q) (x := 1 + (0 : ℝ) * m)
          (Or.inl hne)).comp (0 : ℝ) h1
        exact h
      exact h2.congr_deriv (by norm_num)
    have hslope : Tendsto (fun ε : ℝ ↦ ((1 + ε * m) ^ (-q) - 1) / ε) (𝓝[>] 0) (𝓝 (-q * m)) := by
      have h := hd.tendsto_slope_zero_right
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp [inv_mul_eq_div]
    have hpow : Tendsto (fun ε : ℝ ↦ ε ^ (1 - q)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : ContinuousAt (fun ε : ℝ ↦ ε ^ (1 - q)) 0 :=
        continuousAt_id.rpow_const (Or.inr h1mq.le)
      simpa [zero_rpow h1mq.ne'] using h0.tendsto.mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun ε : ℝ ↦ ε ^ (1 - q) * (((1 + ε * m) ^ (-q) - 1) / ε))
        (𝓝[>] 0) (𝓝 (0 * (-q * m))) := hpow.mul hslope
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [Real.rpow_sub hε, Real.rpow_one]
    field_simp [hε.ne', (rpow_pos_of_pos hε q).ne']
  have hA : Tendsto (fun ε : ℝ ↦
      (1 - t ε) * (1 + ε * m0) ^ (-q) * A0 + t ε * (1 + ε * m1) ^ (-q) * A1 -
        (1 + ε * mm) ^ (-q) * Am) (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * A0 + (1 / 2 : ℝ) * A1 - Am)) := by
    have h := (((h1mt.mul (hM m0)).mul_const A0).add
      ((ht.mul (hM m1)).mul_const A1)).sub ((hM mm).mul_const Am)
    simpa using h
  have hB : Tendsto (fun ε : ℝ ↦ b0 * ((1 - t ε) * (((1 + ε * m0) ^ (-q) - 1) / ε ^ q) +
      t ε * (((1 + ε * m1) ^ (-q) - 1) / ε ^ q) - (((1 + ε * mm) ^ (-q) - 1) / ε ^ q)))
      (𝓝[>] 0) (𝓝 0) := by
    have h := ((((h1mt.mul (hMdiff m0)).add
      (ht.mul (hMdiff m1))).sub (hMdiff mm)).const_mul b0)
    simpa using h
  have hL : Tendsto (fun ε : ℝ ↦ lam / 2 * t ε * (1 - t ε) * (δ ε ^ 2 / ε) * ε ^ (1 - q))
      (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun ε : ℝ ↦ ε ^ (1 - q)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : ContinuousAt (fun ε : ℝ ↦ ε ^ (1 - q)) 0 :=
        continuousAt_id.rpow_const (Or.inr h1mq.le)
      simpa [zero_rpow h1mq.ne'] using h0.tendsto.mono_left nhdsWithin_le_nhds
    have h := ((((ht.const_mul (lam / 2)).mul h1mt).mul hδ).mul hpow)
    simpa using h
  have htot := (hA.add hB).sub hL
  rw [add_zero, sub_zero] at htot
  have hge : 0 ≤ (1 / 2 : ℝ) * A0 + (1 / 2 : ℝ) * A1 - Am := by
    refine ge_of_tendsto htot ?_
    filter_upwards [hineq, self_mem_nhdsWithin] with ε hεi (hε : 0 < ε)
    have hqpos : 0 < ε ^ q := rpow_pos_of_pos hε q
    have hdiv := div_nonneg hεi hqpos.le
    have hsub : ε ^ (1 - q) = ε / ε ^ q := by rw [Real.rpow_sub hε, Real.rpow_one]
    convert hdiv using 1
    rw [hsub]
    field_simp [hε.ne', hqpos.ne']
    ring
  linarith

end EVIPaper.Sec3.RigidityDilution
