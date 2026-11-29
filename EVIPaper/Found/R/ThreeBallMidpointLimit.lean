module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic

/-!
# The three-ball midpoint limit on SHK

The real-variable limit in E6, equation (4.1), allows both shrinking-ball
averages of the potential to vary with the angle.

Proofs by antigravity. Canonical integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open Set Filter Real
open scoped Topology

/-- `[scalar]` **Theorem 4.1 (Exact `ε ↓ 0` 3-ball `SHK` midpoint excess limit `(4.1)`).**
Allows the ball averages `V2_eps, V3_eps : ℝ → ℝ` on the shrinking balls `B_2^ε, B_3^ε` to vary
with `ε` and converge to `V2, V3` as `ε ↓ 0`. -/
theorem shk_three_ball_midpoint_limit {E V2_eps V3_eps : ℝ → ℝ}
    {c0 E'c0 V1 V2 V3 lam : ℝ}
    (hc0 : 0 < c0)
    (hEdiff : HasDerivAt E E'c0 c0)
    (hEcont : ContinuousAt E (1 / 4))
    (hV2 : Tendsto V2_eps (𝓝[>] 0) (𝓝 V2))
    (hV3 : Tendsto V3_eps (𝓝[>] 0) (𝓝 V3))
    (hweak : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      let M := 1 - Real.sin eps ^ 2 / 2
      let pot_exc := Real.cos eps ^ 2 * V1 + Real.sin eps ^ 2 * (V2_eps eps + V3_eps eps) / 2
        - (Real.cos eps ^ 2 * V1 + Real.sin eps ^ 2 * (V2_eps eps + V3_eps eps) / 4) / M
      let int_exc := c0⁻¹ * (E (c0 * Real.cos eps ^ 2) - E (c0 * Real.cos eps ^ 2 / M))
        + Real.sin eps ^ 2 * (E 1 - 2 * E (1 / (4 * M)))
      lam / 8 * Real.arccos (Real.cos eps ^ 2) ^ 2 ≤ pot_exc + int_exc) :
    V1 ≤ (V2 + V3) / 2 - lam / 2 + 2 * (E 1 - 2 * E (1 / 4) - E'c0 / 2) := by
  have hsin_div : Tendsto (fun eps : ℝ ↦ Real.sin eps / eps) (𝓝[>] 0) (𝓝 1) := by
    have h := (hasDerivAt_iff_tendsto_slope_left_right.mp (Real.hasDerivAt_sin 0)).2
    simpa [slope_fun_def_field] using h
  have hsin2 : Tendsto (fun eps : ℝ ↦ Real.sin eps ^ 2 / eps ^ 2) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_pow] using hsin_div.pow 2
  have hM_lim : Tendsto (fun eps : ℝ ↦ 1 - Real.sin eps ^ 2 / 2) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun eps : ℝ ↦ Real.sin eps) (𝓝[>] 0) (𝓝 0) :=
      (Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp)
    simpa using tendsto_const_nhds.sub ((h0.pow 2).div_const 2)
  have hcos_lim : Tendsto (fun eps : ℝ ↦ Real.cos eps ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun eps : ℝ ↦ Real.cos eps) (𝓝[>] 0) (𝓝 1) :=
      (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp)
    simpa using h0.pow 2
  have hpot : Tendsto (fun eps : ℝ ↦
      (Real.cos eps ^ 2 * V1 + Real.sin eps ^ 2 * (V2_eps eps + V3_eps eps) / 2
        - (Real.cos eps ^ 2 * V1 + Real.sin eps ^ 2 * (V2_eps eps + V3_eps eps) / 4) /
            (1 - Real.sin eps ^ 2 / 2))
      / eps ^ 2) (𝓝[>] 0) (𝓝 (-V1 / 2 + (V2 + V3) / 4)) := by
    have hlim : Tendsto (fun eps : ℝ ↦
        (Real.sin eps ^ 2 / eps ^ 2) *
          (-Real.cos eps ^ 2 * V1 / (2 * (1 - Real.sin eps ^ 2 / 2))
            + ((1 - Real.sin eps ^ 2) / (4 * (1 - Real.sin eps ^ 2 / 2))) *
                (V2_eps eps + V3_eps eps)))
        (𝓝[>] 0) (𝓝 (-V1 / 2 + (V2 + V3) / 4)) := by
      have h1 : Tendsto (fun eps : ℝ ↦ -Real.cos eps ^ 2 * V1 / (2 * (1 - Real.sin eps ^ 2 / 2)))
          (𝓝[>] 0) (𝓝 (-V1 / 2)) := by
        have h := ((hcos_lim.neg.mul_const V1).div (hM_lim.const_mul 2) (by norm_num))
        rw [show -(1 : ℝ) * V1 / (2 * 1) = -V1 / 2 by ring] at h
        exact h.congr (fun eps ↦ by simp [Pi.div_apply, neg_mul])
      have h2 : Tendsto (fun eps : ℝ ↦
          ((1 - Real.sin eps ^ 2) / (4 * (1 - Real.sin eps ^ 2 / 2))) *
            (V2_eps eps + V3_eps eps))
          (𝓝[>] 0) (𝓝 ((V2 + V3) / 4)) := by
        have hsin0 : Tendsto (fun eps : ℝ ↦ Real.sin eps ^ 2) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds).pow 2
        have hq := ((tendsto_const_nhds (x := (1 : ℝ))).sub hsin0).div
          (hM_lim.const_mul 4) (by norm_num)
        have hqm := hq.mul (hV2.add hV3)
        rw [show (1 - (0 : ℝ)) / (4 * 1) * (V2 + V3) = (V2 + V3) / 4 by ring] at hqm
        exact hqm.congr (fun eps ↦ by simp [Pi.div_apply])
      simpa using hsin2.mul (h1.add h2)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      hM_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with eps heps hMpos
    set M : ℝ := 1 - Real.sin eps ^ 2 / 2 with hM_def
    set E2 : ℝ := eps ^ 2 with hE2_def
    have hMne : M ≠ 0 := by linarith
    have hE2ne : E2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (mem_Ioi.mp heps))
    apply mul_left_cancel₀ (mul_ne_zero hMne hE2ne)
    have hL : M * E2 * ((Real.sin eps ^ 2 / E2) *
        (-Real.cos eps ^ 2 * V1 / (2 * M) +
          (1 - Real.sin eps ^ 2) / (4 * M) * (V2_eps eps + V3_eps eps)))
      = Real.sin eps ^ 2 *
          (-Real.cos eps ^ 2 * V1 / 2 + (1 - Real.sin eps ^ 2) / 4 * (V2_eps eps + V3_eps eps)) := by
      field_simp
    have hR : M * E2 * ((Real.cos eps ^ 2 * V1 + Real.sin eps ^ 2 * (V2_eps eps + V3_eps eps) / 2
        - (Real.cos eps ^ 2 * V1 + Real.sin eps ^ 2 * (V2_eps eps + V3_eps eps) / 4) / M) / E2)
      = M * (Real.cos eps ^ 2 * V1 + Real.sin eps ^ 2 * (V2_eps eps + V3_eps eps) / 2)
        - (Real.cos eps ^ 2 * V1 + Real.sin eps ^ 2 * (V2_eps eps + V3_eps eps) / 4) := by
      field_simp
    rw [hL, hR, hM_def]
    ring
  have hint_B23 : Tendsto (fun eps : ℝ ↦
      Real.sin eps ^ 2 * (E 1 - 2 * E (1 / (4 * (1 - Real.sin eps ^ 2 / 2)))) / eps ^ 2)
      (𝓝[>] 0) (𝓝 (E 1 - 2 * E (1 / 4))) := by
    have harg : Tendsto (fun eps : ℝ ↦ 1 / (4 * (1 - Real.sin eps ^ 2 / 2)))
        (𝓝[>] 0) (𝓝 (1 / 4)) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).div (hM_lim.const_mul 4) (by norm_num)
      rw [show (1 : ℝ) / (4 * 1) = 1 / 4 by ring] at h
      exact h.congr (fun eps ↦ by simp [Pi.div_apply])
    have hEarg := hEcont.tendsto.comp harg
    have hlim := hsin2.mul ((tendsto_const_nhds (x := E 1)).sub (hEarg.const_mul 2))
    rw [one_mul] at hlim
    exact hlim.congr (fun eps ↦ by simp [div_mul_eq_mul_div])
  have hint_B1 : Tendsto (fun eps : ℝ ↦
      c0⁻¹ * (E (c0 * Real.cos eps ^ 2) -
        E (c0 * Real.cos eps ^ 2 / (1 - Real.sin eps ^ 2 / 2))) / eps ^ 2)
      (𝓝[>] 0) (𝓝 (-E'c0 / 2)) := by
    let x1 : ℝ → ℝ := fun eps ↦ c0 * Real.cos eps ^ 2
    let x2 : ℝ → ℝ := fun eps ↦ c0 * Real.cos eps ^ 2 / (1 - Real.sin eps ^ 2 / 2)
    have hdiff1 : Tendsto (fun eps : ℝ ↦ (x1 eps - c0) / eps ^ 2) (𝓝[>] 0) (𝓝 (-c0)) := by
      have hlim : Tendsto (fun eps : ℝ ↦ -(c0 * (Real.sin eps ^ 2 / eps ^ 2)))
          (𝓝[>] 0) (𝓝 (-c0)) := by
        simpa using (hsin2.const_mul c0).neg
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with eps heps
      have he2 : eps ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (mem_Ioi.mp heps))
      dsimp only [x1]
      have hcs : Real.cos eps ^ 2 = 1 - Real.sin eps ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq eps]
      rw [hcs]; field_simp; ring
    have hdiff2 : Tendsto (fun eps : ℝ ↦ (x2 eps - c0) / eps ^ 2) (𝓝[>] 0) (𝓝 (-c0 / 2)) := by
      have hlim : Tendsto (fun eps : ℝ ↦
          -(c0 / 2) * (Real.sin eps ^ 2 / eps ^ 2) / (1 - Real.sin eps ^ 2 / 2))
          (𝓝[>] 0) (𝓝 (-c0 / 2)) := by
        have h := (hsin2.const_mul (-(c0 / 2))).div hM_lim (by norm_num)
        rw [show -(c0 / 2) * 1 / 1 = -c0 / 2 by ring] at h
        exact h.congr (fun eps ↦ by simp [Pi.div_apply])
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        hM_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with eps heps hMpos
      set M : ℝ := 1 - Real.sin eps ^ 2 / 2 with hM_def
      set E2 : ℝ := eps ^ 2 with hE2_def
      have hMne : M ≠ 0 := by linarith
      have hE2ne : E2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (mem_Ioi.mp heps))
      dsimp only [x2]
      have hcs : Real.cos eps ^ 2 = 1 - Real.sin eps ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq eps]
      rw [hcs]
      apply mul_left_cancel₀ (mul_ne_zero hMne hE2ne)
      have hL : M * E2 * (-(c0 / 2) * (Real.sin eps ^ 2 / E2) / M) =
          -(c0 / 2) * Real.sin eps ^ 2 := by
        field_simp
      have hR : M * E2 * ((c0 * (1 - Real.sin eps ^ 2) / M - c0) / E2) =
          c0 * (1 - Real.sin eps ^ 2) - c0 * M := by
        field_simp
      rw [hL, hR, hM_def]
      ring
    have hslope := hasDerivAt_iff_tendsto_slope.mp hEdiff
    have hpeano (y : ℝ → ℝ) (L : ℝ)
        (hy : Tendsto (fun eps ↦ (y eps - c0) / eps ^ 2) (𝓝[>] 0) (𝓝 L)) :
        Tendsto (fun eps ↦ (E (y eps) - E c0) / eps ^ 2) (𝓝[>] 0) (𝓝 (E'c0 * L)) := by
      have hyl : Tendsto y (𝓝[>] 0) (𝓝 c0) := by
        have h0 : Tendsto (fun eps : ℝ ↦ eps ^ 2) (𝓝[>] 0) (𝓝 0) := by
          have hid : Tendsto (fun eps : ℝ ↦ eps) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
            tendsto_id.mono_left nhdsWithin_le_nhds
          simpa using hid.pow 2
        have hmul := hy.mul h0
        simp only [mul_zero] at hmul
        have hsub : Tendsto (fun eps ↦ y eps - c0) (𝓝[>] 0) (𝓝 0) := by
          refine hmul.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with eps heps
          exact div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt (mem_Ioi.mp heps)))
        simpa using hsub.add_const c0
      have hg : Tendsto (fun z ↦ if z = c0 then E'c0 else (E z - E c0) / (z - c0))
          (𝓝 c0) (𝓝 E'c0) := by
        rw [Metric.tendsto_nhds]
        intro δ hδ
        have h := Metric.tendsto_nhds.mp hslope δ hδ
        rw [eventually_nhdsWithin_iff] at h
        filter_upwards [h] with z hz
        by_cases hzc : z = c0
        · simp [hzc, hδ]
        · simpa [hzc, slope_def_field] using hz hzc
      have hcomp := (hg.comp hyl).mul hy
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with eps heps
      dsimp only [Function.comp_apply]
      by_cases hzc : y eps = c0
      · simp [hzc]
      · simp only [hzc, ↓reduceIte]
        field_simp [sub_ne_zero.mpr hzc, pow_ne_zero 2 (ne_of_gt (mem_Ioi.mp heps))]
    have hE1 := hpeano x1 (-c0) hdiff1
    have hE2 := hpeano x2 (-c0 / 2) hdiff2
    have hsub := (hE1.sub hE2).const_mul c0⁻¹
    have hval : c0⁻¹ * (E'c0 * -c0 - E'c0 * (-c0 / 2)) = -E'c0 / 2 := by
      field_simp [hc0.ne']; ring
    rw [hval] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with eps _
    dsimp only [x1, x2]; ring
  have harccos2 : Tendsto (fun eps : ℝ ↦ Real.arccos (Real.cos eps ^ 2) ^ 2 / eps ^ 2)
      (𝓝[>] 0) (𝓝 2) := by
    have hθ0 : Tendsto (fun eps : ℝ ↦ Real.arccos (Real.cos eps ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuous_arccos.tendsto 1).comp hcos_lim
      simpa [Function.comp_def, Real.arccos_one] using h
    have hsin_half : Tendsto (fun u : ℝ ↦ Real.sin (u / 2) / (u / 2)) (𝓝[>] 0) (𝓝 1) := by
      have hhalf : Tendsto (fun u : ℝ ↦ u / 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        have hid : Tendsto (fun u : ℝ ↦ u) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        refine ⟨by simpa using hid.div_const 2, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with u hu
        show 0 < u / 2
        linarith [mem_Ioi.mp hu]
      exact hsin_div.comp hhalf
    have hθ_pos : ∀ᶠ eps in 𝓝[>] (0 : ℝ), 0 < Real.arccos (Real.cos eps ^ 2) := by
      have hltpi : ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ), eps < Real.pi / 2 :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2))
      filter_upwards [self_mem_nhdsWithin, hltpi] with eps heps hpi
      have heps' : 0 < eps := mem_Ioi.mp heps
      have hcos_lt : Real.cos eps < 1 := by
        have h := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
          ⟨heps'.le, by linarith [Real.pi_pos]⟩ heps'
        simpa using h
      have hcos_nn : 0 ≤ Real.cos eps := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hpi.le⟩
      have hsq_lt : Real.cos eps ^ 2 < 1 := by nlinarith
      rw [← Real.arccos_one]
      exact Real.strictAntiOn_arccos ⟨by nlinarith, hsq_lt.le⟩
        (right_mem_Icc.mpr (by norm_num)) hsq_lt
    have hθ_nhds : Tendsto (fun eps : ℝ ↦ Real.arccos (Real.cos eps ^ 2)) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hθ0, hθ_pos⟩
    have hratio : Tendsto (fun eps : ℝ ↦
        2 * (Real.sin eps / eps) ^ 2 / (Real.sin (Real.arccos (Real.cos eps ^ 2) / 2) /
          (Real.arccos (Real.cos eps ^ 2) / 2)) ^ 2) (𝓝[>] 0) (𝓝 2) := by
      have h := ((hsin_div.pow 2).const_mul 2).div
        ((hsin_half.comp hθ_nhds).pow 2) (by norm_num)
      rw [show 2 * (1 : ℝ) ^ 2 / 1 ^ 2 = 2 by norm_num] at h
      exact h.congr (fun eps ↦ by simp [Pi.div_apply])
    refine hratio.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hθ_pos] with eps heps hθp
    have hcos_eq : Real.cos (Real.arccos (Real.cos eps ^ 2)) = Real.cos eps ^ 2 :=
      Real.cos_arccos (by nlinarith [sq_nonneg (Real.cos eps)]) (by nlinarith [Real.cos_sq_le_one eps])
    have h1mc : 1 - Real.cos (Real.arccos (Real.cos eps ^ 2)) =
        2 * Real.sin (Real.arccos (Real.cos eps ^ 2) / 2) ^ 2 := by
      have h := Real.cos_two_mul (Real.arccos (Real.cos eps ^ 2) / 2)
      rw [show 2 * (Real.arccos (Real.cos eps ^ 2) / 2) = Real.arccos (Real.cos eps ^ 2) by ring] at h
      linarith [Real.sin_sq_add_cos_sq (Real.arccos (Real.cos eps ^ 2) / 2)]
    have hsin2_eq : Real.sin eps ^ 2 = 2 * Real.sin (Real.arccos (Real.cos eps ^ 2) / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq eps, hcos_eq, h1mc]
    have hsin_θ_ne : Real.sin (Real.arccos (Real.cos eps ^ 2) / 2) ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hsin2_eq
      have hcos1 : Real.cos eps ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq eps]
      rw [hcos1, Real.arccos_one] at hθp
      exact lt_irrefl 0 hθp
    have hene : eps ≠ 0 := ne_of_gt (mem_Ioi.mp heps)
    have hθne : Real.arccos (Real.cos eps ^ 2) ≠ 0 := ne_of_gt hθp
    rw [div_pow, div_pow, hsin2_eq]
    field_simp [hene, hθne, hsin_θ_ne]
  have hLHS : Tendsto (fun eps : ℝ ↦ lam / 8 * Real.arccos (Real.cos eps ^ 2) ^ 2 / eps ^ 2)
      (𝓝[>] 0) (𝓝 (lam / 4)) := by
    have h := harccos2.const_mul (lam / 8)
    convert h using 1
    · ext eps; ring
    · ring
  have hRHS := hpot.add (hint_B1.add hint_B23)
  have hlim_le : lam / 4 ≤ (-V1 / 2 + (V2 + V3) / 4) + (-E'c0 / 2 + (E 1 - 2 * E (1 / 4))) := by
    apply le_of_tendsto_of_tendsto hLHS hRHS
    filter_upwards [hweak, self_mem_nhdsWithin] with eps hwe heps
    have he2 : 0 < eps ^ 2 := sq_pos_of_pos (mem_Ioi.mp heps)
    have hdiv := div_le_div_of_nonneg_right hwe he2.le
    convert hdiv using 1
    ring
  linarith

end EVIPaper.E6
