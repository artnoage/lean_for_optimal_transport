module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec4.NegativePowers
public import EVIPaper.Found.M.SeparatedBlocks

/-!
Negative midpoint defect at the center of a radial negative-power perturbation.
Appendix D, Step 2 of Theorem `tr:rigidity` applies the derivative test from Lemma `nc:clause1`.

Proofs by antigravity. Canonical integration and verification by codex.
-/

@[expose] public section

namespace EVIPaper.Sec4.Rigidity

open Set Filter Topology Real

/-- Positive chord radius at the center. -/
noncomputable def r0 (α s τ : ℝ) : ℝ := (1 - s) * exp (-2 * α * τ) + s

/-- Fraction of the center radius supplied by the first endpoint. -/
noncomputable def p0 (α s τ : ℝ) : ℝ := (1 - s) * exp (-2 * α * τ) / r0 α s τ

/-- Radial scale at the center. -/
noncomputable def h0 (α β s τ : ℝ) : ℝ := 1 - τ * β * p0 α s τ

/-- Negative-power energy integrand at the center. -/
noncomputable def f0 (d : ℕ) (q α β s τ : ℝ) : ℝ :=
  -(r0 α s τ ^ (2 * q) * h0 α β s τ ^ ((d : ℝ) * (1 - q)))

/-- Midpoint second difference of the center profile at `u = 0`. -/
noncomputable def F0 (d : ℕ) (q α β τ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * f0 d q α β 0 τ + (1 / 2 : ℝ) * f0 d q α β 1 τ - f0 d q α β (1 / 2) τ

theorem F0_eq (d : ℕ) (q α β τ : ℝ) :
    F0 d q α β τ =
      -(1 / 2 : ℝ) * (exp (-4 * q * α * τ) * (1 - τ * β) ^ ((d : ℝ) * (1 - q)))
      - (1 / 2 : ℝ)
      + (((exp (-2 * α * τ) + 1) / 2) ^ (2 * q) *
          (1 - τ * β * (exp (-2 * α * τ) / (exp (-2 * α * τ) + 1))) ^ ((d : ℝ) * (1 - q))) := by
  unfold F0 f0 h0 p0 r0
  have h1 : (1 - (0 : ℝ)) * exp (-2 * α * τ) + 0 = exp (-2 * α * τ) := by ring
  have h1' : (1 - (0 : ℝ)) * exp (-2 * α * τ) = exp (-2 * α * τ) := by ring
  have h2 : (1 - (1 : ℝ)) * exp (-2 * α * τ) + 1 = 1 := by ring
  have h2' : (1 - (1 : ℝ)) * exp (-2 * α * τ) = 0 := by ring
  have h3 : (1 - (1 / 2 : ℝ)) * exp (-2 * α * τ) + 1 / 2 = (exp (-2 * α * τ) + 1) / 2 := by ring
  have h4 : (1 - (1 / 2 : ℝ)) * exp (-2 * α * τ) / ((exp (-2 * α * τ) + 1) / 2) =
      exp (-2 * α * τ) / (exp (-2 * α * τ) + 1) := by
    have hpos : (0 : ℝ) < exp (-2 * α * τ) + 1 := by positivity
    field_simp [hpos.ne']
    ring
  have hexp : exp (-2 * α * τ) ^ (2 * q) = exp (-4 * q * α * τ) := by
    rw [← exp_mul]
    congr 1; ring
  rw [h1, h1', h2, h2', h3, h4, hexp, div_self (exp_pos _).ne', zero_div, mul_zero, sub_zero,
    one_rpow, one_rpow, mul_one, mul_one]
  ring

theorem F0_zero (d : ℕ) (q α β : ℝ) : F0 d q α β 0 = 0 := by
  rw [F0_eq]; norm_num

/-- Existence of a single fixed `τ₀ ∈ (0, τ_max]` with `F0 d q α β τ₀ < 0`
whenever `powerForm d q (-d * β) (4 * α) < 0` (using only 1D `HasDerivAt` twice at `0`). -/
theorem exists_neg_F0 {d : ℕ} (hd : 1 ≤ d) {q α β τ_max : ℝ} (hτm : 0 < τ_max)
    (hτβ : τ_max * |β| ≤ 1 / 4)
    (hneg : powerForm d q (-(d : ℝ) * β) (4 * α) < 0) :
    ∃ τ₀ ∈ Ioc 0 τ_max, F0 d q α β τ₀ < 0 := by
  let a (τ : ℝ) : ℝ := exp (-2 * α * τ)
  let R (τ : ℝ) : ℝ := (a τ + 1) / 2
  let P (τ : ℝ) : ℝ := a τ / (a τ + 1)
  let H (τ : ℝ) : ℝ := 1 - τ * β * P τ
  let R' (τ : ℝ) : ℝ := -α * a τ
  let P' (τ : ℝ) : ℝ := -2 * α * a τ / (a τ + 1) ^ 2
  let H' (τ : ℝ) : ℝ := -β * P τ - τ * β * P' τ
  let g0 (τ : ℝ) : ℝ := exp (-4 * q * α * τ) * (1 - τ * β) ^ ((d : ℝ) * (1 - q))
  let L0 (τ : ℝ) : ℝ := -4 * q * α - (d : ℝ) * (1 - q) * β / (1 - τ * β)
  let gm (τ : ℝ) : ℝ := R τ ^ (2 * q) * H τ ^ ((d : ℝ) * (1 - q))
  let Lm (τ : ℝ) : ℝ := 2 * q * (R' τ / R τ) + (d : ℝ) * (1 - q) * (H' τ / H τ)
  let F0' (τ : ℝ) : ℝ := -(1 / 2 : ℝ) * (g0 τ * L0 τ) + gm τ * Lm τ
  have h1mβ : ∀ τ ∈ Ioo (-τ_max) τ_max, 0 < 1 - τ * β := by
    intro τ hτ
    have h1 : |τ * β| ≤ 1 / 4 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_lt.mpr hτ).le (abs_nonneg _)).trans hτβ
    linarith [le_abs_self (τ * β)]
  have hP_mem : ∀ τ : ℝ, 0 < P τ ∧ P τ < 1 := by
    intro τ
    have ha : 0 < a τ := exp_pos _
    exact ⟨div_pos ha (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hH_pos : ∀ τ ∈ Ioo (-τ_max) τ_max, 0 < H τ := by
    intro τ hτ
    have h1 : |τ * β| ≤ 1 / 4 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_lt.mpr hτ).le (abs_nonneg _)).trans hτβ
    have hP := hP_mem τ
    have h2 : |τ * β * P τ| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hP.1]
      nlinarith [abs_nonneg (τ * β)]
    dsimp [H]
    linarith [le_abs_self (τ * β * P τ)]
  have hR_pos : ∀ τ : ℝ, 0 < R τ := fun τ ↦ by dsimp [R, a]; positivity
  have ha_deriv (τ : ℝ) : HasDerivAt a (-2 * α * a τ) τ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -2 * α * t) (-2 * α) τ := by
      simpa using (hasDerivAt_id τ).const_mul (-2 * α)
    simpa [a, mul_comm] using h1.exp
  have hR_deriv (τ : ℝ) : HasDerivAt R (R' τ) τ := by
    have h1 := ((ha_deriv τ).add_const 1).div_const 2
    convert h1 using 1; dsimp [R']; ring
  have hP_deriv (τ : ℝ) : HasDerivAt P (P' τ) τ := by
    have ha1 : a τ + 1 ≠ 0 := by dsimp [a]; positivity
    have h1 := (ha_deriv τ).div ((ha_deriv τ).add_const 1) ha1
    convert h1 using 1; dsimp [P']; field_simp [ha1]; ring
  have hH_deriv (τ : ℝ) : HasDerivAt H (H' τ) τ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * β) β τ := by
      simpa using (hasDerivAt_id τ).mul_const β
    have h2 := (h1.mul (hP_deriv τ)).const_sub 1
    convert h2 using 1; dsimp [H']; ring
  have hF0_deriv : ∀ τ ∈ Ioo (-τ_max) τ_max, HasDerivAt (F0 d q α β) (F0' τ) τ := by
    intro τ hτ
    have h1 := h1mβ τ hτ
    have hH := hH_pos τ hτ
    have hR := hR_pos τ
    have hg0 : HasDerivAt g0 (g0 τ * L0 τ) τ := by
      have he1 : HasDerivAt (fun t : ℝ ↦ exp (-4 * q * α * t))
          (-4 * q * α * exp (-4 * q * α * τ)) τ := by
        have hlin : HasDerivAt (fun t : ℝ ↦ -4 * q * α * t) (-4 * q * α) τ := by
          simpa using (hasDerivAt_id τ).const_mul (-4 * q * α)
        simpa [mul_comm] using hlin.exp
      have hlin2 : HasDerivAt (fun t : ℝ ↦ 1 - t * β) (-β) τ := by
        have hmul : HasDerivAt (fun t : ℝ ↦ t * β) β τ := by
          simpa using (hasDerivAt_id τ).mul_const β
        exact hmul.const_sub 1
      have hrp : HasDerivAt (fun t : ℝ ↦ (1 - t * β) ^ ((d : ℝ) * (1 - q)))
          ((d : ℝ) * (1 - q) * (1 - τ * β) ^ ((d : ℝ) * (1 - q) - 1) * (-β)) τ := by
        have h := (Real.hasDerivAt_rpow_const (p := (d : ℝ) * (1 - q)) (x := 1 - τ * β)
          (Or.inl h1.ne')).comp τ hlin2
        exact h
      have hm := he1.mul hrp
      convert hm using 1
      dsimp [g0, L0]
      rw [Real.rpow_sub_one h1.ne']
      field_simp [h1.ne']
      ring
    have hgm : HasDerivAt gm (gm τ * Lm τ) τ := by
      have hr1 : HasDerivAt (fun t : ℝ ↦ R t ^ (2 * q))
          (2 * q * R τ ^ (2 * q - 1) * R' τ) τ := by
        have h := (Real.hasDerivAt_rpow_const (p := 2 * q) (x := R τ)
          (Or.inl hR.ne')).comp τ (hR_deriv τ)
        exact h
      have hr2 : HasDerivAt (fun t : ℝ ↦ H t ^ ((d : ℝ) * (1 - q)))
          ((d : ℝ) * (1 - q) * H τ ^ ((d : ℝ) * (1 - q) - 1) * H' τ) τ := by
        have h := (Real.hasDerivAt_rpow_const (p := (d : ℝ) * (1 - q)) (x := H τ)
          (Or.inl hH.ne')).comp τ (hH_deriv τ)
        exact h
      have hm := hr1.mul hr2
      convert hm using 1
      dsimp [gm, Lm]
      rw [Real.rpow_sub_one hR.ne', Real.rpow_sub_one hH.ne']
      field_simp [hR.ne', hH.ne']
    have hfun : F0 d q α β = fun t ↦ -(1 / 2 : ℝ) * g0 t - (1 / 2 : ℝ) + gm t := by
      funext t; exact F0_eq d q α β t
    rw [hfun]
    exact ((hg0.const_mul (-(1 / 2 : ℝ))).sub_const (1 / 2 : ℝ)).add hgm
  have hF0'_zero : F0' 0 = 0 := by
    dsimp [F0', g0, L0, gm, Lm, R, R', P, P', H, H', a]
    norm_num
    ring
  -- Second derivative of `F0` at `0` equals `powerForm d q (-d * β) (4 * α) / 4`.
  have hF0'_deriv_zero : HasDerivAt F0' (powerForm d q (-(d : ℝ) * β) (4 * α) / 4) 0 := by
    have ha0 : a 0 = 1 := by simp [a]
    have hR0 : R 0 = 1 := by simp [R, a]
    have hR'0 : R' 0 = -α := by simp [R', a]
    have hP0 : P 0 = 1 / 2 := by simp [P, a]; norm_num
    have hP'0 : P' 0 = -α / 2 := by simp [P', a]; ring
    have hH0 : H 0 = 1 := by simp [H]
    have hH'0 : H' 0 = -β / 2 := by simp [H', hP0]; ring
    have hg00 : g0 0 = 1 := by simp [g0]
    have hgm0 : gm 0 = 1 := by simp [gm, hR0, hH0]
    have hL00 : L0 0 = -4 * q * α - (d : ℝ) * (1 - q) * β := by simp [L0]
    have hLm0 : Lm 0 = -2 * q * α - (d : ℝ) * (1 - q) * β / 2 := by
      simp [Lm, hR0, hR'0, hH0, hH'0]; ring
    have hlin0 : HasDerivAt (fun t : ℝ ↦ 1 - t * β) (-β) 0 := by
      have hmul : HasDerivAt (fun t : ℝ ↦ t * β) β 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const β
      exact hmul.const_sub 1
    have hg0_d : HasDerivAt g0 (L0 0) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ exp (-4 * q * α * t)) (-4 * q * α) 0 := by
        have hl : HasDerivAt (fun t : ℝ ↦ -4 * q * α * t) (-4 * q * α) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-4 * q * α)
        simpa using hl.exp
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t * β) ^ ((d : ℝ) * (1 - q)))
          (-((d : ℝ) * (1 - q) * β)) 0 := by
        have hne : (1 - (0 : ℝ) * β) ≠ 0 := by norm_num
        have hrp : HasDerivAt (fun t : ℝ ↦ (1 - t * β) ^ ((d : ℝ) * (1 - q)))
            ((d : ℝ) * (1 - q) * (1 - (0 : ℝ) * β) ^ ((d : ℝ) * (1 - q) - 1) * (-β)) 0 := by
          have h := (Real.hasDerivAt_rpow_const (p := (d : ℝ) * (1 - q))
            (x := 1 - (0 : ℝ) * β) (Or.inl hne)).comp (0 : ℝ) hlin0
          exact h
        exact hrp.congr_deriv (by norm_num)
      convert h1.mul h2 using 1
      rw [hL00]; norm_num; ring
    have hL0_d : HasDerivAt L0 (-((d : ℝ) * (1 - q) * β ^ 2)) 0 := by
      have hdiv := (hasDerivAt_const (0 : ℝ) ((d : ℝ) * (1 - q) * β)).div hlin0 (by norm_num)
      have hsub := hdiv.const_sub (-4 * q * α)
      convert hsub using 1; norm_num; ring
    have hR'_d : HasDerivAt R' (2 * α ^ 2) 0 := by
      have h1 := (ha_deriv 0).const_mul (-α)
      convert h1 using 1; rw [ha0]; ring
    have hH'_d : HasDerivAt H' (α * β) 0 := by
      have h1 := (hP_deriv 0).const_mul (-β)
      have h2 : HasDerivAt (fun t : ℝ ↦ t * β * P' t) (β * P' 0) 0 := by
        have hl : HasDerivAt (fun t : ℝ ↦ t * β) β 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const β
        have hd' : DifferentiableAt ℝ P' 0 := by
          dsimp [P', a]
          fun_prop (disch := positivity)
        convert hl.mul hd'.hasDerivAt using 1; ring
      convert h1.sub h2 using 1; rw [hP'0]; ring
    have hgm_d : HasDerivAt gm (Lm 0) 0 := by
      have hr1 : HasDerivAt (fun t : ℝ ↦ R t ^ (2 * q)) (2 * q * R' 0) 0 := by
        have h : HasDerivAt (fun t : ℝ ↦ R t ^ (2 * q))
            (2 * q * R 0 ^ (2 * q - 1) * R' 0) 0 :=
          (Real.hasDerivAt_rpow_const (p := 2 * q) (x := R 0)
            (Or.inl (by rw [hR0]; norm_num))).comp (0 : ℝ) (hR_deriv 0)
        exact h.congr_deriv (by rw [hR0]; norm_num)
      have hr2 : HasDerivAt (fun t : ℝ ↦ H t ^ ((d : ℝ) * (1 - q)))
          ((d : ℝ) * (1 - q) * H' 0) 0 := by
        have h : HasDerivAt (fun t : ℝ ↦ H t ^ ((d : ℝ) * (1 - q)))
            ((d : ℝ) * (1 - q) * H 0 ^ ((d : ℝ) * (1 - q) - 1) * H' 0) 0 :=
          (Real.hasDerivAt_rpow_const (p := (d : ℝ) * (1 - q)) (x := H 0)
            (Or.inl (by rw [hH0]; norm_num))).comp (0 : ℝ) (hH_deriv 0)
        exact h.congr_deriv (by rw [hH0]; norm_num)
      convert hr1.mul hr2 using 1
      rw [hR0, hH0, hR'0, hH'0, hLm0]; norm_num; ring
    have hLm_d : HasDerivAt Lm (2 * q * α ^ 2 + (d : ℝ) * (1 - q) * (α * β - β ^ 2 / 4)) 0 := by
      have hd1 := (hR'_d.div (hR_deriv 0) (by rw [hR0]; norm_num)).const_mul (2 * q)
      have hd2 := (hH'_d.div (hH_deriv 0) (by rw [hH0]; norm_num)).const_mul ((d : ℝ) * (1 - q))
      convert hd1.add hd2 using 1
      rw [hR0, hR'0, hH0, hH'0]; ring
    have hcomb := ((hg0_d.mul hL0_d).const_mul (-(1 / 2 : ℝ))).add (hgm_d.mul hLm_d)
    convert hcomb using 1
    rw [hg00, hgm0, hL00, hLm0]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold powerForm
    field_simp [hd_ne]
    ring
  have hslope : Tendsto (fun τ : ℝ ↦ F0' τ / τ) (𝓝[>] 0)
      (𝓝 (powerForm d q (-(d : ℝ) * β) (4 * α) / 4)) := by
    have h := hF0'_deriv_zero.tendsto_slope_zero_right
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ _
    rw [zero_add, hF0'_zero, sub_zero, smul_eq_mul, inv_mul_eq_div]
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), F0' τ < 0 := by
    filter_upwards [hslope.eventually
      (Iio_mem_nhds (by linarith : powerForm d q (-(d : ℝ) * β) (4 * α) / 4 < 0)),
      self_mem_nhdsWithin] with τ hlt (hτ : 0 < τ)
    exact (div_neg_iff.mp hlt).resolve_left (fun h ↦ by linarith [h.2]) |>.1
  obtain ⟨δ, hδpos, hδneg⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let τ₀ := min (δ / 2) (τ_max / 2)
  have hτ₀_pos : 0 < τ₀ := lt_min (half_pos hδpos) (half_pos hτm)
  have hτ₀_lt : τ₀ < τ_max := (min_le_right _ _).trans_lt (by linarith)
  have hanti : StrictAntiOn (F0 d q α β) (Icc 0 τ₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 τ₀) ?_ ?_
    · intro τ hτ
      have hmem : τ ∈ Ioo (-τ_max) τ_max := ⟨by linarith [hτ.1], by linarith [hτ.2, hτ₀_lt]⟩
      exact (hF0_deriv τ hmem).continuousAt.continuousWithinAt
    · intro τ hτ
      rw [interior_Icc] at hτ
      have hmem : τ ∈ Ioo (-τ_max) τ_max := ⟨by linarith [hτ.1], by linarith [hτ.2, hτ₀_lt]⟩
      rw [(hF0_deriv τ hmem).deriv]
      apply hδneg
      refine ⟨?_, hτ.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ.1]
      linarith [hτ.2, min_le_left (δ / 2) (τ_max / 2)]
  refine ⟨τ₀, ⟨hτ₀_pos, hτ₀_lt.le⟩, ?_⟩
  have hlt := hanti (left_mem_Icc.mpr hτ₀_pos.le) (right_mem_Icc.mpr hτ₀_pos.le) hτ₀_pos
  rwa [F0_zero] at hlt

/-- Outside the classified exponent range, one radial test has strictly negative
center defect and obeys both smallness bounds on the chosen spatial ball. (codex) -/
theorem tr_rigidity_radial_profile {d : ℕ} (hd : 1 ≤ d) {q r : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hout : ¬ QRange d q) (hr : 0 ≤ r) :
    ∃ α β τ : ℝ, 0 < τ ∧ τ * |β| ≤ 1 / 4 ∧ τ * |β| * r ≤ 1 / 4 ∧
      powerForm d q (-(d : ℝ) * β) (4 * α) < 0 ∧ F0 d q α β τ < 0 := by
  obtain ⟨x, y, hxy⟩ := exists_negative_direction hd hq0 hq1 hout
  let α := y / 4
  let β := -x / (d : ℝ)
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
  have hx : -(d : ℝ) * β = x := by dsimp [β]; field_simp
  have hy : 4 * α = y := by dsimp [α]; ring
  have hneg : powerForm d q (-(d : ℝ) * β) (4 * α) < 0 := by rwa [hx, hy]
  let bound := 4 * (1 + |β|) * (1 + r)
  have hb : 0 < bound := by dsimp [bound]; positivity
  have hsmall : bound⁻¹ * |β| ≤ 1 / 4 := by
    rw [inv_mul_eq_div, div_le_iff₀ hb]
    dsimp [bound]
    nlinarith [mul_nonneg (abs_nonneg β) hr]
  have hsmallr : bound⁻¹ * |β| * r ≤ 1 / 4 := by
    rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hb]
    dsimp [bound]
    nlinarith [abs_nonneg β]
  obtain ⟨τ, hτ, hF⟩ := exists_neg_F0 hd (inv_pos.mpr hb) hsmall hneg
  have hτβ := mul_le_mul_of_nonneg_right hτ.2 (abs_nonneg β)
  exact ⟨α, β, τ, hτ.1, hτβ.trans hsmall,
    (mul_le_mul_of_nonneg_right hτβ hr).trans hsmallr, hneg, hF⟩

/-- Geometric and scalar data for the radial test in Steps 1–2 of Theorem `tr:rigidity`.
Compactness and a reference measure enter later in the construction. (codex) -/
theorem tr_rigidity_radial_data {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {K : Set Y} (hconv : Convex ℝ K)
    (hopen : (interior K).Nonempty) (hdiam : Real.pi / 2 < Metric.diam K)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hout : ¬ QRange (Module.finrank ℝ Y) q) :
    ∃ (x y : Y) (r α β τ : ℝ), 0 < r ∧ r ≤ Real.pi / 5 ∧
      Metric.ball x (2 * r) ⊆ interior K ∧ Metric.ball y r ⊆ interior K ∧
      (∀ p ∈ Metric.ball x (2 * r), ∀ z ∈ Metric.ball y r, Real.pi / 2 < dist p z) ∧
      0 < τ ∧ τ * |β| ≤ 1 / 4 ∧ τ * |β| * r ≤ 1 / 4 ∧
      powerForm (Module.finrank ℝ Y) q (-(Module.finrank ℝ Y : ℝ) * β) (4 * α) < 0 ∧
      F0 (Module.finrank ℝ Y) q α β τ < 0 := by
  obtain ⟨hd, x, y, r, hr, hrπ, hx, hy, hsep⟩ := exists_separated_interior_balls hconv hopen hdiam
  obtain ⟨α, β, τ, hτ⟩ := tr_rigidity_radial_profile hd hq0 hq1 hout hr.le
  exact ⟨x, y, r, α, β, τ, hr, hrπ, hx, hy, hsep, hτ⟩

end EVIPaper.Sec4.Rigidity
