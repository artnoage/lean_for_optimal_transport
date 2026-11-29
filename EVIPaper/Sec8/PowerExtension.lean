module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec6.EVILimits
public import EVIPaper.Sec8.Sublevel

/-! The abstract slope, dissipation, contraction and extension lemmas for Outlook Problem 4.
Source proofs by antigravity in Outlook4_SublevelExtension. Canonical port by codex. -/

@[expose] public section

namespace EVIPaper.Sec8.PowerExtension

open Set Filter Topology Real
open EVIPaper.Sec2 EVIPaper.Sec6 EVIPaper.Sec8

/-! ## Section 1. Restricted sublevel slope equals ambient metric slope -/

section SublevelSlope

variable {X : Type*} [MetricSpace X]

/-- **Lemma 4.D(1).** On any metric space `(X, d)` and any `NeverBot φ : X → EReal`, restricting
`φ` to a sublevel `𝒳_c = {y | φ y ≤ c}` (via canonical `EVIPaper.Sec6.restrictTo`) leaves the
metric slope unchanged at every point `x ∈ 𝒳_c`. -/
theorem metricSlope_restrictTo_sublevel_eq {φ : X → EReal} (hbot : NeverBot φ)
    {c : ℝ} {x : X} (hx : x ∈ sublevel φ c) :
    metricSlope (restrictTo φ (sublevel φ c)) x = metricSlope φ x := by
  have hx_dom : x ∈ dom φ := lt_of_le_of_lt hx (EReal.coe_lt_top c)
  have hx_rdom : x ∈ dom (restrictTo φ (sublevel φ c)) := by
    change restrictTo φ (sublevel φ c) x < ⊤
    rw [restrictTo_of_mem hx]
    exact hx_dom
  have hquot : slopeQuotient (restrictTo φ (sublevel φ c)) x = slopeQuotient φ x := by
    funext y
    unfold slopeQuotient
    rw [restrictTo_of_mem hx]
    by_cases hy : y ∈ sublevel φ c
    · rw [restrictTo_of_mem hy]
    · simp only [restrictTo, hy, ite_false]
      have hgt : φ x < φ y := lt_of_le_of_lt hx (not_le.mp hy)
      have hnotlt1 : ¬((⊤ : EReal) < φ x) := not_lt_of_ge le_top
      have hnotlt2 : ¬(φ y < φ x) := not_lt_of_ge hgt.le
      have hsub_top : φ x - ⊤ ≤ 0 := by
        rw [← coe_toReal_of_mem_dom hbot hx_dom]
        simp [sub_eq_add_neg]
      have hsub_y : φ x - φ y ≤ 0 := by
        by_cases hy_top : φ y = ⊤
        · rw [hy_top]; exact hsub_top
        · have hy_dom : y ∈ dom φ := lt_top_iff_ne_top.mpr hy_top
          rw [← coe_toReal_of_mem_dom hbot hx_dom, ← coe_toReal_of_mem_dom hbot hy_dom,
            ← EReal.coe_sub]
          have hle : (φ x).toReal ≤ (φ y).toReal := by
            have := hgt.le
            rw [← coe_toReal_of_mem_dom hbot hx_dom, ← coe_toReal_of_mem_dom hbot hy_dom,
              EReal.coe_le_coe_iff] at this
            exact this
          exact EReal.coe_le_coe_iff.mpr (sub_nonpos.mpr hle)
      simp only [hnotlt1, hnotlt2, ite_false, max_eq_right hsub_top, max_eq_right hsub_y]
  simp only [metricSlope, hx_dom, hx_rdom, ite_true, hquot]

end SublevelSlope

/-! ## Section 2. Dissipation exponent, threshold, and two-regime `L^∞` algebra -/

section DissipationAlgebra

/-- The scalar exponential factor in the two-regime density estimate (4.10). -/
theorem div_one_sub_exp_neg_le {x : ℝ} (hx : 0 < x) :
    x / (1 - Real.exp (-x)) ≤ 1 + x := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) h1
  have hden_pos : 0 < 1 - Real.exp (-x) := by
    have : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
    linarith
  have hden_ge : x / (1 + x) ≤ 1 - Real.exp (-x) := by
    have hsub : 1 - (1 + x)⁻¹ = x / (1 + x) := by
      field_simp [show 1 + x ≠ 0 by linarith]; ring
    linarith only [h2, hsub]
  rw [div_le_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_left hden_ge (show 0 ≤ 1 + x by linarith)
  have hcancel : (1 + x) * (x / (1 + x)) = x := mul_div_cancel₀ x (by linarith)
  linarith only [hmul, hcancel]

/-- **Lemma 4.C algebraic core.** Exact exponent and threshold algebra for the super-quadratic
dissipation inequality in dimension `d ≥ 1` and top power `p > 1`, together with the elementary
two-regime `L^∞` bound `x / (1 - exp(-x)) ≤ 1 + x`. -/
theorem dissipation_threshold_algebra {d : ℕ} (hd : 1 ≤ d) {p αstar η CS κ Alow E : ℝ}
    (hp : 1 < p) (hα : 0 < αstar) (hη : 0 < η) (hCS : 0 < CS) (hκ : 0 ≤ κ)
    (hE_thr : max (2 * Alow) (η⁻¹ * (2 * CS * κ / (αstar * η)) ^ ((d : ℝ) * (p - 1))) ≤ E)
    (hE_pos : 0 < E) :
    let γ : ℝ := 2 + 2 / ((d : ℝ) * (p - 1))
    let αexp : ℝ := ((d : ℝ) * (p - 1)) / ((d : ℝ) * (p - 1) + 2)
    2 < γ ∧
      0 < αexp ∧ αexp < 1 ∧
      αexp = 1 / (γ - 1) ∧
      CS * κ * (p - 1) * E ≤ (1 / 2) * (αstar * (p - 1) * (η * E) ^ (1 + 1 / ((d : ℝ) * (p - 1)))) ∧
      (∀ x : ℝ, 0 < x → x / (1 - Real.exp (-x)) ≤ 1 + x) := by
  intro γ αexp
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hdp : 0 < (d : ℝ) * (p - 1) := mul_pos hd_pos hp1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [γ]; linarith [div_pos (show (0 : ℝ) < 2 by norm_num) hdp]
  · dsimp only [αexp]; exact div_pos hdp (by linarith)
  · dsimp only [αexp]; rw [div_lt_one (by linarith)]; linarith
  · have h1 : γ - 1 = ((d : ℝ) * (p - 1) + 2) / ((d : ℝ) * (p - 1)) := by
      dsimp only [γ]; field_simp [hdp.ne']; ring
    dsimp only [αexp]
    rw [h1, one_div_div]
  · have hE_ge : η⁻¹ * (2 * CS * κ / (αstar * η)) ^ ((d : ℝ) * (p - 1)) ≤ E :=
      (le_max_right _ _).trans hE_thr
    have hηE_ge : (2 * CS * κ / (αstar * η)) ^ ((d : ℝ) * (p - 1)) ≤ η * E := by
      have := mul_le_mul_of_nonneg_left hE_ge hη.le
      rwa [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul] at this
    have hpow_ge : 2 * CS * κ / (αstar * η) ≤ (η * E) ^ (1 / ((d : ℝ) * (p - 1))) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hηE_ge
        (div_nonneg zero_le_one hdp.le)
      rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * CS * κ / (αstar * η)),
        mul_one_div_cancel hdp.ne', Real.rpow_one] at h1
      exact h1
    have hmul1 : 2 * CS * κ ≤ αstar * η * (η * E) ^ (1 / ((d : ℝ) * (p - 1))) := by
      have := (div_le_iff₀ (mul_pos hα hη)).mp hpow_ge
      linarith only [this]
    have hmul2 : 2 * CS * κ * ((p - 1) * E) ≤
        αstar * η * (η * E) ^ (1 / ((d : ℝ) * (p - 1))) * ((p - 1) * E) :=
      mul_le_mul_of_nonneg_right hmul1 (mul_pos hp1 hE_pos).le
    have hpow_add : (η * E) ^ (1 + 1 / ((d : ℝ) * (p - 1))) =
        (η * E) * (η * E) ^ (1 / ((d : ℝ) * (p - 1))) := by
      rw [Real.rpow_add (mul_pos hη hE_pos), Real.rpow_one]
    rw [hpow_add]
    linarith only [hmul2]
  · exact fun _ hx ↦ div_one_sub_exp_neg_le hx

end DissipationAlgebra

/-! ## Section 3. Pointwise right-derivative ODI integration -/

section ODIIntegration

/-- **Elementary Dini–Zygmund monotonicity lemma.** A continuous function on `[a, b]` whose
right derivative is nonnegative at every point of `[a, b)` is nondecreasing on `[a, b]`. -/
private theorem le_of_continuousOn_hasDerivWithinAt_Ici_nonneg {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn h (Icc a b))
    (hderiv : ∀ r ∈ Ico a b, ∃ d ≥ 0, HasDerivWithinAt h d (Ici r) r) :
    h a ≤ h b := by
  by_contra hlt
  push Not at hlt
  rcases hab.eq_or_lt with rfl | hab_lt
  · exact lt_irrefl _ hlt
  let ε : ℝ := (h a - h b) / (2 * (b - a))
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by linarith)
  let g : ℝ → ℝ := fun r ↦ h r + ε * (r - a)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hcont.add ((continuousOn_const).mul (continuousOn_id.sub continuousOn_const))
  have hgb : g b < g a := by
    dsimp only [g]
    have hεba : ε * (b - a) = (h a - h b) / 2 := by
      dsimp only [ε]; field_simp [show b - a ≠ 0 by linarith]
    linarith only [hlt, hεba]
  let S : Set ℝ := {r ∈ Icc a b | g a ≤ g r}
  have hS_ne : S.Nonempty := ⟨a, left_mem_Icc.mpr hab, le_rfl⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ hr ↦ hr.1.2⟩
  let s : ℝ := sSup S
  have ha_le_s : a ≤ s := le_csSup hS_bdd ⟨left_mem_Icc.mpr hab, le_rfl⟩
  have hs_le_b : s ≤ b := csSup_le hS_ne fun _ hr ↦ hr.1.2
  have hS_closed : IsClosed S := by
    have h1 : S = Icc a b ∩ {r | g a ≤ g r} := rfl
    have hpre : IsClosed {r ∈ Icc a b | g a ≤ g r} :=
      hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    exact hpre
  have hs_mem : s ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs_lt_b : s < b := by
    rcases hs_le_b.eq_or_lt with hsb | hlt'
    · rw [hsb] at hs_mem
      exact absurd hs_mem.2 (not_le.mpr hgb)
    · exact hlt'
  obtain ⟨d, hd0, hds⟩ := hderiv s ⟨ha_le_s, hs_lt_b⟩
  have hgd : HasDerivWithinAt g (d + ε) (Ici s) s := by
    have hlin : HasDerivWithinAt (fun r : ℝ ↦ ε * (r - a)) ε (Ici s) s := by
      have h1 := ((hasDerivAt_id' s).fun_sub (hasDerivAt_const s a)).const_mul ε
      simpa only [sub_zero, mul_one] using h1.hasDerivWithinAt
    exact hds.fun_add hlin
  have hslope : Tendsto (fun x : ℝ ↦ (x - s)⁻¹ * (g x - g s)) (𝓝[>] s) (𝓝 (d + ε)) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp hgd
    have hset : Ici s \ {s} = Ioi s := by
      ext y; simp [lt_iff_le_and_ne, ne_comm]
    rw [hset] at h
    exact h.congr fun x ↦ by rw [slope_def_field, div_eq_inv_mul]
  have hpos_lim : 0 < d + ε := add_pos_of_nonneg_of_pos hd0 hε
  have hev : ∀ᶠ x in 𝓝[>] s, 0 < (x - s)⁻¹ * (g x - g s) :=
    hslope.eventually (Ioi_mem_nhds hpos_lim)
  have hev_lt : ∀ᶠ x in 𝓝[>] s, x < b :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs_lt_b)
  have hall : ∀ᶠ x in 𝓝[>] s, s < x ∧ 0 < (x - s)⁻¹ * (g x - g s) ∧ x < b := by
    filter_upwards [self_mem_nhdsWithin, hev, hev_lt] with x hx1 hx2 hx3
    exact ⟨hx1, hx2, hx3⟩
  obtain ⟨x, hx_gt, hx_slope, hx_lt⟩ := hall.exists
  have hgt : g s < g x := by
    have h1 : 0 < g x - g s := pos_of_mul_pos_right hx_slope (inv_nonneg.mpr (sub_pos.mpr hx_gt).le)
    linarith only [h1]
  have hmem_x : x ∈ S :=
    ⟨⟨by linarith [ha_le_s, hx_gt], hx_lt.le⟩, hs_mem.2.trans hgt.le⟩
  have hle_s : x ≤ s := le_csSup hS_bdd hmem_x
  linarith only [hle_s, hx_gt]

/-- **Lemma 4.D(2) (Universal energy-independent smoothing from right-derivative ODI).**
If `e : (0, ∞) → (0, ∞)` is continuous and nonincreasing, and at every `r > 0` with
`e r > E_thr` its right derivative satisfies `d⁺e/dt(r) ≤ -c_* (e r)^γ` (`c_* > 0`, `γ > 1`),
then for every `t > 0`,
`e t ≤ max E_thr (((γ - 1) * c_* * t) ^ (-(1 / (γ - 1))))`. -/
theorem odi_universal_energy_bound {e : ℝ → ℝ} {E_thr cstar γ : ℝ}
    (hc : 0 < cstar) (hγ : 1 < γ)
    (hcont : ContinuousOn e (Ioi 0))
    (hanti : AntitoneOn e (Ioi 0))
    (hpos : ∀ r > 0, 0 < e r)
    (hodi : ∀ r > 0, E_thr < e r → ∃ d, d ≤ -cstar * (e r) ^ γ ∧ HasDerivWithinAt e d (Ici r) r)
    {t : ℝ} (ht : 0 < t) :
    e t ≤ max E_thr (((γ - 1) * cstar * t) ^ (-(1 / (γ - 1)))) := by
  by_cases hle : e t ≤ E_thr
  · exact hle.trans (le_max_left _ _)
  push Not at hle
  apply le_trans _ (le_max_right _ _)
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hpow_ge : (γ - 1) * cstar * t ≤ (e t) ^ (-(γ - 1)) := by
    have hε_bound : ∀ ε ∈ Ioo 0 t, (γ - 1) * cstar * (t - ε) ≤ (e t) ^ (-(γ - 1)) := by
      intro ε hε
      let h : ℝ → ℝ := fun r ↦ (e r) ^ (-(γ - 1)) - (γ - 1) * cstar * r
      have hh_cont : ContinuousOn h (Icc ε t) := by
        have hsub : Icc ε t ⊆ Ioi (0 : ℝ) := fun r hr ↦ lt_of_lt_of_le hε.1 hr.1
        have hec : ContinuousOn e (Icc ε t) := hcont.mono hsub
        have hrp : ContinuousOn (fun r ↦ (e r) ^ (-(γ - 1))) (Icc ε t) :=
          hec.rpow_const fun r hr ↦ Or.inl (hpos r (hsub hr)).ne'
        exact hrp.sub ((continuousOn_const).mul continuousOn_id)
      have hh_deriv : ∀ r ∈ Ico ε t, ∃ d ≥ 0, HasDerivWithinAt h d (Ici r) r := by
        intro r hr
        have hr_pos : 0 < r := lt_of_lt_of_le hε.1 hr.1
        have her_gt : E_thr < e r := lt_of_lt_of_le hle (hanti hr_pos ht hr.2.le)
        obtain ⟨de, hde_le, hde⟩ := hodi r hr_pos her_gt
        have her_pos : 0 < e r := hpos r hr_pos
        have hrp_d := hde.rpow_const (p := -(γ - 1)) (Or.inl her_pos.ne')
        have hlin_d : HasDerivWithinAt (fun s : ℝ ↦ (γ - 1) * cstar * s) ((γ - 1) * cstar) (Ici r) r := by
          simpa only [mul_one] using ((hasDerivAt_id' r).const_mul ((γ - 1) * cstar)).hasDerivWithinAt
        refine ⟨de * -(γ - 1) * (e r) ^ (-(γ - 1) - 1) - (γ - 1) * cstar, ?_, hrp_d.fun_sub hlin_d⟩
        have hpow_neg : (e r) ^ (-(γ - 1) - 1) = (e r) ^ (-γ) := by congr 1; ring
        have hprod : (e r) ^ (-γ) * (e r) ^ γ = 1 := by
          rw [← Real.rpow_add her_pos, neg_add_cancel, Real.rpow_zero]
        have hmul : (-(γ - 1) * (e r) ^ (-γ)) * (-cstar * (e r) ^ γ) ≤
            (-(γ - 1) * (e r) ^ (-γ)) * de :=
          mul_le_mul_of_nonpos_left hde_le
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ1.le) (Real.rpow_nonneg her_pos.le _))
        have hLHS : (-(γ - 1) * (e r) ^ (-γ)) * (-cstar * (e r) ^ γ) = (γ - 1) * cstar := by
          calc (-(γ - 1) * (e r) ^ (-γ)) * (-cstar * (e r) ^ γ)
              = (γ - 1) * cstar * ((e r) ^ (-γ) * (e r) ^ γ) := by ring
            _ = (γ - 1) * cstar := by rw [hprod, mul_one]
        have hcomm : de * -(γ - 1) * (e r) ^ (-γ) = (-(γ - 1) * (e r) ^ (-γ)) * de := by ring
        rw [hpow_neg, hcomm]
        linarith only [hmul, hLHS]
      have hmono := le_of_continuousOn_hasDerivWithinAt_Ici_nonneg hε.2.le hh_cont hh_deriv
      dsimp only [h] at hmono
      have hpos_eε : 0 < (e ε) ^ (-(γ - 1)) := Real.rpow_pos_of_pos (hpos ε hε.1) _
      linarith only [hmono, hpos_eε]
    have hlim : Tendsto (fun ε : ℝ ↦ (γ - 1) * cstar * (t - ε)) (𝓝[>] 0)
        (𝓝 ((γ - 1) * cstar * t)) := by
      have h1 : Tendsto (fun ε : ℝ ↦ (γ - 1) * cstar * (t - ε)) (𝓝 0)
          (𝓝 ((γ - 1) * cstar * (t - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_id)
      simpa only [sub_zero] using h1.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with ε hε0 hεt
    exact hε_bound ε ⟨hε0, hεt⟩
  have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hpow_ge
    (neg_nonpos.mpr (div_nonneg zero_le_one hγ1.le))
  have h2 : ((e t) ^ (-(γ - 1))) ^ (-(1 / (γ - 1))) = e t := by
    rw [← Real.rpow_mul (hpos t ht).le]
    have : -(γ - 1) * -(1 / (γ - 1)) = 1 := by field_simp [hγ1.ne']
    rw [this, Real.rpow_one]
  rwa [h2] at h1

end ODIIntegration

/-! ## Section 4. Integrable sublevel contraction and unique extension to `closure (dom φ)` -/

section SublevelExtension

variable {X : Type*} [MetricSpace X]

/-- Explicit integrable contraction factor `K(t) = exp(L * (E_thr * t + C_E / (1 - α) * t^{1 - α}))`. -/
noncomputable def contractionFactor (L E_thr C_E α t : ℝ) : ℝ :=
  Real.exp (L * (E_thr * t + C_E / (1 - α) * t ^ (1 - α)))

theorem contractionFactor_mono {L E_thr C_E α : ℝ} (hL : 0 ≤ L) (hEthr : 0 ≤ E_thr)
    (hCE : 0 ≤ C_E) (hα1 : α < 1) :
    MonotoneOn (contractionFactor L E_thr C_E α) (Ici 0) := by
  intro s hs t ht hst
  unfold contractionFactor
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hL
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1 : E_thr * s ≤ E_thr * t := mul_le_mul_of_nonneg_left hst hEthr
  have h2 : C_E / (1 - α) * s ^ (1 - α) ≤ C_E / (1 - α) * t ^ (1 - α) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hst h1α.le) (div_nonneg hCE h1α.le)
  linarith only [h1, h2]

/-- Auxiliary elementary integral bound for the uniform left Riemann sum of `r ↦ r ^ (-α)`. -/
private theorem sum_rpow_neg_le {α s t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s)
    (hst : s < t) {N : ℕ} (hN : 0 < N) :
    let δ : ℝ := (t - s) / (N : ℝ)
    (∑ j ∈ Finset.range N, (s + (j : ℝ) * δ) ^ (-α) * δ) ≤
      s ^ (-α) * δ + (t ^ (1 - α) - s ^ (1 - α)) / (1 - α) := by
  intro δ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδ : 0 < δ := div_pos (sub_pos.mpr hst) hNpos
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hstep (j : ℕ) (hj : 1 ≤ j) :
      (s + (j : ℝ) * δ) ^ (-α) * δ ≤
        ((s + (j : ℝ) * δ) ^ (1 - α) - (s + ((j - 1 : ℕ) : ℝ) * δ) ^ (1 - α)) / (1 - α) := by
    let a : ℝ := s + ((j - 1 : ℕ) : ℝ) * δ
    let b : ℝ := s + (j : ℝ) * δ
    have ha : 0 < a := add_pos_of_pos_of_nonneg hs (mul_nonneg (Nat.cast_nonneg _) hδ.le)
    have hba : b - a = δ := by
      dsimp only [a, b]
      have : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj, Nat.cast_one]
      rw [this]; ring
    have hab : a < b := by linarith only [hba, hδ]
    have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (1 - α)) (Icc a b) :=
      continuousOn_id.rpow_const fun r hr ↦ Or.inl (lt_of_lt_of_le ha hr.1).ne'
    have hdiff : ∀ r ∈ Ioo a b, HasDerivAt (fun x : ℝ ↦ x ^ (1 - α)) ((1 - α) * r ^ (-α)) r := by
      intro r hr
      have hr_pos : 0 < r := lt_trans ha hr.1
      have hd := (hasDerivAt_id' r).rpow_const (p := 1 - α) (Or.inl hr_pos.ne')
      convert hd using 1
      have : (1 - α) - 1 = -α := by ring
      rw [this, one_mul]
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 - α))
      (fun r ↦ (1 - α) * r ^ (-α)) hab hcont hdiff
    have hcb : b ^ (-α) ≤ c ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (lt_trans ha hc.1) hc.2.le (neg_nonpos.mpr hα0.le)
    have hmul : (1 - α) * b ^ (-α) ≤ (b ^ (1 - α) - a ^ (1 - α)) / (b - a) := by
      rw [← hmv]
      exact mul_le_mul_of_nonneg_left hcb h1α.le
    rw [hba] at hmul
    have h1 := (le_div_iff₀ hδ).mp hmul
    rw [le_div_iff₀ h1α]
    linarith only [h1]
  have hsplit : ∑ j ∈ Finset.range N, (s + (j : ℝ) * δ) ^ (-α) * δ =
      s ^ (-α) * δ + ∑ k ∈ Finset.range (N - 1), (s + ((k + 1 : ℕ) : ℝ) * δ) ^ (-α) * δ := by
    cases N with
    | zero => exact absurd rfl hN.ne'
    | succ M =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel, add_comm]
  rw [hsplit]
  have hsum_le : ∑ k ∈ Finset.range (N - 1), (s + ((k + 1 : ℕ) : ℝ) * δ) ^ (-α) * δ ≤
      ∑ k ∈ Finset.range (N - 1),
        ((s + ((k + 1 : ℕ) : ℝ) * δ) ^ (1 - α) - (s + (k : ℝ) * δ) ^ (1 - α)) / (1 - α) := by
    apply Finset.sum_le_sum
    intro k _
    simpa only [Nat.add_sub_cancel] using hstep (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have htele : ∑ k ∈ Finset.range (N - 1),
      ((s + ((k + 1 : ℕ) : ℝ) * δ) ^ (1 - α) - (s + (k : ℝ) * δ) ^ (1 - α)) / (1 - α) =
      ((s + ((N - 1 : ℕ) : ℝ) * δ) ^ (1 - α) - s ^ (1 - α)) / (1 - α) := by
    rw [← Finset.sum_div, Finset.sum_range_sub (fun k : ℕ ↦ (s + (k : ℝ) * δ) ^ (1 - α))]
    simp only [Nat.cast_zero, zero_mul, add_zero]
  have hlast : s + ((N - 1 : ℕ) : ℝ) * δ ≤ t := by
    have h1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
    have h2 : ((N - 1 : ℕ) : ℝ) * δ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right h1 hδ.le
    have h3 : (N : ℝ) * δ = t - s := mul_div_cancel₀ (t - s) hNpos.ne'
    linarith only [h2, h3]
  have hlast_pow : (s + ((N - 1 : ℕ) : ℝ) * δ) ^ (1 - α) ≤ t ^ (1 - α) :=
    Real.rpow_le_rpow (add_nonneg hs.le (mul_nonneg (Nat.cast_nonneg _) hδ.le)) hlast h1α.le
  have hdiv_le : ((s + ((N - 1 : ℕ) : ℝ) * δ) ^ (1 - α) - s ^ (1 - α)) / (1 - α) ≤
      (t ^ (1 - α) - s ^ (1 - α)) / (1 - α) :=
    div_le_div_of_nonneg_right (sub_le_sub_right hlast_pow _) h1α.le
  linarith only [hsum_le, htele, hdiv_le]

/-- **Lemma 4.E(1) (Uniform energy-independent Lipschitz contraction on all of `dom φ`).**
If a semigroup `S_t` on `dom φ` is continuous at `0+`, satisfies a universal energy smoothing
bound `φ(S_t x) ≤ max E_thr (C_E t^{-α})` with `α ∈ (0, 1)`, and satisfies sublevel contraction
`d(S_h x, S_h y) ≤ exp(L c h) d(x, y)` on every sublevel `𝒳_c`, then `S_t` satisfies the uniform
energy-independent Lipschitz estimate `d(S_t x, S_t y) ≤ contractionFactor L E_thr C_E α t * d(x, y)`
for all `x, y ∈ dom φ` and all `t ≥ 0`. -/
theorem integrable_sublevel_contraction {φ : X → EReal}
    {S : ℝ → X → X} {L E_thr C_E α : ℝ}
    (hL : 0 ≤ L) (hEthr : 0 ≤ E_thr) (hCE : 0 ≤ C_E) (hα0 : 0 < α) (hα1 : α < 1)
    (hS0 : ∀ x ∈ dom φ, S 0 x = x)
    (hsemi : ∀ x ∈ dom φ, ∀ s ≥ 0, ∀ t ≥ 0, S (t + s) x = S t (S s x))
    (hcont0 : ∀ x ∈ dom φ, Tendsto (fun t ↦ S t x) (𝓝[>] 0) (𝓝 x))
    (hsmooth : ∀ x ∈ dom φ, ∀ t > 0, S t x ∈ sublevel φ (max E_thr (C_E * t ^ (-α))))
    (hcontr : ∀ c ≥ 0, ∀ x ∈ sublevel φ c, ∀ y ∈ sublevel φ c, ∀ h ≥ 0,
      dist (S h x) (S h y) ≤ Real.exp (L * c * h) * dist x y)
    {x y : X} (hx : x ∈ dom φ) (hy : y ∈ dom φ) {t : ℝ} (ht : 0 ≤ t) :
    dist (S t x) (S t y) ≤ contractionFactor L E_thr C_E α t * dist x y := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have h1α : 0 < 1 - α := sub_pos.mpr hα1
    rw [hS0 x hx, hS0 y hy]
    unfold contractionFactor
    rw [Real.zero_rpow h1α.ne']
    simp
  have hst_bound : ∀ s ∈ Ioo 0 t,
      dist (S t x) (S t y) ≤ contractionFactor L E_thr C_E α t * dist (S s x) (S s y) := by
    intro s hs
    have hN_bound (N : ℕ) (hN : 0 < N) :
        let δ : ℝ := (t - s) / (N : ℝ)
        dist (S t x) (S t y) ≤
          Real.exp (L * (E_thr * (t - s) + C_E * (s ^ (-α) * δ + (t ^ (1 - α) - s ^ (1 - α)) / (1 - α)))) *
            dist (S s x) (S s y) := by
      intro δ
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hδ : 0 < δ := div_pos (sub_pos.mpr hs.2) hNpos
      have hind : ∀ k : ℕ,
          dist (S (s + (k : ℝ) * δ) x) (S (s + (k : ℝ) * δ) y) ≤
            Real.exp (L * ∑ j ∈ Finset.range k, max E_thr (C_E * (s + (j : ℝ) * δ) ^ (-α)) * δ) *
              dist (S s x) (S s y) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have htk_pos : 0 < s + (k : ℝ) * δ :=
            add_pos_of_pos_of_nonneg hs.1 (mul_nonneg (Nat.cast_nonneg k) hδ.le)
          have hshift : s + ((k + 1 : ℕ) : ℝ) * δ = δ + (s + (k : ℝ) * δ) := by
            push_cast; ring
          rw [hshift, hsemi x hx (s + (k : ℝ) * δ) htk_pos.le δ hδ.le,
            hsemi y hy (s + (k : ℝ) * δ) htk_pos.le δ hδ.le]
          let c_k : ℝ := max E_thr (C_E * (s + (k : ℝ) * δ) ^ (-α))
          have hck_nn : 0 ≤ c_k := hEthr.trans (le_max_left _ _)
          have hstep := hcontr c_k hck_nn (S (s + (k : ℝ) * δ) x) (hsmooth x hx _ htk_pos)
            (S (s + (k : ℝ) * δ) y) (hsmooth y hy _ htk_pos) δ hδ.le
          calc dist (S δ (S (s + (k : ℝ) * δ) x)) (S δ (S (s + (k : ℝ) * δ) y))
              ≤ Real.exp (L * c_k * δ) * dist (S (s + (k : ℝ) * δ) x) (S (s + (k : ℝ) * δ) y) := hstep
            _ ≤ Real.exp (L * c_k * δ) *
                  (Real.exp (L * ∑ j ∈ Finset.range k, max E_thr (C_E * (s + (j : ℝ) * δ) ^ (-α)) * δ) *
                    dist (S s x) (S s y)) :=
                mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
            _ = Real.exp (L * ∑ j ∈ Finset.range (k + 1), max E_thr (C_E * (s + (j : ℝ) * δ) ^ (-α)) * δ) *
                  dist (S s x) (S s y) := by
                rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ, mul_add]
                congr 2; ring
      have hN_eq : s + (N : ℝ) * δ = t := by
        dsimp only [δ]; rw [mul_div_cancel₀ _ hNpos.ne']; ring
      have hbase := hind N
      rw [hN_eq] at hbase
      refine hbase.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hL)) dist_nonneg)
      have hmax_le (j : ℕ) :
          max E_thr (C_E * (s + (j : ℝ) * δ) ^ (-α)) * δ ≤
            E_thr * δ + C_E * ((s + (j : ℝ) * δ) ^ (-α) * δ) := by
        have h1 : max E_thr (C_E * (s + (j : ℝ) * δ) ^ (-α)) ≤
            E_thr + C_E * (s + (j : ℝ) * δ) ^ (-α) :=
          max_le (le_add_of_nonneg_right (mul_nonneg hCE (Real.rpow_nonneg
            (add_nonneg hs.1.le (mul_nonneg (Nat.cast_nonneg j) hδ.le)) _)))
            (le_add_of_nonneg_left hEthr)
        have h2 := mul_le_mul_of_nonneg_right h1 hδ.le
        linarith only [h2]
      calc ∑ j ∈ Finset.range N, max E_thr (C_E * (s + (j : ℝ) * δ) ^ (-α)) * δ
          ≤ ∑ j ∈ Finset.range N, (E_thr * δ + C_E * ((s + (j : ℝ) * δ) ^ (-α) * δ)) :=
            Finset.sum_le_sum fun j _ ↦ hmax_le j
        _ = E_thr * (t - s) + C_E * ∑ j ∈ Finset.range N, (s + (j : ℝ) * δ) ^ (-α) * δ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← Finset.mul_sum, ← mul_assoc, mul_comm (N : ℝ) E_thr, mul_assoc]
            dsimp only [δ]; rw [mul_div_cancel₀ _ hNpos.ne']
        _ ≤ E_thr * (t - s) + C_E * (s ^ (-α) * δ + (t ^ (1 - α) - s ^ (1 - α)) / (1 - α)) := by
            gcongr
            exact sum_rpow_neg_le hα0 hα1 hs.1 hs.2 hN
    have hlimN : Tendsto (fun N : ℕ ↦
        Real.exp (L * (E_thr * (t - s) +
          C_E * (s ^ (-α) * ((t - s) / ((N : ℝ) + 1)) + (t ^ (1 - α) - s ^ (1 - α)) / (1 - α)))) *
          dist (S s x) (S s y)) atTop
        (𝓝 (Real.exp (L * (E_thr * (t - s) +
          C_E * (0 + (t ^ (1 - α) - s ^ (1 - α)) / (1 - α)))) * dist (S s x) (S s y))) := by
      have h0 : Tendsto (fun N : ℕ ↦ (t - s) / ((N : ℝ) + 1)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv
      have hterm : Tendsto (fun N : ℕ ↦ s ^ (-α) * ((t - s) / ((N : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul h0
      have harg := ((((hterm.add (tendsto_const_nhds (x := (t ^ (1 - α) - s ^ (1 - α)) / (1 - α)))).const_mul C_E).const_add
        (E_thr * (t - s))).const_mul L)
      exact ((Real.continuous_exp.tendsto _).comp harg).mul_const _
    have hle_s := ge_of_tendsto hlimN (Eventually.of_forall fun N ↦ by
      have h := hN_bound (N + 1) (Nat.succ_pos N)
      simpa only [Nat.cast_add, Nat.cast_one] using h)
    refine hle_s.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hL)) dist_nonneg)
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have hs1 : 0 ≤ E_thr * s := mul_nonneg hEthr hs.1.le
    have hs2 : 0 ≤ s ^ (1 - α) := Real.rpow_nonneg hs.1.le _
    have hdiv : (t ^ (1 - α) - s ^ (1 - α)) / (1 - α) ≤ t ^ (1 - α) / (1 - α) :=
      div_le_div_of_nonneg_right (by linarith only [hs2]) h1α.le
    have hmulC : C_E * ((t ^ (1 - α) - s ^ (1 - α)) / (1 - α)) ≤ C_E / (1 - α) * t ^ (1 - α) := by
      calc C_E * ((t ^ (1 - α) - s ^ (1 - α)) / (1 - α))
          ≤ C_E * (t ^ (1 - α) / (1 - α)) := mul_le_mul_of_nonneg_left hdiv hCE
        _ = C_E / (1 - α) * t ^ (1 - α) := by ring
    linarith only [hs1, hmulC]
  have hlim_s : Tendsto (fun s : ℝ ↦ contractionFactor L E_thr C_E α t * dist (S s x) (S s y))
      (𝓝[>] 0) (𝓝 (contractionFactor L E_thr C_E α t * dist x y)) :=
    tendsto_const_nhds.mul ((hcont0 x hx).dist (hcont0 y hy))
  apply ge_of_tendsto hlim_s
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht_pos)] with s hs0 hst
  exact hst_bound s ⟨hs0, hst⟩

/-- **Lemma 4.E(2) (Complete sublevel-flow extension and uniqueness theorem on `closure (dom φ)`).**
On any complete metric space `(X, d)` with lower semicontinuous `φ : X → EReal`, if a semigroup
`S_t` on `dom φ` satisfies uniform Lipschitz stability `d(S_t x, S_t y) ≤ K t * d(x, y)` (with
`K` nondecreasing on `[0, ∞)`) and universal energy smoothing `φ(S_t x) ≤ E_star t` for `t > 0`,
then `S_t` extends uniquely to a continuous semigroup `Sbar_t` on `closure (dom φ)` with instant
energy regularisation into `sublevel φ (E_star t) ⊂ dom φ`, shifted trajectories coinciding with
`S`, and uniqueness among all continuous curves starting at `x` whose positive-time shifts follow `S`. -/
theorem sublevel_flow_extension_unique [CompleteSpace X]
    {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    {S : ℝ → X → X} {K E_star : ℝ → ℝ}
    (hK_mono : MonotoneOn K (Ici 0)) (hK_nn : ∀ t ≥ 0, 0 ≤ K t)
    (hS0 : ∀ x ∈ dom φ, S 0 x = x)
    (hS_dom : ∀ x ∈ dom φ, ∀ t ≥ 0, S t x ∈ dom φ)
    (hS_cont : ∀ x ∈ dom φ, ContinuousOn (fun t ↦ S t x) (Ici 0))
    (hS_semi : ∀ x ∈ dom φ, ∀ s ≥ 0, ∀ t ≥ 0, S (t + s) x = S t (S s x))
    (hS_smooth : ∀ x ∈ dom φ, ∀ t > 0, S t x ∈ sublevel φ (E_star t))
    (hS_lip : ∀ x ∈ dom φ, ∀ y ∈ dom φ, ∀ t ≥ 0, dist (S t x) (S t y) ≤ K t * dist x y) :
    ∃ Sbar : ℝ → X → X,
      (∀ x ∈ dom φ, ∀ t ≥ 0, Sbar t x = S t x) ∧
      (∀ x ∈ closure (dom φ), Sbar 0 x = x) ∧
      (∀ x ∈ closure (dom φ), ContinuousOn (fun t ↦ Sbar t x) (Ici 0)) ∧
      (∀ x ∈ closure (dom φ), ∀ t ≥ 0, Sbar t x ∈ closure (dom φ)) ∧
      (∀ x ∈ closure (dom φ), ∀ y ∈ closure (dom φ), ∀ t ≥ 0,
        dist (Sbar t x) (Sbar t y) ≤ K t * dist x y) ∧
      (∀ x ∈ closure (dom φ), ∀ s ≥ 0, ∀ t ≥ 0, Sbar (t + s) x = Sbar t (Sbar s x)) ∧
      (∀ x ∈ closure (dom φ), ∀ t > 0, Sbar t x ∈ sublevel φ (E_star t)) ∧
      (∀ x ∈ closure (dom φ), ∀ t₀ > 0, ∀ h ≥ 0, Sbar (t₀ + h) x = S h (Sbar t₀ x)) ∧
      (∀ x ∈ closure (dom φ), ∀ v : ℝ → X,
        ContinuousOn v (Ici 0) → v 0 = x → (∀ t > 0, v t ∈ dom φ) →
        (∀ s > 0, ∀ h ≥ 0, v (s + h) = S h (v s)) →
        ∀ t ≥ 0, v t = Sbar t x) := by
  classical
  have hseq_exists (x : X) (hx : x ∈ closure (dom φ)) :
      ∃ u : ℕ → X, (∀ n, u n ∈ dom φ) ∧ Tendsto u atTop (𝓝 x) :=
    mem_closure_iff_seq_limit.mp hx
  have hlim_exists (t : ℝ) (ht : 0 ≤ t) (x : X) (hx : x ∈ closure (dom φ)) :
      ∃ y : X, ∀ u : ℕ → X, (∀ n, u n ∈ dom φ) → Tendsto u atTop (𝓝 x) →
        Tendsto (fun n ↦ S t (u n)) atTop (𝓝 y) := by
    obtain ⟨u₀, hu₀_dom, hu₀_lim⟩ := hseq_exists x hx
    have hcauchy : CauchySeq (fun n ↦ S t (u₀ n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      let M : ℝ := K t + 1
      have hM : 0 < M := by linarith [hK_nn t ht]
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu₀_lim.cauchySeq (ε / M) (div_pos hε hM)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h1 := hS_lip (u₀ m) (hu₀_dom m) (u₀ n) (hu₀_dom n) t ht
      have h2 := hN m hm n hn
      have h3 : K t * dist (u₀ m) (u₀ n) < M * (ε / M) := by
        have hKm : K t < M := by dsimp only [M]; linarith
        by_cases h0 : dist (u₀ m) (u₀ n) = 0
        · rw [h0, mul_zero]; positivity
        · have hdp : 0 < dist (u₀ m) (u₀ n) := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
          calc K t * dist (u₀ m) (u₀ n) < M * dist (u₀ m) (u₀ n) := mul_lt_mul_of_pos_right hKm hdp
            _ < M * (ε / M) := mul_lt_mul_of_pos_left h2 hM
      rw [mul_div_cancel₀ ε hM.ne'] at h3
      exact lt_of_le_of_lt h1 h3
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨y, fun u hu_dom hu_lim ↦ ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M : ℝ := K t + 1
    have hM : 0 < M := by linarith [hK_nn t ht]
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hy (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hu₀_lim (ε / (4 * M)) (by positivity)
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hu_lim (ε / (4 * M)) (by positivity)
    refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
    have hn2 : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hn3 : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hd1 : dist (S t (u n)) (S t (u₀ n)) ≤ K t * dist (u n) (u₀ n) :=
      hS_lip (u n) (hu_dom n) (u₀ n) (hu₀_dom n) t ht
    have hd2 : dist (u n) (u₀ n) < ε / (2 * M) := by
      have htr := dist_triangle_right (u n) (u₀ n) x
      have ha := hN₃ n hn3
      have hb := hN₂ n hn2
      have hhalf : ε / (4 * M) + ε / (4 * M) = ε / (2 * M) := by
        field_simp [hM.ne']; ring
      linarith only [htr, ha, hb, hhalf]
    have hd3 : K t * dist (u n) (u₀ n) < ε / 2 := by
      have hKm : K t ≤ M := by dsimp only [M]; linarith
      calc K t * dist (u n) (u₀ n) ≤ M * dist (u n) (u₀ n) := mul_le_mul_of_nonneg_right hKm dist_nonneg
        _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hd2 hM
        _ = ε / 2 := by field_simp [hM.ne']
    have hd4 : dist (S t (u₀ n)) y < ε / 2 := hN₁ n hn1
    have htri := dist_triangle (S t (u n)) (S t (u₀ n)) y
    linarith only [htri, hd1, hd3, hd4]
  let Sbar : ℝ → X → X := fun t x ↦
    if h : 0 ≤ t ∧ x ∈ closure (dom φ) then Classical.choose (hlim_exists t h.1 x h.2) else x
  have hSbar_lim {t : ℝ} (ht : 0 ≤ t) {x : X} (hx : x ∈ closure (dom φ))
      {u : ℕ → X} (hu_dom : ∀ n, u n ∈ dom φ) (hu_lim : Tendsto u atTop (𝓝 x)) :
      Tendsto (fun n ↦ S t (u n)) atTop (𝓝 (Sbar t x)) := by
    simp only [Sbar, ht, hx, and_self, ↓reduceDIte]
    exact Classical.choose_spec (hlim_exists t ht x hx) u hu_dom hu_lim
  have h1_ext : ∀ x ∈ dom φ, ∀ t ≥ 0, Sbar t x = S t x := by
    intro x hx t ht
    have hlim := hSbar_lim ht (subset_closure hx) (u := fun _ ↦ x) (fun _ ↦ hx) tendsto_const_nhds
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have h2_zero : ∀ x ∈ closure (dom φ), Sbar 0 x = x := by
    intro x hx
    obtain ⟨u, hu_dom, hu_lim⟩ := hseq_exists x hx
    have hlim := hSbar_lim (le_refl 0) hx hu_dom hu_lim
    have hconst : (fun n ↦ S 0 (u n)) = u := funext fun n ↦ hS0 (u n) (hu_dom n)
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim hu_lim
  have h4_mem : ∀ x ∈ closure (dom φ), ∀ t ≥ 0, Sbar t x ∈ closure (dom φ) := by
    intro x hx t ht
    obtain ⟨u, hu_dom, hu_lim⟩ := hseq_exists x hx
    exact mem_closure_of_tendsto (hSbar_lim ht hx hu_dom hu_lim)
      (Eventually.of_forall fun n ↦ hS_dom (u n) (hu_dom n) t ht)
  have h5_lip : ∀ x ∈ closure (dom φ), ∀ y ∈ closure (dom φ), ∀ t ≥ 0,
      dist (Sbar t x) (Sbar t y) ≤ K t * dist x y := by
    intro x hx y hy t ht
    obtain ⟨u, hu_dom, hu_lim⟩ := hseq_exists x hx
    obtain ⟨v, hv_dom, hv_lim⟩ := hseq_exists y hy
    have hL := (hSbar_lim ht hx hu_dom hu_lim).dist (hSbar_lim ht hy hv_dom hv_lim)
    have hR : Tendsto (fun n ↦ K t * dist (u n) (v n)) atTop (𝓝 (K t * dist x y)) :=
      tendsto_const_nhds.mul (hu_lim.dist hv_lim)
    exact le_of_tendsto_of_tendsto hL hR
      (Eventually.of_forall fun n ↦ hS_lip (u n) (hu_dom n) (v n) (hv_dom n) t ht)
  have h3_cont : ∀ x ∈ closure (dom φ), ContinuousOn (fun t ↦ Sbar t x) (Ici 0) := by
    intro x hx t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let T : ℝ := t + 1
    have hT0 : 0 ≤ T := by linarith [mem_Ici.mp ht]
    let M : ℝ := K T + 1
    have hM : 0 < M := by linarith [hK_nn T hT0]
    obtain ⟨u, hu_dom, hu_lim⟩ := hseq_exists x hx
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_lim (ε / (3 * M)) (by positivity)
    have hcu := Metric.continuousWithinAt_iff.mp (hS_cont (u N) (hu_dom N) t ht) (ε / 3) (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := hcu
    refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun s hs hst ↦ ?_⟩
    have hs0 : 0 ≤ s := mem_Ici.mp hs
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    have hsT : s ≤ T := by
      have h1 : |s - t| < 1 := (Real.dist_eq s t ▸ hst).trans_le (min_le_right _ _)
      linarith [(abs_lt.mp h1).2]
    have hst_δ : dist s t < δ := hst.trans_le (min_le_left _ _)
    have h1 : dist (Sbar s x) (S s (u N)) < ε / 3 := by
      rw [← h1_ext (u N) (hu_dom N) s hs0]
      have hlip := h5_lip x hx (u N) (subset_closure (hu_dom N)) s hs0
      have hKs : K s ≤ M := (hK_mono hs0 hT0 hsT).trans (by dsimp only [M]; linarith)
      have hdist : dist x (u N) < ε / (3 * M) := by rw [dist_comm]; exact hN N le_rfl
      calc dist (Sbar s x) (Sbar s (u N)) ≤ K s * dist x (u N) := hlip
        _ ≤ M * dist x (u N) := mul_le_mul_of_nonneg_right hKs dist_nonneg
        _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hdist hM
        _ = ε / 3 := by field_simp [hM.ne']
    have h2 : dist (S s (u N)) (S t (u N)) < ε / 3 := hδ hs hst_δ
    have h3 : dist (S t (u N)) (Sbar t x) < ε / 3 := by
      rw [dist_comm, ← h1_ext (u N) (hu_dom N) t ht0]
      have hlip := h5_lip x hx (u N) (subset_closure (hu_dom N)) t ht0
      have hKt : K t ≤ M := (hK_mono ht0 hT0 (by dsimp only [T]; linarith)).trans (by dsimp only [M]; linarith)
      have hdist : dist x (u N) < ε / (3 * M) := by rw [dist_comm]; exact hN N le_rfl
      calc dist (Sbar t x) (Sbar t (u N)) ≤ K t * dist x (u N) := hlip
        _ ≤ M * dist x (u N) := mul_le_mul_of_nonneg_right hKt dist_nonneg
        _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hdist hM
        _ = ε / 3 := by field_simp [hM.ne']
    have htri1 := dist_triangle (Sbar s x) (S s (u N)) (Sbar t x)
    have htri2 := dist_triangle (S s (u N)) (S t (u N)) (Sbar t x)
    linarith only [htri1, htri2, h1, h2, h3]
  have h6_semi : ∀ x ∈ closure (dom φ), ∀ s ≥ 0, ∀ t ≥ 0, Sbar (t + s) x = Sbar t (Sbar s x) := by
    intro x hx s hs t ht
    obtain ⟨u, hu_dom, hu_lim⟩ := hseq_exists x hx
    have hlimL := hSbar_lim (add_nonneg ht hs) hx hu_dom hu_lim
    have hlimS := hSbar_lim hs hx hu_dom hu_lim
    have hlimR := hSbar_lim ht (h4_mem x hx s hs) (u := fun n ↦ S s (u n))
      (fun n ↦ hS_dom (u n) (hu_dom n) s hs) hlimS
    have heq : (fun n ↦ S (t + s) (u n)) = fun n ↦ S t (S s (u n)) :=
      funext fun n ↦ hS_semi (u n) (hu_dom n) s hs t ht
    rw [heq] at hlimL
    exact tendsto_nhds_unique hlimL hlimR
  have h7_smooth : ∀ x ∈ closure (dom φ), ∀ t > 0, Sbar t x ∈ sublevel φ (E_star t) := by
    intro x hx t ht
    obtain ⟨u, hu_dom, hu_lim⟩ := hseq_exists x hx
    have hlim := hSbar_lim ht.le hx hu_dom hu_lim
    exact (isClosed_sublevel hlsc (E_star t)).mem_of_tendsto hlim
      (Eventually.of_forall fun n ↦ hS_smooth (u n) (hu_dom n) t ht)
  have h8_shift : ∀ x ∈ closure (dom φ), ∀ t₀ > 0, ∀ h ≥ 0, Sbar (t₀ + h) x = S h (Sbar t₀ x) := by
    intro x hx t₀ ht₀ h hh
    have hdom0 : Sbar t₀ x ∈ dom φ :=
      lt_of_le_of_lt (h7_smooth x hx t₀ ht₀) (EReal.coe_lt_top (E_star t₀))
    rw [add_comm, h6_semi x hx t₀ ht₀.le h hh, h1_ext (Sbar t₀ x) hdom0 h hh]
  have h9_uniq : ∀ x ∈ closure (dom φ), ∀ v : ℝ → X,
      ContinuousOn v (Ici 0) → v 0 = x → (∀ t > 0, v t ∈ dom φ) →
      (∀ s > 0, ∀ h ≥ 0, v (s + h) = S h (v s)) →
      ∀ t ≥ 0, v t = Sbar t x := by
    intro x hx v hv_cont hv0 hv_dom hv_shift t ht
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [hv0, h2_zero x hx]
    apply eq_of_dist_eq_zero
    apply le_antisymm _ dist_nonneg
    have hbound : ∀ s ∈ Ioo 0 t, dist (v t) (Sbar t x) ≤ K t * dist (v s) (Sbar s x) := by
      intro s hs
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
      have hv_eq : v t = S (t - s) (v s) := by
        have := hv_shift s hs.1 (t - s) hts
        rwa [add_sub_cancel] at this
      have hS_eq : Sbar t x = S (t - s) (Sbar s x) := by
        have := h8_shift x hx s hs.1 (t - s) hts
        rwa [add_sub_cancel] at this
      have hSbar_dom : Sbar s x ∈ dom φ :=
        lt_of_le_of_lt (h7_smooth x hx s hs.1) (EReal.coe_lt_top (E_star s))
      rw [hv_eq, hS_eq]
      calc dist (S (t - s) (v s)) (S (t - s) (Sbar s x))
          ≤ K (t - s) * dist (v s) (Sbar s x) := hS_lip (v s) (hv_dom s hs.1) (Sbar s x) hSbar_dom (t - s) hts
        _ ≤ K t * dist (v s) (Sbar s x) :=
            mul_le_mul_of_nonneg_right (hK_mono hts ht_pos.le (by linarith [hs.1])) dist_nonneg
    have hlim_v : Tendsto v (𝓝[>] 0) (𝓝 x) := by
      rw [← hv0]
      exact (hv_cont 0 (mem_Ici.mpr (le_refl 0))).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hlim_S : Tendsto (fun s ↦ Sbar s x) (𝓝[>] 0) (𝓝 x) := by
      simpa only [h2_zero x hx] using
        (h3_cont x hx 0 (mem_Ici.mpr (le_refl 0))).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hlim0 : Tendsto (fun s ↦ K t * dist (v s) (Sbar s x)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [dist_self, mul_zero] using tendsto_const_nhds.mul (hlim_v.dist hlim_S)
    apply ge_of_tendsto hlim0
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht_pos)] with s hs0 hst
    exact hbound s ⟨hs0, hst⟩
  exact ⟨Sbar, h1_ext, h2_zero, h3_cont, h4_mem, h5_lip, h6_semi, h7_smooth, h8_shift, h9_uniq⟩

end SublevelExtension

end EVIPaper.Sec8.PowerExtension
