module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 3.
   Written by antigravity (Google DeepMind) under the direction of Vaios Laschos. -/

public import Mathlib
public import GradientFlows.Ch2.MoreauYosida
public import GradientFlows.Ch2.ConvexSlope

/-!
# AGS Section 3.1 (3.1.5–3.1.6) & Section 3.4 (3.4.1–3.4.2): Slope duality and convex discrete estimates

Formalises:
* `AGS-3.1.5` (Lemma 3.1.5, pp. 62–64, general `1 < p`, (3.1.16)–(3.1.17) and (3.1.24)–(3.1.25)):
  duality formula `|∂φ|(u)^q / q = limsup_{τ ↓ 0} (φ(u) - φ_τ(u)) / τ` (proved without assuming
  minimiser existence, under coercivity 2.1b), and the sequence characterization (3.1.17)/(3.1.25).
* `AGS-3.1.6` (Theorem 3.1.6, pp. 64–65, (3.1.20)–(3.1.22), and Remark 3.1.7 (3.1.28)–(3.1.29)):
  slope and energy estimates for functionals satisfying Assumption 2.4.5, plus the general `p > 1`
  estimates for `λ = 0`.
* `AGS-3.4.1` (Lemma 3.4.1, p. 73, (3.4.8)–(3.4.9)): monotonicity of `e^{λ_τ t_n} |∂φ|(U_τ^n)`
  and `e^{2 λ_τ t_n} (φ(U_τ^n) - inf φ)` along discrete solutions.
* `AGS-3.4.2` (Corollary 3.4.2, p. 74, (3.4.15)): discrete exponential convergence for `λ > 0`.
-/

@[expose] public section

namespace GradientFlows

open Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X]

/-! ### `AGS-3.1.5`: Lemma 3.1.5 (Duality formula for the local slope, general `p > 1`) -/

section Lemma315

private lemma toENNReal_coe_real (r : ℝ) : ((r : ℝ) : EReal).toENNReal = ENNReal.ofReal r := by
  rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top r), EReal.toReal_coe]

/-- Helper: under `IsCoercive φ p` (`p > 1`), approximate minimisers of `Φ(τ, u; ·)` for `u ∈ dom φ`
converge to `u` as `τ ↓ 0`. -/
private theorem tendsto_dist_approx_minimizer {φ : X → EReal} {p : ℝ} (hp : 1 < p)
    (hcoerc : IsCoercive φ p) {u : X} (hu : u ∈ dom φ) (hnb : NeverBot φ)
    {v : ℝ → X} (hv : ∀ᶠ τ in 𝓝[>] (0 : ℝ), mmFunctionalP φ p τ u (v τ) ≤ φ u + ((τ : ℝ) : EReal)) :
    Tendsto (fun τ => dist (v τ) u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨τs, hτs, us, hus⟩ := hcoerc
  obtain ⟨m, hm⟩ := exists_coe_le_of_bot_lt hus
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hs0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hs1 : (1 / 2 : ℝ) < 1 := by norm_num
  set B : ℝ := (1 - (1 / 2 : ℝ)) ^ (1 - p) * τs ^ (1 - p) / p
  set C : ℝ := (φ u).toReal + 1 - m + B * dist u us ^ p
  have hbound : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      dist (v τ) u ^ p ≤ (2 * p * max C 1) * τ ^ (p - 1) := by
    have hτ_small : ∃ τ₁ : ℝ, 0 < τ₁ ∧ τ₁ ≤ 1 ∧ (2 * τ₁ / τs) ^ (p - 1) ≤ 1 / 2 := by
      set τ₁ : ℝ := min 1 (τs / 2 * (1 / 2 : ℝ) ^ (1 / (p - 1)))
      have hτ₁_pos : 0 < τ₁ := lt_min zero_lt_one (by positivity)
      refine ⟨τ₁, hτ₁_pos, min_le_left _ _, ?_⟩
      have h1 : 2 * τ₁ / τs ≤ (1 / 2 : ℝ) ^ (1 / (p - 1)) := by
        have hle := min_le_right 1 (τs / 2 * (1 / 2 : ℝ) ^ (1 / (p - 1)))
        rw [div_le_iff₀ hτs]; linarith
      calc (2 * τ₁ / τs) ^ (p - 1)
          ≤ ((1 / 2 : ℝ) ^ (1 / (p - 1))) ^ (p - 1) :=
            Real.rpow_le_rpow (by positivity) h1 hp1.le
        _ = 1 / 2 := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hp1.ne', Real.rpow_one]
    obtain ⟨τ₁, hτ₁_pos, hτ₁_le1, hτ₁_pow⟩ := hτ_small
    filter_upwards [hv, Ioo_mem_nhdsGT hτ₁_pos] with τ hvτ hτ
    have hlow := le_mmFunctionalP hp.le hτ.1 hτs hs0 hs1 hm u (v τ)
    have hcomb := hlow.trans hvτ
    have hu_eq : φ u = ((φ u).toReal : EReal) := (EReal.coe_toReal hu.ne (hnb u)).symm
    rw [hu_eq, ← EReal.coe_add, EReal.coe_le_coe_iff] at hcomb
    have hcoeff : (1 / (2 * p)) * τ ^ (1 - p) ≤ (τ ^ (1 - p) - (1 / 2 : ℝ) ^ (1 - p) * τs ^ (1 - p)) / p := by
      have hτ_le : (2 * τ / τs) ^ (p - 1) ≤ 1 / 2 :=
        (Real.rpow_le_rpow (div_nonneg (mul_nonneg (by norm_num) hτ.1.le) hτs.le)
          (div_le_div_of_nonneg_right (by linarith [hτ.2]) hτs.le) hp1.le).trans hτ₁_pow
      have hratio : (1 / 2 : ℝ) ^ (1 - p) * τs ^ (1 - p) = (2 * τ / τs) ^ (p - 1) * τ ^ (1 - p) := by
        have h1 : (1 / 2 : ℝ) ^ (1 - p) = (2 : ℝ) ^ (p - 1) := by
          rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num),
            show -(1 - p) = p - 1 by ring]
        have h2 : τs ^ (1 - p) = (τs ^ (p - 1))⁻¹ := by
          rw [← Real.rpow_neg hτs.le, show -(p - 1) = 1 - p by ring]
        have hτ0 : τ ^ (p - 1) * τ ^ (1 - p) = 1 := by
          rw [← Real.rpow_add hτ.1, show p - 1 + (1 - p) = 0 by ring, Real.rpow_zero]
        rw [h1, h2, Real.div_rpow (mul_nonneg (by norm_num) hτ.1.le) hτs.le,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hτ.1.le]
        calc (2 : ℝ) ^ (p - 1) * (τs ^ (p - 1))⁻¹
            = (2 : ℝ) ^ (p - 1) * (τ ^ (p - 1) * τ ^ (1 - p)) / τs ^ (p - 1) := by
                rw [hτ0, mul_one, div_eq_mul_inv]
          _ = 2 ^ (p - 1) * τ ^ (p - 1) / τs ^ (p - 1) * τ ^ (1 - p) := by ring
      rw [hratio]
      have hτ_pow_pos : 0 < τ ^ (1 - p) := Real.rpow_pos_of_pos hτ.1 _
      have hsub : (1 / 2 : ℝ) * τ ^ (1 - p) ≤ τ ^ (1 - p) - (2 * τ / τs) ^ (p - 1) * τ ^ (1 - p) := by
        nlinarith
      rw [show (1 / (2 * p)) * τ ^ (1 - p) = ((1 / 2 : ℝ) * τ ^ (1 - p)) / p by ring]
      exact div_le_div_of_nonneg_right hsub hp0.le
    have hstep : (1 / (2 * p)) * τ ^ (1 - p) * dist (v τ) u ^ p ≤ max C 1 := by
      have h1 : (1 / (2 * p)) * τ ^ (1 - p) * dist (v τ) u ^ p ≤
          (τ ^ (1 - p) - (1 / 2 : ℝ) ^ (1 - p) * τs ^ (1 - p)) / p * dist (v τ) u ^ p :=
        mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg dist_nonneg _)
      have hτ1 : τ ≤ 1 := hτ.2.le.trans hτ₁_le1
      have hC_ge : C ≤ max C 1 := le_max_left _ _
      dsimp only [C, B] at hC_ge ⊢
      linarith
    have hmul := mul_le_mul_of_nonneg_left hstep
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp0.le) (Real.rpow_nonneg hτ.1.le (p - 1)))
    have hL : 2 * p * τ ^ (p - 1) * (1 / (2 * p) * τ ^ (1 - p) * dist (v τ) u ^ p) = dist (v τ) u ^ p := by
      have hpow : τ ^ (p - 1) * τ ^ (1 - p) = 1 := by
        rw [← Real.rpow_add hτ.1, show p - 1 + (1 - p) = 0 by ring, Real.rpow_zero]
      calc 2 * p * τ ^ (p - 1) * (1 / (2 * p) * τ ^ (1 - p) * dist (v τ) u ^ p)
          = (2 * p * (1 / (2 * p))) * (τ ^ (p - 1) * τ ^ (1 - p)) * dist (v τ) u ^ p := by ring
        _ = dist (v τ) u ^ p := by rw [hpow]; field_simp [hp0.ne']
    rw [hL] at hmul
    linarith
  have hpow_zero : Tendsto (fun τ : ℝ => dist (v τ) u ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun τ => Real.rpow_nonneg dist_nonneg p) hbound ?_
    have h0 : Tendsto (fun τ : ℝ => τ ^ (p - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun τ : ℝ => τ ^ (p - 1)) 0 :=
        Real.continuousAt_rpow_const 0 (p - 1) (Or.inr hp1.le)
      simpa [Real.zero_rpow hp1.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h0.const_mul (2 * p * max C 1)
  have hinv_cont : ContinuousAt (fun r : ℝ => r ^ (1 / p)) 0 :=
    Real.continuousAt_rpow_const 0 (1 / p) (Or.inr (by positivity))
  have hcomp := (hinv_cont.tendsto.comp hpow_zero)
  simp only [Real.zero_rpow (by positivity : (1 / p : ℝ) ≠ 0)] at hcomp
  refine hcomp.congr fun τ => ?_
  dsimp only [Function.comp_apply]
  rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- **AGS Lemma 3.1.5, lower bound ((3.1.18) / `p`-form (3.1.24)):**
without any coercivity or lower semicontinuity assumption, for every `NeverBot φ`, `u ∈ dom φ`,
and `1 < p` with `q = p.conjExponent`,
`|∂φ|(u)^q / q ≤ limsup_{τ ↓ 0} (φ(u) - φ_τ(u)) / τ`. -/
theorem metricSlope_rpow_div_le_limsup_moreauYosidaP {φ : X → EReal} (hnb : NeverBot φ)
    {p : ℝ} (hp : 1 < p) {u : X} (hu : u ∈ dom φ) :
    (metricSlope φ u).toENNReal ^ p.conjExponent / ENNReal.ofReal p.conjExponent ≤
      Filter.limsup (fun τ : ℝ => (φ u - moreauYosidaP φ p τ u).toENNReal / ENNReal.ofReal τ)
        (𝓝[>] (0 : ℝ)) := by
  set q : ℝ := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hq1 : 1 < q := hpq.symm.lt
  have hqm1 : 0 < q - 1 := sub_pos.2 hq1
  have hqp : (q - 1) * p = q := by
    have hinv := hpq.inv_add_inv_eq_one
    field_simp [hp0.ne', hq0.ne'] at hinv ⊢
    linarith
  have hq_inv : 1 - 1 / p = 1 / q := by
    have hinv := hpq.inv_add_inv_eq_one
    rw [one_div, one_div]; linarith
  set S : ℝ≥0∞ := Filter.limsup
    (fun τ : ℝ => (φ u - moreauYosidaP φ p τ u).toENNReal / ENNReal.ofReal τ) (𝓝[>] (0 : ℝ))
  -- Show `ENNReal.ofReal (L^q / q) ≤ S` for every `0 < L` with `(L : EReal) < metricSlope φ u`
  have hL_le : ∀ L : ℝ, 0 < L → (L : EReal) < metricSlope φ u → ENNReal.ofReal (L ^ q / q) ≤ S := by
    intro L hL hLlt
    refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨η, hη, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
    -- Find `v ≠ u` with `0 < dist u v < η * L^(q - 1)` and `slopeQuotient φ u v > L`
    rw [metricSlope, ite_eq_left hu] at hLlt
    have hLlt' : (L : EReal) < Filter.limsup (slopeQuotient φ u) (𝓝[≠] u) := by
      rcases le_total (0 : EReal) (Filter.limsup (slopeQuotient φ u) (𝓝[≠] u)) with h | h
      · rwa [max_eq_right h] at hLlt
      · rw [max_eq_left h] at hLlt
        exact absurd hLlt (not_lt.2 (EReal.coe_nonneg.2 hL.le))
    have hfreq_v : ∃ᶠ v in 𝓝[≠] u, (L : EReal) < slopeQuotient φ u v :=
      Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hLlt'
    set δ : ℝ := η * L ^ (q - 1)
    have hδ0 : 0 < δ := mul_pos hη (Real.rpow_pos_of_pos hL _)
    obtain ⟨v, hv_lt, hv_ball, hv_ne⟩ :=
      (hfreq_v.and_eventually (Filter.inter_mem
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds u hδ0)) self_mem_nhdsWithin)).exists
    have hdist_pos : 0 < dist u v := dist_pos.2 (Ne.symm hv_ne)
    have hdist_lt : dist u v < δ := by rwa [Metric.mem_ball, dist_comm] at hv_ball
    have hv_dom : v ∈ dom φ := by
      by_contra hnt
      have htop : φ v = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hnt
      have hu_eq : φ u = ((φ u).toReal : EReal) := (EReal.coe_toReal hu.ne (hnb u)).symm
      have hsub : φ u - φ v = ⊥ := by rw [hu_eq, htop]; rfl
      rw [slopeQuotient, ite_eq_right hdist_pos.ne', hsub, max_eq_right bot_le, EReal.zero_div] at hv_lt
      exact not_lt.2 (EReal.coe_nonneg.2 hL.le) hv_lt
    have hv_drop : L * dist u v < (φ u).toReal - (φ v).toReal := by
      rw [slopeQuotient, ite_eq_right hdist_pos.ne'] at hv_lt
      have hu_eq : φ u = ((φ u).toReal : EReal) := (EReal.coe_toReal hu.ne (hnb u)).symm
      have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv_dom.ne (hnb v)).symm
      rw [hu_eq, hv_eq, ← EReal.coe_sub] at hv_lt
      rcases le_total ((φ u).toReal - (φ v).toReal) 0 with h | h
      · rw [max_eq_right (EReal.coe_nonpos.2 h), EReal.zero_div] at hv_lt
        exact absurd hv_lt (not_lt.2 (EReal.coe_nonneg.2 hL.le))
      · rw [max_eq_left (EReal.coe_nonneg.2 h), ← EReal.coe_div, EReal.coe_lt_coe_iff,
          lt_div_iff₀ hdist_pos] at hv_lt
        exact hv_lt
    -- Choose `τ = dist u v / L^(q - 1) ∈ (0, η)`
    set τ : ℝ := dist u v / L ^ (q - 1)
    have hτ_pos : 0 < τ := div_pos hdist_pos (Real.rpow_pos_of_pos hL _)
    have hτ_lt : τ < η := (div_lt_iff₀ (Real.rpow_pos_of_pos hL _)).2 hdist_lt
    refine ⟨τ, hIoo ⟨hτ_pos, hτ_lt⟩, ?_⟩
    have hratio : dist u v / τ = L ^ (q - 1) := by
      dsimp only [τ]; field_simp [(Real.rpow_pos_of_pos hL (q - 1)).ne']
    have hcalc : L ^ q / q ≤ ((φ u).toReal - (φ v).toReal - dist u v ^ p / (p * τ ^ (p - 1))) / τ := by
      have h1 : ((φ u).toReal - (φ v).toReal - dist u v ^ p / (p * τ ^ (p - 1))) / τ =
          ((φ u).toReal - (φ v).toReal) / τ - (dist u v / τ) ^ p / p := by
        rw [sub_div, Real.div_rpow dist_nonneg hτ_pos.le]
        have hτp : τ ^ (p - 1) * τ = τ ^ p := by
          rw [← Real.rpow_add_one hτ_pos.ne', sub_add_cancel]
        congr 1
        rw [div_div, div_div, mul_assoc, hτp, mul_comm p]
      rw [h1, hratio, ← Real.rpow_mul hL.le, hqp]
      have h2 : L * L ^ (q - 1) < ((φ u).toReal - (φ v).toReal) / τ := by
        rw [← hratio, ← mul_div_assoc]
        exact div_lt_div_of_pos_right hv_drop hτ_pos
      have h3 : L * L ^ (q - 1) = L ^ q := by
        rw [← Real.rpow_one_add' hL.le (by linarith)]; congr 1; ring
      rw [h3] at h2
      have h4 : L ^ q / q = L ^ q - L ^ q / p := by
        calc L ^ q / q = L ^ q * (1 / q) := by ring
          _ = L ^ q * (1 - 1 / p) := by rw [hq_inv]
          _ = L ^ q - L ^ q / p := by ring
      linarith
    have hmy_le : moreauYosidaP φ p τ u ≤ mmFunctionalP φ p τ u v := iInf_le _ v
    have hdiff_ge : (((φ u).toReal - (φ v).toReal - dist u v ^ p / (p * τ ^ (p - 1)) : ℝ) : EReal) ≤
        φ u - moreauYosidaP φ p τ u := by
      have hsub_le := EReal.sub_le_sub (le_refl (φ u)) hmy_le
      refine le_trans ?_ hsub_le
      unfold mmFunctionalP
      have hu_eq : φ u = ((φ u).toReal : EReal) := (EReal.coe_toReal hu.ne (hnb u)).symm
      have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv_dom.ne (hnb v)).symm
      conv_rhs => rw [hu_eq, hv_eq, ← EReal.coe_add, ← EReal.coe_sub]
      rw [EReal.coe_le_coe_iff]
      linarith
    have hdiv_enn : ENNReal.ofReal (L ^ q / q) ≤
        ENNReal.ofReal ((φ u).toReal - (φ v).toReal - dist u v ^ p / (p * τ ^ (p - 1))) /
          ENNReal.ofReal τ := by
      rw [← ENNReal.ofReal_div_of_pos hτ_pos]
      exact ENNReal.ofReal_le_ofReal hcalc
    refine hdiv_enn.trans (ENNReal.div_le_div_right ?_ _)
    have h1 := EReal.toENNReal_le_toENNReal hdiff_ge
    rwa [toENNReal_coe_real] at h1
  -- Pass from all `0 < L < metricSlope φ u` to `(metricSlope φ u).toENNReal ^ q / q ≤ S`
  rcases eq_or_ne (metricSlope φ u) ⊤ with htop | hntop
  · rw [htop, EReal.toENNReal_top, ENNReal.top_rpow_of_pos hq0,
      ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, top_le_iff]
    rw [eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    have hc_ne : c ≠ ⊤ := hc.ne
    set L : ℝ := ((c.toReal + 1) * q) ^ (1 / q)
    have hL0 : 0 < L := Real.rpow_pos_of_pos (by positivity) _
    have hLq : L ^ q / q = c.toReal + 1 := by
      dsimp only [L]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq0.ne', Real.rpow_one,
        mul_div_cancel_right₀ _ hq0.ne']
    have hle := hL_le L hL0 (by rw [htop]; exact EReal.coe_lt_top L)
    rw [hLq] at hle
    refine le_trans ?_ hle
    conv_lhs => rw [← ENNReal.ofReal_toReal hc_ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hms0 : 0 ≤ (metricSlope φ u).toReal := EReal.toReal_nonneg (metricSlope_nonneg φ u)
    have hms_eq : (metricSlope φ u).toENNReal = ENNReal.ofReal (metricSlope φ u).toReal :=
      EReal.toENNReal_of_ne_top hntop
    rw [hms_eq, ENNReal.ofReal_rpow_of_nonneg hms0 hq0.le, ← ENNReal.ofReal_div_of_pos hq0]
    rcases eq_or_lt_of_le hms0 with h0 | hpos
    · rw [← h0, Real.zero_rpow hq0.ne', zero_div, ENNReal.ofReal_zero]; exact bot_le
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    have hc_ne : c ≠ ⊤ := ne_top_of_lt (hc.trans_le le_top)
    rw [← ENNReal.ofReal_toReal hc_ne, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hc
    -- Pick `0 < L < (metricSlope φ u).toReal` with `c.toReal < L^q / q`
    have hcont : ContinuousAt (fun x : ℝ => x ^ q / q) (metricSlope φ u).toReal :=
      (Real.continuousAt_rpow_const _ _ (Or.inr hq0.le)).div_const q
    obtain ⟨L, hL_gt, hL_Ioo⟩ := ((hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds hc) |>.and (Ioo_mem_nhdsLT hpos)).exists
    have hL_lt : (L : EReal) < metricSlope φ u := by
      have hnb_ms : metricSlope φ u ≠ ⊥ :=
        ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (metricSlope_nonneg φ u))
      rw [← EReal.coe_toReal hntop hnb_ms, EReal.coe_lt_coe_iff]
      exact hL_Ioo.2
    have hle := hL_le L hL_Ioo.1 hL_lt
    rw [← ENNReal.ofReal_toReal hc_ne]
    exact (ENNReal.ofReal_le_ofReal hL_gt.le).trans hle

/-- **AGS Lemma 3.1.5, upper bound ((3.1.19) / `p`-form (3.1.24)):**
under coercivity 2.1b (`IsCoercive φ p`), without assuming minimiser existence, for every
`NeverBot φ`, `u ∈ dom φ`, and `1 < p` with `q = p.conjExponent`,
`limsup_{τ ↓ 0} (φ(u) - φ_τ(u)) / τ ≤ |∂φ|(u)^q / q`. -/
theorem limsup_moreauYosidaP_le_metricSlope_rpow_div {φ : X → EReal} (hnb : NeverBot φ)
    {p : ℝ} (hp : 1 < p) (hcoerc : IsCoercive φ p) {u : X} (hu : u ∈ dom φ) :
    Filter.limsup (fun τ : ℝ => (φ u - moreauYosidaP φ p τ u).toENNReal / ENNReal.ofReal τ)
        (𝓝[>] (0 : ℝ)) ≤
      (metricSlope φ u).toENNReal ^ p.conjExponent / ENNReal.ofReal p.conjExponent := by
  set q : ℝ := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  rcases eq_or_ne (metricSlope φ u) ⊤ with htop | hntop
  · rw [htop, EReal.toENNReal_top, ENNReal.top_rpow_of_pos hq0,
      ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact le_top
  have hms0 : 0 ≤ (metricSlope φ u).toReal := EReal.toReal_nonneg (metricSlope_nonneg φ u)
  set M : ℝ := (metricSlope φ u).toReal
  have hms_eq : (metricSlope φ u).toENNReal = ENNReal.ofReal M := EReal.toENNReal_of_ne_top hntop
  -- Obtain `τs > 0` with `φ_τ(u) > ⊥` for all `0 < τ < τs`
  obtain ⟨τs, hτs, us, hus⟩ := hcoerc
  obtain ⟨m, hm⟩ := exists_coe_le_of_bot_lt hus
  -- Choose approximate minimisers `v τ` for `0 < τ < τs` with `Φ(τ, u; v τ) ≤ φ_τ(u) + τ^2`
  have hex_v : ∀ τ : ℝ, ∃ v : X,
      (0 < τ → τ < τs → mmFunctionalP φ p τ u v ≤ moreauYosidaP φ p τ u + ((τ ^ 2 : ℝ) : EReal)) := by
    intro τ
    by_cases hτ : 0 < τ ∧ τ < τs
    · obtain ⟨A, hA, B, -, hAB⟩ := exists_le_mmFunctionalP hp hτ.1 hτ.2 hm
      have hmy_ge := le_moreauYosidaP hA hAB u
      have hmy_le : moreauYosidaP φ p τ u ≤ φ u := moreauYosidaP_le φ hp0 τ u
      have hmy_lt_top : moreauYosidaP φ p τ u < ⊤ := hmy_le.trans_lt hu
      have hmy_ne_bot : moreauYosidaP φ p τ u ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hmy_ge
      have hlt : moreauYosidaP φ p τ u < moreauYosidaP φ p τ u + ((τ ^ 2 : ℝ) : EReal) := by
        rw [← EReal.coe_toReal hmy_lt_top.ne hmy_ne_bot, ← EReal.coe_add, EReal.coe_lt_coe_iff]
        have : 0 < τ ^ 2 := sq_pos_of_pos hτ.1
        linarith
      obtain ⟨v, hv⟩ := iInf_lt_iff.1 hlt
      exact ⟨v, fun _ _ => hv.le⟩
    · exact ⟨u, fun h1 h2 => absurd ⟨h1, h2⟩ hτ⟩
  choose v hv using hex_v
  have hv_le_u : ∀ᶠ τ in 𝓝[>] (0 : ℝ), mmFunctionalP φ p τ u (v τ) ≤ φ u + ((τ : ℝ) : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hτs)] with τ hτ
    have h1 := hv τ hτ.1 (hτ.2.trans_le (min_le_right _ _))
    have h2 : moreauYosidaP φ p τ u ≤ φ u := moreauYosidaP_le φ hp0 τ u
    have h3 : ((τ ^ 2 : ℝ) : EReal) ≤ (τ : EReal) :=
      EReal.coe_le_coe_iff.2 (by nlinarith [hτ.1, hτ.2.trans_le (min_le_left _ _)])
    exact h1.trans (add_le_add h2 h3)
  have hdist_zero : Tendsto (fun τ => dist (v τ) u) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_dist_approx_minimizer hp ⟨τs, hτs, us, hus⟩ hu hnb hv_le_u
  -- Show `limsup ≤ ENNReal.ofReal ((M + ε)^q / q + ε)` for every `ε > 0`
  have hle_eps : ∀ ε : ℝ, 0 < ε →
      Filter.limsup (fun τ : ℝ => (φ u - moreauYosidaP φ p τ u).toENNReal / ENNReal.ofReal τ)
        (𝓝[>] (0 : ℝ)) ≤ ENNReal.ofReal ((M + ε) ^ q / q + ε) := by
    intro ε hε
    -- Near `u`, `(φ u).toReal - (φ w).toReal ≤ (M + ε) * dist u w`
    have hslope_ev : ∀ᶠ w in 𝓝[≠] u, slopeQuotient φ u w < ((M + ε : ℝ) : EReal) := by
      have hlt : Filter.limsup (slopeQuotient φ u) (𝓝[≠] u) < ((M + ε : ℝ) : EReal) := by
        have h1 : Filter.limsup (slopeQuotient φ u) (𝓝[≠] u) ≤ metricSlope φ u := by
          rw [metricSlope, ite_eq_left hu]; exact le_max_right _ _
        have hnb_ms : metricSlope φ u ≠ ⊥ :=
          ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (metricSlope_nonneg φ u))
        exact h1.trans_lt (by rw [← EReal.coe_toReal hntop hnb_ms, EReal.coe_lt_coe_iff]; linarith)
      exact Filter.eventually_lt_of_limsup_lt hlt
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope_ev
    obtain ⟨δ, hδ0, hδ⟩ := hslope_ev
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε hτs),
      hdist_zero.eventually (gt_mem_nhds hδ0)] with τ hτ hdv
    have hτ_pos : 0 < τ := hτ.1
    have hτ_lt_ε : τ < ε := hτ.2.trans_le (min_le_left _ _)
    have hτ_lt_τs : τ < τs := hτ.2.trans_le (min_le_right _ _)
    have hvτ := hv τ hτ_pos hτ_lt_τs
    -- `v τ ∈ dom φ` and `φ_τ(u)` is finite
    obtain ⟨A, hA, B, -, hAB⟩ := exists_le_mmFunctionalP hp hτ_pos hτ_lt_τs hm
    have hmy_ge := le_moreauYosidaP hA hAB u
    have hmy_le : moreauYosidaP φ p τ u ≤ φ u := moreauYosidaP_le φ hp0 τ u
    have hmy_lt_top : moreauYosidaP φ p τ u < ⊤ := hmy_le.trans_lt hu
    have hmy_ne_bot : moreauYosidaP φ p τ u ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hmy_ge
    have hv_dom : v τ ∈ dom φ := by
      have hlt : mmFunctionalP φ p τ u (v τ) < ⊤ :=
        lt_of_le_of_lt hvτ (by rw [← EReal.coe_toReal hmy_lt_top.ne hmy_ne_bot, ← EReal.coe_add]; exact EReal.coe_lt_top _)
      unfold mmFunctionalP at hlt
      rwa [add_coe_lt_top_iff] at hlt
    have hv_drop : (φ u).toReal - (φ (v τ)).toReal ≤ (M + ε) * dist (v τ) u := by
      by_cases hveq : v τ = u
      · rw [hveq, sub_self, dist_self, mul_zero]
      · have hsq := hδ hdv hveq
        have hd_pos : 0 < dist u (v τ) := dist_pos.2 (Ne.symm hveq)
        rw [slopeQuotient, ite_eq_right hd_pos.ne'] at hsq
        have hu_eq : φ u = ((φ u).toReal : EReal) := (EReal.coe_toReal hu.ne (hnb u)).symm
        have hv_eq : φ (v τ) = ((φ (v τ)).toReal : EReal) := (EReal.coe_toReal hv_dom.ne (hnb _)).symm
        rw [hu_eq, hv_eq, ← EReal.coe_sub] at hsq
        rcases le_total ((φ u).toReal - (φ (v τ)).toReal) 0 with h | h
        · exact h.trans (mul_nonneg (by linarith) dist_nonneg)
        · rw [max_eq_left (EReal.coe_nonneg.2 h), ← EReal.coe_div, EReal.coe_lt_coe_iff,
            div_lt_iff₀ hd_pos] at hsq
          rw [dist_comm]
          exact hsq.le
    -- Convert `hvτ` to real numbers
    have hvτ_R : (φ (v τ)).toReal + dist u (v τ) ^ p / (p * τ ^ (p - 1)) ≤
        (moreauYosidaP φ p τ u).toReal + τ ^ 2 := by
      unfold mmFunctionalP at hvτ
      rw [← EReal.coe_toReal hv_dom.ne (hnb _), ← EReal.coe_toReal hmy_lt_top.ne hmy_ne_bot,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hvτ
      exact hvτ
    have hquot : ((φ u).toReal - (moreauYosidaP φ p τ u).toReal) / τ ≤ (M + ε) ^ q / q + ε := by
      set r : ℝ := dist (v τ) u / τ
      have hr0 : 0 ≤ r := div_nonneg dist_nonneg hτ_pos.le
      have hY := Real.young_inequality (M + ε) r hpq.symm
      rw [abs_of_nonneg (by linarith), abs_of_nonneg hr0] at hY
      have hr_pow : dist u (v τ) ^ p / (p * τ ^ (p - 1)) / τ = r ^ p / p := by
        dsimp only [r]
        rw [dist_comm, Real.div_rpow dist_nonneg hτ_pos.le]
        have hτp : τ ^ (p - 1) * τ = τ ^ p := by
          rw [← Real.rpow_add_one hτ_pos.ne', sub_add_cancel]
        rw [div_div, div_div, mul_assoc, hτp, mul_comm p]
      have h1 : ((φ u).toReal - (moreauYosidaP φ p τ u).toReal) / τ ≤
          ((φ u).toReal - (φ (v τ)).toReal) / τ - dist u (v τ) ^ p / (p * τ ^ (p - 1)) / τ + τ := by
        have : τ ^ 2 / τ = τ := by field_simp [hτ_pos.ne']
        have hdiv := div_le_div_of_nonneg_right (show (φ u).toReal - (moreauYosidaP φ p τ u).toReal ≤
          (φ u).toReal - (φ (v τ)).toReal - dist u (v τ) ^ p / (p * τ ^ (p - 1)) + τ ^ 2 by linarith) hτ_pos.le
        rw [add_div, this] at hdiv
        linarith [sub_div ((φ u).toReal - (φ (v τ)).toReal) (dist u (v τ) ^ p / (p * τ ^ (p - 1))) τ]
      have h2 : ((φ u).toReal - (φ (v τ)).toReal) / τ ≤ (M + ε) * r := by
        dsimp only [r]; rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hv_drop hτ_pos.le
      rw [hr_pow] at h1
      linarith
    have hsub_eq : φ u - moreauYosidaP φ p τ u =
        (((φ u).toReal - (moreauYosidaP φ p τ u).toReal : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal hu.ne (hnb u), ← EReal.coe_toReal hmy_lt_top.ne hmy_ne_bot]
      rw [EReal.coe_sub]
    rw [hsub_eq, toENNReal_coe_real, ← ENNReal.ofReal_div_of_pos hτ_pos]
    exact ENNReal.ofReal_le_ofReal hquot
  -- Let `ε ↓ 0`
  rw [hms_eq, ENNReal.ofReal_rpow_of_nonneg hms0 hq0.le, ← ENNReal.ofReal_div_of_pos hq0]
  have hcont : ContinuousAt (fun ε : ℝ => ENNReal.ofReal ((M + ε) ^ q / q + ε)) 0 :=
    ENNReal.continuous_ofReal.continuousAt.comp
      ((((continuousAt_const.add continuousAt_id).rpow_const (Or.inr hq0.le)).div_const q).add
        continuousAt_id)
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal ((M + ε) ^ q / q + ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal (M ^ q / q))) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => hle_eps ε hε)

/-- **AGS Lemma 3.1.5, (3.1.16) / `p`-form (3.1.24):**
under coercivity 2.1b (`IsCoercive φ p`), for every `NeverBot φ`, `u ∈ dom φ`, and `1 < p` with
`q = p.conjExponent`,
`|∂φ|(u)^q / q = limsup_{τ ↓ 0} (φ(u) - φ_τ(u)) / τ`. -/
theorem metricSlope_rpow_div_eq_limsup_moreauYosidaP {φ : X → EReal} (hnb : NeverBot φ)
    {p : ℝ} (hp : 1 < p) (hcoerc : IsCoercive φ p) {u : X} (hu : u ∈ dom φ) :
    (metricSlope φ u).toENNReal ^ p.conjExponent / ENNReal.ofReal p.conjExponent =
      Filter.limsup (fun τ : ℝ => (φ u - moreauYosidaP φ p τ u).toENNReal / ENNReal.ofReal τ)
        (𝓝[>] (0 : ℝ)) :=
  le_antisymm (metricSlope_rpow_div_le_limsup_moreauYosidaP hnb hp hu)
    (limsup_moreauYosidaP_le_metricSlope_rpow_div hnb hp hcoerc hu)

/-- **AGS Lemma 3.1.5, (3.1.17) / `p`-form (3.1.25):**
if `IsCoercive φ p`, `LowerSemicontinuous φ` (needed only when `|∂φ|(u) = ∞`), `u ∈ dom φ`, and
`uτ τ ∈ resolvent φ p τ u` for all sufficiently small `τ > 0`, then there exists a sequence
`τ_n ↓ 0` such that `(d(u_{τ_n}, u) / τ_n)^p → |∂φ|(u)^q`,
`(φ(u) - φ(u_{τ_n})) / τ_n → |∂φ|(u)^q`, and `liminf_{τ ↓ 0} |∂φ|(u_τ)^q ≤ |∂φ|(u)^q`. -/
theorem exists_seq_tendsto_metricSlope_rpow {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    (hnb : NeverBot φ) {p : ℝ} (hp : 1 < p) (hcoerc : IsCoercive φ p) {u : X} (hu : u ∈ dom φ)
    {uτ : ℝ → X} (hres : ∀ᶠ τ in 𝓝[>] (0 : ℝ), uτ τ ∈ resolvent φ p τ u) :
    ∃ τ : ℕ → ℝ, (∀ n, 0 < τ n) ∧ Tendsto τ atTop (𝓝 0) ∧
      Tendsto (fun n => ENNReal.ofReal ((dist (uτ (τ n)) u / τ n) ^ p)) atTop
        (𝓝 ((metricSlope φ u).toENNReal ^ p.conjExponent)) ∧
      Tendsto (fun n => (φ u - φ (uτ (τ n))).toENNReal / ENNReal.ofReal (τ n)) atTop
        (𝓝 ((metricSlope φ u).toENNReal ^ p.conjExponent)) ∧
      Filter.liminf (fun r : ℝ => (metricSlope φ (uτ r)).toENNReal ^ p.conjExponent) (𝓝[>] (0 : ℝ)) ≤
        (metricSlope φ u).toENNReal ^ p.conjExponent := by
  set q : ℝ := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hD : (dom φ).Nonempty := ⟨u, hu⟩
  have hlim_eq := metricSlope_rpow_div_eq_limsup_moreauYosidaP hnb hp hcoerc hu
  -- Distance of minimisers to `u` tends to `0` as `τ ↓ 0`
  have hv_le_u : ∀ᶠ τ in 𝓝[>] (0 : ℝ), mmFunctionalP φ p τ u (uτ τ) ≤ φ u + ((τ : ℝ) : EReal) := by
    filter_upwards [hres, self_mem_nhdsWithin] with τ hτ (hτpos : 0 < τ)
    calc mmFunctionalP φ p τ u (uτ τ) = moreauYosidaP φ p τ u := mmFunctionalP_eq_moreauYosidaP hτ
      _ ≤ φ u := moreauYosidaP_le φ hp0 τ u
      _ ≤ φ u + (τ : EReal) := le_add_of_nonneg_right (EReal.coe_nonneg.2 hτpos.le)
  have hdist_zero : Tendsto (fun τ => dist (uτ τ) u) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_dist_approx_minimizer hp hcoerc hu hnb hv_le_u
  rcases eq_or_ne (metricSlope φ u) ⊤ with htop | hntop
  · -- Case `|∂φ|(u) = ⊤`: prove `∀ M, ∀ δ > 0, ∃ τ ∈ (0, δ), M < dist (uτ τ) u / τ` by dyadic chain
    have hunbdd : ∀ M : ℝ, ∀ δ : ℝ, 0 < δ → ∃ τ ∈ Ioo (0 : ℝ) δ, M < dist (uτ τ) u / τ := by
      intro M δ hδ
      by_contra hbdd
      push Not at hbdd
      set M' : ℝ := max M 0
      obtain ⟨δ₁, hδ₁, hres_Ioo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hres
      set δ₀ : ℝ := min δ δ₁
      have hδ₀ : 0 < δ₀ := lt_min hδ hδ₁
      have hres_all : ∀ r ∈ Ioo (0 : ℝ) δ₀, uτ r ∈ resolvent φ p r u :=
        fun r hr => hres_Ioo ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
      have hdist_all : ∀ r ∈ Ioo (0 : ℝ) δ₀, dist (uτ r) u ≤ M' * r := fun r hr =>
        (div_le_iff₀ hr.1).1 ((hbdd r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩).trans (le_max_left _ _))
      -- Dyadic chain: for any `r ∈ (0, δ₀)`, `φ u - φ (uτ r) ≤ (2^p * M'^p / p) * r`
      have hdyadic : ∀ r ∈ Ioo (0 : ℝ) δ₀,
          (φ u).toReal - (φ (uτ r)).toReal ≤ (2 ^ p * M' ^ p / p) * r := by
        intro r hr
        have hstep : ∀ k : ℕ,
            (φ (uτ (r / 2 ^ (k + 1)))).toReal - (φ (uτ (r / 2 ^ k))).toReal ≤
              (2 ^ (p - 1) * M' ^ p / p) * (r / 2 ^ k) := by
          intro k
          set r₁ : ℝ := r / 2 ^ k
          set r₂ : ℝ := r / 2 ^ (k + 1)
          have hr₁_pos : 0 < r₁ := div_pos hr.1 (by positivity)
          have hr₂_pos : 0 < r₂ := div_pos hr.1 (by positivity)
          have hr₁_lt : r₁ < δ₀ := (div_le_self hr.1.le (by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            exact this)).trans_lt hr.2
          have hr₂_lt : r₂ < δ₀ := (div_le_self hr.1.le (by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
            exact this)).trans_lt hr.2
          have h1 := toReal_add_le_of_mem_resolvent hnb hr₂_pos (hres_all r₂ ⟨hr₂_pos, hr₂_lt⟩)
            (mem_dom_of_mem_resolvent hnb hD (hres_all r₂ ⟨hr₂_pos, hr₂_lt⟩))
            (mem_dom_of_mem_resolvent hnb hD (hres_all r₁ ⟨hr₁_pos, hr₁_lt⟩))
          have hdn : 0 ≤ r₂ ^ (1 - p) / p * dist u (uτ r₂) ^ p :=
            mul_nonneg (div_nonneg (Real.rpow_nonneg hr₂_pos.le _) hp0.le)
              (Real.rpow_nonneg dist_nonneg _)
          have hd1 : dist u (uτ r₁) ^ p ≤ (M' * r₁) ^ p := by
            rw [dist_comm]; exact Real.rpow_le_rpow dist_nonneg (hdist_all r₁ ⟨hr₁_pos, hr₁_lt⟩) hp0.le
          have hr₂_eq : r₂ = r₁ / 2 := by dsimp only [r₁, r₂]; rw [pow_succ]; ring
          have hcalc : r₂ ^ (1 - p) / p * (M' * r₁) ^ p = (2 ^ (p - 1) * M' ^ p / p) * r₁ := by
            rw [hr₂_eq, Real.div_rpow hr₁_pos.le (by norm_num : (0 : ℝ) ≤ 2),
              Real.mul_rpow (le_max_right M 0) hr₁_pos.le]
            have h2p : (2 : ℝ) ^ (1 - p) = ((2 : ℝ) ^ (p - 1))⁻¹ := by
              rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(p - 1) = 1 - p by ring]
            have hrp : r₁ ^ (1 - p) * r₁ ^ p = r₁ := by
              rw [← Real.rpow_add hr₁_pos, show 1 - p + p = 1 by ring, Real.rpow_one]
            rw [h2p, div_inv_eq_mul]
            calc r₁ ^ (1 - p) * (2 : ℝ) ^ (p - 1) / p * (M' ^ p * r₁ ^ p)
                = (2 ^ (p - 1) * M' ^ p / p) * (r₁ ^ (1 - p) * r₁ ^ p) := by ring
              _ = (2 ^ (p - 1) * M' ^ p / p) * r₁ := by rw [hrp]
          have h2 : r₂ ^ (1 - p) / p * dist u (uτ r₁) ^ p ≤ r₂ ^ (1 - p) / p * (M' * r₁) ^ p :=
            mul_le_mul_of_nonneg_left hd1 (div_nonneg (Real.rpow_nonneg hr₂_pos.le _) hp0.le)
          linarith
        -- Sum over `k = 0, ..., N - 1`
        have hsumN : ∀ N : ℕ,
            (φ (uτ (r / 2 ^ N))).toReal - (φ (uτ r)).toReal ≤ (2 ^ p * M' ^ p / p) * r := by
          intro N
          have htele : (φ (uτ (r / 2 ^ N))).toReal - (φ (uτ r)).toReal =
              ∑ k ∈ Finset.range N, ((φ (uτ (r / 2 ^ (k + 1)))).toReal - (φ (uτ (r / 2 ^ k))).toReal) := by
            rw [Finset.sum_range_sub (fun k => (φ (uτ (r / 2 ^ k))).toReal) N]
            simp
          have hgeom : ∑ k ∈ Finset.range N, (r / (2 : ℝ) ^ k) ≤ 2 * r := by
            have h1 : ∑ k ∈ Finset.range N, (r / (2 : ℝ) ^ k) =
                r * ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ k) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
              rw [one_div, inv_pow, div_eq_mul_inv]
            rw [h1, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
            rw [show ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N by ring]
            nlinarith [hr.1]
          have h2p : (2 ^ (p - 1) * M' ^ p / p) * (2 * r) = (2 ^ p * M' ^ p / p) * r := by
            have : (2 : ℝ) ^ (p - 1) * 2 = 2 ^ p := by
              rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
            calc (2 ^ (p - 1) * M' ^ p / p) * (2 * r)
                = ((2 ^ (p - 1) * 2) * M' ^ p / p) * r := by ring
              _ = (2 ^ p * M' ^ p / p) * r := by rw [this]
          calc (φ (uτ (r / 2 ^ N))).toReal - (φ (uτ r)).toReal
              = ∑ k ∈ Finset.range N, ((φ (uτ (r / 2 ^ (k + 1)))).toReal - (φ (uτ (r / 2 ^ k))).toReal) := htele
            _ ≤ ∑ k ∈ Finset.range N, (2 ^ (p - 1) * M' ^ p / p) * (r / 2 ^ k) :=
                Finset.sum_le_sum fun k _ => hstep k
            _ = (2 ^ (p - 1) * M' ^ p / p) * ∑ k ∈ Finset.range N, (r / 2 ^ k) := by
                rw [← Finset.mul_sum]
            _ ≤ (2 ^ (p - 1) * M' ^ p / p) * (2 * r) :=
                mul_le_mul_of_nonneg_left hgeom (by positivity)
            _ = (2 ^ p * M' ^ p / p) * r := h2p
        -- Send `N → ∞` using lower semicontinuity of `φ` at `u`
        have hseq_tend : Tendsto (fun N : ℕ => uτ (r / 2 ^ N)) atTop (𝓝 u) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          have h0 : Tendsto (fun N : ℕ => r / (2 : ℝ) ^ N) atTop (𝓝[>] (0 : ℝ)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Eventually.of_forall fun N => div_pos hr.1 (by positivity)⟩
            have : Tendsto (fun N : ℕ => r * (1 / 2 : ℝ) ^ N) atTop (𝓝 (r * 0)) :=
              (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul r
            simpa [one_div, inv_pow, div_eq_mul_inv] using this
          exact (hdist_zero.comp h0).eventually (gt_mem_nhds hε)
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hlt_u : (((φ u).toReal - ε : ℝ) : EReal) < φ u := by
          conv_rhs => rw [← EReal.coe_toReal hu.ne (hnb u)]
          rw [EReal.coe_lt_coe_iff]; linarith
        obtain ⟨N, hN⟩ := (hseq_tend.eventually (hlsc u _ hlt_u)).exists
        have hrN_pos : 0 < r / 2 ^ N := div_pos hr.1 (by positivity)
        have hrN_lt : r / 2 ^ N < δ₀ := (div_le_self hr.1.le (one_le_pow₀ (by norm_num))).trans_lt hr.2
        have hdomN := mem_dom_of_mem_resolvent hnb hD (hres_all _ ⟨hrN_pos, hrN_lt⟩)
        rw [gt_iff_lt, ← EReal.coe_toReal hdomN.ne (hnb _), EReal.coe_lt_coe_iff] at hN
        linarith [hsumN N]
      -- Contradicts `limsup (φ u - φ_τ u) / τ = ⊤`!
      have hlimsup_le : Filter.limsup
          (fun τ : ℝ => (φ u - moreauYosidaP φ p τ u).toENNReal / ENNReal.ofReal τ) (𝓝[>] (0 : ℝ)) ≤
          ENNReal.ofReal (2 ^ p * M' ^ p / p) := by
        refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [Ioo_mem_nhdsGT hδ₀] with r hr
        have hres_r := hres_all r hr
        have hdom_r := mem_dom_of_mem_resolvent hnb hD hres_r
        have hmy_eq : moreauYosidaP φ p r u = mmFunctionalP φ p r u (uτ r) :=
          (mmFunctionalP_eq_moreauYosidaP hres_r).symm
        have hle_diff : φ u - moreauYosidaP φ p r u ≤
            (((φ u).toReal - (φ (uτ r)).toReal : ℝ) : EReal) := by
          rw [hmy_eq, mmFunctionalP]
          have hu_eq : φ u = ((φ u).toReal : EReal) := (EReal.coe_toReal hu.ne (hnb u)).symm
          have hr_eq : φ (uτ r) = ((φ (uτ r)).toReal : EReal) := (EReal.coe_toReal hdom_r.ne (hnb _)).symm
          conv_lhs => rw [hu_eq, hr_eq, ← EReal.coe_add, ← EReal.coe_sub]
          rw [EReal.coe_le_coe_iff]
          have hnn : 0 ≤ dist u (uτ r) ^ p / (p * r ^ (p - 1)) :=
            div_nonneg (Real.rpow_nonneg dist_nonneg _) (mul_pos hp0 (Real.rpow_pos_of_pos hr.1 _)).le
          linarith
        have h1 : (φ u - moreauYosidaP φ p r u).toENNReal ≤
            ENNReal.ofReal ((φ u).toReal - (φ (uτ r)).toReal) := by
          have hle := EReal.toENNReal_le_toENNReal hle_diff
          rwa [toENNReal_coe_real] at hle
        calc (φ u - moreauYosidaP φ p r u).toENNReal / ENNReal.ofReal r
            ≤ ENNReal.ofReal ((φ u).toReal - (φ (uτ r)).toReal) / ENNReal.ofReal r :=
              ENNReal.div_le_div_right h1 _
          _ = ENNReal.ofReal (((φ u).toReal - (φ (uτ r)).toReal) / r) :=
              (ENNReal.ofReal_div_of_pos hr.1).symm
          _ ≤ ENNReal.ofReal (2 ^ p * M' ^ p / p) :=
              ENNReal.ofReal_le_ofReal ((div_le_iff₀ hr.1).2 (hdyadic r hr))
      rw [← hlim_eq, htop, EReal.toENNReal_top, ENNReal.top_rpow_of_pos hq0,
        ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at hlimsup_le
      exact ENNReal.ofReal_ne_top (top_le_iff.1 hlimsup_le)
    -- Extract `τ_n ∈ (0, min (1/(n+1)) δ₁)` with `n < dist (uτ (τ_n)) u / τ_n`
    obtain ⟨δ₁, hδ₁, hres_Ioo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hres
    have hex_n : ∀ n : ℕ, ∃ r ∈ Ioo (0 : ℝ) (min (1 / ((n : ℝ) + 1)) δ₁),
        (n : ℝ) < dist (uτ r) u / r := fun n =>
      hunbdd n (min (1 / ((n : ℝ) + 1)) δ₁) (lt_min (by positivity) hδ₁)
    choose τ hτ_mem hτ_gt using hex_n
    have hτ_pos : ∀ n, 0 < τ n := fun n => (hτ_mem n).1
    have hτ_zero : Tendsto τ atTop (𝓝 0) := by
      refine squeeze_zero (fun n => (hτ_pos n).le)
        (fun n => (hτ_mem n).2.le.trans (min_le_left _ _))
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have htop_target : (metricSlope φ u).toENNReal ^ q = ⊤ := by
      rw [htop, EReal.toENNReal_top, ENNReal.top_rpow_of_pos hq0]
    have hdist_top : Tendsto (fun n => ENNReal.ofReal ((dist (uτ (τ n)) u / τ n) ^ p)) atTop (𝓝 ⊤) := by
      rw [ENNReal.tendsto_nhds_top_iff_nnreal]
      intro B
      obtain ⟨N, hN⟩ := exists_nat_gt ((B : ℝ) ^ (1 / p) + 1)
      filter_upwards [eventually_ge_atTop N] with n hn
      have h1 : (B : ℝ) ^ (1 / p) < dist (uτ (τ n)) u / τ n := by
        have hNle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
        linarith [hτ_gt n]
      have h2 : (B : ℝ) < (dist (uτ (τ n)) u / τ n) ^ p := by
        have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg B.coe_nonneg _) h1 hp0
        rwa [← Real.rpow_mul B.coe_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt B.coe_nonneg h2)).2 h2
    have henergy_top : Tendsto (fun n => (φ u - φ (uτ (τ n))).toENNReal / ENNReal.ofReal (τ n)) atTop (𝓝 ⊤) := by
      rw [ENNReal.tendsto_nhds_top_iff_nnreal]
      intro B
      set Bp : ℝ≥0 := ⟨(B : ℝ) * p, by positivity⟩
      have hB' := (ENNReal.tendsto_nhds_top_iff_nnreal.1 hdist_top) Bp
      filter_upwards [hB'] with n hn
      have hres_n := hres_Ioo ⟨(hτ_mem n).1, (hτ_mem n).2.trans_le (min_le_right _ _)⟩
      have hdom_n := mem_dom_of_mem_resolvent hnb hD hres_n
      have hmin_n := toReal_add_le_of_mem_resolvent hnb (hτ_pos n) hres_n hdom_n hu
      rw [dist_self, Real.zero_rpow hp0.ne', mul_zero, add_zero] at hmin_n
      have hdrop_n : (dist (uτ (τ n)) u / τ n) ^ p / p ≤ ((φ u).toReal - (φ (uτ (τ n))).toReal) / τ n := by
        have hpow : (dist (uτ (τ n)) u / τ n) ^ p / p =
            ((τ n) ^ (1 - p) / p * dist u (uτ (τ n)) ^ p) / τ n := by
          rw [dist_comm, Real.div_rpow dist_nonneg (hτ_pos n).le]
          have h1 : (τ n) ^ (1 - p) / (τ n) = ((τ n) ^ p)⁻¹ := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (hτ_pos n),
              show 1 - p + -1 = -p by ring, Real.rpow_neg (hτ_pos n).le]
          calc dist u (uτ (τ n)) ^ p / (τ n) ^ p / p
              = dist u (uτ (τ n)) ^ p * ((τ n) ^ p)⁻¹ / p := by ring
            _ = dist u (uτ (τ n)) ^ p * ((τ n) ^ (1 - p) / τ n) / p := by rw [h1]
            _ = (τ n) ^ (1 - p) / p * dist u (uτ (τ n)) ^ p / τ n := by ring
        rw [hpow]
        exact div_le_div_of_nonneg_right (by linarith) (hτ_pos n).le
      have hsub_eq : φ u - φ (uτ (τ n)) = (((φ u).toReal - (φ (uτ (τ n))).toReal : ℝ) : EReal) := by
        conv_lhs => rw [← EReal.coe_toReal hu.ne (hnb u), ← EReal.coe_toReal hdom_n.ne (hnb _)]
        rw [EReal.coe_sub]
      rw [hsub_eq, toENNReal_coe_real, ← ENNReal.ofReal_div_of_pos (hτ_pos n)]
      have hlt_R : (B : ℝ) * p < (dist (uτ (τ n)) u / τ n) ^ p := by
        rw [← ENNReal.ofReal_coe_nnreal] at hn
        exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos
          (lt_of_le_of_lt (by positivity) (hτ_gt n)) _)).1 hn
      have hlt_B : (B : ℝ) < ((φ u).toReal - (φ (uτ (τ n))).toReal) / τ n :=
        lt_of_lt_of_le ((lt_div_iff₀ hp0).2 hlt_R) hdrop_n
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt B.coe_nonneg hlt_B)).2 hlt_B
    exact ⟨τ, hτ_pos, hτ_zero, htop_target ▸ hdist_top, htop_target ▸ henergy_top, htop_target ▸ le_top⟩
  · -- Case `|∂φ|(u) = M < ⊤`
    set M : ℝ := (metricSlope φ u).toReal
    have hM0 : 0 ≤ M := EReal.toReal_nonneg (metricSlope_nonneg φ u)
    have hms_eq : (metricSlope φ u).toENNReal = ENNReal.ofReal M := EReal.toENNReal_of_ne_top hntop
    have htarget : (metricSlope φ u).toENNReal ^ q = ENNReal.ofReal (M ^ q) := by
      rw [hms_eq, ENNReal.ofReal_rpow_of_nonneg hM0 hq0.le]
    have htarget_div : (metricSlope φ u).toENNReal ^ q / ENNReal.ofReal q = ENNReal.ofReal (M ^ q / q) := by
      rw [htarget, ← ENNReal.ofReal_div_of_pos hq0]
    -- Extract a sequence `τ_n ↓ 0` realizing the `limsup` `M^q / q`
    obtain ⟨δ₁, hδ₁, hres_Ioo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hres
    obtain ⟨τs, hτs, us, hus⟩ := hcoerc
    have hex_n : ∀ n : ℕ, ∃ r ∈ Ioo (0 : ℝ) (min (1 / ((n : ℝ) + 1)) (min δ₁ τs)),
        ENNReal.ofReal (M ^ q / q - 1 / ((n : ℝ) + 1)) ≤
          (φ u - moreauYosidaP φ p r u).toENNReal / ENNReal.ofReal r := by
      intro n
      have hmin_pos : 0 < min (1 / ((n : ℝ) + 1)) (min δ₁ τs) :=
        lt_min (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity) (lt_min hδ₁ hτs)
      rcases le_or_gt (M ^ q / q - 1 / ((n : ℝ) + 1)) 0 with hle0 | hgt0
      · set r : ℝ := min (1 / ((n : ℝ) + 1)) (min δ₁ τs) / 2
        refine ⟨r, ⟨half_pos hmin_pos, half_lt_self hmin_pos⟩, ?_⟩
        rw [ENNReal.ofReal_of_nonpos hle0]; exact bot_le
      · have h1n_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hlt_lim : ENNReal.ofReal (M ^ q / q - 1 / ((n : ℝ) + 1)) <
            Filter.limsup (fun r : ℝ => (φ u - moreauYosidaP φ p r u).toENNReal / ENNReal.ofReal r)
              (𝓝[>] (0 : ℝ)) := by
          rw [← hlim_eq, htarget_div]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
        have hfreq := Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hlt_lim
        obtain ⟨r, hr_lt, hr_Ioo⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT hmin_pos)).exists
        exact ⟨r, hr_Ioo, hr_lt.le⟩
    choose τ hτ_mem hτ_ge using hex_n
    have hτ_pos : ∀ n, 0 < τ n := fun n => (hτ_mem n).1
    have hτ_zero : Tendsto τ atTop (𝓝 0) :=
      squeeze_zero (fun n => (hτ_pos n).le)
        (fun n => (hτ_mem n).2.le.trans (min_le_left _ _))
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hτ_nhdsGT : Tendsto τ atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hτ_zero, Eventually.of_forall hτ_pos⟩
    have hres_n : ∀ n, uτ (τ n) ∈ resolvent φ p (τ n) u := fun n =>
      hres_Ioo ⟨(hτ_mem n).1, (hτ_mem n).2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hdom_n : ∀ n, uτ (τ n) ∈ dom φ := fun n => mem_dom_of_mem_resolvent hnb hD (hres_n n)
    -- Real-valued convergence `((φ u).toReal - (φ_{τ_n} u).toReal) / τ n → M^q / q`
    set Q : ℕ → ℝ := fun n => ((φ u).toReal - (φ (uτ (τ n))).toReal -
      dist u (uτ (τ n)) ^ p / (p * (τ n) ^ (p - 1))) / τ n
    set R : ℕ → ℝ := fun n => dist (uτ (τ n)) u / τ n
    have hR0 : ∀ n, 0 ≤ R n := fun n => div_nonneg dist_nonneg (hτ_pos n).le
    have hQ_eq : ∀ n, (φ u - moreauYosidaP φ p (τ n) u).toENNReal / ENNReal.ofReal (τ n) =
        ENNReal.ofReal (Q n) := fun n => by
      have hmy := (mmFunctionalP_eq_moreauYosidaP (hres_n n)).symm
      rw [hmy, mmFunctionalP]
      have hu_eq : φ u = ((φ u).toReal : EReal) := (EReal.coe_toReal hu.ne (hnb u)).symm
      have hn_eq : φ (uτ (τ n)) = ((φ (uτ (τ n))).toReal : EReal) :=
        (EReal.coe_toReal (hdom_n n).ne (hnb _)).symm
      rw [hu_eq, hn_eq, ← EReal.coe_add, ← EReal.coe_sub, toENNReal_coe_real,
        ← ENNReal.ofReal_div_of_pos (hτ_pos n)]
      congr 1; dsimp only [Q]; ring
    have hQ_nn : ∀ n, 0 ≤ Q n := fun n => by
      have h1 := toReal_add_le_of_mem_resolvent hnb (hτ_pos n) (hres_n n) (hdom_n n) hu
      rw [dist_self, Real.zero_rpow hp0.ne', mul_zero, add_zero] at h1
      have h2 : dist u (uτ (τ n)) ^ p / (p * (τ n) ^ (p - 1)) =
          (τ n) ^ (1 - p) / p * dist u (uτ (τ n)) ^ p := by
        rw [div_eq_mul_one_div, one_div_mul_rpow_sub_one (hτ_pos n)]; ring
      exact div_nonneg (by linarith) (hτ_pos n).le
    have hQ_tend : Tendsto Q atTop (𝓝 (M ^ q / q)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hup_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
          (φ u - moreauYosidaP φ p r u).toENNReal / ENNReal.ofReal r <
            ENNReal.ofReal (M ^ q / q + ε) := by
        refine Filter.eventually_lt_of_limsup_lt ?_
        rw [← hlim_eq, htarget_div]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      filter_upwards [hτ_nhdsGT.eventually hup_ev, eventually_ge_atTop N] with n hup hn
      rw [hQ_eq n] at hup
      have hlt1 : Q n < M ^ q / q + ε :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hup
      have hge1 := hτ_ge n
      rw [hQ_eq n] at hge1
      have hge2 : M ^ q / q - 1 / ((n : ℝ) + 1) ≤ Q n := by
        rcases le_or_gt (M ^ q / q - 1 / ((n : ℝ) + 1)) 0 with h0 | hpos
        · exact h0.trans (hQ_nn n)
        · exact (ENNReal.ofReal_le_ofReal_iff (hQ_nn n)).1 hge1
      have h1n : 1 / ((n : ℝ) + 1) < ε := by
        have hNle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hpos]
        have h2 : 1 < N * ε := (div_lt_iff₀ hε).1 hN
        nlinarith
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    -- For every `ε > 0`, eventually `((φ u).toReal - (φ (uτ (τ n))).toReal) / τ n ≤ (M + ε) * R n`
    have hdrop_ub : ∀ ε > 0, ∀ᶠ n in atTop,
        ((φ u).toReal - (φ (uτ (τ n))).toReal) / τ n ≤ (M + ε) * R n := by
      intro ε hε
      have hslope_ev : ∀ᶠ w in 𝓝[≠] u, slopeQuotient φ u w < ((M + ε : ℝ) : EReal) := by
        have hlt : Filter.limsup (slopeQuotient φ u) (𝓝[≠] u) < ((M + ε : ℝ) : EReal) := by
          have h1 : Filter.limsup (slopeQuotient φ u) (𝓝[≠] u) ≤ metricSlope φ u := by
            rw [metricSlope, ite_eq_left hu]; exact le_max_right _ _
          have hnb_ms : metricSlope φ u ≠ ⊥ :=
            ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (metricSlope_nonneg φ u))
          exact h1.trans_lt (by rw [← EReal.coe_toReal hntop hnb_ms, EReal.coe_lt_coe_iff]; linarith)
        exact Filter.eventually_lt_of_limsup_lt hlt
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope_ev
      obtain ⟨δ, hδ0, hδ⟩ := hslope_ev
      filter_upwards [(hdist_zero.comp hτ_nhdsGT).eventually (gt_mem_nhds hδ0)] with n hdn
      have hdrop : (φ u).toReal - (φ (uτ (τ n))).toReal ≤ (M + ε) * dist (uτ (τ n)) u := by
        by_cases heq : uτ (τ n) = u
        · rw [heq, sub_self, dist_self, mul_zero]
        · have hsq := hδ hdn heq
          have hd_pos : 0 < dist u (uτ (τ n)) := dist_pos.2 (Ne.symm heq)
          rw [slopeQuotient, ite_eq_right hd_pos.ne'] at hsq
          have hu_eq : φ u = ((φ u).toReal : EReal) := (EReal.coe_toReal hu.ne (hnb u)).symm
          have hn_eq : φ (uτ (τ n)) = ((φ (uτ (τ n))).toReal : EReal) :=
            (EReal.coe_toReal (hdom_n n).ne (hnb _)).symm
          rw [hu_eq, hn_eq, ← EReal.coe_sub] at hsq
          rcases le_total ((φ u).toReal - (φ (uτ (τ n))).toReal) 0 with h | h
          · exact h.trans (mul_nonneg (by linarith) dist_nonneg)
          · rw [max_eq_left (EReal.coe_nonneg.2 h), ← EReal.coe_div, EReal.coe_lt_coe_iff,
              div_lt_iff₀ hd_pos] at hsq
            rw [dist_comm]
            exact hsq.le
      dsimp only [R]; rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hdrop (hτ_pos n).le
    -- Rewrite `Q n = ((φ u).toReal - (φ (uτ (τ n))).toReal) / τ n - R n ^ p / p`
    have hQ_split : ∀ n, Q n = ((φ u).toReal - (φ (uτ (τ n))).toReal) / τ n - R n ^ p / p := fun n => by
      dsimp only [Q, R]
      rw [sub_div, dist_comm u (uτ (τ n)), Real.div_rpow dist_nonneg (hτ_pos n).le]
      have hτp : (τ n) ^ (p - 1) * τ n = (τ n) ^ p := by
        rw [← Real.rpow_add_one (hτ_pos n).ne', sub_add_cancel]
      congr 1
      rw [div_div, div_div, mul_assoc, hτp, mul_comm p]
    -- `R n` is eventually bounded
    have hR_bdd : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, R n ≤ K := by
      set K : ℝ := (2 * p * (M + 1)) ^ (1 / (p - 1)) + 1
      have hp1 : 0 < p - 1 := sub_pos.2 hp
      refine ⟨K, by positivity, ?_⟩
      filter_upwards [hdrop_ub 1 zero_lt_one] with n hn
      have h1 : R n ^ p / p ≤ (M + 1) * R n := by linarith [hQ_nn n, hQ_split n]
      by_contra hgt; push Not at hgt
      have hRpos : 0 < R n := lt_of_lt_of_le (by positivity) hgt.le
      have hpow : R n ^ p = R n ^ (p - 1) * R n := by
        rw [← Real.rpow_add_one hRpos.ne', sub_add_cancel]
      rw [hpow] at h1
      have h2 : R n ^ (p - 1) ≤ p * (M + 1) := by
        have h3 := (div_le_iff₀ hp0).1 h1
        nlinarith
      have h3 : (2 * p * (M + 1)) ^ (1 / (p - 1)) < R n := by dsimp only [K] at hgt; linarith
      have h4 := Real.rpow_lt_rpow (by positivity) h3 hp1
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1.ne', Real.rpow_one] at h4
      nlinarith
    obtain ⟨K, hK0, hR_le_K⟩ := hR_bdd
    -- Young defect `M^q / q + R n ^ p / p - M * R n → 0`, forcing `R n → M^(q - 1)`
    have hdefect : Tendsto (fun n => M ^ q / q + R n ^ p / p - M * R n) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hnn : ∀ n, 0 ≤ M ^ q / q + R n ^ p / p - M * R n := fun n => by
        have hY := Real.young_inequality M (R n) hpq.symm
        rw [abs_of_nonneg hM0, abs_of_nonneg (hR0 n)] at hY
        linarith
      set η : ℝ := ε / (2 * (K + 1))
      filter_upwards [hQ_tend.eventually (Metric.ball_mem_nhds (M ^ q / q) (half_pos hε)),
        hdrop_ub η (div_pos hε (by linarith)), hR_le_K] with n hQn hdn hRnK
      rw [Real.dist_eq] at hQn
      have hQ_ge : M ^ q / q - ε / 2 < Q n := by linarith [(abs_lt.1 hQn).1]
      have hηK : η * R n ≤ ε / 2 := by
        have h1 : η * R n ≤ η * (K + 1) := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le (by linarith))
        have h2 : η * (K + 1) = ε / 2 := by dsimp only [η]; field_simp [show (K + 1 : ℝ) ≠ 0 by linarith]
        linarith
      have hle : M ^ q / q + R n ^ p / p - M * R n < ε := by
        linarith [hQ_split n]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn n)]
      exact hle
    set rStar : ℝ := M ^ (q - 1)
    have hR_tend : Tendsto R atTop (𝓝 rStar) := by
      -- Prove by contradiction + Bolzano–Weierstrass on `[0, K]`
      by_contra hnot
      rw [Metric.tendsto_nhds] at hnot
      push Not at hnot
      obtain ⟨ε, hε, hfreq⟩ := hnot
      -- Extract a subsequence `ψ` with `R (ψ k) ∈ [0, K]` and `ε ≤ |R (ψ k) - rStar|`
      have hfreq2 : ∃ᶠ n in atTop, R n ∈ Icc (0 : ℝ) K ∧ ε ≤ |R n - rStar| :=
        (hfreq.and_eventually hR_le_K).mono fun n ⟨h1, h2⟩ =>
          ⟨⟨hR0 n, h2⟩, by rwa [Real.dist_eq] at h1⟩
      obtain ⟨ψ, hψ_mono, hψ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq2
      obtain ⟨r₀, hr₀_mem, φs, hφs_mono, hr₀_lim⟩ :=
        isCompact_Icc.tendsto_subseq (fun k => (hψ_prop k).1)
      have hdef_lim : Tendsto (fun k => M ^ q / q + R (ψ (φs k)) ^ p / p - M * R (ψ (φs k))) atTop
          (𝓝 (M ^ q / q + r₀ ^ p / p - M * r₀)) := by
        have hcont : ContinuousAt (fun x : ℝ => M ^ q / q + x ^ p / p - M * x) r₀ :=
          (continuousAt_const.add ((Real.continuousAt_rpow_const r₀ p (Or.inr hp0.le)).div_const p)).sub
            (continuousAt_const.mul continuousAt_id)
        exact hcont.tendsto.comp hr₀_lim
      have hdef_zero : M ^ q / q + r₀ ^ p / p - M * r₀ = 0 :=
        tendsto_nhds_unique hdef_lim (hdefect.comp (hψ_mono.comp hφs_mono).tendsto_atTop)
      have hr₀_eq : r₀ = rStar := by
        have hY_eq : ENNReal.ofReal M * ENNReal.ofReal r₀ =
            ENNReal.ofReal M ^ q / ENNReal.ofReal q + ENNReal.ofReal r₀ ^ p / ENNReal.ofReal p := by
          rw [← ENNReal.ofReal_mul hM0, ENNReal.ofReal_rpow_of_nonneg hM0 hq0.le,
            ENNReal.ofReal_rpow_of_nonneg hr₀_mem.1 hp0.le,
            ← ENNReal.ofReal_div_of_pos hq0, ← ENNReal.ofReal_div_of_pos hp0,
            ← ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg hM0 _) hq0.le)
              (div_nonneg (Real.rpow_nonneg hr₀_mem.1 _) hp0.le)]
          congr 1; linarith
        have hpow_eq : ENNReal.ofReal M ^ q = ENNReal.ofReal r₀ ^ p := by
          rcases (ENNReal.young_inequality_eq_iff _ _ hpq.symm).1 hY_eq with h | h | h
          · exact absurd h.1 ENNReal.ofReal_ne_top
          · exact absurd h.2 ENNReal.ofReal_ne_top
          · exact h
        rw [ENNReal.ofReal_rpow_of_nonneg hM0 hq0.le, ENNReal.ofReal_rpow_of_nonneg hr₀_mem.1 hp0.le,
          ENNReal.ofReal_eq_ofReal_iff (Real.rpow_nonneg hM0 _) (Real.rpow_nonneg hr₀_mem.1 _)] at hpow_eq
        have hqp : (q - 1) * p = q := by
          have hinv := hpq.inv_add_inv_eq_one
          field_simp [hp0.ne', hq0.ne'] at hinv ⊢; linarith
        have hpow_eq' : r₀ ^ p = rStar ^ p := by
          dsimp only [rStar]; rw [← Real.rpow_mul hM0, hqp, hpow_eq]
        exact (Real.rpow_left_inj hr₀_mem.1 (Real.rpow_nonneg hM0 _) hp0.ne').1 hpow_eq'
      have hge_ε : ε ≤ |r₀ - rStar| :=
        ge_of_tendsto ((continuous_abs.comp (continuous_id.sub continuous_const)).tendsto r₀ |>.comp hr₀_lim)
          (Eventually.of_forall fun k => (hψ_prop (φs k)).2)
      rw [hr₀_eq, sub_self, abs_zero] at hge_ε
      linarith
    -- Deduce all three conclusions from `R n → M^(q - 1)` and `Q n → M^q / q`!
    have hqp : (q - 1) * p = q := by
      have hinv := hpq.inv_add_inv_eq_one
      field_simp [hp0.ne', hq0.ne'] at hinv ⊢; linarith
    have hRp_tend : Tendsto (fun n => R n ^ p) atTop (𝓝 (M ^ q)) := by
      have hcont : ContinuousAt (fun x : ℝ => x ^ p) rStar :=
        Real.continuousAt_rpow_const rStar p (Or.inr hp0.le)
      have h1 := hcont.tendsto.comp hR_tend
      have hrp : rStar ^ p = M ^ q := by dsimp only [rStar]; rw [← Real.rpow_mul hM0, hqp]
      rwa [hrp] at h1
    have hdist_tend : Tendsto (fun n => ENNReal.ofReal ((dist (uτ (τ n)) u / τ n) ^ p)) atTop
        (𝓝 ((metricSlope φ u).toENNReal ^ q)) := by
      rw [htarget]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hRp_tend
    have henergy_tend : Tendsto (fun n => (φ u - φ (uτ (τ n))).toENNReal / ENNReal.ofReal (τ n)) atTop
        (𝓝 ((metricSlope φ u).toENNReal ^ q)) := by
      rw [htarget]
      have hsum : Tendsto (fun n => Q n + R n ^ p / p) atTop (𝓝 (M ^ q / q + M ^ q / p)) :=
        hQ_tend.add (hRp_tend.div_const p)
      have hsum_eq : M ^ q / q + M ^ q / p = M ^ q := by
        have hinv := hpq.inv_add_inv_eq_one
        calc M ^ q / q + M ^ q / p = M ^ q * (p⁻¹ + q⁻¹) := by ring
          _ = M ^ q := by rw [hinv, mul_one]
      rw [hsum_eq] at hsum
      refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsum).congr fun n => ?_
      have hsub_eq : φ u - φ (uτ (τ n)) = (((φ u).toReal - (φ (uτ (τ n))).toReal : ℝ) : EReal) := by
        conv_lhs => rw [← EReal.coe_toReal hu.ne (hnb u), ← EReal.coe_toReal (hdom_n n).ne (hnb _)]
        rw [EReal.coe_sub]
      rw [hsub_eq, toENNReal_coe_real, ← ENNReal.ofReal_div_of_pos (hτ_pos n)]
      dsimp only [Function.comp_apply]
      congr 1
      linarith [hQ_split n]
    have hliminf_le : Filter.liminf (fun r : ℝ => (metricSlope φ (uτ r)).toENNReal ^ q) (𝓝[>] (0 : ℝ)) ≤
        (metricSlope φ u).toENNReal ^ q := by
      have h1 : Filter.liminf (fun r : ℝ => (metricSlope φ (uτ r)).toENNReal ^ q) (𝓝[>] (0 : ℝ)) ≤
          Filter.liminf (fun n => (metricSlope φ (uτ (τ n))).toENNReal ^ q) atTop := by
        refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
        refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
        exact hτ_nhdsGT.eventually ((Filter.eventually_lt_of_lt_liminf hc).mono fun _ h => h.le)
      refine h1.trans ?_
      have h2 : ∀ n, (metricSlope φ (uτ (τ n))).toENNReal ^ q ≤ ENNReal.ofReal ((dist (uτ (τ n)) u / τ n) ^ p) := by
        intro n
        have hms_n := metricSlope_le_of_mem_resolvent hnb hD hp (hτ_pos n) (hres_n n)
        have hle1 : (metricSlope φ (uτ (τ n))).toENNReal ≤ ENNReal.ofReal ((dist (uτ (τ n)) u / τ n) ^ (p - 1)) := by
          have h := EReal.toENNReal_le_toENNReal hms_n
          rwa [toENNReal_coe_real] at h
        have hpow_q := ENNReal.rpow_le_rpow hle1 hq0.le
        refine hpow_q.trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (div_nonneg dist_nonneg (hτ_pos n).le) _) hq0.le,
          ← Real.rpow_mul (div_nonneg dist_nonneg (hτ_pos n).le)]
        congr 2
        have hinv := hpq.inv_add_inv_eq_one
        field_simp [hp0.ne', hq0.ne'] at hinv ⊢; linarith
      calc Filter.liminf (fun n => (metricSlope φ (uτ (τ n))).toENNReal ^ q) atTop
          ≤ Filter.liminf (fun n => ENNReal.ofReal ((dist (uτ (τ n)) u / τ n) ^ p)) atTop :=
            Filter.liminf_le_liminf (Eventually.of_forall h2) (by isBoundedDefault) (by isBoundedDefault)
        _ = (metricSlope φ u).toENNReal ^ q := hdist_tend.liminf_eq
    exact ⟨τ, hτ_pos, hτ_zero, hdist_tend, henergy_tend, hliminf_le⟩

end Lemma315

/-! ### `AGS-3.1.6`: Theorem 3.1.6 (Slope estimates for convex functionals) & Remark 3.1.7 -/

section Theorem316

/-- **AGS Theorem 3.1.6 (i), first & second inequalities ((3.1.20)):**
under Assumption 2.4.5, if `u ∈ dom φ`, `τ > 0`, `1 + λ τ > 0`, and `uτ ∈ J_τ[u]`, then
`(1 + λ τ) |∂φ|(uτ)² ≤ (1 + λ τ) (d(uτ, u) / τ)² ≤ 2 (φ(u) - φ_τ(u)) / τ`. -/
theorem slope_le_dist_le_moreauYosida_of_convex {φ : X → EReal} (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) {u uτ : X} (hu : u ∈ dom φ)
    {τ : ℝ} (hτ : 0 < τ) (hτadm : 0 < 1 + lam * τ)
    (hres : uτ ∈ resolvent φ 2 τ u) :
    uτ ∈ dom φ ∧
      (1 + lam * τ) * (metricSlope φ uτ).toReal ^ 2 ≤ (1 + lam * τ) * (dist uτ u / τ) ^ 2 ∧
      (1 + lam * τ) * (dist uτ u / τ) ^ 2 ≤
        2 * ((φ u).toReal - (moreauYosidaP φ 2 τ u).toReal) / τ ∧
      (1 + lam * τ / 2) * (dist uτ u ^ 2 / τ) ≤ (φ u).toReal - (φ uτ).toReal := by
  have hD : (dom φ).Nonempty := ⟨u, hu⟩
  have huτ_dom : uτ ∈ dom φ := mem_dom_of_mem_resolvent hnb hD hres
  -- First inequality: from Lemma 3.1.3 (`p = 2`)
  have hslope_le : (metricSlope φ uτ).toReal ≤ dist uτ u / τ := by
    have h1 := metricSlope_le_of_mem_resolvent hnb hD (by norm_num : (1 : ℝ) < 2) hτ hres
    norm_num at h1
    have hfin : metricSlope φ uτ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) h1
    have hnb_ms : metricSlope φ uτ ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (metricSlope_nonneg φ uτ))
    rw [← EReal.coe_toReal hfin hnb_ms, EReal.coe_le_coe_iff] at h1
    exact h1
  have hineq1 : (1 + lam * τ) * (metricSlope φ uτ).toReal ^ 2 ≤ (1 + lam * τ) * (dist uτ u / τ) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ hτadm.le
    exact pow_le_pow_left₀ (EReal.toReal_nonneg (metricSlope_nonneg φ uτ)) hslope_le 2
  -- Core estimate: `(1/τ + λ/2) d²(u, uτ) + φ(uτ) - φ(u) ≤ 0` via (2.4.7b)
  obtain ⟨γ, hγ0, hγ1, hΦ⟩ := hconv u hu uτ huτ_dom
  have hcore : (1 + lam * τ / 2) * (dist uτ u ^ 2 / τ) ≤ (φ u).toReal - (φ uτ).toReal := by
    have hstep : ∀ t ∈ Ico (0 : ℝ) 1,
        ((1 + t + lam * τ * t) / (2 * τ)) * dist uτ u ^ 2 ≤ (φ u).toReal - (φ uτ).toReal := by
      intro t ht
      have h247b := (endpointInequality_mmFunctional_iff hnb hu huτ_dom hγ0 hγ1 hτ).1
        (hΦ τ hτ hτadm) t ⟨ht.1, ht.2.le⟩
      have hmin : mmFunctional φ τ u uτ ≤ mmFunctional φ τ u (γ t) := by
        simpa [mmFunctionalP_two] using hres (γ t)
      have hcomb := hmin.trans h247b
      unfold mmFunctional at hcomb
      rw [← EReal.coe_toReal huτ_dom.ne (hnb uτ), ← EReal.coe_add, EReal.coe_le_coe_iff,
        EReal.toReal_coe] at hcomb
      have h1mt : 0 < 1 - t := sub_pos.2 ht.2
      rw [dist_comm uτ u]
      have hmul : (1 - t) * (((1 + t + lam * τ * t) / (2 * τ)) * dist u uτ ^ 2) ≤
          (1 - t) * ((φ u).toReal - (φ uτ).toReal) := by
        have halg : (1 - t) * ((1 + t + lam * τ * t) / (2 * τ)) =
            1 / (2 * τ) - t / (2 * τ) * (t - lam * τ * (1 - t)) := by
          field_simp [hτ.ne']; ring
        have : (1 - t) * (((1 + t + lam * τ * t) / (2 * τ)) * dist u uτ ^ 2) =
            dist u uτ ^ 2 / (2 * τ) - t / (2 * τ) * (t - lam * τ * (1 - t)) * dist u uτ ^ 2 := by
          rw [← mul_assoc, halg]; ring
        linarith
      exact le_of_mul_le_mul_left hmul h1mt
    have hT : Tendsto (fun t : ℝ => ((1 + t + lam * τ * t) / (2 * τ)) * dist uτ u ^ 2)
        (𝓝[<] (1 : ℝ)) (𝓝 (((1 + 1 + lam * τ * 1) / (2 * τ)) * dist uτ u ^ 2)) := by
      have hcont : Continuous (fun t : ℝ => ((1 + t + lam * τ * t) / (2 * τ)) * dist uτ u ^ 2) := by
        fun_prop
      exact (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    have hlim := le_of_tendsto hT (Filter.eventually_of_mem (Ico_mem_nhdsLT zero_lt_one) hstep)
    have halg : ((1 + 1 + lam * τ * 1) / (2 * τ)) * dist uτ u ^ 2 =
        (1 + lam * τ / 2) * (dist uτ u ^ 2 / τ) := by field_simp [hτ.ne']; ring
    rwa [halg] at hlim
  -- Second inequality: `(1 + λ τ) (d(uτ, u) / τ)² ≤ 2 (φ(u) - φ_τ(u)) / τ`
  have hmy_eq : (moreauYosidaP φ 2 τ u).toReal = (φ uτ).toReal + dist uτ u ^ 2 / (2 * τ) := by
    rw [← mmFunctionalP_eq_moreauYosidaP hres, mmFunctionalP_two, mmFunctional,
      toReal_add_coe huτ_dom.ne (hnb uτ), dist_comm]
  have hineq2 : (1 + lam * τ) * (dist uτ u / τ) ^ 2 ≤
      2 * ((φ u).toReal - (moreauYosidaP φ 2 τ u).toReal) / τ := by
    rw [hmy_eq]
    have h1 : (1 + lam * τ) * (dist uτ u / τ) ^ 2 =
        2 * ((1 + lam * τ / 2) * (dist uτ u ^ 2 / τ) - dist uτ u ^ 2 / (2 * τ)) / τ := by
      field_simp [hτ.ne']; ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith) hτ.le
  exact ⟨huτ_dom, hineq1, hineq2, hcore⟩

/-- **AGS Theorem 3.1.6 (i), third inequality ((3.1.20), without assuming `J_τ[u]` nonempty):**
under Assumption 2.4.5, if `u ∈ dom φ`, `τ > 0`, `1 + λ τ > 0`, then
`2 (φ(u) - φ_τ(u)) / τ ≤ |∂φ|²(u) / (1 + λ τ)`. -/
theorem moreauYosida_sub_le_metricSlope_sq_of_convex {φ : X → EReal} (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) {u : X} (hu : u ∈ dom φ)
    {τ : ℝ} (hτ : 0 < τ) (hτadm : 0 < 1 + lam * τ) :
    ENNReal.ofReal 2 * ((φ u - moreauYosidaP φ 2 τ u).toENNReal / ENNReal.ofReal τ) ≤
      (metricSlope φ u).toENNReal ^ 2 / ENNReal.ofReal (1 + lam * τ) := by
  rcases eq_or_ne (metricSlope φ u) ⊤ with htop | hntop
  · rw [htop, EReal.toENNReal_top, ENNReal.top_pow (by norm_num),
      ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact le_top
  set M : ℝ := (metricSlope φ u).toReal
  have hM0 : 0 ≤ M := EReal.toReal_nonneg (metricSlope_nonneg φ u)
  have hms_eq : (metricSlope φ u).toENNReal = ENNReal.ofReal M := EReal.toENNReal_of_ne_top hntop
  -- Pointwise lower bound on `Φ(τ, u; v)` for all `v : X`: `φ(u) - M² τ / (2(1 + λ τ)) ≤ Φ(τ, u; v)`
  have hlow : ∀ v : X,
      (((φ u).toReal - M ^ 2 * τ / (2 * (1 + lam * τ)) : ℝ) : EReal) ≤ mmFunctionalP φ 2 τ u v := by
    intro v
    rw [mmFunctionalP_two, mmFunctional]
    by_cases hv : v ∈ dom φ
    swap
    · have htop : φ v = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hv
      rw [htop, EReal.top_add_coe]; exact le_top
    rw [← EReal.coe_toReal hv.ne (hnb v), ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hdrop : (φ u).toReal - (φ v).toReal ≤ M * dist u v - lam / 2 * dist u v ^ 2 := by
      by_cases huv : v = u
      · rw [huv, sub_self, dist_self, mul_zero, sq, mul_zero, mul_zero, sub_zero]
      · have hle : lamSlopeQuotient φ lam u v ≤ metricSlope φ u := by
          rw [metricSlope_eq_iSup_lamSlopeQuotient hnb hconv hu]; exact le_iSup _ v
        have hnb_ms : metricSlope φ u ≠ ⊥ :=
          ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (metricSlope_nonneg φ u))
        rw [lamSlopeQuotient_eq_of_mem_dom hnb hu hv huv, ← EReal.coe_toReal hntop hnb_ms,
          EReal.coe_le_coe_iff] at hle
        have h1 := (le_max_left _ _).trans hle
        have hd_pos : 0 < dist u v := dist_pos.2 (Ne.symm huv)
        have hmul := mul_le_mul_of_nonneg_right h1 hd_pos.le
        rw [add_mul, div_mul_cancel₀ _ hd_pos.ne'] at hmul
        nlinarith
    -- Completing the square with `a = (1 + lam * τ) / (2 * τ) > 0`
    set a : ℝ := (1 + lam * τ) / (2 * τ)
    have ha0 : 0 < a := div_pos hτadm (by linarith)
    have hsq : 0 ≤ (Real.sqrt a * dist u v - M / (2 * Real.sqrt a)) ^ 2 := sq_nonneg _
    have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
    have hsq' : (Real.sqrt a * dist u v - M / (2 * Real.sqrt a)) ^ 2 =
        a * dist u v ^ 2 - M * dist u v + M ^ 2 / (4 * a) := by
      rw [sub_sq, mul_pow, div_pow, mul_pow, Real.sq_sqrt ha0.le]
      field_simp [hsqrt_pos.ne', ha0.ne']; ring
    have ha1 : a * dist u v ^ 2 = lam / 2 * dist u v ^ 2 + dist u v ^ 2 / (2 * τ) := by
      dsimp only [a]; field_simp [hτ.ne']; ring
    have ha2 : M ^ 2 / (4 * a) = M ^ 2 * τ / (2 * (1 + lam * τ)) := by
      dsimp only [a]; field_simp [hτ.ne', hτadm.ne']; ring
    linarith
  have hmy_ge : (((φ u).toReal - M ^ 2 * τ / (2 * (1 + lam * τ)) : ℝ) : EReal) ≤
      moreauYosidaP φ 2 τ u := le_iInf hlow
  have hdiff_le : φ u - moreauYosidaP φ 2 τ u ≤
      ((M ^ 2 * τ / (2 * (1 + lam * τ)) : ℝ) : EReal) := by
    have hsub := EReal.sub_le_sub (le_refl (φ u)) hmy_ge
    refine hsub.trans ?_
    conv_lhs => rw [← EReal.coe_toReal hu.ne (hnb u)]
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.toReal_coe]
    linarith
  have h1 : (φ u - moreauYosidaP φ 2 τ u).toENNReal ≤ ENNReal.ofReal (M ^ 2 * τ / (2 * (1 + lam * τ))) := by
    have h := EReal.toENNReal_le_toENNReal hdiff_le
    rwa [toENNReal_coe_real] at h
  rw [hms_eq, ← ENNReal.ofReal_pow hM0, ← ENNReal.ofReal_div_of_pos hτadm]
  calc ENNReal.ofReal 2 * ((φ u - moreauYosidaP φ 2 τ u).toENNReal / ENNReal.ofReal τ)
      ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (M ^ 2 * τ / (2 * (1 + lam * τ))) / ENNReal.ofReal τ) :=
        mul_le_mul_right (ENNReal.div_le_div_right h1 _) _
    _ = ENNReal.ofReal (2 * (M ^ 2 * τ / (2 * (1 + lam * τ)) / τ)) := by
        rw [← ENNReal.ofReal_div_of_pos hτ, ← ENNReal.ofReal_mul (by norm_num)]
    _ = ENNReal.ofReal (M ^ 2 / (1 + lam * τ)) := by
        congr 1; field_simp [hτ.ne', hτadm.ne']

/-- **AGS Theorem 3.1.6 (ii), (3.1.21):** for `λ ≥ 0`, `u ∈ dom φ`, `uτ ∈ J_τ[u]`, and finite
infimum `m = inf φ > -∞`,
`φ(uτ) - inf φ ≤ (1 / (1 + λ τ)²) (φ(u) - inf φ)`. -/
theorem sub_iInf_resolvent_le_of_nonneg {φ : X → EReal} (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) (hlam : 0 ≤ lam)
    {u uτ : X} (hu : u ∈ dom φ) {τ : ℝ} (hτ : 0 < τ)
    (hres : uτ ∈ resolvent φ 2 τ u) (hinf_bot : ⊥ < ⨅ v : X, φ v) :
    (φ uτ).toReal - (⨅ v : X, φ v).toReal ≤
      ((φ u).toReal - (⨅ v : X, φ v).toReal) / (1 + lam * τ) ^ 2 := by
  have hτadm : 0 < 1 + lam * τ := by nlinarith
  obtain ⟨huτ_dom, h1, _, hcore⟩ := slope_le_dist_le_moreauYosida_of_convex hnb hconv hu hτ hτadm hres
  have hinf_lt : ⨅ v : X, φ v < ⊤ := (iInf_le φ u).trans_lt hu
  have hinf_eq : ⨅ v : X, φ v = (((⨅ v : X, φ v).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal hinf_lt.ne hinf_bot.ne').symm
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp only [zero_mul, add_zero, one_pow, div_one, zero_div] at hcore ⊢
    have hnn : 0 ≤ dist uτ u ^ 2 / τ := div_nonneg (sq_nonneg _) hτ.le
    linarith
  · -- `lam > 0`: combine `hcore`, `h1`, and Lemma 2.4.13 (2.4.18)
    have hms_lt : metricSlope φ uτ < ⊤ := by
      have hD : (dom φ).Nonempty := ⟨u, hu⟩
      have hle := metricSlope_le_of_mem_resolvent hnb hD (by norm_num : (1 : ℝ) < 2) hτ hres
      exact lt_of_le_of_lt hle (EReal.coe_lt_top _)
    have hPL : (φ uτ).toReal - (⨅ v : X, φ v).toReal ≤ (metricSlope φ uτ).toReal ^ 2 / (2 * lam) := by
      have h2 := sub_iInf_le_metricSlope_sq_div hnb hconv hlam_pos huτ_dom
      have hms_nn : 0 ≤ (metricSlope φ uτ).toReal := EReal.toReal_nonneg (metricSlope_nonneg φ uτ)
      have hms_eq : (metricSlope φ uτ).toENNReal = ENNReal.ofReal (metricSlope φ uτ).toReal :=
        EReal.toENNReal_of_ne_top hms_lt.ne
      rw [← EReal.coe_toReal huτ_dom.ne (hnb uτ), hinf_eq, ← EReal.coe_sub, hms_eq,
        ← ENNReal.ofReal_pow hms_nn, ← ENNReal.ofReal_div_of_pos (by linarith),
        EReal.coe_ennreal_ofReal, max_eq_left (by positivity), EReal.coe_le_coe_iff] at h2
      exact h2
    have hms_le_d : (metricSlope φ uτ).toReal ^ 2 ≤ (dist uτ u / τ) ^ 2 :=
      le_of_mul_le_mul_left h1 hτadm
    have hms_sq : (1 + lam * τ / 2) * τ * (metricSlope φ uτ).toReal ^ 2 ≤ (φ u).toReal - (φ uτ).toReal := by
      have hstep : (1 + lam * τ / 2) * τ * (metricSlope φ uτ).toReal ^ 2 ≤
          (1 + lam * τ / 2) * τ * (dist uτ u / τ) ^ 2 :=
        mul_le_mul_of_nonneg_left hms_le_d (by positivity)
      have halg : (1 + lam * τ / 2) * τ * (dist uτ u / τ) ^ 2 =
          (1 + lam * τ / 2) * (dist uτ u ^ 2 / τ) := by field_simp [hτ.ne']
      linarith
    have h2lam : 2 * lam * ((φ uτ).toReal - (⨅ v : X, φ v).toReal) ≤ (metricSlope φ uτ).toReal ^ 2 := by
      have := (le_div_iff₀ (by linarith : 0 < 2 * lam)).1 hPL; linarith
    have hmul := mul_le_mul_of_nonneg_left h2lam (show 0 ≤ (1 + lam * τ / 2) * τ by positivity)
    rw [le_div_iff₀ (sq_pos_of_pos hτadm)]
    nlinarith

/-- **AGS Theorem 3.1.6 (iii), (3.1.22):** for `λ ≥ 0` and every `u ∈ dom φ`,
`sup_{τ > 0} (φ(u) - φ_τ(u)) / τ = |∂φ|²(u) / 2`. -/
theorem iSup_moreauYosida_eq_metricSlope_sq_div_two {φ : X → EReal} (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) (hlam : 0 ≤ lam) {u : X} (hu : u ∈ dom φ) :
    (⨆ (τ : ℝ) (_ : 0 < τ), (φ u - moreauYosidaP φ 2 τ u).toENNReal / ENNReal.ofReal τ) =
      (metricSlope φ u).toENNReal ^ 2 / ENNReal.ofReal 2 := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun τ hτ => ?_
    have hτadm : 0 < 1 + lam * τ := by nlinarith
    have h1 := moreauYosida_sub_le_metricSlope_sq_of_convex hnb hconv hu hτ hτadm
    have hge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + lam * τ) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
    have h2 : (metricSlope φ u).toENNReal ^ 2 / ENNReal.ofReal (1 + lam * τ) ≤
        (metricSlope φ u).toENNReal ^ 2 := by
      calc (metricSlope φ u).toENNReal ^ 2 / ENNReal.ofReal (1 + lam * τ)
          ≤ (metricSlope φ u).toENNReal ^ 2 / 1 := ENNReal.div_le_div_left hge1 _
        _ = (metricSlope φ u).toENNReal ^ 2 := div_one _
    have h3 := h1.trans h2
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h3
  · have h2conj : (2 : ℝ).conjExponent = 2 := by rw [Real.conjExponent]; norm_num
    have h1 := metricSlope_rpow_div_le_limsup_moreauYosidaP hnb (by norm_num : (1 : ℝ) < 2) hu
    rw [h2conj, ENNReal.rpow_two] at h1
    refine h1.trans ?_
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    exact le_iSup₂_of_le τ hτ le_rfl

/-- **AGS Remark 3.1.7, (3.1.28) (`p`-estimates for `λ = 0`):**
for any `1 < p` with `q = p.conjExponent`, `HasConvexMMFunctional φ 0`, `u ∈ dom φ`, and `τ > 0`:
(a) if `uτ ∈ J_τ[u]`, then `|∂φ|(uτ)^q ≤ (d(uτ, u) / τ)^p ≤ q (φ(u) - φ_τ(u)) / τ`;
(b) unconditionally (without `J_τ[u]` nonempty), `q (φ(u) - φ_τ(u)) / τ ≤ |∂φ|(u)^q`. -/
theorem slope_estimates_p_of_zero {φ : X → EReal} (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctional φ 0) {p : ℝ} (hp : 1 < p) {u : X} (hu : u ∈ dom φ)
    {τ : ℝ} (hτ : 0 < τ) :
    (∀ uτ ∈ resolvent φ p τ u,
      uτ ∈ dom φ ∧
        (metricSlope φ uτ).toReal ^ p.conjExponent ≤ (dist uτ u / τ) ^ p ∧
        (dist uτ u / τ) ^ p ≤ p.conjExponent * ((φ u).toReal - (moreauYosidaP φ p τ u).toReal) / τ) ∧
    ENNReal.ofReal p.conjExponent * ((φ u - moreauYosidaP φ p τ u).toENNReal / ENNReal.ofReal τ) ≤
      (metricSlope φ u).toENNReal ^ p.conjExponent := by
  set q : ℝ := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hD : (dom φ).Nonempty := ⟨u, hu⟩
  have hpm1q : (p - 1) * q = p := by
    have hinv := hpq.inv_add_inv_eq_one
    field_simp [hp0.ne', hq0.ne'] at hinv ⊢; linarith
  constructor
  · intro uτ hres
    have huτ_dom := mem_dom_of_mem_resolvent hnb hD hres
    -- First inequality: from Lemma 3.1.3
    have h1 : (metricSlope φ uτ).toReal ^ q ≤ (dist uτ u / τ) ^ p := by
      have hms := metricSlope_le_of_mem_resolvent hnb hD hp hτ hres
      have hfin : metricSlope φ uτ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hms
      have hnb_ms : metricSlope φ uτ ≠ ⊥ :=
        ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (metricSlope_nonneg φ uτ))
      rw [← EReal.coe_toReal hfin hnb_ms, EReal.coe_le_coe_iff] at hms
      calc (metricSlope φ uτ).toReal ^ q
          ≤ ((dist uτ u / τ) ^ (p - 1)) ^ q :=
            Real.rpow_le_rpow (EReal.toReal_nonneg (metricSlope_nonneg φ uτ)) hms hq0.le
        _ = (dist uτ u / τ) ^ p := by
            rw [← Real.rpow_mul (div_nonneg dist_nonneg hτ.le), hpm1q]
    -- Second inequality: convex combination along `γ` and `t ↑ 1`
    obtain ⟨γ, hγ0, hγ1, hd, h0conv⟩ := (hasConvexMMFunctional_zero_iff hnb).1 hconv u hu uτ huτ_dom
    have hcore : dist uτ u ^ p / τ ^ (p - 1) ≤ (φ u).toReal - (φ uτ).toReal := by
      have hstep : ∀ t ∈ Ico (0 : ℝ) 1,
          ((1 - t ^ p) / (1 - t)) * (dist uτ u ^ p / (p * τ ^ (p - 1))) ≤
            (φ u).toReal - (φ uτ).toReal := by
        intro t ht
        have h1mt : 0 < 1 - t := sub_pos.2 ht.2
        have hmin := hres (γ t)
        have hφt := h0conv (hγ0.symm ▸ hu) (hγ1.symm ▸ huτ_dom) t ⟨ht.1, ht.2.le⟩
        rw [hγ0, hγ1] at hφt
        have hdt : dist u (γ t) ^ p ≤ t ^ p * dist u uτ ^ p := by
          rw [← Real.mul_rpow ht.1 dist_nonneg]
          exact Real.rpow_le_rpow dist_nonneg (hd t ⟨ht.1, ht.2.le⟩) hp0.le
        have hcomb : mmFunctionalP φ p τ u uτ ≤
            (((1 - t) * (φ u).toReal + t * (φ uτ).toReal +
              t ^ p * dist u uτ ^ p / (p * τ ^ (p - 1)) : ℝ) : EReal) := by
          refine hmin.trans ?_
          unfold mmFunctionalP
          have hadd := add_le_add hφt (EReal.coe_le_coe_iff.2
            (div_le_div_of_nonneg_right hdt (mul_pos hp0 (Real.rpow_pos_of_pos hτ (p - 1))).le))
          refine hadd.trans_eq ?_
          rw [← EReal.coe_add]
          congr 1; ring
        unfold mmFunctionalP at hcomb
        rw [← EReal.coe_toReal huτ_dom.ne (hnb uτ), ← EReal.coe_add, EReal.coe_le_coe_iff,
          EReal.toReal_coe] at hcomb
        rw [dist_comm uτ u]
        have hmul : (1 - t) * (((1 - t ^ p) / (1 - t)) * (dist u uτ ^ p / (p * τ ^ (p - 1)))) ≤
            (1 - t) * ((φ u).toReal - (φ uτ).toReal) := by
          rw [← mul_assoc, mul_div_cancel₀ _ h1mt.ne']
          have halg : t ^ p * dist u uτ ^ p / (p * τ ^ (p - 1)) =
              t ^ p * (dist u uτ ^ p / (p * τ ^ (p - 1))) := by ring
          rw [halg] at hcomb
          linarith
        exact le_of_mul_le_mul_left hmul h1mt
      have hderiv_p : Tendsto (fun t : ℝ => (1 - t ^ p) / (1 - t)) (𝓝[<] (1 : ℝ)) (𝓝 p) := by
        have hd1 : HasDerivAt (fun t : ℝ => t ^ p) p 1 := by
          simpa using Real.hasDerivAt_rpow_const (p := p) (x := (1 : ℝ)) (Or.inl one_ne_zero)
        have hsl := (hasDerivAt_iff_tendsto_slope.1 hd1).mono_left
          (nhdsWithin_mono (1 : ℝ) fun t ht => ne_of_lt ht)
        refine hsl.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
        rw [slope_def_field, Real.one_rpow]
        have hne : t - 1 ≠ 0 := sub_ne_zero.2 (ne_of_lt ht)
        field_simp [hne, sub_ne_zero.2 (ne_of_gt ht)]; ring
      have hlim := le_of_tendsto (hderiv_p.mul_const (dist uτ u ^ p / (p * τ ^ (p - 1))))
        (Filter.eventually_of_mem (Ico_mem_nhdsLT zero_lt_one) hstep)
      have halg : p * (dist uτ u ^ p / (p * τ ^ (p - 1))) = dist uτ u ^ p / τ ^ (p - 1) := by
        field_simp [hp0.ne', (Real.rpow_pos_of_pos hτ (p - 1)).ne']
      rwa [halg] at hlim
    have hmy_eq : (moreauYosidaP φ p τ u).toReal =
        (φ uτ).toReal + dist uτ u ^ p / (p * τ ^ (p - 1)) := by
      rw [← mmFunctionalP_eq_moreauYosidaP hres, mmFunctionalP,
        toReal_add_coe huτ_dom.ne (hnb uτ), dist_comm]
    have h2 : (dist uτ u / τ) ^ p ≤ q * ((φ u).toReal - (moreauYosidaP φ p τ u).toReal) / τ := by
      rw [hmy_eq]
      have h1_inv : 1 - 1 / p = 1 / q := by
        have hinv := hpq.inv_add_inv_eq_one; rw [one_div, one_div]; linarith
      have hpow : (dist uτ u / τ) ^ p =
          q * (dist uτ u ^ p / τ ^ (p - 1) - dist uτ u ^ p / (p * τ ^ (p - 1))) / τ := by
        have hfactor : dist uτ u ^ p / τ ^ (p - 1) - dist uτ u ^ p / (p * τ ^ (p - 1)) =
            (1 - 1 / p) * (dist uτ u ^ p / τ ^ (p - 1)) := by ring
        rw [hfactor, h1_inv, Real.div_rpow dist_nonneg hτ.le]
        have hτp : τ ^ (p - 1) * τ = τ ^ p := by
          rw [← Real.rpow_add_one hτ.ne', sub_add_cancel]
        calc dist uτ u ^ p / τ ^ p
            = dist uτ u ^ p / (τ ^ (p - 1) * τ) := by rw [hτp]
          _ = q * (1 / q * (dist uτ u ^ p / τ ^ (p - 1))) / τ := by
              field_simp [hq0.ne', hτ.ne', (Real.rpow_pos_of_pos hτ (p - 1)).ne']
      rw [hpow]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hq0.le) hτ.le
    exact ⟨huτ_dom, h1, h2⟩
  · -- Part (b): `q (φ(u) - φ_τ(u)) / τ ≤ |∂φ|(u)^q`
    rcases eq_or_ne (metricSlope φ u) ⊤ with htop | hntop
    · rw [htop, EReal.toENNReal_top, ENNReal.top_rpow_of_pos hq0]; exact le_top
    set M : ℝ := (metricSlope φ u).toReal
    have hM0 : 0 ≤ M := EReal.toReal_nonneg (metricSlope_nonneg φ u)
    have hms_eq : (metricSlope φ u).toENNReal = ENNReal.ofReal M := EReal.toENNReal_of_ne_top hntop
    have hgs_eq : globalSlope φ u = metricSlope φ u :=
      (metricSlope_eq_globalSlope_of_hasConvexMMFunctional_nonneg hnb hconv le_rfl u).symm
    have hlow : ∀ v : X, (((φ u).toReal - M ^ q * τ / q : ℝ) : EReal) ≤ mmFunctionalP φ p τ u v := by
      intro v
      unfold mmFunctionalP
      by_cases hv : v ∈ dom φ
      swap
      · have htop : φ v = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hv
        rw [htop, EReal.top_add_coe]; exact le_top
      rw [← EReal.coe_toReal hv.ne (hnb v), ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hdrop : (φ u).toReal - (φ v).toReal ≤ M * dist u v := by
        have h1 := toReal_sub_le_globalSlope_mul_dist hnb (hgs_eq ▸ lt_top_iff_ne_top.2 hntop) hv
        rwa [hgs_eq] at h1
      have hY := Real.young_inequality M (dist u v / τ) hpq.symm
      rw [abs_of_nonneg hM0, abs_of_nonneg (div_nonneg dist_nonneg hτ.le)] at hY
      have hpow : (dist u v / τ) ^ p / p * τ = dist u v ^ p / (p * τ ^ (p - 1)) := by
        rw [Real.div_rpow dist_nonneg hτ.le]
        have hτp : τ ^ p = τ ^ (p - 1) * τ := by
          rw [← Real.rpow_add_one hτ.ne', sub_add_cancel]
        rw [hτp]
        field_simp [hp0.ne', hτ.ne', (Real.rpow_pos_of_pos hτ (p - 1)).ne']
      have hmul := mul_le_mul_of_nonneg_right hY hτ.le
      rw [add_mul, hpow, mul_div_assoc', div_mul_cancel₀ _ hτ.ne', div_mul_eq_mul_div] at hmul
      linarith
    have hmy_ge : (((φ u).toReal - M ^ q * τ / q : ℝ) : EReal) ≤ moreauYosidaP φ p τ u := le_iInf hlow
    have hdiff_le : φ u - moreauYosidaP φ p τ u ≤ ((M ^ q * τ / q : ℝ) : EReal) := by
      have hsub := EReal.sub_le_sub (le_refl (φ u)) hmy_ge
      refine hsub.trans ?_
      conv_lhs => rw [← EReal.coe_toReal hu.ne (hnb u)]
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.toReal_coe]
      linarith
    have h1 : (φ u - moreauYosidaP φ p τ u).toENNReal ≤ ENNReal.ofReal (M ^ q * τ / q) := by
      have h := EReal.toENNReal_le_toENNReal hdiff_le
      rwa [toENNReal_coe_real] at h
    rw [hms_eq, ENNReal.ofReal_rpow_of_nonneg hM0 hq0.le]
    calc ENNReal.ofReal q * ((φ u - moreauYosidaP φ p τ u).toENNReal / ENNReal.ofReal τ)
        ≤ ENNReal.ofReal q * (ENNReal.ofReal (M ^ q * τ / q) / ENNReal.ofReal τ) :=
          mul_le_mul_right (ENNReal.div_le_div_right h1 _) _
      _ = ENNReal.ofReal (q * (M ^ q * τ / q / τ)) := by
          rw [← ENNReal.ofReal_div_of_pos hτ, ← ENNReal.ofReal_mul hq0.le]
      _ = ENNReal.ofReal (M ^ q) := by
          congr 1; field_simp [hq0.ne', hτ.ne']

/-- **AGS Remark 3.1.7, (3.1.29):** for any `1 < p` with `q = p.conjExponent`,
`HasConvexMMFunctional φ 0`, and `u ∈ dom φ`,
`sup_{τ > 0} (φ(u) - φ_τ(u)) / τ = |∂φ|(u)^q / q`. -/
theorem iSup_moreauYosidaP_eq_metricSlope_rpow_div_of_zero {φ : X → EReal} (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctional φ 0) {p : ℝ} (hp : 1 < p) {u : X} (hu : u ∈ dom φ) :
    (⨆ (τ : ℝ) (_ : 0 < τ), (φ u - moreauYosidaP φ p τ u).toENNReal / ENNReal.ofReal τ) =
      (metricSlope φ u).toENNReal ^ p.conjExponent / ENNReal.ofReal p.conjExponent := by
  have hq0 : 0 < p.conjExponent := (Real.HolderConjugate.conjExponent hp).symm.pos
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun τ hτ => ?_
    have h1 := (slope_estimates_p_of_zero hnb hconv hp hu hτ).2
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hq0).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h1
  · refine (metricSlope_rpow_div_le_limsup_moreauYosidaP hnb hp hu).trans ?_
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    exact le_iSup₂_of_le τ hτ le_rfl

end Theorem316

/-! ### `AGS-3.4.1` & `AGS-3.4.2`: Monotone discrete quantities and discrete exponential convergence -/

section Section34

/-- **AGS (3.4.8):** the discrete decay rate `λ_τ := log(1 + λ |τ|) / |τ|`. -/
noncomputable def lamTau (lam : ℝ) (P : Partition) : ℝ :=
  Real.log (1 + lam * P.mesh) / P.mesh

/-- Elementary concavity bound behind AGS (3.4.8) & (3.4.10): for `0 < s ≤ M` and `1 + λ M > 0`,
`log(1 + λ M) / M ≤ log(1 + λ s) / s ≤ λ`, hence `1 / (1 + λ s) ≤ exp(-λ_τ s)`. -/
theorem lamTau_le_log_div_step {lam : ℝ} {P : Partition} (hmesh : 0 < 1 + lam * P.mesh) (n : ℕ) :
    lamTau lam P ≤ Real.log (1 + lam * P.step n) / P.step n ∧
      Real.log (1 + lam * P.step n) / P.step n ≤ lam := by
  have hs0 : 0 < P.step n := P.step_pos n
  have hM0 : 0 < P.mesh := P.mesh_pos
  have hsM : P.step n ≤ P.mesh := P.step_le_mesh n
  have hs_adm : 0 < 1 + lam * P.step n := by
    by_cases hlam : 0 ≤ lam
    · nlinarith
    · nlinarith
  have h2 : Real.log (1 + lam * P.step n) / P.step n ≤ lam := by
    rw [div_le_iff₀ hs0]
    have hlog := Real.log_le_sub_one_of_pos hs_adm
    linarith
  refine ⟨?_, h2⟩
  -- Concavity of `t ↦ log(1 + λ t)` on `[0, M]`: `log(1 + λ s) ≥ (s / M) * log(1 + λ M)`
  unfold lamTau
  rw [div_le_div_iff₀ hM0 hs0]
  have hconc : ConcaveOn ℝ (Ioi (0 : ℝ)) Real.log := strictConcaveOn_log_Ioi.concaveOn
  set θ : ℝ := P.step n / P.mesh
  have hθ0 : 0 ≤ θ := div_nonneg hs0.le hM0.le
  have hθ1 : θ ≤ 1 := (div_le_one hM0).2 hsM
  have hcomb := hconc.2 (show (0 : ℝ) < 1 from zero_lt_one) hmesh (sub_nonneg.2 hθ1) hθ0 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hcomb
  have heq : (1 - θ) * 1 + θ * (1 + lam * P.mesh) = 1 + lam * P.step n := by
    dsimp only [θ]; field_simp [hM0.ne']; ring
  rw [heq] at hcomb
  dsimp only [θ] at hcomb
  have hmul := mul_le_mul_of_nonneg_right hcomb hM0.le
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hM0.ne'] at hmul
  linarith

/- Infimum characterization in (3.4.8), codex. -/
/-- The infimum characterization of the discrete exponential rate in AGS (3.4.8). -/
theorem lamTau_eq_iInf_log_div_step {lam : ℝ} {P : Partition} (hmesh : 0 < 1 + lam * P.mesh) :
    lamTau lam P = ⨅ n, Real.log (1 + lam * P.step n) / P.step n := by
  let f (s : ℝ) := Real.log (1 + lam * s) / s
  have hle (n : ℕ) : lamTau lam P ≤ f (P.step n) := (lamTau_le_log_div_step hmesh n).1
  have hbdd : BddBelow (range fun n ↦ f (P.step n)) := ⟨_, forall_mem_range.mpr hle⟩
  refine le_antisymm (le_ciInf hle) ?_
  have hcont : ContinuousAt f P.mesh := by
    dsimp [f]
    fun_prop (disch := first | exact hmesh.ne' | exact P.mesh_pos.ne')
  have hcl : P.mesh ∈ closure (range P.step) := csSup_mem_closure (range_nonempty _) P.bddAbove_step
  have hs : f '' range P.step ⊆ Ici (⨅ n, f (P.step n)) := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ciInf_le hbdd n
  exact closure_minimal hs isClosed_Ici (hcont.continuousWithinAt.mem_closure_image hcl)

/-- **AGS (3.4.10):** `1 / (1 + λ τ_n) ≤ exp(-λ_τ τ_n)`. -/
theorem inv_one_add_le_exp_neg_lamTau {lam : ℝ} {P : Partition}
    (hmesh : 0 < 1 + lam * P.mesh) (n : ℕ) :
    (1 + lam * P.step n)⁻¹ ≤ Real.exp (-(lamTau lam P * P.step n)) := by
  have hs0 : 0 < P.step n := P.step_pos n
  have hs_adm : 0 < 1 + lam * P.step n := by
    have hsM : P.step n ≤ P.mesh := P.step_le_mesh n
    by_cases hlam : 0 ≤ lam <;> nlinarith
  have h1 := (lamTau_le_log_div_step hmesh n).1
  have h2 : lamTau lam P * P.step n ≤ Real.log (1 + lam * P.step n) := (le_div_iff₀ hs0).1 h1
  rw [Real.exp_neg, ← Real.exp_log hs_adm]
  exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.2 h2)

/-- **AGS Lemma 3.4.1, first part ((3.4.9)):**
under Assumption 2.4.5 with `1 + λ |τ| > 0`, along any 2-discrete solution `U` with `U 0 ∈ dom φ`,
the sequence `n ↦ exp(λ_τ t_n) * |∂φ|(U n)` is nonincreasing. -/
theorem antitone_exp_mul_metricSlope_discrete {φ : X → EReal} (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) {P : Partition}
    (hmesh : 0 < 1 + lam * P.mesh) {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U)
    (hU0 : U 0 ∈ dom φ) :
    Antitone (fun n : ℕ => ENNReal.ofReal (Real.exp (lamTau lam P * P.t n)) *
      (metricSlope φ (U n)).toENNReal) := by
  have hD : (dom φ).Nonempty := ⟨U 0, hU0⟩
  have hU_dom : ∀ n, U n ∈ dom φ := fun n => by
    cases n with
    | zero => exact hU0
    | succ k => exact mem_dom_of_mem_resolvent hnb hD (hU k)
  refine antitone_nat_of_succ_le fun n => ?_
  have hs0 : 0 < P.step n := P.step_pos n
  have hs_adm : 0 < 1 + lam * P.step n := by
    have hsM : P.step n ≤ P.mesh := P.step_le_mesh n
    by_cases hlam : 0 ≤ lam <;> nlinarith
  rcases eq_or_ne (metricSlope φ (U n)) ⊤ with htop | hntop
  · rw [htop, EReal.toENNReal_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne']
    exact le_top
  -- One-step contraction: `(1 + λ τ_n) |∂φ|(U (n + 1)) ≤ |∂φ|(U n)` from Theorem 3.1.6 (i)
  obtain ⟨hdom1, h1, h2, _⟩ :=
    slope_le_dist_le_moreauYosida_of_convex hnb hconv (hU_dom n) hs0 hs_adm (hU n)
  have h3 := moreauYosida_sub_le_metricSlope_sq_of_convex hnb hconv (hU_dom n) hs0 hs_adm
  have hms_n0 : 0 ≤ (metricSlope φ (U n)).toReal := EReal.toReal_nonneg (metricSlope_nonneg φ (U n))
  have hms_s0 : 0 ≤ (metricSlope φ (U (n + 1))).toReal :=
    EReal.toReal_nonneg (metricSlope_nonneg φ (U (n + 1)))
  have hms_s_lt : metricSlope φ (U (n + 1)) < ⊤ :=
    lt_of_le_of_lt (metricSlope_le_of_mem_resolvent hnb hD (by norm_num : (1 : ℝ) < 2) hs0 (hU n))
      (EReal.coe_lt_top _)
  -- Convert `h3` to real numbers
  have hmy_eq : moreauYosidaP φ 2 (P.step n) (U n) =
      mmFunctionalP φ 2 (P.step n) (U n) (U (n + 1)) := (mmFunctionalP_eq_moreauYosidaP (hU n)).symm
  have hmy_fin : moreauYosidaP φ 2 (P.step n) (U n) ≠ ⊤ ∧ moreauYosidaP φ 2 (P.step n) (U n) ≠ ⊥ := by
    rw [hmy_eq, mmFunctionalP_two, mmFunctional, ← EReal.coe_toReal hdom1.ne (hnb _), ← EReal.coe_add]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have h3_R : 2 * ((φ (U n)).toReal - (moreauYosidaP φ 2 (P.step n) (U n)).toReal) / P.step n ≤
      (metricSlope φ (U n)).toReal ^ 2 / (1 + lam * P.step n) := by
    have hsub_eq : φ (U n) - moreauYosidaP φ 2 (P.step n) (U n) =
        (((φ (U n)).toReal - (moreauYosidaP φ 2 (P.step n) (U n)).toReal : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal (hU_dom n).ne (hnb _), ← EReal.coe_toReal hmy_fin.1 hmy_fin.2]
      rw [EReal.coe_sub]
    rw [hsub_eq, toENNReal_coe_real, ← ENNReal.ofReal_div_of_pos hs0,
      ← ENNReal.ofReal_mul (by norm_num), EReal.toENNReal_of_ne_top hntop,
      ← ENNReal.ofReal_pow hms_n0, ← ENNReal.ofReal_div_of_pos hs_adm,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    rwa [← mul_div_assoc] at h3
  have hstep_sq : ((1 + lam * P.step n) * (metricSlope φ (U (n + 1))).toReal) ^ 2 ≤
      (metricSlope φ (U n)).toReal ^ 2 := by
    have hcomb := h1.trans (h2.trans h3_R)
    have hmul := mul_le_mul_of_nonneg_right hcomb hs_adm.le
    rw [div_mul_cancel₀ _ hs_adm.ne'] at hmul
    nlinarith
  have hstep : (metricSlope φ (U (n + 1))).toReal ≤
      (1 + lam * P.step n)⁻¹ * (metricSlope φ (U n)).toReal := by
    have h4 : (1 + lam * P.step n) * (metricSlope φ (U (n + 1))).toReal ≤
        (metricSlope φ (U n)).toReal := by nlinarith
    rw [← div_eq_inv_mul, le_div_iff₀' hs_adm]
    exact h4
  have hexp_step : Real.exp (lamTau lam P * P.t (n + 1)) * (metricSlope φ (U (n + 1))).toReal ≤
      Real.exp (lamTau lam P * P.t n) * (metricSlope φ (U n)).toReal := by
    have hexp_split : Real.exp (lamTau lam P * P.t (n + 1)) =
        Real.exp (lamTau lam P * P.t n) * Real.exp (lamTau lam P * P.step n) := by
      rw [P.t_succ n, mul_add, Real.exp_add]
    have hinv := inv_one_add_le_exp_neg_lamTau hmesh n
    have hprod : Real.exp (lamTau lam P * P.step n) * (1 + lam * P.step n)⁻¹ ≤ 1 := by
      calc Real.exp (lamTau lam P * P.step n) * (1 + lam * P.step n)⁻¹
          ≤ Real.exp (lamTau lam P * P.step n) * Real.exp (-(lamTau lam P * P.step n)) :=
            mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hexp_split, mul_assoc]
    calc Real.exp (lamTau lam P * P.t n) *
          (Real.exp (lamTau lam P * P.step n) * (metricSlope φ (U (n + 1))).toReal)
        ≤ Real.exp (lamTau lam P * P.t n) *
          (Real.exp (lamTau lam P * P.step n) * ((1 + lam * P.step n)⁻¹ * (metricSlope φ (U n)).toReal)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (lamTau lam P * P.t n) *
          ((Real.exp (lamTau lam P * P.step n) * (1 + lam * P.step n)⁻¹) * (metricSlope φ (U n)).toReal) := by
          ring
      _ ≤ Real.exp (lamTau lam P * P.t n) * (1 * (metricSlope φ (U n)).toReal) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod hms_n0) (Real.exp_pos _).le
      _ = Real.exp (lamTau lam P * P.t n) * (metricSlope φ (U n)).toReal := by rw [one_mul]
  rw [EReal.toENNReal_of_ne_top hms_s_lt.ne, EReal.toENNReal_of_ne_top hntop,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal hexp_step

/-- **AGS Lemma 3.4.1, second part ((3.4.9)):**
for `λ ≥ 0` and finite `inf φ > -∞`, along any 2-discrete solution `U` with `U 0 ∈ dom φ`,
the sequence `n ↦ exp(2 λ_τ t_n) (φ(U n) - inf φ)` is nonincreasing. -/
theorem antitone_exp_mul_sub_iInf_discrete {φ : X → EReal} (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) (hlam : 0 ≤ lam) {P : Partition}
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hinf_bot : ⊥ < ⨅ v : X, φ v) :
    Antitone (fun n : ℕ => Real.exp (2 * lamTau lam P * P.t n) *
      ((φ (U n)).toReal - (⨅ v : X, φ v).toReal)) := by
  have hD : (dom φ).Nonempty := ⟨U 0, hU0⟩
  have hU_dom : ∀ n, U n ∈ dom φ := fun n => by
    cases n with
    | zero => exact hU0
    | succ k => exact mem_dom_of_mem_resolvent hnb hD (hU k)
  have hmesh : 0 < 1 + lam * P.mesh := by nlinarith [P.mesh_pos]
  have hinf_lt : ⨅ v : X, φ v < ⊤ := (iInf_le φ (U 0)).trans_lt hU0
  refine antitone_nat_of_succ_le fun n => ?_
  have hs0 : 0 < P.step n := P.step_pos n
  have hstep := sub_iInf_resolvent_le_of_nonneg hnb hconv hlam (hU_dom n) hs0 (hU n) hinf_bot
  have hdiff_nn : 0 ≤ (φ (U n)).toReal - (⨅ v : X, φ v).toReal := by
    have hle : ⨅ v : X, φ v ≤ φ (U n) := iInf_le φ (U n)
    rw [← EReal.coe_toReal hinf_lt.ne hinf_bot.ne', ← EReal.coe_toReal (hU_dom n).ne (hnb _),
      EReal.coe_le_coe_iff] at hle
    linarith
  have hinv := inv_one_add_le_exp_neg_lamTau hmesh n
  have hinv_sq : ((1 + lam * P.step n) ^ 2)⁻¹ ≤ Real.exp (-(2 * lamTau lam P * P.step n)) := by
    have h1 : ((1 + lam * P.step n) ^ 2)⁻¹ = ((1 + lam * P.step n)⁻¹) ^ 2 := by rw [inv_pow]
    have h2 : Real.exp (-(2 * lamTau lam P * P.step n)) =
        (Real.exp (-(lamTau lam P * P.step n))) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [h1, h2]
    have hs_adm : 0 < 1 + lam * P.step n := by nlinarith
    exact pow_le_pow_left₀ (inv_nonneg.2 hs_adm.le) hinv 2
  have hexp_split : Real.exp (2 * lamTau lam P * P.t (n + 1)) =
      Real.exp (2 * lamTau lam P * P.t n) * Real.exp (2 * lamTau lam P * P.step n) := by
    rw [P.t_succ n, mul_add, Real.exp_add]
  have hprod : Real.exp (2 * lamTau lam P * P.step n) * ((1 + lam * P.step n) ^ 2)⁻¹ ≤ 1 := by
    calc Real.exp (2 * lamTau lam P * P.step n) * ((1 + lam * P.step n) ^ 2)⁻¹
        ≤ Real.exp (2 * lamTau lam P * P.step n) * Real.exp (-(2 * lamTau lam P * P.step n)) :=
          mul_le_mul_of_nonneg_left hinv_sq (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hexp_split, mul_assoc]
  rw [div_eq_mul_inv, mul_comm ((φ (U n)).toReal - _)] at hstep
  calc Real.exp (2 * lamTau lam P * P.t n) *
        (Real.exp (2 * lamTau lam P * P.step n) * ((φ (U (n + 1))).toReal - (⨅ v : X, φ v).toReal))
      ≤ Real.exp (2 * lamTau lam P * P.t n) *
        (Real.exp (2 * lamTau lam P * P.step n) *
          (((1 + lam * P.step n) ^ 2)⁻¹ * ((φ (U n)).toReal - (⨅ v : X, φ v).toReal))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (2 * lamTau lam P * P.t n) *
        ((Real.exp (2 * lamTau lam P * P.step n) * ((1 + lam * P.step n) ^ 2)⁻¹) *
          ((φ (U n)).toReal - (⨅ v : X, φ v).toReal)) := by ring
    _ ≤ Real.exp (2 * lamTau lam P * P.t n) *
        (1 * ((φ (U n)).toReal - (⨅ v : X, φ v).toReal)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod hdiff_nn) (Real.exp_pos _).le
    _ = Real.exp (2 * lamTau lam P * P.t n) * ((φ (U n)).toReal - (⨅ v : X, φ v).toReal) := by
        rw [one_mul]

/-- **AGS Corollary 3.4.2, (3.4.15) (Discrete exponential convergence for `λ > 0`):**
under Assumption 2.4.5 with `λ > 0` and a minimiser `uBar ∈ dom φ`, any 2-discrete solution `U`
with `U 0 ∈ dom φ` satisfies, for every `n : ℕ`,
`(λ / 2) d²(U n, uBar) ≤ φ(U n) - φ(uBar) ≤ (φ(U 0) - φ(uBar)) exp(-2 λ_τ t_n)`. -/
theorem discrete_exponential_convergence {φ : X → EReal} (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) (hlam : 0 < lam)
    {uBar : X} (huBar : uBar ∈ dom φ) (hmin : ∀ v : X, φ uBar ≤ φ v)
    {P : Partition} {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ) (n : ℕ) :
    U n ∈ dom φ ∧
      lam / 2 * dist (U n) uBar ^ 2 ≤ (φ (U n)).toReal - (φ uBar).toReal ∧
      (φ (U n)).toReal - (φ uBar).toReal ≤
        ((φ (U 0)).toReal - (φ uBar).toReal) * Real.exp (-2 * lamTau lam P * P.t n) := by
  have hD : (dom φ).Nonempty := ⟨U 0, hU0⟩
  have hUn : U n ∈ dom φ := by
    cases n with
    | zero => exact hU0
    | succ k => exact mem_dom_of_mem_resolvent hnb hD (hU k)
  have hinf_eq : (⨅ v : X, φ v) = φ uBar := le_antisymm (iInf_le φ uBar) (le_iInf hmin)
  have hinf_bot : ⊥ < ⨅ v : X, φ v := by rw [hinf_eq]; exact bot_lt_iff_ne_bot.2 (hnb uBar)
  have hanti := antitone_exp_mul_sub_iInf_discrete hnb hconv hlam.le hU hU0 hinf_bot (Nat.zero_le n)
  simp only [hinf_eq, P.t_zero, mul_zero, Real.exp_zero, one_mul] at hanti
  have hmul := mul_le_mul_of_nonneg_left hanti (Real.exp_pos (-(2 * lamTau lam P * P.t n))).le
  have hL : Real.exp (-(2 * lamTau lam P * P.t n)) *
      (Real.exp (2 * lamTau lam P * P.t n) * ((φ (U n)).toReal - (φ uBar).toReal)) =
      (φ (U n)).toReal - (φ uBar).toReal := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hR : Real.exp (-(2 * lamTau lam P * P.t n)) * ((φ (U 0)).toReal - (φ uBar).toReal) =
      ((φ (U 0)).toReal - (φ uBar).toReal) * Real.exp (-2 * lamTau lam P * P.t n) := by
    rw [mul_comm]; congr 2; ring
  rw [hL, hR] at hmul
  exact ⟨hUn, dist_sq_le_sub_minimizer hnb hconv hlam huBar hmin hUn, hmul⟩

/- Positive-part energy estimate in (3.4.9), codex. -/
/-- AGS (3.4.9), with the positive part of the computed rate and the extended energy gap. -/
theorem antitone_exp_posPart_mul_sub_iInf_discrete {φ : X → EReal} (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) {P : Partition} (hmesh : 0 < 1 + lam * P.mesh)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ) :
    Antitone (fun n : ℕ ↦ (Real.exp (2 * max (lamTau lam P) 0 * P.t n) : EReal) *
      (φ (U n) - ⨅ v : X, φ v)) := by
  have hE : Antitone (φ ∘ U) := antitone_nat_of_succ_le fun n ↦
    le_of_mem_resolvent (φ := φ) (by norm_num : (0 : ℝ) < 2) (P.step_pos n) (hU n)
  rcases le_or_gt 0 lam with hlam | hlam
  · have hrate : 0 ≤ lamTau lam P := div_nonneg
      (Real.log_nonneg (by nlinarith [P.mesh_pos] : 1 ≤ 1 + lam * P.mesh)) P.mesh_pos.le
    simp only [max_eq_left hrate]
    rcases eq_or_ne (⨅ v : X, φ v) ⊥ with hinf | hinf
    · intro i j _
      simp only [hinf, EReal.sub_bot (hnb _), EReal.coe_mul_top_of_pos (Real.exp_pos _), le_rfl]
    have he (n : ℕ) : (((φ (U n)).toReal : ℝ) : EReal) = φ (U n) :=
      EReal.coe_toReal ((hE (Nat.zero_le n)).trans_lt hU0).ne (hnb _)
    have hi := EReal.coe_toReal ((iInf_le φ (U 0)).trans_lt hU0).ne hinf
    intro i j hij
    have h := antitone_exp_mul_sub_iInf_discrete hnb hconv hlam hU hU0
      (bot_lt_iff_ne_bot.mpr hinf) hij
    simpa only [EReal.coe_mul, EReal.coe_sub, he, hi] using (EReal.coe_le_coe_iff.mpr h)
  · have hstep := lamTau_le_log_div_step hmesh 0
    have hrate : lamTau lam P ≤ 0 := hstep.1.trans (hstep.2.trans hlam.le)
    simp only [max_eq_right hrate, mul_zero, zero_mul, Real.exp_zero, EReal.coe_one, one_mul]
    intro i j hij
    exact EReal.sub_le_sub (hE hij) le_rfl

end Section34

end GradientFlows
