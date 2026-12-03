module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by antigravity. -/

public import GradientFlows.Ch8.ContinuityEquation
public import GradientFlows.Ch8.LpHilbertDuality
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# AGS §8.4 (first part): the tangent and cotangent bundles to `P_p(X)`

Formalises Definition 8.4.1, Lemma 8.4.2, Proposition 8.4.3, and Remark 8.4.4 (pp. 189–190) for
any finite Borel measure `μ` on a separable Hilbert space `X` and `1 < p < ∞`:

* `lpDualityMap` and `lpDualityHomeomorph`: the `L^p(μ; X) → L^q(μ; X)` duality homeomorphism
  induced pointwise by `hilbertDualityMap`, with continuity proved via uniform convexity.
* `cotangentSpace` (`(8.4.5)`): the closed linear subspace `closure {∇φ : φ ∈ Cyl(X)}` of
  `Lp X q μ` (proved closed under addition using finite-dimensional smooth cutoffs).
* `tangentSpace` (Definition 8.4.1): `closure {j_q(∇φ) : φ ∈ Cyl(X)}` in `Lp X p μ`, equal to
  the image of `cotangentSpace` under `lpDualityMap`.
* `divFreeSubmodule`, `mem_tangentSpace_iff_forall_divFree_norm_le` (`(8.4.1)`),
  `tangentProj` (`Π`), `eq_tangentProj_of_mem_tangentSpace`, and
  `integral_inner_hilbertDualityMap_sub_tangentProj` (`(8.4.2)`): Lemma 8.4.2.
* `isDivFree_iff_forall_tangent_norm_le`, `eq_zero_of_isDivFree_of_norm_sub_eq`, and
  `mem_orthogonal_tangentSpaceTwo_iff` (`(8.4.4)`): Proposition 8.4.3.
* `tangentSpaceEquivQuotient`: Remark 8.4.4 identification `Tan_μ P_p(X) ≃ L^p(μ; X) / DivFree`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

namespace GradientFlows

/-! ### Duality homeomorphism between `Lp X p μ` and `Lp X q μ` -/

section LpDualityMap

variable {α X : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

lemma holderConjugate_gt_one {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) : 1 < q ∧ q ≠ ⊤ := by
  have hq1 : 1 < q := by
    refine lt_of_le_of_ne hpq.symm.one_le ?_
    intro hqeq
    have hinv := hpq.inv_add_inv_eq_one
    rw [← hqeq, inv_one] at hinv
    have h1 : 1 + p⁻¹ = 1 + 0 := by rw [add_comm, add_zero]; exact hinv
    exact hp_top (ENNReal.inv_eq_zero.1 ((ENNReal.add_right_inj ENNReal.one_ne_top).1 h1))
  have hq_top : q ≠ ⊤ := by
    intro h
    have hinv := hpq.inv_add_inv_eq_one
    rw [h, ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] at hinv
    exact hp1.ne' hinv
  exact ⟨hq1, hq_top⟩

/-- Pointwise duality map `j_p : Lp X p μ → Lp X q μ` for Hölder conjugate `1 < p, q < ∞`. -/
noncomputable def lpDualityMap {p : ℝ≥0∞} (q : ℝ≥0∞) [hpq : p.HolderConjugate q]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (v : Lp X p μ) : Lp X q μ :=
  let hq := holderConjugate_gt_one (q := q) hp1 hp_top
  (memLp_duality_of_memLp hq.1 hq.2 v).toLp _

theorem lpDualityMap_ae {p : ℝ≥0∞} (q : ℝ≥0∞) [hpq : p.HolderConjugate q]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (v : Lp X p μ) :
    (lpDualityMap q hp1 hp_top v : α → X) =ᵐ[μ] fun x ↦ hilbertDualityMap p.toReal (v x) :=
  let hq := holderConjugate_gt_one (q := q) hp1 hp_top
  (memLp_duality_of_memLp hq.1 hq.2 v).coeFn_toLp

theorem norm_lpDualityMap {p : ℝ≥0∞} (q : ℝ≥0∞) [hpq : p.HolderConjugate q]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (v : Lp X p μ) :
    ‖lpDualityMap q hp1 hp_top v‖ = ‖v‖ ^ (p.toReal - 1) := by
  have hq := holderConjugate_gt_one (q := q) hp1 hp_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq.1).ne'
  have hconj : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq.2
  have hpow : ‖lpDualityMap q hp1 hp_top v‖ ^ q.toReal = ‖v‖ ^ p.toReal := by
    rw [lp_norm_rpow_eq_integral hq0 hq.2, lp_norm_rpow_eq_integral hp0 hp_top]
    refine integral_congr_ae ?_
    filter_upwards [lpDualityMap_ae q hp1 hp_top v] with x hx
    rw [hx, norm_hilbertDualityMap_rpow hconj]
  have h1 := congrArg (fun r : ℝ ↦ r ^ (1 / q.toReal)) hpow
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  have : Fact (1 ≤ q) := ⟨hq.1.le⟩
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hconj.symm.pos.ne', Real.rpow_one,
    ← Real.rpow_mul (norm_nonneg _)] at h1
  rw [h1]
  congr 1
  have := hconj.inv_add_inv_eq_one
  field_simp [hconj.pos.ne', hconj.symm.pos.ne'] at this ⊢
  linarith

theorem lpDualityMap_zero {p : ℝ≥0∞} (q : ℝ≥0∞) [hpq : p.HolderConjugate q]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    lpDualityMap (μ := μ) q hp1 hp_top (0 : Lp X p μ) = 0 := by
  apply Lp.ext
  filter_upwards [lpDualityMap_ae q hp1 hp_top (0 : Lp X p μ), Lp.coeFn_zero X p μ,
    Lp.coeFn_zero X q μ] with x h1 h2 h3
  rw [h1, h2, h3, Pi.zero_apply, hilbertDualityMap_zero]

theorem lpDualityMap_smul {p : ℝ≥0∞} (q : ℝ≥0∞) [hpq : p.HolderConjugate q]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (c : ℝ) (v : Lp X p μ) :
    lpDualityMap q hp1 hp_top (c • v) = (|c| ^ (p.toReal - 2) * c) • lpDualityMap q hp1 hp_top v := by
  apply Lp.ext
  filter_upwards [lpDualityMap_ae q hp1 hp_top (c • v), Lp.coeFn_smul c v,
    Lp.coeFn_smul (|c| ^ (p.toReal - 2) * c) (lpDualityMap q hp1 hp_top v),
    lpDualityMap_ae q hp1 hp_top v] with x h1 h2 h3 h4
  simp only [Pi.smul_apply] at h2 h3
  rw [h1, h2, h3, h4, hilbertDualityMap, hilbertDualityMap, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg (v x)), smul_smul, smul_smul]
  congr 1
  ring

theorem lpDualityMap_neg {p : ℝ≥0∞} (q : ℝ≥0∞) [hpq : p.HolderConjugate q]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (v : Lp X p μ) :
    lpDualityMap q hp1 hp_top (-v) = -lpDualityMap q hp1 hp_top v := by
  have h := lpDualityMap_smul q hp1 hp_top (-1 : ℝ) v
  simpa [abs_neg, abs_one, Real.one_rpow] using h

theorem lpDualityMap_lpDualityMap {p : ℝ≥0∞} (q : ℝ≥0∞) [hpq : p.HolderConjugate q]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (v : Lp X p μ) :
    lpDualityMap p (holderConjugate_gt_one (q := q) hp1 hp_top).1
      (holderConjugate_gt_one (q := q) hp1 hp_top).2 (lpDualityMap q hp1 hp_top v) = v := by
  have hq := holderConjugate_gt_one (q := q) hp1 hp_top
  have hconj : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq.2
  apply Lp.ext
  filter_upwards [lpDualityMap_ae p hq.1 hq.2 (lpDualityMap q hp1 hp_top v),
    lpDualityMap_ae q hp1 hp_top v] with x h1 h2
  rw [h1, h2, hilbertDualityMap_hilbertDualityMap hconj]

/-- Continuity of `lpDualityMap : Lp X p μ → Lp X q μ` (`1 < p, q < ∞`), proved directly from
uniform convexity of `Lp X q μ` and Hölder's inequality. -/
theorem continuous_lpDualityMap {p : ℝ≥0∞} (q : ℝ≥0∞) [hpq : p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    Continuous (lpDualityMap (X := X) (μ := μ) (p := p) q hp1 hp_top) := by
  have hq := holderConjugate_gt_one (q := q) hp1 hp_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hconj : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq.2
  have : UniformConvexSpace (Lp X q μ) := uniformConvexSpace_Lp hq.1 hq.2
  rw [continuous_iff_continuousAt]
  intro v
  set u : Lp X q μ := lpDualityMap q hp1 hp_top v
  by_cases hv : v = 0
  · subst hv
    rw [ContinuousAt, lpDualityMap_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_lpDualityMap q hp1 hp_top]
    have hnorm : Tendsto (fun w : Lp X p μ ↦ ‖w‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : Lp X p μ))
    simpa [Real.zero_rpow (by linarith [hconj.lt] : p.toReal - 1 ≠ 0)] using
      hnorm.rpow_const (Or.inr (by linarith [hconj.lt] : 0 ≤ p.toReal - 1))
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hu_norm : ‖u‖ = ‖v‖ ^ (p.toReal - 1) := norm_lpDualityMap q hp1 hp_top v
    have hu_pos : 0 < ‖u‖ := hu_norm ▸ Real.rpow_pos_of_pos hv_pos _
    rw [Metric.continuousAt_iff]
    intro ε hε
    set ε' : ℝ := min ε ‖u‖
    have hε'_pos : 0 < ε' := lt_min hε hu_pos
    obtain ⟨δ₀, hδ₀, huc⟩ := exists_forall_closed_ball_dist_add_le_two_sub (Lp X q μ)
      (div_pos hε'_pos (by linarith : 0 < 2 * ‖u‖))
    set δ : ℝ := min δ₀ 1
    have hδ_pos : 0 < δ := lt_min hδ₀ one_pos
    have hδ_le1 : δ ≤ 1 := min_le_right _ _
    have hnorm_tend : Tendsto (fun w : Lp X p μ ↦ ‖lpDualityMap q hp1 hp_top w‖) (𝓝 v) (𝓝 ‖u‖) := by
      simp_rw [norm_lpDualityMap q hp1 hp_top, hu_norm]
      exact (continuous_norm.tendsto v).rpow_const (Or.inl hv_pos.ne')
    have hpair_bound : ∀ (a : Lp X q μ) (b : Lp X p μ), |∫ x, ⟪a x, b x⟫ ∂μ| ≤ ‖a‖ * ‖b‖ := by
      intro a b
      have hB : ‖(innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ)‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
        rw [one_mul]; exact abs_real_inner_le_norm x y
      have hholder := ContinuousLinearMap.norm_holder_apply_apply_le (innerSL ℝ) a b (r := 1)
      have heq : ∫ x, ⟪a x, b x⟫ ∂μ = ∫ x, ((innerSL ℝ).holder 1 a b) x ∂μ :=
        integral_congr_ae (((innerSL ℝ).coeFn_holder a b).symm)
      rw [← Real.norm_eq_abs, heq]
      calc ‖∫ x, ((innerSL ℝ).holder 1 a b) x ∂μ‖
          ≤ ∫ x, ‖((innerSL ℝ).holder 1 a b) x‖ ∂μ := norm_integral_le_integral_norm _
        _ = ‖(innerSL ℝ).holder 1 a b‖ := by
            have h := lp_norm_rpow_eq_integral (p := 1) one_ne_zero ENNReal.one_ne_top
              ((innerSL ℝ).holder 1 a b)
            simpa using h.symm
        _ ≤ ‖innerSL ℝ‖ * ‖a‖ * ‖b‖ := hholder
        _ ≤ 1 * ‖a‖ * ‖b‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (norm_nonneg a)) (norm_nonneg b)
        _ = ‖a‖ * ‖b‖ := by ring
    have hpair_self : ∀ w : Lp X p μ,
        ∫ x, ⟪(lpDualityMap q hp1 hp_top w) x, w x⟫ ∂μ = ‖w‖ ^ p.toReal := fun w ↦ by
      rw [lp_norm_rpow_eq_integral hp0 hp_top]
      refine integral_congr_ae ?_
      filter_upwards [lpDualityMap_ae q hp1 hp_top w] with x hx
      rw [hx, inner_hilbertDualityMap_self hconj.pos]
    have hpair_tend : Tendsto (fun w : Lp X p μ ↦ ∫ x, ⟪(lpDualityMap q hp1 hp_top w) x, v x⟫ ∂μ)
        (𝓝 v) (𝓝 (‖v‖ ^ p.toReal)) := by
      have h1 : Tendsto (fun w : Lp X p μ ↦ ‖w‖ ^ p.toReal) (𝓝 v) (𝓝 (‖v‖ ^ p.toReal)) :=
        (continuous_norm.tendsto v).rpow_const (Or.inl hv_pos.ne')
      have h2 : Tendsto (fun w : Lp X p μ ↦ ‖lpDualityMap q hp1 hp_top w‖ * ‖v - w‖) (𝓝 v) (𝓝 0) := by
        have hdiff : Tendsto (fun w : Lp X p μ ↦ ‖v - w‖) (𝓝 v) (𝓝 0) := by
          have hc : Continuous (fun w : Lp X p μ ↦ ‖v - w‖) := (continuous_const.sub continuous_id).norm
          simpa [sub_self] using hc.tendsto v
        simpa [mul_zero] using hnorm_tend.mul hdiff
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h1.sub h2 |> fun h ↦ by simpa using h)
        (h1.add h2 |> fun h ↦ by simpa using h) ?_ ?_
      all_goals
        refine Eventually.of_forall fun w ↦ ?_
        have hsub : ∫ x, ⟪(lpDualityMap q hp1 hp_top w) x, v x⟫ ∂μ - ‖w‖ ^ p.toReal =
            ∫ x, ⟪(lpDualityMap q hp1 hp_top w) x, (v - w) x⟫ ∂μ := by
          rw [← hpair_self w]
          have hmap := ((innerSL ℝ).lpPairing μ q p (lpDualityMap q hp1 hp_top w)).map_sub v w
          rw [(innerSL ℝ).lpPairing_eq_integral, (innerSL ℝ).lpPairing_eq_integral,
            (innerSL ℝ).lpPairing_eq_integral] at hmap
          exact hmap.symm
        have habs := hpair_bound (lpDualityMap q hp1 hp_top w) (v - w)
        rw [← hsub, abs_le] at habs
        linarith
    set η : ℝ := δ * ‖u‖ / 4
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ ‖u‖ := by dsimp only [η]; nlinarith
    have huv : ‖v‖ ^ p.toReal = ‖u‖ * ‖v‖ := by
      rw [hu_norm, mul_comm, ← Real.rpow_one_add' hv_pos.le (by linarith [hconj.lt] : 1 + (p.toReal - 1) ≠ 0)]
      ring_nf
    have hev_norm : ∀ᶠ w in 𝓝 v, ‖lpDualityMap q hp1 hp_top w‖ < ‖u‖ + η :=
      hnorm_tend.eventually (gt_mem_nhds (by linarith))
    have hev_pair : ∀ᶠ w in 𝓝 v, (2 - δ / 2) * ‖u‖ * ‖v‖ <
        ∫ x, ⟪(lpDualityMap q hp1 hp_top w) x, v x⟫ ∂μ + ‖v‖ ^ p.toReal := by
      have hlim : Tendsto (fun w : Lp X p μ ↦ ∫ x, ⟪(lpDualityMap q hp1 hp_top w) x, v x⟫ ∂μ + ‖v‖ ^ p.toReal)
          (𝓝 v) (𝓝 (2 * (‖u‖ * ‖v‖))) := by
        rw [← huv, two_mul]
        exact hpair_tend.add_const (‖v‖ ^ p.toReal)
      have hlt : (2 - δ / 2) * ‖u‖ * ‖v‖ < 2 * (‖u‖ * ‖v‖) := by
        have hpos : 0 < δ * ‖u‖ * ‖v‖ := by positivity
        linarith
      exact hlim.eventually (lt_mem_nhds hlt)
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.1 (hev_norm.and hev_pair)
    refine ⟨ρ, hρ_pos, fun w hw ↦ ?_⟩
    obtain ⟨hwn, hwp⟩ := hρ hw
    rw [dist_eq_norm]
    by_contra hge
    push Not at hge
    have hR_pos : 0 < ‖u‖ + η := by linarith
    have hR_le : ‖u‖ + η ≤ 2 * ‖u‖ := by linarith
    set uw : Lp X q μ := lpDualityMap q hp1 hp_top w
    have huw1 : ‖(‖u‖ + η)⁻¹ • uw‖ ≤ 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.2 hR_pos.le), inv_mul_le_iff₀ hR_pos, mul_one]
      exact hwn.le
    have hu1 : ‖(‖u‖ + η)⁻¹ • u‖ ≤ 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.2 hR_pos.le), inv_mul_le_iff₀ hR_pos, mul_one]
      linarith
    have hdiff : ε' / (2 * ‖u‖) ≤ ‖(‖u‖ + η)⁻¹ • uw - (‖u‖ + η)⁻¹ • u‖ := by
      rw [← smul_sub, norm_smul_of_nonneg (inv_nonneg.2 hR_pos.le), inv_mul_eq_div]
      calc ε' / (2 * ‖u‖) ≤ ε' / (‖u‖ + η) := div_le_div_of_nonneg_left hε'_pos.le hR_pos hR_le
        _ ≤ ‖uw - u‖ / (‖u‖ + η) := div_le_div_of_nonneg_right ((min_le_left ε ‖u‖).trans hge) hR_pos.le
    have hsum := huc huw1 hu1 hdiff
    rw [← smul_add, norm_smul_of_nonneg (inv_nonneg.2 hR_pos.le), inv_mul_le_iff₀ hR_pos] at hsum
    have hsum_le : ‖uw + u‖ ≤ (2 - δ) * (‖u‖ + η) := by
      nlinarith [min_le_left δ₀ 1]
    have hpair_add : ∫ x, ⟪(uw + u) x, v x⟫ ∂μ =
        ∫ x, ⟪uw x, v x⟫ ∂μ + ‖v‖ ^ p.toReal := by
      let hlin := (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).lpPairing μ q p
      have hmap := congrArg (fun f : StrongDual ℝ (Lp X p μ) ↦ f v) (hlin.map_add uw u)
      simp only [add_apply, hlin, (innerSL ℝ).lpPairing_eq_integral] at hmap
      change ∫ x, ⟪(uw + u) x, v x⟫ ∂μ = ∫ x, ⟪uw x, v x⟫ ∂μ + ∫ x, ⟪u x, v x⟫ ∂μ at hmap
      rw [hmap, hpair_self v]
    have hlow : ∫ x, ⟪uw x, v x⟫ ∂μ + ‖v‖ ^ p.toReal ≤ ‖uw + u‖ * ‖v‖ := by
      rw [← hpair_add]
      exact (le_abs_self _).trans (hpair_bound (uw + u) v)
    have hcomb : (2 - δ / 2) * ‖u‖ * ‖v‖ < (2 - δ) * (‖u‖ + η) * ‖v‖ :=
      hwp.trans_le (hlow.trans (mul_le_mul_of_nonneg_right hsum_le hv_pos.le))
    have hcancel : (2 - δ / 2) * ‖u‖ < (2 - δ) * (‖u‖ + η) :=
      lt_of_mul_lt_mul_right hcomb hv_pos.le
    dsimp only [η] at hcancel
    have hpos : 0 < δ * δ * ‖u‖ := by positivity
    nlinarith

/-- The duality homeomorphism `Lp X p μ ≃ₜ Lp X q μ` (`1 < p, q < ∞` conjugate). -/
noncomputable def lpDualityHomeomorph {p : ℝ≥0∞} (q : ℝ≥0∞) [hpq : p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    Lp X p μ ≃ₜ Lp X q μ where
  toFun := lpDualityMap q hp1 hp_top
  invFun := lpDualityMap p (holderConjugate_gt_one (q := q) hp1 hp_top).1
    (holderConjugate_gt_one (q := q) hp1 hp_top).2
  left_inv := lpDualityMap_lpDualityMap q hp1 hp_top
  right_inv := lpDualityMap_lpDualityMap p (holderConjugate_gt_one (q := q) hp1 hp_top).1
    (holderConjugate_gt_one (q := q) hp1 hp_top).2
  continuous_toFun := continuous_lpDualityMap q hp1 hp_top
  continuous_invFun := continuous_lpDualityMap p (holderConjugate_gt_one (q := q) hp1 hp_top).1
    (holderConjugate_gt_one (q := q) hp1 hp_top).2

end LpDualityMap

/-! ### Cylindrical gradients in `Lp` and the cotangent space (`AGS-8.4.4`, `(8.4.5)`) -/

section CotangentAndTangent

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
/-- Continuous gradient of a cylindrical function. -/
theorem CylindricalFun.continuous_gradient (φ : CylindricalFun X) :
    Continuous (gradient (φ : X → ℝ)) := by
  have heq : gradient (φ : X → ℝ) = fun x ↦ φ.proj.adjoint (gradient φ.profile (φ.proj.toCLM x)) :=
    funext φ.gradient_eq
  rw [heq]
  have hcont_prof : Continuous (gradient φ.profile) := by
    have hfd : Continuous (fderiv ℝ φ.profile) := φ.smooth.continuous_fderiv (by simp)
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin φ.dim))).symm.continuous.comp hfd
  exact φ.proj.adjoint.continuous.comp (hcont_prof.comp φ.proj.toCLM.continuous)

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
/-- Uniform bound on `‖∇φ‖` for any `φ ∈ Cyl(X)`. -/
theorem CylindricalFun.exists_bound_gradient (φ : CylindricalFun X) :
    ∃ C : ℝ, ∀ x : X, ‖gradient (φ : X → ℝ) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (φ.smooth.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨C, fun x ↦ ?_⟩
  rw [φ.gradient_eq, φ.proj.adjoint.norm_map]
  have hd := (φ.smooth.differentiable (by simp) (φ.proj.toCLM x)).hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt] at hd
  have h1 := hd.fderiv
  have hnorm : ‖gradient φ.profile (φ.proj.toCLM x)‖ = ‖fderiv ℝ φ.profile (φ.proj.toCLM x)‖ := by
    rw [h1, LinearIsometryEquiv.norm_map]
  rw [hnorm]
  exact hC _

/-- Every cylindrical gradient lies in `Lp X q μ` for any finite measure `μ` and `q : ℝ≥0∞`. -/
theorem CylindricalFun.memLp_gradient (φ : CylindricalFun X) (q : ℝ≥0∞)
    (μ : Measure X) [IsFiniteMeasure μ] :
    MemLp (gradient (φ : X → ℝ)) q μ := by
  obtain ⟨C, hC⟩ := φ.exists_bound_gradient
  exact MemLp.of_bound φ.continuous_gradient.aestronglyMeasurable C (Eventually.of_forall hC)

/-- `∇φ` viewed as an element of `Lp X q μ`. -/
noncomputable def CylindricalFun.gradientLp (φ : CylindricalFun X) (q : ℝ≥0∞)
    (μ : Measure X) [IsFiniteMeasure μ] : Lp X q μ :=
  (φ.memLp_gradient q μ).toLp (gradient (φ : X → ℝ))

theorem CylindricalFun.coeFn_gradientLp (φ : CylindricalFun X) (q : ℝ≥0∞)
    (μ : Measure X) [IsFiniteMeasure μ] :
    (φ.gradientLp q μ : X → X) =ᵐ[μ] gradient (φ : X → ℝ) :=
  MemLp.coeFn_toLp _

/-- Zero cylindrical function. -/
noncomputable def CylindricalFun.zeroFun (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] : CylindricalFun X where
  dim := 0
  proj := ⟨Fin.elim0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  profile := 0
  smooth := contDiff_const
  hasCompactSupport := HasCompactSupport.zero

theorem CylindricalFun.gradientLp_zeroFun (q : ℝ≥0∞) (μ : Measure X) [IsFiniteMeasure μ] :
    (CylindricalFun.zeroFun X).gradientLp q μ = 0 := by
  apply Lp.ext
  filter_upwards [(CylindricalFun.zeroFun X).coeFn_gradientLp q μ, Lp.coeFn_zero X q μ] with x h1 h2
  rw [h1, h2, Pi.zero_apply]
  have h0 : ((CylindricalFun.zeroFun X : CylindricalFun X) : X → ℝ) = fun _ ↦ (0 : ℝ) := by
    funext y; rfl
  rw [h0]
  have hg : HasGradientAt (fun _ : X ↦ (0 : ℝ)) (0 : X) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hasFDerivAt_const (0 : ℝ) x
  exact hg.gradient

/-- Scalar multiple of a cylindrical function. -/
noncomputable def CylindricalFun.smulFun (c : ℝ) (φ : CylindricalFun X) : CylindricalFun X where
  dim := φ.dim
  proj := φ.proj
  profile := c • φ.profile
  smooth := contDiff_const.smul φ.smooth
  hasCompactSupport := φ.hasCompactSupport.smul_left

theorem CylindricalFun.gradientLp_smulFun (c : ℝ) (φ : CylindricalFun X) (q : ℝ≥0∞)
    (μ : Measure X) [IsFiniteMeasure μ] :
    (φ.smulFun c).gradientLp q μ = c • φ.gradientLp q μ := by
  apply Lp.ext
  filter_upwards [(φ.smulFun c).coeFn_gradientLp q μ, Lp.coeFn_smul c (φ.gradientLp q μ),
    φ.coeFn_gradientLp q μ] with x h1 h2 h3
  simp only [Pi.smul_apply] at h2
  rw [h1, h2, h3]
  have hfun : ((φ.smulFun c : CylindricalFun X) : X → ℝ) = fun y ↦ c • φ y := by
    funext y; rfl
  have hgrad : HasGradientAt (fun y ↦ c • φ y) (c • gradient (φ : X → ℝ) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    have hfd := (hasGradientAt_iff_hasFDerivAt.1 (φ.hasGradientAt x)).const_smul c
    rwa [← φ.gradient_eq x] at hfd
  rw [hfun]
  exact hgrad.gradient

/-- Combining two cylindrical gradients: `∇φ₁ + ∇φ₂` lies in the `Lp X q μ`-closure of
`{∇φ : φ ∈ Cyl(X)}` for any `q ≠ ⊤` and finite measure `μ` (using finite-dimensional smooth cutoffs). -/
theorem add_mem_closure_range_gradientLp {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] (φ₁ φ₂ : CylindricalFun X) :
    φ₁.gradientLp q μ + φ₂.gradientLp q μ ∈
      closure (Set.range (fun φ : CylindricalFun X ↦ φ.gradientLp q μ)) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne'
  -- Build a common orthonormal projection `π` spanning `range φ₁.proj.vec ∪ range φ₂.proj.vec`.
  set S : Set X := Set.range φ₁.proj.vec ∪ Set.range φ₂.proj.vec
  have hS_fin : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  set V : Submodule ℝ X := Submodule.span ℝ S
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ hS_fin
  set d : ℕ := Module.finrank ℝ V
  let e : OrthonormalBasis (Fin d) ℝ V := stdOrthonormalBasis ℝ V
  let π : OrthonormalProj d X :=
    ⟨fun i ↦ (e i : X), by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · exact e.orthonormal.1 i
      · exact e.orthonormal.2 hij⟩
  -- Factor `φ₁.proj.toCLM = A₁ ∘ π.toCLM` and `φ₂.proj.toCLM = A₂ ∘ π.toCLM`.
  have hfactor : ∀ (k : ℕ) (ρ : OrthonormalProj k X), (∀ j, ρ.vec j ∈ V) →
      ∃ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k),
        ∀ x : X, A (π.toCLM x) = ρ.toCLM x := by
    intro k ρ hρV
    let A_lin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
      { toFun := fun y ↦ WithLp.toLp 2 (fun j ↦ ⟪π.adjoint y, ρ.vec j⟫)
        map_add' := fun y₁ y₂ ↦ by ext j; simp [map_add, inner_add_left]
        map_smul' := fun c y ↦ by ext j; simp [map_smul, inner_smul_left] }
    refine ⟨A_lin.toContinuousLinearMap, fun x ↦ ?_⟩
    ext j
    change ⟪π.adjoint (π.toCLM x), ρ.vec j⟫ = ⟪x, ρ.vec j⟫
    set v : V := ⟨ρ.vec j, hρV j⟩
    have hv_repr : ρ.vec j = ∑ i : Fin d, ⟪(e i : X), ρ.vec j⟫ • (e i : X) := by
      have h := congrArg (Subtype.val : V → X) (e.sum_repr' v).symm
      simpa [v, map_sum, map_smul] using h
    rw [π.adjoint_apply, sum_inner]
    conv_rhs => rw [hv_repr, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, π.toCLM_apply]
    change ⟪x, (e i : X)⟫ * ⟪(e i : X), ρ.vec j⟫ = ⟪(e i : X), ρ.vec j⟫ * ⟪x, (e i : X)⟫
    ring
  obtain ⟨A₁, hA₁⟩ := hfactor φ₁.dim φ₁.proj (fun j ↦ Submodule.subset_span (Or.inl ⟨j, rfl⟩))
  obtain ⟨A₂, hA₂⟩ := hfactor φ₂.dim φ₂.proj (fun j ↦ Submodule.subset_span (Or.inr ⟨j, rfl⟩))
  -- Define smooth cutoffs `χ_n(y) = b ((n+1)⁻¹ • y)` on `ℝ^d`.
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n y ↦ b (((n : ℝ) + 1)⁻¹ • y)
  have hχ_smooth : ∀ n, ContDiff ℝ ∞ (χ n) := fun n ↦
    b.contDiff.comp (contDiff_id.const_smul (((n : ℝ) + 1)⁻¹))
  have hχ_csupp : ∀ n, HasCompactSupport (χ n) := fun n ↦ by
    have hne : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact b.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero _ hne)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ φ₁.profile (A₁ y) + φ₂.profile (A₂ y)
  have hg_smooth : ContDiff ℝ ∞ g :=
    (φ₁.smooth.comp A₁.contDiff).add (φ₂.smooth.comp A₂.contDiff)
  let φn : ℕ → CylindricalFun X := fun n ↦
    { dim := d
      proj := π
      profile := fun y ↦ χ n y * g y
      smooth := (hχ_smooth n).mul hg_smooth
      hasCompactSupport := (hχ_csupp n).mul_right }
  -- Bound `‖fderiv ℝ b‖ ≤ Cb`, `|φ₁ + φ₂| ≤ Mf`, `‖∇φ₁ + ∇φ₂‖ ≤ Mg`.
  have hb_smooth : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨Cb, hCb⟩ := (hb_smooth.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv (𝕜 := ℝ))
  obtain ⟨C₁, hC₁⟩ := φ₁.bounded
  obtain ⟨C₂, hC₂⟩ := φ₂.bounded
  obtain ⟨G₁, hG₁⟩ := φ₁.exists_bound_gradient
  obtain ⟨G₂, hG₂⟩ := φ₂.exists_bound_gradient
  have hgrad_n : ∀ (n : ℕ) (x : X),
      gradient (φn n : X → ℝ) x =
        χ n (π.toCLM x) • (gradient (φ₁ : X → ℝ) x + gradient (φ₂ : X → ℝ) x) +
        (φ₁ x + φ₂ x) • (π.adjoint (gradient (χ n) (π.toCLM x))) := by
    intro n x
    have hφn_eq : (φn n : X → ℝ) = fun z ↦ χ n (π.toCLM z) * (φ₁ z + φ₂ z) := by
      funext z
      change χ n (π.toCLM z) * (φ₁.profile (A₁ (π.toCLM z)) + φ₂.profile (A₂ (π.toCLM z))) = _
      rw [hA₁, hA₂]
    have hχ_fd : HasFDerivAt (fun z ↦ χ n (π.toCLM z))
        (InnerProductSpace.toDual ℝ X (π.adjoint (gradient (χ n) (π.toCLM x)))) x := by
      let ψ_χ : CylindricalFun X := ⟨d, π, χ n, hχ_smooth n, hχ_csupp n⟩
      exact hasGradientAt_iff_hasFDerivAt.1 (ψ_χ.hasGradientAt x)
    have hsum_fd : HasFDerivAt (fun z ↦ φ₁ z + φ₂ z)
        (InnerProductSpace.toDual ℝ X (gradient (φ₁ : X → ℝ) x + gradient (φ₂ : X → ℝ) x)) x := by
      have h1 := hasGradientAt_iff_hasFDerivAt.1 (φ₁.hasGradientAt x)
      rw [← φ₁.gradient_eq x] at h1
      have h2 := hasGradientAt_iff_hasFDerivAt.1 (φ₂.hasGradientAt x)
      rw [← φ₂.gradient_eq x] at h2
      rw [map_add]
      exact h1.add h2
    have hmul : HasGradientAt (fun z ↦ χ n (π.toCLM z) * (φ₁ z + φ₂ z))
        (χ n (π.toCLM x) • (gradient (φ₁ : X → ℝ) x + gradient (φ₂ : X → ℝ) x) +
          (φ₁ x + φ₂ x) • π.adjoint (gradient (χ n) (π.toCLM x))) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul]
      exact hχ_fd.mul hsum_fd
    rw [hφn_eq]
    exact hmul.gradient
  have hχ_grad_norm : ∀ (n : ℕ) (y : EuclideanSpace ℝ (Fin d)),
      ‖gradient (χ n) y‖ ≤ ((n : ℝ) + 1)⁻¹ * Cb := by
    intro n y
    have hdiff : HasFDerivAt (χ n)
        ((fderiv ℝ b (((n : ℝ) + 1)⁻¹ • y)).comp (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ _)) y := by
      have hsmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ((n : ℝ) + 1)⁻¹ • z)
          (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
        (hasFDerivAt_id y).const_smul (((n : ℝ) + 1)⁻¹)
      exact ((hb_smooth.differentiable (by simp) _).hasFDerivAt).comp y hsmul
    have hgd := ((hχ_smooth n).differentiable (by simp) y).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt] at hgd
    have hfeq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient (χ n) y) =
        (fderiv ℝ b (((n : ℝ) + 1)⁻¹ • y)).comp (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ _) :=
      hgd.unique hdiff
    have hnorm : ‖gradient (χ n) y‖ =
        ‖(fderiv ℝ b (((n : ℝ) + 1)⁻¹ • y)).comp (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ _)‖ := by
      rw [← hfeq, LinearIsometryEquiv.norm_map]
    rw [hnorm]
    calc ‖(fderiv ℝ b (((n : ℝ) + 1)⁻¹ • y)).comp (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ _)‖
        ≤ ‖fderiv ℝ b (((n : ℝ) + 1)⁻¹ • y)‖ * ‖((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Cb * ((n : ℝ) + 1)⁻¹ := by
          refine mul_le_mul (hCb _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hCb 0))
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
      _ = ((n : ℝ) + 1)⁻¹ * Cb := mul_comm _ _
  -- Show `φn n .gradientLp → φ₁.gradientLp + φ₂.gradientLp` in `Lp X q μ` by dominated convergence.
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun n ↦ (φn n).gradientLp q μ, fun n ↦ ⟨φn n, rfl⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound_val : ∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ) (x : X),
      ‖gradient (φn n : X → ℝ) x - (gradient (φ₁ : X → ℝ) x + gradient (φ₂ : X → ℝ) x)‖ ≤ M := by
    refine ⟨max 0 (2 * (max 0 G₁ + max 0 G₂) + (max 0 C₁ + max 0 C₂) * max 0 Cb), le_max_left _ _, fun n x ↦ ?_⟩
    rw [hgrad_n n x]
    have hsub : χ n (π.toCLM x) • (gradient (φ₁ : X → ℝ) x + gradient (φ₂ : X → ℝ) x) +
        (φ₁ x + φ₂ x) • π.adjoint (gradient (χ n) (π.toCLM x)) -
        (gradient (φ₁ : X → ℝ) x + gradient (φ₂ : X → ℝ) x) =
        (χ n (π.toCLM x) - 1) • (gradient (φ₁ : X → ℝ) x + gradient (φ₂ : X → ℝ) x) +
        (φ₁ x + φ₂ x) • π.adjoint (gradient (χ n) (π.toCLM x)) := by
      rw [sub_smul, one_smul]; abel
    rw [hsub]
    have hχ01 : |χ n (π.toCLM x) - 1| ≤ 2 := by
      have h0 : 0 ≤ χ n (π.toCLM x) := b.nonneg
      have h1 : χ n (π.toCLM x) ≤ 1 := b.le_one
      rw [abs_le]; constructor <;> linarith
    have hinv1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc ‖(χ n (π.toCLM x) - 1) • (gradient (φ₁ : X → ℝ) x + gradient (φ₂ : X → ℝ) x) +
            (φ₁ x + φ₂ x) • π.adjoint (gradient (χ n) (π.toCLM x))‖
        ≤ ‖(χ n (π.toCLM x) - 1) • (gradient (φ₁ : X → ℝ) x + gradient (φ₂ : X → ℝ) x)‖ +
          ‖(φ₁ x + φ₂ x) • π.adjoint (gradient (χ n) (π.toCLM x))‖ := norm_add_le _ _
      _ = |χ n (π.toCLM x) - 1| * ‖gradient (φ₁ : X → ℝ) x + gradient (φ₂ : X → ℝ) x‖ +
          |φ₁ x + φ₂ x| * ‖gradient (χ n) (π.toCLM x)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, π.adjoint.norm_map]
      _ ≤ 2 * (max 0 G₁ + max 0 G₂) + (max 0 C₁ + max 0 C₂) * max 0 Cb := by
          gcongr
          · exact (norm_add_le _ _).trans (add_le_add ((hG₁ x).trans (le_max_right 0 G₁))
              ((hG₂ x).trans (le_max_right 0 G₂)))
          · exact (abs_add_le _ _).trans (add_le_add ((hC₁ x).trans (le_max_right 0 C₁))
              ((hC₂ x).trans (le_max_right 0 C₂)))
          · calc ‖gradient (χ n) (π.toCLM x)‖ ≤ ((n : ℝ) + 1)⁻¹ * Cb := hχ_grad_norm n _
              _ ≤ 1 * max 0 Cb := mul_le_mul hinv1 (le_max_right 0 Cb)
                  ((norm_nonneg _).trans (hCb 0)) zero_le_one
              _ = max 0 Cb := one_mul _
      _ ≤ _ := le_max_right _ _
  obtain ⟨M, hM0, hM⟩ := hbound_val
  have hpt_zero : ∀ x : X, Tendsto (fun n ↦
      ‖gradient (φn n : X → ℝ) x - (gradient (φ₁ : X → ℝ) x + gradient (φ₂ : X → ℝ) x)‖ ^ q.toReal)
      atTop (𝓝 0) := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt ‖π.toCLM x‖
    have hev : ∀ᶠ n in atTop,
        ‖gradient (φn n : X → ℝ) x - (gradient (φ₁ : X → ℝ) x + gradient (φ₂ : X → ℝ) x)‖ ^ q.toReal = 0 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hlt : ‖((n : ℝ) + 1)⁻¹ • π.toCLM x‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ (by positivity), mul_one]
        have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hχ1 : χ n (π.toCLM x) = 1 := by
        dsimp only [χ]
        exact b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right] using hlt.le)
      have hχg0 : gradient (χ n) (π.toCLM x) = 0 := by
        have heq_nbhd : χ n =ᶠ[𝓝 (π.toCLM x)] fun _ ↦ (1 : ℝ) := by
          have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | ‖((n : ℝ) + 1)⁻¹ • y‖ < 1} :=
            isOpen_lt (continuous_id.const_smul (((n : ℝ) + 1)⁻¹)).norm continuous_const
          filter_upwards [hopen.mem_nhds hlt] with y hy
          dsimp only [χ]
          exact b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right] using hy.le)
        have hhd : HasGradientAt (χ n) 0 (π.toCLM x) := by
          rw [hasGradientAt_iff_hasFDerivAt, map_zero]
          exact (hasFDerivAt_const (1 : ℝ) (π.toCLM x)).congr_of_eventuallyEq heq_nbhd
        exact hhd.gradient
      rw [hgrad_n n x, hχ1, one_smul, hχg0, map_zero, smul_zero, add_zero, sub_self, norm_zero,
        Real.zero_rpow (ENNReal.toReal_pos hq0 hq_top).ne']
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hint_zero : Tendsto (fun n ↦ ∫ x,
      ‖gradient (φn n : X → ℝ) x - (gradient (φ₁ : X → ℝ) x + gradient (φ₂ : X → ℝ) x)‖ ^ q.toReal ∂μ)
      atTop (𝓝 0) := by
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    simpa [integral_zero] using tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ q.toReal)
      (fun n ↦ (continuous_id.rpow_const fun _ ↦ Or.inr hq_pos.le).comp_aestronglyMeasurable
        (((φn n).continuous_gradient.sub
          (φ₁.continuous_gradient.add φ₂.continuous_gradient)).norm.aestronglyMeasurable))
      (integrable_const _)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        dsimp only [id, Pi.sub_apply, Pi.add_apply]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hM n x) hq_pos.le)
      (Eventually.of_forall hpt_zero)
  have hnorm_eq : ∀ n, ‖(φn n).gradientLp q μ - (φ₁.gradientLp q μ + φ₂.gradientLp q μ)‖ =
      (∫ x, ‖gradient (φn n : X → ℝ) x - (gradient (φ₁ : X → ℝ) x + gradient (φ₂ : X → ℝ) x)‖ ^ q.toReal ∂μ) ^
        (1 / q.toReal) := fun n ↦ by
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have h1 := lp_norm_rpow_eq_integral hq0 hq_top
      ((φn n).gradientLp q μ - (φ₁.gradientLp q μ + φ₂.gradientLp q μ))
    have h2 : ∫ x, ‖((φn n).gradientLp q μ - (φ₁.gradientLp q μ + φ₂.gradientLp q μ)) x‖ ^ q.toReal ∂μ =
        ∫ x, ‖gradient (φn n : X → ℝ) x - (gradient (φ₁ : X → ℝ) x + gradient (φ₂ : X → ℝ) x)‖ ^ q.toReal ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((φn n).gradientLp q μ) (φ₁.gradientLp q μ + φ₂.gradientLp q μ),
        Lp.coeFn_add (φ₁.gradientLp q μ) (φ₂.gradientLp q μ),
        (φn n).coeFn_gradientLp q μ, φ₁.coeFn_gradientLp q μ, φ₂.coeFn_gradientLp q μ]
        with x hsub hadd hgn hg1 hg2
      simp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
      rw [hsub, hadd, hgn, hg1, hg2]
    rw [h2] at h1
    have h3 := congrArg (fun r : ℝ ↦ r ^ (1 / q.toReal)) h1
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one] at h3
    exact h3
  simp_rw [hnorm_eq]
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  simpa [one_div, Real.zero_rpow (inv_ne_zero hq_pos.ne')] using
    hint_zero.rpow_const (Or.inr (one_div_nonneg.2 hq_pos.le))

/-- **AGS Remark 8.4.4 (`(8.4.5)`): the cotangent space `CoTan_μ P_p(X)`**, defined as the closed
linear subspace `closure {∇φ : φ ∈ Cyl(X)}` of `Lp X q μ`. -/
noncomputable def cotangentSpace (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] : Submodule ℝ (Lp X q μ) where
  carrier := closure (Set.range (fun φ : CylindricalFun X ↦ φ.gradientLp q μ))
  zero_mem' := subset_closure ⟨CylindricalFun.zeroFun X, CylindricalFun.gradientLp_zeroFun q μ⟩
  add_mem' := by
    set S := Set.range (fun φ : CylindricalFun X ↦ φ.gradientLp q μ)
    have hS_add : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ closure S := by
      rintro _ ⟨φ₁, rfl⟩ _ ⟨φ₂, rfl⟩
      exact add_mem_closure_range_gradientLp hq_top μ φ₁ φ₂
    -- If `a, b ∈ closure S`, approximate `a_n, b_n ∈ S` so `a_n + b_n ∈ closure S` and pass to the limit.
    intro a b ha hb
    rw [mem_closure_iff_seq_limit] at ha hb
    obtain ⟨an, han_mem, han_lim⟩ := ha
    obtain ⟨bn, hbn_mem, hbn_lim⟩ := hb
    exact isClosed_closure.mem_of_tendsto (han_lim.add hbn_lim)
      (Eventually.of_forall fun n ↦ hS_add (an n) (han_mem n) (bn n) (hbn_mem n))
  smul_mem' := by
    intro c a ha
    rw [mem_closure_iff_seq_limit] at ha
    obtain ⟨an, han_mem, han_lim⟩ := ha
    refine isClosed_closure.mem_of_tendsto (han_lim.const_smul c) (Eventually.of_forall fun n ↦ ?_)
    obtain ⟨φ, hφ⟩ := han_mem n
    exact subset_closure ⟨φ.smulFun c, by dsimp only at hφ ⊢; rw [φ.gradientLp_smulFun, hφ]⟩

theorem coe_cotangentSpace (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] :
    (cotangentSpace q hq_top μ : Set (Lp X q μ)) =
      closure (Set.range (fun φ : CylindricalFun X ↦ φ.gradientLp q μ)) := rfl

theorem isClosed_cotangentSpace (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] :
    IsClosed (cotangentSpace q hq_top μ : Set (Lp X q μ)) := isClosed_closure

theorem gradientLp_mem_cotangentSpace (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] (φ : CylindricalFun X) :
    φ.gradientLp q μ ∈ cotangentSpace q hq_top μ :=
  subset_closure ⟨φ, rfl⟩

/-- Pointwise `j_q(∇φ)` lies in `Lp X p μ` for any finite measure `μ` and `1 < p < ∞` (where
`q = p / (p - 1)`). -/
theorem CylindricalFun.memLp_hilbertDualityMap_gradient (φ : CylindricalFun X)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤) (μ : Measure X) [IsFiniteMeasure μ] :
    let q_real := p.toReal / (p.toReal - 1)
    MemLp (fun x ↦ hilbertDualityMap q_real (gradient (φ : X → ℝ) x)) p μ := by
  have hp1_real : 1 < p.toReal := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp1
    simpa using h
  set q_real : ℝ := p.toReal / (p.toReal - 1)
  have hq1_real : 1 < q_real := by
    dsimp only [q_real]
    rw [one_lt_div (by linarith)]
    linarith
  obtain ⟨C, hC⟩ := φ.exists_bound_gradient
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine MemLp.of_bound
    ((continuous_hilbertDualityMap hq1_real).comp φ.continuous_gradient).aestronglyMeasurable
    (C ^ (q_real - 1)) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_hilbertDualityMap hq1_real]
  exact Real.rpow_le_rpow (norm_nonneg _) (hC x) (by linarith)

/-- `j_q(∇φ)` viewed as an element of `Lp X p μ`. -/
noncomputable def CylindricalFun.dualityGradientLp (φ : CylindricalFun X)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤) (μ : Measure X) [IsFiniteMeasure μ] :
    Lp X p μ :=
  (φ.memLp_hilbertDualityMap_gradient hp1 hp_top μ).toLp _

theorem CylindricalFun.dualityGradientLp_eq_lpDualityMap (φ : CylindricalFun X)
    {p q : ℝ≥0∞} [hpq : p.HolderConjugate q] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] :
    φ.dualityGradientLp hp1 hp_top μ =
      lpDualityMap p (holderConjugate_gt_one (q := q) hp1 hp_top).1
        (holderConjugate_gt_one (q := q) hp1 hp_top).2 (φ.gradientLp q μ) := by
  have hq := holderConjugate_gt_one (q := q) hp1 hp_top
  have hconj : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq.2
  have hq_eq : p.toReal / (p.toReal - 1) = q.toReal := by
    have := hconj.inv_add_inv_eq_one
    field_simp [hconj.pos.ne', hconj.symm.pos.ne', (by linarith [hconj.lt] : p.toReal - 1 ≠ 0)] at this ⊢
    linarith
  apply Lp.ext
  filter_upwards [(φ.memLp_hilbertDualityMap_gradient hp1 hp_top μ).coeFn_toLp,
    lpDualityMap_ae p hq.1 hq.2 (φ.gradientLp q μ), φ.coeFn_gradientLp q μ] with x h1 h2 h3
  dsimp only [CylindricalFun.dualityGradientLp]
  rw [h1, h2, h3, hq_eq]

/-- **AGS Definition 8.4.1: the tangent space `Tan_μ P_p(X)`**, defined as the `L^p(μ; X)`-closure
of `{j_q(∇φ) : φ ∈ Cyl(X)}` (`1 < p < ∞`, `q = p / (p - 1)`). -/
def tangentSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] : Set (Lp X p μ) :=
  closure (Set.range fun φ : CylindricalFun X ↦ φ.dualityGradientLp hp1 hp_top μ)

theorem isClosed_tangentSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] :
    IsClosed (tangentSpace hp1 hp_top μ) := isClosed_closure

theorem dualityGradientLp_mem_tangentSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] (φ : CylindricalFun X) :
    φ.dualityGradientLp hp1 hp_top μ ∈ tangentSpace hp1 hp_top μ :=
  subset_closure ⟨φ, rfl⟩

/-- **AGS Definition 8.4.1 (equivalent form)**: `Tan_μ P_p(X) = j_q(CoTan_μ P_p(X))`. -/
theorem tangentSpace_eq_image_cotangentSpace {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] :
    tangentSpace hp1 hp_top μ =
      lpDualityMap p (holderConjugate_gt_one (q := q) hp1 hp_top).1
        (holderConjugate_gt_one (q := q) hp1 hp_top).2 ''
          (cotangentSpace q (holderConjugate_gt_one (q := q) hp1 hp_top).2 μ : Set (Lp X q μ)) := by
  have hq := holderConjugate_gt_one (q := q) hp1 hp_top
  let e : Lp X q μ ≃ₜ Lp X p μ := lpDualityHomeomorph p hq.1 hq.2
  have hrange : Set.range (fun φ : CylindricalFun X ↦ φ.dualityGradientLp hp1 hp_top μ) =
      e '' Set.range (fun φ : CylindricalFun X ↦ φ.gradientLp q μ) := by
    ext v
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    constructor
    · rintro ⟨φ, rfl⟩
      exact ⟨φ, (φ.dualityGradientLp_eq_lpDualityMap hp1 hp_top μ).symm⟩
    · rintro ⟨φ, rfl⟩
      exact ⟨φ, φ.dualityGradientLp_eq_lpDualityMap hp1 hp_top μ⟩
  rw [tangentSpace, hrange, ← e.image_closure]
  rfl

/-- `v ∈ Tan_μ P_p(X) ↔ j_p(v) ∈ CoTan_μ P_p(X)`. -/
theorem mem_tangentSpace_iff_lpDualityMap_mem_cotangentSpace {p q : ℝ≥0∞}
    [hpq : p.HolderConjugate q] [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] (v : Lp X p μ) :
    v ∈ tangentSpace hp1 hp_top μ ↔
      lpDualityMap q hp1 hp_top v ∈
        cotangentSpace q (holderConjugate_gt_one (q := q) hp1 hp_top).2 μ := by
  have hq := holderConjugate_gt_one (q := q) hp1 hp_top
  rw [tangentSpace_eq_image_cotangentSpace (q := q) hp1 hp_top μ]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rwa [lpDualityMap_lpDualityMap p hq.1 hq.2 u]
  · intro hv
    exact ⟨lpDualityMap q hp1 hp_top v, hv, lpDualityMap_lpDualityMap q hp1 hp_top v⟩

theorem zero_mem_tangentSpace {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] :
    (0 : Lp X p μ) ∈ tangentSpace hp1 hp_top μ := by
  rw [mem_tangentSpace_iff_lpDualityMap_mem_cotangentSpace (q := q) hp1 hp_top μ,
    lpDualityMap_zero]
  exact Submodule.zero_mem _

theorem smul_mem_tangentSpace {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] {v : Lp X p μ} (hv : v ∈ tangentSpace hp1 hp_top μ)
    (c : ℝ) : c • v ∈ tangentSpace hp1 hp_top μ := by
  rw [mem_tangentSpace_iff_lpDualityMap_mem_cotangentSpace (q := q) hp1 hp_top μ] at hv ⊢
  rw [lpDualityMap_smul]
  exact Submodule.smul_mem _ _ hv

theorem neg_mem_tangentSpace {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] {v : Lp X p μ} (hv : v ∈ tangentSpace hp1 hp_top μ) :
    -v ∈ tangentSpace hp1 hp_top μ := by
  simpa using smul_mem_tangentSpace (q := q) hp1 hp_top μ hv (-1 : ℝ)

end CotangentAndTangent

/-! ### Lemma 8.4.2, Proposition 8.4.3, and Remark 8.4.4 -/

section VariationalSelection

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- Subspace of divergence-free vector fields in `Lp X p μ` (`1 ≤ p`). -/
noncomputable def divFreeSubmodule (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure X) [IsFiniteMeasure μ] :
    Submodule ℝ (Lp X p μ) where
  carrier := {w : Lp X p μ | IsDivFree μ w}
  zero_mem' := by
    refine ⟨(Lp.memLp (0 : Lp X p μ)).integrable (Fact.out : (1 : ℝ≥0∞) ≤ p), fun φ ↦ ?_⟩
    have h0 : (fun x ↦ ⟪gradient (φ : X → ℝ) x, ((0 : Lp X p μ) : X → X) x⟫) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero X p μ] with x hx
      rw [hx, Pi.zero_apply, inner_zero_right]
    rw [integral_congr_ae h0, integral_zero]
  add_mem' := by
    intro w₁ w₂ hw₁ hw₂
    refine ⟨(Lp.memLp (w₁ + w₂)).integrable (Fact.out : (1 : ℝ≥0∞) ≤ p), fun φ ↦ ?_⟩
    obtain ⟨C, hC⟩ := φ.exists_bound_gradient
    have hint : ∀ w : Lp X p μ, Integrable (fun x ↦ ⟪gradient (φ : X → ℝ) x, w x⟫) μ := fun w ↦ by
      have hw1 : Integrable (w : X → X) μ := (Lp.memLp w).integrable (Fact.out : (1 : ℝ≥0∞) ≤ p)
      refine (hw1.norm.const_mul (max 0 C)).mono'
        (continuous_inner.comp_aestronglyMeasurable
          (φ.continuous_gradient.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable w)))
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hC x).trans (le_max_right 0 C)) (norm_nonneg _))
    have hae : (fun x ↦ ⟪gradient (φ : X → ℝ) x, (w₁ + w₂) x⟫) =ᵐ[μ]
        fun x ↦ ⟪gradient (φ : X → ℝ) x, w₁ x⟫ + ⟪gradient (φ : X → ℝ) x, w₂ x⟫ := by
      filter_upwards [Lp.coeFn_add w₁ w₂] with x hx
      rw [hx, Pi.add_apply, inner_add_right]
    rw [integral_congr_ae hae, integral_add (hint w₁) (hint w₂), hw₁.2 φ, hw₂.2 φ, add_zero]
  smul_mem' := by
    intro c w hw
    refine ⟨(Lp.memLp (c • w)).integrable (Fact.out : (1 : ℝ≥0∞) ≤ p), fun φ ↦ ?_⟩
    have hae : (fun x ↦ ⟪gradient (φ : X → ℝ) x, (c • w) x⟫) =ᵐ[μ]
        fun x ↦ c * ⟪gradient (φ : X → ℝ) x, w x⟫ := by
      filter_upwards [Lp.coeFn_smul c w] with x hx
      rw [hx, Pi.smul_apply, real_inner_smul_right]
    rw [integral_congr_ae hae, integral_const_mul, hw.2 φ, mul_zero]

theorem mem_divFreeSubmodule_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X} [IsFiniteMeasure μ]
    {w : Lp X p μ} : w ∈ divFreeSubmodule p μ ↔ IsDivFree μ w := Iff.rfl

theorem isClosed_divFreeSubmodule {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (μ : Measure X) [IsFiniteMeasure μ] :
    IsClosed (divFreeSubmodule p μ : Set (Lp X p μ)) := by
  have heq : (divFreeSubmodule p μ : Set (Lp X p μ)) =
      ⋂ φ : CylindricalFun X, {w : Lp X p μ |
        ((innerSL ℝ).lpPairing μ q p (φ.gradientLp q μ)) w = 0} := by
    ext w
    simp only [SetLike.mem_coe, mem_divFreeSubmodule_iff, IsDivFree, Set.mem_iInter,
      Set.mem_ofPred_eq, (innerSL ℝ).lpPairing_eq_integral]
    constructor
    · intro hw φ
      refine (integral_congr_ae ?_).trans (hw.2 φ)
      filter_upwards [φ.coeFn_gradientLp q μ] with x hx
      rw [hx, innerSL_apply_apply]
    · intro h
      refine ⟨(Lp.memLp w).integrable (Fact.out : (1 : ℝ≥0∞) ≤ p), fun φ ↦ ?_⟩
      refine (integral_congr_ae ?_).trans (h φ)
      filter_upwards [φ.coeFn_gradientLp q μ] with x hx
      rw [hx, innerSL_apply_apply]
  rw [heq]
  exact isClosed_iInter fun φ ↦ isClosed_eq ((innerSL ℝ).lpPairing μ q p (φ.gradientLp q μ)).continuous
    continuous_const

/-- **AGS Lemma 8.4.2 (`(8.4.3)` in the cotangent space)**: `u ∈ CoTan_μ P_p(X)` iff
`∫ ⟨u, w⟩ dμ = 0` for every divergence-free `w ∈ L^p(μ; X)`. -/
theorem mem_cotangentSpace_iff_forall_divFree_integral_eq_zero {p q : ℝ≥0∞}
    [hpq : p.HolderConjugate q] [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] (u : Lp X q μ) :
    u ∈ cotangentSpace q (holderConjugate_gt_one (q := q) hp1 hp_top).2 μ ↔
      ∀ w : Lp X p μ, IsDivFree μ w → ∫ x, ⟪u x, w x⟫ ∂μ = 0 := by
  have hq := holderConjugate_gt_one (q := q) hp1 hp_top
  constructor
  · intro hu w hw
    have hcont : Continuous (fun g : Lp X q μ ↦ ∫ x, ⟪g x, w x⟫ ∂μ) := by
      have heq : (fun g : Lp X q μ ↦ ∫ x, ⟪g x, w x⟫ ∂μ) =
          fun g ↦ ((innerSL ℝ).lpPairing μ p q w) g := by
        funext g
        rw [(innerSL ℝ).lpPairing_eq_integral]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
      rw [heq]
      exact ((innerSL ℝ).lpPairing μ p q w).continuous
    have hsub : Set.range (fun φ : CylindricalFun X ↦ φ.gradientLp q μ) ⊆
        {g : Lp X q μ | ∫ x, ⟪g x, w x⟫ ∂μ = 0} := by
      rintro _ ⟨φ, rfl⟩
      simp only [Set.mem_ofPred_eq]
      refine (integral_congr_ae ?_).trans (hw.2 φ)
      filter_upwards [φ.coeFn_gradientLp q μ] with x hx
      rw [hx]
    have hcl := closure_minimal hsub (isClosed_eq hcont continuous_const)
    exact hcl hu
  · intro horth
    by_contra hnot
    -- Apply geometric Hahn–Banach to separate `u` from the closed subspace `cotangentSpace q hq.2 μ`.
    obtain ⟨Λ, c, hΛ_sub, hΛ_u⟩ := geometric_hahn_banach_closed_point
      (cotangentSpace q hq.2 μ).convex (isClosed_cotangentSpace q hq.2 μ) hnot
    have hΛ_zero : ∀ g ∈ cotangentSpace q hq.2 μ, Λ g = 0 := by
      intro g hg
      by_contra hne
      have hscaled : ((c + 1) / Λ g) • g ∈ cotangentSpace q hq.2 μ :=
        Submodule.smul_mem _ _ hg
      have hlt := hΛ_sub _ hscaled
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
      linarith
    have hΛ_u_ne : Λ u ≠ 0 := by
      have h0 : Λ 0 < c := hΛ_sub 0 (Submodule.zero_mem _)
      rw [map_zero] at h0
      linarith
    obtain ⟨w, ⟨hw_rep, -⟩, -⟩ := existsUnique_integral_inner_eq (μ := μ) hp1 hp_top Λ
    have hw_div : IsDivFree μ w := by
      refine ⟨(Lp.memLp w).integrable (Fact.out : (1 : ℝ≥0∞) ≤ p), fun φ ↦ ?_⟩
      have h1 : Λ (φ.gradientLp q μ) = 0 := hΛ_zero _ (gradientLp_mem_cotangentSpace q hq.2 μ φ)
      rw [hw_rep] at h1
      refine (integral_congr_ae ?_).trans h1
      filter_upwards [φ.coeFn_gradientLp q μ] with x hx
      rw [hx, real_inner_comm]
    have hu0 : ∫ x, ⟪u x, w x⟫ ∂μ = 0 := horth w hw_div
    have hΛ_u_eq : Λ u = 0 := by
      rw [hw_rep]
      exact (integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)).trans hu0
    exact hΛ_u_ne hΛ_u_eq

/-- **AGS Lemma 8.4.2 (`(8.4.3)`)**: `v ∈ Tan_μ P_p(X)` iff
`∫ ⟨j_p(v), w⟩ dμ = 0` for every divergence-free `w ∈ L^p(μ; X)`. -/
theorem mem_tangentSpace_iff_forall_divFree_integral_eq_zero {p q : ℝ≥0∞}
    [hpq : p.HolderConjugate q] [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] (v : Lp X p μ) :
    v ∈ tangentSpace hp1 hp_top μ ↔
      ∀ w : Lp X p μ, IsDivFree μ w → ∫ x, ⟪hilbertDualityMap p.toReal (v x), w x⟫ ∂μ = 0 := by
  rw [mem_tangentSpace_iff_lpDualityMap_mem_cotangentSpace (q := q) hp1 hp_top μ,
    mem_cotangentSpace_iff_forall_divFree_integral_eq_zero (p := p) (q := q) hp1 hp_top μ]
  refine forall₂_congr fun w _ ↦ ?_
  have heq : ∫ x, ⟪(lpDualityMap q hp1 hp_top v) x, w x⟫ ∂μ =
      ∫ x, ⟪hilbertDualityMap p.toReal (v x), w x⟫ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [lpDualityMap_ae q hp1 hp_top v] with x hx
    rw [hx]
  rw [heq]

/-- **AGS Lemma 8.4.2 (`(8.4.1)`)**: `v ∈ Tan_μ P_p(X)` iff
`‖v + w‖_{L^p(μ; X)} ≥ ‖v‖_{L^p(μ; X)}` for every divergence-free `w ∈ L^p(μ; X)`. -/
theorem mem_tangentSpace_iff_forall_divFree_norm_le {p q : ℝ≥0∞}
    [hpq : p.HolderConjugate q] [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] (v : Lp X p μ) :
    v ∈ tangentSpace hp1 hp_top μ ↔
      ∀ w : Lp X p μ, IsDivFree μ w → ‖v‖ ≤ ‖v + w‖ := by
  rw [mem_tangentSpace_iff_forall_divFree_integral_eq_zero (q := q) hp1 hp_top μ]
  constructor
  · intro h w hw
    have h0 := (forall_norm_le_add_smul_iff_integral_inner_eq_zero hp1 hp_top v w).2 (h w hw)
    simpa using h0 1
  · intro h w hw
    simp only [hilbertDualityMap]
    rw [← forall_norm_le_add_smul_iff_integral_inner_eq_zero hp1 hp_top v w]
    intro t
    exact h (t • w) ((divFreeSubmodule p μ).smul_mem t hw)

/-- **AGS Lemma 8.4.2 (existence and uniqueness of `Π(v)`)**: in the equivalence class of `v` modulo
divergence-free vector fields, there exists a unique element `u ∈ Tan_μ P_p(X)`; it is the unique
element of minimal `L^p(μ; X)`-norm in `v + DivFree`. -/
theorem existsUnique_tangent_in_divFree_coset {p q : ℝ≥0∞}
    [hpq : p.HolderConjugate q] [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] (v : Lp X p μ) :
    ∃! u : Lp X p μ,
      u ∈ tangentSpace hp1 hp_top μ ∧ IsDivFree μ ((v - u : Lp X p μ) : X → X) ∧
      ∀ w : Lp X p μ, IsDivFree μ w → ‖u‖ ≤ ‖v + w‖ := by
  have : UniformConvexSpace (Lp X p μ) := uniformConvexSpace_Lp hp1 hp_top
  obtain ⟨w₀, ⟨hw₀_mem, hw₀_min⟩, hw₀_uniq⟩ :=
    existsUnique_dist_eq_iInf_of_isClosed_convex
      ⟨(0 : Lp X p μ), (divFreeSubmodule p μ).zero_mem⟩
      (isClosed_divFreeSubmodule (q := q) μ)
      (divFreeSubmodule p μ).convex v
  set u : Lp X p μ := v - w₀
  have hvu : v - u = w₀ := sub_sub_cancel v w₀
  have hu_min : ∀ w : Lp X p μ, IsDivFree μ w → ‖u‖ ≤ ‖v + w‖ := fun w hw ↦ by
    have hneg : -w ∈ divFreeSubmodule p μ :=
      (divFreeSubmodule p μ).neg_mem ((mem_divFreeSubmodule_iff).2 hw)
    simpa [u, sub_neg_eq_add] using hw₀_min (-w) hneg
  have hu_tan : u ∈ tangentSpace hp1 hp_top μ := by
    rw [mem_tangentSpace_iff_forall_divFree_norm_le (q := q) hp1 hp_top μ]
    intro w hw
    have hmem : w - w₀ ∈ divFreeSubmodule p μ :=
      (divFreeSubmodule p μ).sub_mem ((mem_divFreeSubmodule_iff).2 hw) hw₀_mem
    have hadd : u + w = v + (w - w₀) := by dsimp only [u]; abel
    rw [hadd]
    exact hu_min (w - w₀) ((mem_divFreeSubmodule_iff).1 hmem)
  have hu_div : IsDivFree μ ((v - u : Lp X p μ) : X → X) := by
    rw [hvu]; exact (mem_divFreeSubmodule_iff).1 hw₀_mem
  refine ⟨u, ⟨hu_tan, hu_div, hu_min⟩, ?_⟩
  rintro u' ⟨hu'_tan, hu'_div, -⟩
  have hw'_mem : v - u' ∈ divFreeSubmodule p μ := (mem_divFreeSubmodule_iff).2 hu'_div
  have hw'_min : ∀ y ∈ (divFreeSubmodule p μ : Set (Lp X p μ)), ‖v - (v - u')‖ ≤ ‖v - y‖ := by
    intro y hy
    rw [sub_sub_cancel]
    have hdiff : (v - u') - y ∈ divFreeSubmodule p μ := (divFreeSubmodule p μ).sub_mem hw'_mem hy
    have heq : v - y = u' + ((v - u') - y) := by abel
    rw [heq]
    exact (mem_tangentSpace_iff_forall_divFree_norm_le (q := q) hp1 hp_top μ u').1 hu'_tan _
      ((mem_divFreeSubmodule_iff).1 hdiff)
  have hw'_eq : v - u' = w₀ := hw₀_uniq (v - u') ⟨hw'_mem, hw'_min⟩
  have : u' = v - w₀ := by rw [← hw'_eq, sub_sub_cancel]
  exact this

/-- **AGS Lemma 8.4.2: the nonlinear tangent projection `Π : L^p(μ; X) → Tan_μ P_p(X)`**. -/
noncomputable def tangentProj {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] (v : Lp X p μ) : Lp X p μ :=
  (existsUnique_tangent_in_divFree_coset (q := q) hp1 hp_top μ v).choose

theorem tangentProj_mem_tangentSpace {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] (v : Lp X p μ) :
    tangentProj (q := q) hp1 hp_top μ v ∈ tangentSpace hp1 hp_top μ :=
  (existsUnique_tangent_in_divFree_coset (q := q) hp1 hp_top μ v).choose_spec.1.1

theorem sub_tangentProj_isDivFree {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] (v : Lp X p μ) :
    IsDivFree μ ((v - tangentProj (q := q) hp1 hp_top μ v : Lp X p μ) : X → X) :=
  (existsUnique_tangent_in_divFree_coset (q := q) hp1 hp_top μ v).choose_spec.1.2.1

theorem norm_tangentProj_le {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] (v : Lp X p μ) {w : Lp X p μ} (hw : IsDivFree μ w) :
    ‖tangentProj (q := q) hp1 hp_top μ v‖ ≤ ‖v + w‖ :=
  (existsUnique_tangent_in_divFree_coset (q := q) hp1 hp_top μ v).choose_spec.1.2.2 w hw

theorem eq_tangentProj_of_mem_tangentSpace {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] {v u : Lp X p μ}
    (hu_tan : u ∈ tangentSpace hp1 hp_top μ) (hdiv : IsDivFree μ ((v - u : Lp X p μ) : X → X)) :
    u = tangentProj (q := q) hp1 hp_top μ v := by
  refine (existsUnique_tangent_in_divFree_coset (q := q) hp1 hp_top μ v).choose_spec.2 u
    ⟨hu_tan, hdiv, fun w hw ↦ ?_⟩
  have hmem : (v - u) + w ∈ divFreeSubmodule p μ :=
    (divFreeSubmodule p μ).add_mem ((mem_divFreeSubmodule_iff).2 hdiv) ((mem_divFreeSubmodule_iff).2 hw)
  have heq : v + w = u + ((v - u) + w) := by abel
  rw [heq]
  exact (mem_tangentSpace_iff_forall_divFree_norm_le (q := q) hp1 hp_top μ u).1 hu_tan _
    ((mem_divFreeSubmodule_iff).1 hmem)

theorem tangentProj_eq_self_iff {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] (v : Lp X p μ) :
    tangentProj (q := q) hp1 hp_top μ v = v ↔ v ∈ tangentSpace hp1 hp_top μ := by
  constructor
  · intro h; rw [← h]; exact tangentProj_mem_tangentSpace (q := q) hp1 hp_top μ v
  · intro hv
    have h0 : IsDivFree μ ((v - v : Lp X p μ) : X → X) := by
      rw [sub_self]
      exact (mem_divFreeSubmodule_iff).1 (divFreeSubmodule p μ).zero_mem
    exact (eq_tangentProj_of_mem_tangentSpace (q := q) hp1 hp_top μ hv h0).symm

/-- **AGS Lemma 8.4.2 (`(8.4.2)`)**: `∫ ⟨j_p(v), w - Π(w)⟩ dμ = 0` for all `v ∈ Tan_μ P_p(X)`
and `w ∈ L^p(μ; X)`. -/
theorem integral_inner_hilbertDualityMap_sub_tangentProj {p q : ℝ≥0∞}
    [hpq : p.HolderConjugate q] [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] {v : Lp X p μ} (hv : v ∈ tangentSpace hp1 hp_top μ)
    (w : Lp X p μ) :
    ∫ x, ⟪hilbertDualityMap p.toReal (v x), (w - tangentProj (q := q) hp1 hp_top μ w) x⟫ ∂μ = 0 :=
  (mem_tangentSpace_iff_forall_divFree_integral_eq_zero (q := q) hp1 hp_top μ v).1 hv _
    (sub_tangentProj_isDivFree (q := q) hp1 hp_top μ w)

/-- **AGS Proposition 8.4.3 (characterization of divergence-free fields)**:
`∇ · (w μ) = 0` iff `‖v - w‖_{L^p(μ; X)} ≥ ‖v‖_{L^p(μ; X)}` for every `v ∈ Tan_μ P_p(X)`. -/
theorem isDivFree_iff_forall_tangent_norm_le {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] (w : Lp X p μ) :
    IsDivFree μ w ↔ ∀ v ∈ tangentSpace hp1 hp_top μ, ‖v‖ ≤ ‖v - w‖ := by
  have hq := holderConjugate_gt_one (q := q) hp1 hp_top
  constructor
  · intro hw v hv
    have hneg : IsDivFree μ ((-w : Lp X p μ) : X → X) :=
      (mem_divFreeSubmodule_iff).1 ((divFreeSubmodule p μ).neg_mem ((mem_divFreeSubmodule_iff).2 hw))
    simpa [sub_eq_add_neg] using
      (mem_tangentSpace_iff_forall_divFree_norm_le (q := q) hp1 hp_top μ v).1 hv (-w) hneg
  · intro hle
    have horth : ∀ v ∈ tangentSpace hp1 hp_top μ,
        ∫ x, ⟪hilbertDualityMap p.toReal (v x), w x⟫ ∂μ = 0 := by
      intro v hv
      simp only [hilbertDualityMap]
      rw [← forall_norm_le_add_smul_iff_integral_inner_eq_zero hp1 hp_top v w]
      intro t
      rcases eq_or_ne t 0 with rfl | ht
      · simp
      · have htv : (-t⁻¹) • v ∈ tangentSpace hp1 hp_top μ :=
          smul_mem_tangentSpace (q := q) hp1 hp_top μ hv (-t⁻¹)
        have h := hle _ htv
        have h1 : (-t⁻¹) • v - w = (-t⁻¹) • (v + t • w) := by
          rw [smul_add, smul_smul, neg_mul, inv_mul_cancel₀ ht, neg_one_smul, sub_eq_add_neg]
        rw [h1, norm_smul, norm_smul] at h
        exact le_of_mul_le_mul_left h (norm_pos_iff.2 (neg_ne_zero.2 (inv_ne_zero ht)))
    refine ⟨(Lp.memLp w).integrable (Fact.out : (1 : ℝ≥0∞) ≤ p), fun φ ↦ ?_⟩
    have hv_tan := dualityGradientLp_mem_tangentSpace hp1 hp_top μ φ
    have h0 := horth _ hv_tan
    have hconj : p.toReal.HolderConjugate q.toReal :=
      ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq.2
    refine (integral_congr_ae ?_).trans h0
    have heq := φ.dualityGradientLp_eq_lpDualityMap (q := q) hp1 hp_top μ
    filter_upwards [φ.coeFn_gradientLp q μ,
      lpDualityMap_ae p hq.1 hq.2 (φ.gradientLp q μ)] with x hgx hdu
    rw [heq, hdu, hgx, hilbertDualityMap_hilbertDualityMap hconj.symm]

/-- **AGS Proposition 8.4.3 (strictness)**: if `∇ · (w μ) = 0` and `‖v - w‖_{L^p} = ‖v‖_{L^p}`
for some `v ∈ Tan_μ P_p(X)`, then `w = 0`. -/
theorem eq_zero_of_isDivFree_of_norm_sub_eq {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] {w v : Lp X p μ}
    (hw : IsDivFree μ w) (hv : v ∈ tangentSpace hp1 hp_top μ) (heq : ‖v - w‖ = ‖v‖) :
    w = 0 := by
  have : UniformConvexSpace (Lp X p μ) := uniformConvexSpace_Lp hp1 hp_top
  obtain ⟨w₀, ⟨-, -⟩, hw₀_uniq⟩ :=
    existsUnique_dist_eq_iInf_of_isClosed_convex
      ⟨(0 : Lp X p μ), (divFreeSubmodule p μ).zero_mem⟩
      (isClosed_divFreeSubmodule (q := q) μ)
      (divFreeSubmodule p μ).convex v
  have hmin0 : ∀ y ∈ (divFreeSubmodule p μ : Set (Lp X p μ)), ‖v - 0‖ ≤ ‖v - y‖ := fun y hy ↦ by
    rw [sub_zero]
    exact (isDivFree_iff_forall_tangent_norm_le (q := q) hp1 hp_top μ y).1
      ((mem_divFreeSubmodule_iff).1 hy) v hv
  have hminw : ∀ y ∈ (divFreeSubmodule p μ : Set (Lp X p μ)), ‖v - w‖ ≤ ‖v - y‖ := fun y hy ↦ by
    rw [heq]
    exact (isDivFree_iff_forall_tangent_norm_le (q := q) hp1 hp_top μ y).1
      ((mem_divFreeSubmodule_iff).1 hy) v hv
  have h0eq : (0 : Lp X p μ) = w₀ := hw₀_uniq 0 ⟨(divFreeSubmodule p μ).zero_mem, hmin0⟩
  have hweq : w = w₀ := hw₀_uniq w ⟨(mem_divFreeSubmodule_iff).2 hw, hminw⟩
  exact hweq.trans h0eq.symm

/-- For `p = 2`, `Tan_μ P_2(X)` is a closed linear subspace of `Lp X 2 μ`, equal to `CoTan_μ P_2(X)`. -/
noncomputable def tangentSpaceTwoSubmodule (μ : Measure X) [IsFiniteMeasure μ] :
    Submodule ℝ (Lp X 2 μ) :=
  cotangentSpace 2 (by norm_num) μ

theorem coe_tangentSpaceTwoSubmodule (μ : Measure X) [IsFiniteMeasure μ] :
    (tangentSpaceTwoSubmodule μ : Set (Lp X 2 μ)) =
      tangentSpace (p := 2) (by norm_num) (by norm_num) μ := by
  have : (2 : ℝ≥0∞).HolderConjugate 2 := by
    refine ENNReal.HolderConjugate.of_toReal ?_
    simpa using Real.HolderConjugate.two_two
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hid : ∀ u : Lp X 2 μ,
      lpDualityMap (p := 2) 2 (by norm_num) (by norm_num) u = u := fun u ↦ by
    apply Lp.ext
    filter_upwards [lpDualityMap_ae (p := 2) 2 (by norm_num) (by norm_num) u] with x hx
    rw [hx, h2, hilbertDualityMap, sub_self, Real.rpow_zero, one_smul]
  rw [tangentSpace_eq_image_cotangentSpace (p := 2) (q := 2) (by norm_num) (by norm_num) μ]
  ext v
  simp only [Set.mem_image, SetLike.mem_coe, tangentSpaceTwoSubmodule]
  constructor
  · intro hv; exact ⟨v, hv, hid v⟩
  · rintro ⟨u, hu, rfl⟩; rwa [hid u]

/-- **AGS Proposition 8.4.3 (`(8.4.4)`)**: for `p = 2`, the orthogonal complement of `Tan_μ P_2(X)`
in `L^2(μ; X)` is precisely the space of divergence-free vector fields. -/
theorem mem_orthogonal_tangentSpaceTwo_iff (μ : Measure X) [IsFiniteMeasure μ] (w : Lp X 2 μ) :
    w ∈ (tangentSpaceTwoSubmodule μ)ᗮ ↔ IsDivFree μ w := by
  have : (2 : ℝ≥0∞).HolderConjugate 2 := by
    refine ENNReal.HolderConjugate.of_toReal ?_
    simpa using Real.HolderConjugate.two_two
  rw [Submodule.mem_orthogonal]
  constructor
  · intro horth
    refine ⟨(Lp.memLp w).integrable (by norm_num), fun φ ↦ ?_⟩
    have h0 := horth (φ.gradientLp 2 μ) (gradientLp_mem_cotangentSpace 2 (by norm_num) μ φ)
    rw [L2.inner_def] at h0
    refine (integral_congr_ae ?_).trans h0
    filter_upwards [φ.coeFn_gradientLp 2 μ] with x hx
    rw [hx]
  · intro hw u hu
    rw [L2.inner_def]
    exact (mem_cotangentSpace_iff_forall_divFree_integral_eq_zero (p := 2) (q := 2)
      (by norm_num) (by norm_num) μ u).1 hu w hw

/-- **AGS Remark 8.4.4**: `Π` induces a canonical bijection between `Tan_μ P_p(X)` and the quotient
`L^p(μ; X) / DivFree`. -/
noncomputable def tangentSpaceEquivQuotient {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] :
    tangentSpace hp1 hp_top μ ≃ (Lp X p μ ⧸ divFreeSubmodule p μ) where
  toFun v := Submodule.Quotient.mk v.1
  invFun := Quotient.lift
    (fun v ↦ ⟨tangentProj (q := q) hp1 hp_top μ v, tangentProj_mem_tangentSpace (q := q) hp1 hp_top μ v⟩)
    (fun v₁ v₂ hrel ↦ by
      apply Subtype.ext
      change tangentProj (q := q) hp1 hp_top μ v₁ = tangentProj (q := q) hp1 hp_top μ v₂
      have hdiff : v₁ - v₂ ∈ divFreeSubmodule p μ := (Submodule.quotientRel_def _).1 hrel
      have hdiv : IsDivFree μ ((v₂ - tangentProj (q := q) hp1 hp_top μ v₁ : Lp X p μ) : X → X) := by
        have h1 : v₁ - tangentProj (q := q) hp1 hp_top μ v₁ ∈ divFreeSubmodule p μ :=
          (mem_divFreeSubmodule_iff).2 (sub_tangentProj_isDivFree (q := q) hp1 hp_top μ v₁)
        have heq : v₂ - tangentProj (q := q) hp1 hp_top μ v₁ =
            (v₁ - tangentProj (q := q) hp1 hp_top μ v₁) - (v₁ - v₂) := by abel
        rw [heq]
        exact (mem_divFreeSubmodule_iff).1 ((divFreeSubmodule p μ).sub_mem h1 hdiff)
      exact eq_tangentProj_of_mem_tangentSpace (q := q) hp1 hp_top μ
        (tangentProj_mem_tangentSpace (q := q) hp1 hp_top μ v₁) hdiv)
  left_inv v := by
    apply Subtype.ext
    exact (tangentProj_eq_self_iff (q := q) hp1 hp_top μ v.1).2 v.2
  right_inv := by
    refine Quotient.ind fun v ↦ ?_
    change Submodule.Quotient.mk (tangentProj (q := q) hp1 hp_top μ v) = Submodule.Quotient.mk v
    rw [Submodule.Quotient.eq]
    have h : v - tangentProj (q := q) hp1 hp_top μ v ∈ divFreeSubmodule p μ :=
      (mem_divFreeSubmodule_iff).2 (sub_tangentProj_isDivFree (q := q) hp1 hp_top μ v)
    simpa [neg_sub] using (divFreeSubmodule p μ).neg_mem h

end VariationalSelection

end GradientFlows
