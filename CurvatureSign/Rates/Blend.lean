module

/- Part of the formalisation of the CurvatureSign project:
   The χ-blend lemma for Proposition `p:rate-M` (Section `s:rates`): combining a backward
   geometric excess bound on `{χ < 1}` with a forward semiconcavity/LAC bound on `{χ > 0}`
   using a common observer geodesic, together with geometric discharges from `CAT(0)`,
   `CBB(0)`, and local semiconcavity + LAC.
   Written by antigravity (Google) under the direction of Vaios Laschos. -/

public import CurvatureSign.Rates.RateM
public import CurvatureSign.Metric.Split
public import MetricGeometry.CBB0

/-!
# Lemma `l:blend`: Blending backward and forward geometric bounds

Paper: Section `s:rates`, Proposition `p:rate-M` and Lemma `l:blend`.

Using a single observer geodesic `η` from `x` to `v` in both branches, the `χ`-weighted
comparison hypothesis of `p_rate_M` follows by convex combination with weights `1 - χ(x)` and
`χ(x)` from:
* a backward geometric cubic-excess bound on `{χ < 1}`;
* a forward geometric cubic-excess bound (with turn defect `d(x, v) Δ(ξ, ζ)`) on `{χ > 0}`.

Because `upProd_le_barDelta` holds universally on any metric space via
`EVIPaper.Sec5.cp_firstvar_eventually`, the Lean statements below only require the weaker
forward-patch membership (`ζ([0, 1]) ⊆ K_cbb` and `v ∈ K_cbb`, without requiring `a`, `ξ`, or
`η` to remain inside the CBB patch).

## Contents

* `upProd_le_barDelta` — universal first-variation link `⟨ξ, η⟩_up ≤ δ̄_a(η)` on any
  metric space, via `EVIPaper.Sec5.cp_firstvar_eventually`.
* `one_sub_sq_div_two_le_cos`, `one_sub_sq_div_two_le_z_cot`, `zCoth`, `one_le_zCoth`,
  `zCoth_sub_one_le` — the elementary model-space bounds `1 - z²/2 ≤ cos z ≤ z cot z` on
  `(0, π/2]` and `z coth z - 1 ≤ z²/3` on `[0, ∞)`.
* `blend_pointwise`, `blend_pointwise_upProd`, `p_rate_M_of_blend` — abstract convex combination
  of backward and forward cubic-excess bounds with `K₀ = max K_back K_fwd`, feeding `p_rate_M`.
* `l_blend_pointwise`, `l_blend` — Lemma `l:blend` with exact constant `K₀ = D * max (κ/4) (μ/6)`
  from the backward `(κ/4) s_a² (s_a + r)²` bound and forward `zCoth`-semiconcavity + `LAC`.
* `backward_of_cat0`, `forward_of_semiconcave_lac`, `forward_of_quad_semiconcave_lac`,
  `forward_of_one_semiconcave_lac` — geometric discharges from `CAT0On` and segmentwise
  semiconcavity + `LAC`.
* `cbb0_concaveOn_of_subset` — segmentwise `1`-semiconcavity of `½ d²(·, v)` along any geodesic
  contained in a (possibly closed) `CBB0 K` patch with `v ∈ K`.
* `cbb0_lac_of_open`, `cbb0_geomHyp_of_open`, `cbb0_geomHyp` — discharge of `LAC` and
  `GeomHyp 1` from `MetricGeometry.CBB0` on any open geodesically convex patch `K` (and
  globally on `X`).
* `blend_of_cat0_semiconcave`, `blend_of_cat0_cbb0_lac`, `blend_of_cat0_cbb0`,
  `p_rate_M_of_cat0_cbb0_lac_blend`, `p_rate_M_of_cat0_cbb0_blend` — fully discharged `CAT(0)` /
  `CBB(0)` blends (both for node-dependent possibly closed patches with ambient `LAC` and for
  open geodesically convex patches) feeding directly into `p_rate_M`.

## Scope of the geometric discharges

The public libraries currently provide `CAT0On` (`CurvatureSign.Metric.Split`), `CBB0`
(`MetricGeometry.CBB0`), and segmentwise `κ`-semiconcavity + `LAC`
(`EVIPaper.Found.G.Geometry`). Positive upper curvature `CAT(κ)` (`κ > 0`, spherical comparison
and `z cot z` Hessian lower bound) and negative Alexandrov lower curvature `CBB(-μ)` (`μ > 0`,
hyperbolic comparison and `z coth z`-semiconcavity + `LAC`) are not yet in the public library;
they enter `l_blend_pointwise` / `l_blend` and `blend_pointwise` / `p_rate_M_of_blend` directly
through their stated geometric hypotheses.
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology
open EVIPaper.Sec2 EVIPaper.Sec5
open MetricFlows
open MetricGeometry

/-! ### Section 1: Universal first-variation link and model-space elementary bounds -/

section FirstVariation

variable {X : Type*} [MetricSpace X]

/-- Upper bound on `(F_a(η 0) - F_a(η s)) / s` along a geodesic `η` for `s ∈ (0, 1]`. -/
private theorem barDelta_quot_le {a : X} {η : ℝ → X} (hη : IsGeodesic η) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    (Fsq a (η 0) - Fsq a (η s)) / s ≤ dist (η 0) a * dist (η 0) (η 1) := by
  have hs0 : 0 < s := hs.1
  have htri : dist (η 0) a ≤ dist (η s) a + s * dist (η 0) (η 1) := by
    have h1 := dist_triangle (η 0) (η s) a
    rw [hη.dist_zero_left ⟨hs.1.le, hs.2⟩] at h1
    linarith
  have hdiff : dist (η 0) a - dist (η s) a ≤ s * dist (η 0) (η 1) := by linarith
  have hsum : dist (η 0) a + dist (η s) a ≤ 2 * dist (η 0) a + s * dist (η 0) (η 1) := by
    have h1 := dist_triangle (η s) (η 0) a
    rw [dist_comm (η s) (η 0), hη.dist_zero_left ⟨hs.1.le, hs.2⟩] at h1
    linarith
  have hsq : dist (η 0) a ^ 2 - dist (η s) a ^ 2 ≤
      2 * s * dist (η 0) a * dist (η 0) (η 1) := by
    have hge : 0 ≤ dist (η 0) a - s * dist (η 0) (η 1) ∨
        dist (η 0) a - s * dist (η 0) (η 1) < 0 := le_or_gt 0 _
    rcases hge with h1 | h1
    · have h2 : (dist (η 0) a - s * dist (η 0) (η 1)) ^ 2 ≤ dist (η s) a ^ 2 :=
        pow_le_pow_left₀ h1 (by linarith) 2
      nlinarith [sq_nonneg (s * dist (η 0) (η 1))]
    · nlinarith [sq_nonneg (dist (η s) a), dist_nonneg (x := η 0) (y := a),
        mul_nonneg hs0.le (dist_nonneg (x := η 0) (y := η 1))]
  rw [div_le_iff₀ hs0]
  unfold Fsq
  linarith

/-- **Universal first-variation link**: for geodesics `ξ` from `x` to `a` and `η` from `x` to `v`
on any pseudometric space (including zero-length sides), `⟨ξ, η⟩_up ≤ δ̄_a(η)`. -/
theorem upProd_le_barDelta {a x v : X} {ξ η : ℝ → X}
    (hξ : IsGeodesicBetween ξ x a) (hη : IsGeodesicBetween η x v) :
    upProd ξ η ≤ barDelta a η := by
  have hξ' : IsGeodesicBetween ξ (η 0) a := by rw [hη.2.1]; exact hξ
  have hbd_le : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      (fun s : ℝ => (Fsq a (η 0) - Fsq a (η s)) / s) :=
    ⟨dist (η 0) a * dist (η 0) (η 1),
      Filter.eventually_map.2
        (Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun _ hs =>
          barDelta_quot_le hη.1 hs)⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      upProd ξ η - ε ≤ (Fsq a (η 0) - Fsq a (η s)) / s := by
    have hfv := cp_firstvar_eventually hη.1 hξ' hε
    rw [upProd_comm η ξ] at hfv
    filter_upwards [hfv] with s hs
    have halg : (Fsq a (η 0) - Fsq a (η s)) / s =
        -((dist (η s) a ^ 2 - dist (η 0) a ^ 2) / (2 * s)) := by
      unfold Fsq; ring
    linarith
  have hle : upProd ξ η - ε ≤ barDelta a η :=
    Filter.le_limsup_of_frequently_le hev.frequently hbd_le
  linarith

end FirstVariation

section ElementaryBounds

/-- `1 - z² / 2 ≤ cos z` for all `z ≥ 0` (via monotonicity of `cos z - (1 - z² / 2)`). -/
theorem one_sub_sq_div_two_le_cos {z : ℝ} (hz : 0 ≤ z) :
    1 - z ^ 2 / 2 ≤ Real.cos z := by
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt f (t - Real.sin t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => Real.cos s) (-Real.sin t) t := Real.hasDerivAt_cos t
    have h2 : HasDerivAt (fun s : ℝ => (1 : ℝ) - s ^ 2 / 2) (0 - (2 * t ^ 1) / 2) t :=
      (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)
    have h3 : HasDerivAt f (-Real.sin t - (0 - (2 * t ^ 1) / 2)) t := h1.sub h2
    convert h3 using 1
    ring
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t).deriv]
        have ht0 : 0 ≤ t := by
          rw [interior_Ici] at ht; exact ht.le
        linarith [Real.sin_le ht0])
  have h0 : f 0 ≤ f z := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hz hz
  simp only [f, Real.cos_zero, sq, zero_mul, zero_div, sub_zero, sub_self] at h0
  linarith

/-- On `(0, π / 2]`, `1 - z² / 2 ≤ cos z ≤ z cot z`. -/
theorem one_sub_sq_div_two_le_z_cot {z : ℝ} (hz0 : 0 < z) (hzpi : z ≤ Real.pi / 2) :
    1 - z ^ 2 / 2 ≤ z * Real.cos z / Real.sin z := by
  have hsin_pos : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz0 (by linarith [Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos z :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hzpi⟩
  have h1 : 1 - z ^ 2 / 2 ≤ Real.cos z := one_sub_sq_div_two_le_cos hz0.le
  have h2 : Real.cos z ≤ z * Real.cos z / Real.sin z := by
    rw [le_div_iff₀ hsin_pos]
    have hsin_le : Real.sin z ≤ z := Real.sin_le hz0.le
    nlinarith
  exact h1.trans h2

/-- Model hyperbolic semiconcavity factor `z coth z` (interpreted as `1` at `z = 0`). -/
noncomputable def zCoth (z : ℝ) : ℝ :=
  if z = 0 then 1 else z * Real.cosh z / Real.sinh z

@[simp] theorem zCoth_zero : zCoth 0 = 1 := by simp [zCoth]

/-- For `z ≥ 0`, `sinh z ≤ z cosh z`. -/
private theorem sinh_le_mul_cosh {z : ℝ} (hz : 0 ≤ z) :
    Real.sinh z ≤ z * Real.cosh z := by
  let f : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hderiv : ∀ t : ℝ, HasDerivAt f (t * Real.sinh t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    have h2 : HasDerivAt (fun s : ℝ => Real.sinh s) (Real.cosh t) t := Real.hasDerivAt_sinh t
    have h3 : HasDerivAt f (1 * Real.cosh t + t * Real.sinh t - Real.cosh t) t := h1.sub h2
    convert h3 using 1
    ring
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t).deriv]
        have ht0 : 0 ≤ t := by rw [interior_Ici] at ht; exact ht.le
        exact mul_nonneg ht0 (Real.sinh_nonneg_iff.2 ht0))
  have h0 : f 0 ≤ f z := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hz hz
  simp only [f, zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

/-- For `z ≥ 0`, `1 ≤ zCoth z`. -/
theorem one_le_zCoth {z : ℝ} (hz : 0 ≤ z) : 1 ≤ zCoth z := by
  unfold zCoth
  by_cases h0 : z = 0
  · simp [h0]
  · rw [ite_eq_right h0, one_le_div (Real.sinh_pos_iff.2 (lt_of_le_of_ne hz (Ne.symm h0)))]
    exact sinh_le_mul_cosh hz

/-- For `z ≥ 0`, `zCoth z - 1 ≤ z² / 3` (via the derivative `z (z cosh z - sinh z) ≥ 0` of
`(3 + z²) sinh z - 3 z cosh z`). -/
theorem zCoth_sub_one_le {z : ℝ} (hz : 0 ≤ z) : zCoth z - 1 ≤ z ^ 2 / 3 := by
  unfold zCoth
  by_cases h0 : z = 0
  · simp [h0]
  · rw [ite_eq_right h0]
    have hzpos : 0 < z := lt_of_le_of_ne hz (Ne.symm h0)
    have hsinh : 0 < Real.sinh z := Real.sinh_pos_iff.2 hzpos
    let g : ℝ → ℝ := fun t => (3 + t ^ 2) * Real.sinh t - 3 * t * Real.cosh t
    have hderiv : ∀ t : ℝ, HasDerivAt g (t * (t * Real.cosh t - Real.sinh t)) t := fun t => by
      have hp : HasDerivAt (fun s : ℝ => (3 : ℝ) + s ^ 2) (0 + 2 * t ^ 1) t :=
        (hasDerivAt_const t (3 : ℝ)).add (hasDerivAt_pow 2 t)
      have h1 : HasDerivAt (fun s : ℝ => ((3 : ℝ) + s ^ 2) * Real.sinh s)
          ((0 + 2 * t ^ 1) * Real.sinh t + (3 + t ^ 2) * Real.cosh t) t :=
        hp.mul (Real.hasDerivAt_sinh t)
      have hq : HasDerivAt (fun s : ℝ => (3 : ℝ) * s) (3 * 1) t :=
        (hasDerivAt_id t).const_mul (3 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ => (3 : ℝ) * s * Real.cosh s)
          ((3 * 1) * Real.cosh t + (3 * t) * Real.sinh t) t :=
        hq.mul (Real.hasDerivAt_cosh t)
      have h3 : HasDerivAt g
          (((0 + 2 * t ^ 1) * Real.sinh t + (3 + t ^ 2) * Real.cosh t) -
            ((3 * 1) * Real.cosh t + (3 * t) * Real.sinh t)) t := h1.sub h2
      convert h3 using 1
      ring
    have hmono : MonotoneOn g (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hderiv t).deriv]
          have ht0 : 0 ≤ t := by rw [interior_Ici] at ht; exact ht.le
          exact mul_nonneg ht0 (sub_nonneg.2 (sinh_le_mul_cosh ht0)))
    have h0g : g 0 ≤ g z := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hz hz
    simp only [g, Real.sinh_zero, mul_zero, zero_mul, sub_self] at h0g
    rw [sub_le_iff_le_add, div_le_iff₀ hsinh]
    linarith

end ElementaryBounds

/-! ### Section 2: Abstract `χ`-blend lemma and plug-in to Proposition `p:rate-M` -/

section AbstractBlend

variable {X : Type*} [MetricSpace X]

/-- **Pointwise `χ`-blend (in `barDelta` form)**: combining a backward geometric cubic-excess
bound (active when `χ_val < 1`) with a forward geometric cubic-excess bound (active when
`0 < χ_val`), using the same observer geodesic `η`, yields the `χ`-weighted node inequality of
Proposition `p:rate-M` with constant `K₀ = max K_back K_fwd`. -/
theorem blend_pointwise {a x b v : X} {ξ ζ η : ℝ → X} {χ_val K_back K_fwd : ℝ}
    (hχ0 : 0 ≤ χ_val) (hχ1 : χ_val ≤ 1) (hKb : 0 ≤ K_back) (hKf : 0 ≤ K_fwd)
    (hback : χ_val < 1 →
      Fsq v x - Fsq v a + 1 / 2 * dist x a ^ 2 ≤
        barDelta a η + K_back * dist x a * (dist x a + dist x v) ^ 2)
    (hfwd : 0 < χ_val →
      Fsq v b - Fsq v x - 1 / 2 * dist x b ^ 2 ≤
        barDelta a η + dist x v * Real.sqrt (DeltaSq ξ ζ) +
          K_fwd * dist x b * (dist x b + dist x v) ^ 2) :
    (1 - χ_val) * (Fsq v x - Fsq v a + 1 / 2 * dist x a ^ 2) +
      χ_val * (Fsq v b - Fsq v x - 1 / 2 * dist x b ^ 2) ≤
    barDelta a η +
      χ_val * dist x v * Real.sqrt (DeltaSq ξ ζ) +
      max K_back K_fwd * (dist x a + dist x b) * (dist x a + dist x b + dist x v) ^ 2 := by
  set K₀ : ℝ := max K_back K_fwd
  have hK₀ : 0 ≤ K₀ := le_max_of_le_left hKb
  have hK₀f : 0 ≤ K₀ := le_max_of_le_right hKf
  have hda : 0 ≤ dist x a := dist_nonneg
  have hdb : 0 ≤ dist x b := dist_nonneg
  have hdv : 0 ≤ dist x v := dist_nonneg
  have hcub_back :
      K_back * dist x a * (dist x a + dist x v) ^ 2 ≤
        K₀ * (dist x a + dist x b) * (dist x a + dist x b + dist x v) ^ 2 := by
    have h1 : K_back * dist x a ≤ K₀ * (dist x a + dist x b) :=
      mul_le_mul (le_max_left K_back K_fwd) (by linarith) hda hK₀
    have h2 : (dist x a + dist x v) ^ 2 ≤ (dist x a + dist x b + dist x v) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg hK₀ (by linarith))
  have hcub_fwd :
      K_fwd * dist x b * (dist x b + dist x v) ^ 2 ≤
        K₀ * (dist x a + dist x b) * (dist x a + dist x b + dist x v) ^ 2 := by
    have h1 : K_fwd * dist x b ≤ K₀ * (dist x a + dist x b) :=
      mul_le_mul (le_max_right K_back K_fwd) (by linarith) hdb hK₀f
    have h2 : (dist x b + dist x v) ^ 2 ≤ (dist x a + dist x b + dist x v) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg hK₀f (by linarith))
  have hterm_b :
      (1 - χ_val) * (Fsq v x - Fsq v a + 1 / 2 * dist x a ^ 2) ≤
        (1 - χ_val) * (barDelta a η +
          K₀ * (dist x a + dist x b) * (dist x a + dist x b + dist x v) ^ 2) := by
    rcases hχ1.eq_or_lt with rfl | hlt
    · simp
    · exact mul_le_mul_of_nonneg_left ((hback hlt).trans (by linarith)) (sub_nonneg.2 hχ1)
  have hterm_f :
      χ_val * (Fsq v b - Fsq v x - 1 / 2 * dist x b ^ 2) ≤
        χ_val * (barDelta a η + dist x v * Real.sqrt (DeltaSq ξ ζ) +
          K₀ * (dist x a + dist x b) * (dist x a + dist x b + dist x v) ^ 2) := by
    rcases hχ0.eq_or_lt with rfl | hgt
    · simp
    · exact mul_le_mul_of_nonneg_left ((hfwd hgt).trans (by linarith)) hχ0
  linarith

/-- **Pointwise `χ`-blend (in `upProd` form)**: same combination when both geometric inputs are
stated against `⟨ξ, η⟩_up`, lifted to `δ̄_a(η)` via `upProd_le_barDelta`. -/
theorem blend_pointwise_upProd {a x b v : X} {ξ ζ η : ℝ → X} {χ_val K_back K_fwd : ℝ}
    (hξ : IsGeodesicBetween ξ x a) (hη : IsGeodesicBetween η x v)
    (hχ0 : 0 ≤ χ_val) (hχ1 : χ_val ≤ 1) (hKb : 0 ≤ K_back) (hKf : 0 ≤ K_fwd)
    (hback : χ_val < 1 →
      Fsq v x - Fsq v a + 1 / 2 * dist x a ^ 2 ≤
        upProd ξ η + K_back * dist x a * (dist x a + dist x v) ^ 2)
    (hfwd : 0 < χ_val →
      Fsq v b - Fsq v x - 1 / 2 * dist x b ^ 2 ≤
        upProd ξ η + dist x v * Real.sqrt (DeltaSq ξ ζ) +
          K_fwd * dist x b * (dist x b + dist x v) ^ 2) :
    (1 - χ_val) * (Fsq v x - Fsq v a + 1 / 2 * dist x a ^ 2) +
      χ_val * (Fsq v b - Fsq v x - 1 / 2 * dist x b ^ 2) ≤
    barDelta a η +
      χ_val * dist x v * Real.sqrt (DeltaSq ξ ζ) +
      max K_back K_fwd * (dist x a + dist x b) * (dist x a + dist x b + dist x v) ^ 2 := by
  have hup := upProd_le_barDelta hξ hη
  exact blend_pointwise hχ0 hχ1 hKb hKf
    (fun h => (hback h).trans (by linarith))
    (fun h => (hfwd h).trans (by linarith))

end AbstractBlend

section PlugInRateM

variable {X : Type*} [MetricSpace X]

/-- **Proposition `p:rate-M` from separate backward and forward geometric inputs**: if at every
active node and time there is an admissible observer geodesic `η` from `U n` to `u t` satisfying
the backward cubic-excess bound whenever `χ (U n) < 1` and the forward cubic-excess bound
whenever `0 < χ (U n)`, then the `p_rate_M` distance estimate holds with
`K₀ = max K_back K_fwd`. -/
theorem p_rate_M_of_blend {φ : X → EReal} {lam τ T K_back K_fwd : ℝ}
    {U : ℕ → X} {back fwd : ℕ → ℝ → X} {u : ℝ → X} {χ : X → ℝ} {ω_χ : ℝ → ℝ}
    (hT : 0 < T) (hKb : 0 ≤ K_back) (hKf : 0 ≤ K_fwd) (hlsc : LowerSemicontinuous φ)
    (hS : EStanding φ (max (-lam) 0) τ (Nat.ceil (T / τ) + 1) U)
    (hu : IsEVISolution φ lam u) (hustart : StartsAt u (U 0)) (hu0 : u 0 = U 0)
    (hω_mono : MonotoneOn ω_χ (Ici 0)) (hω_nn : ∀ r ≥ 0, 0 ≤ ω_χ r)
    (hχ_range : ∀ n ≤ Nat.ceil (T / τ) + 1, 0 ≤ χ (U n) ∧ χ (U n) ≤ 1)
    (hχ_mod : ∀ n ≤ Nat.ceil (T / τ), |χ (U (n + 1)) - χ (U n)| ≤ ω_χ (dist (U n) (U (n + 1))))
    (hblend : ∀ n : ℕ, 1 ≤ n → n ≤ Nat.ceil (T / τ) →
      ∀ t ∈ Icc (((n - 1 : ℕ) : ℝ) * τ) (min ((n : ℝ) * τ) T),
        ∃ η : ℝ → X, IsGeodesicBetween η (U n) (u t) ∧ EndpointInequality φ lam η ∧
          (χ (U n) < 1 →
            Fsq (u t) (U n) - Fsq (u t) (U (n - 1)) + 1 / 2 * dseq U n ^ 2 ≤
              barDelta (U (n - 1)) η +
                K_back * dseq U n * (dseq U n + dist (U n) (u t)) ^ 2) ∧
          (0 < χ (U n) →
            Fsq (u t) (U (n + 1)) - Fsq (u t) (U n) - 1 / 2 * dseq U (n + 1) ^ 2 ≤
              barDelta (U (n - 1)) η +
                dist (U n) (u t) * Real.sqrt (DeltaSq (back n) (fwd n)) +
                K_fwd * dseq U (n + 1) * (dseq U (n + 1) + dist (U n) (u t)) ^ 2)) :
    let K₀ := max K_back K_fwd
    let L := slopeR φ (U 0)
    let M := rateM_M T lam L
    ∀ t ∈ Icc (0 : ℝ) T,
      dist (pcInterp τ U t) (u t) ≤
        rateM_C1 T lam L K₀ * τ +
        rateM_C2 T lam L K₀ * ω_χ (M * τ) +
        rateM_C3 T lam L K₀ *
          ∑ n ∈ Finset.Icc 1 (Nat.ceil (T / τ)),
            χ (U n) * Real.sqrt (DeltaSq (back n) (fwd n)) := by
  refine p_rate_M hT (le_max_of_le_left hKb) hlsc hS hu hustart hu0 hω_mono hω_nn
    hχ_range hχ_mod ?_
  intro n hn1 hnN t ht
  obtain ⟨η, hη, hconv, hback, hfwd⟩ := hblend n hn1 hnN t ht
  refine ⟨η, hη, hconv, ?_⟩
  have hχn := hχ_range n (by omega)
  have hd_n : dseq U n = dist (U n) (U (n - 1)) := by
    unfold dseq; rw [dist_comm]
  have hd_n1 : dseq U (n + 1) = dist (U n) (U (n + 1)) := by
    unfold dseq; simp
  rw [hd_n] at hback ⊢
  rw [hd_n1] at hfwd ⊢
  exact blend_pointwise hχn.1 hχn.2 hKb hKf hback hfwd

end PlugInRateM

/-! ### Section 3: Geometric discharges from `CAT(0)`, semiconcavity + LAC, and `CBB(0)` -/

section GeometricDischarges

variable {X : Type*} [MetricSpace X]

/-- **Backward discharge on a `CAT(0)` patch**: `CAT0On K` gives the backward geometric excess
bound with `K_back = 0`, via `CurvatureSign.p_cat` and `upProd_le_barDelta`. -/
theorem backward_of_cat0 {K : Set X} (hK : CAT0On K) {a x v : X}
    (ha : a ∈ K) (hx : x ∈ K) (hv : v ∈ K)
    {ξ η : ℝ → X} (hξ : IsGeodesicBetween ξ x a) (hη : IsGeodesicBetween η x v) :
    Fsq v x - Fsq v a + 1 / 2 * dist x a ^ 2 ≤ barDelta a η := by
  have hcat := p_cat hK ha hx hv hξ hη
  have hup := upProd_le_barDelta hξ hη
  linarith

/-- **Forward discharge on a single segment**: `LAC x` and `κ`-semiconcavity of `½ d²(·, v)`
along `ζ` (with `κ ≥ 0`) yield the forward bound with remainder `((κ - 1) / 2) d²(x, b)`, via
`EVIPaper.Sec5.cp_deriv_secant` at `0` and `1` and `upProd_le_barDelta`. -/
theorem forward_of_semiconcave_lac {a x b v : X} {ξ ζ η : ℝ → X} {κ : ℝ}
    (hκ : 0 ≤ κ) (hLAC : LAC x)
    (hξ : IsGeodesicBetween ξ x a) (hζ : IsGeodesicBetween ζ x b) (hη : IsGeodesicBetween η x v)
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun t : ℝ => 1 / 2 * dist (ζ t) v ^ 2 - κ / 2 * dist (ζ 0) (ζ 1) ^ 2 * t ^ 2)) :
    Fsq v b - Fsq v x - 1 / 2 * dist x b ^ 2 ≤
      barDelta a η + dist x v * Real.sqrt (DeltaSq ξ ζ) + (κ - 1) / 2 * dist x b ^ 2 := by
  have hη' : IsGeodesicBetween η (ζ 0) v := by rw [hζ.2.1]; exact hη
  have hLAC' : LAC (ζ 0) := by rw [hζ.2.1]; exact hLAC
  have hξ0 : ξ 0 = ζ 0 := by rw [hξ.2.1, hζ.2.1]
  have hsec := cp_deriv_secant hκ hζ.1 hη' hLAC' hξ.1 hξ0 hconc le_rfl zero_le_one le_rfl
  rw [hζ.2.1, hζ.2.2, DeltaSq_comm] at hsec
  have hup := upProd_le_barDelta hξ hη
  unfold Fsq
  nlinarith

/-- **Forward cubic-excess discharge**: when the segmentwise semiconcavity constant satisfies
`κ ≤ 1 + 2 C_sc (d(x, b) + d(x, v))²` and `d(x, b) ≤ D`, the excess over `κ = 1` contributes at
most `(C_sc * D) d(x, b) (d(x, b) + d(x, v))²`. -/
theorem forward_of_quad_semiconcave_lac {a x b v : X} {ξ ζ η : ℝ → X} {κ C_sc D : ℝ}
    (hκ : 0 ≤ κ) (hC : 0 ≤ C_sc) (hD : dist x b ≤ D)
    (hκ_le : κ ≤ 1 + 2 * C_sc * (dist x b + dist x v) ^ 2) (hLAC : LAC x)
    (hξ : IsGeodesicBetween ξ x a) (hζ : IsGeodesicBetween ζ x b) (hη : IsGeodesicBetween η x v)
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun t : ℝ => 1 / 2 * dist (ζ t) v ^ 2 - κ / 2 * dist (ζ 0) (ζ 1) ^ 2 * t ^ 2)) :
    Fsq v b - Fsq v x - 1 / 2 * dist x b ^ 2 ≤
      barDelta a η + dist x v * Real.sqrt (DeltaSq ξ ζ) +
        (C_sc * D) * dist x b * (dist x b + dist x v) ^ 2 := by
  have h1 := forward_of_semiconcave_lac hκ hLAC hξ hζ hη hconc
  have hrem : (κ - 1) / 2 * dist x b ^ 2 ≤
      (C_sc * D) * dist x b * (dist x b + dist x v) ^ 2 := by
    have h2 : (κ - 1) / 2 ≤ C_sc * (dist x b + dist x v) ^ 2 := by linarith
    have h3 : (κ - 1) / 2 * dist x b ^ 2 ≤
        C_sc * (dist x b + dist x v) ^ 2 * dist x b ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have h4 : dist x b ^ 2 ≤ D * dist x b := by
      have := mul_le_mul_of_nonneg_right hD (dist_nonneg (x := x) (y := b))
      linarith [sq (dist x b)]
    have h5 : C_sc * (dist x b + dist x v) ^ 2 * dist x b ^ 2 ≤
        C_sc * (dist x b + dist x v) ^ 2 * (D * dist x b) :=
      mul_le_mul_of_nonneg_left h4 (mul_nonneg hC (sq_nonneg _))
    linarith [show C_sc * (dist x b + dist x v) ^ 2 * (D * dist x b) =
      (C_sc * D) * dist x b * (dist x b + dist x v) ^ 2 by ring]
  linarith

/-- **Forward discharge for `1`-semiconcave + LAC** (`κ ≤ 1`, including `CBB(0)`): zero cubic
excess (`K_fwd = 0`) with no diameter restriction. -/
theorem forward_of_one_semiconcave_lac {a x b v : X} {ξ ζ η : ℝ → X}
    (hLAC : LAC x)
    (hξ : IsGeodesicBetween ξ x a) (hζ : IsGeodesicBetween ζ x b) (hη : IsGeodesicBetween η x v)
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun t : ℝ => 1 / 2 * dist (ζ t) v ^ 2 - 1 / 2 * dist (ζ 0) (ζ 1) ^ 2 * t ^ 2)) :
    Fsq v b - Fsq v x - 1 / 2 * dist x b ^ 2 ≤
      barDelta a η + dist x v * Real.sqrt (DeltaSq ξ ζ) := by
  have h := forward_of_semiconcave_lac zero_le_one hLAC hξ hζ hη hconc
  linarith

end GeometricDischarges

section CBB0Discharges

variable {X : Type*} [PseudoMetricSpace X]

/-! #### Discharging `LAC` and `GeomHyp 1` from `MetricGeometry.CBB0` -/

/-- Rescaling a geodesic `γ` to a subinterval `[a, b] ⊆ [0, 1]` yields a geodesic. -/
private theorem isGeodesic_subsegment {γ : ℝ → X} (hγ : IsGeodesic γ) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    IsGeodesic (fun u : ℝ => γ (a + u * (b - a))) := by
  refine ⟨fun s hs t ht => ?_⟩
  have hsm : a + s * (b - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [ha.1, hs.1], by nlinarith [hb.2, hs.2]⟩
  have htm : a + t * (b - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [ha.1, ht.1], by nlinarith [hb.2, ht.2]⟩
  have h1 := hγ.dist_eq (a + s * (b - a)) hsm (a + t * (b - a)) htm
  have h2 := hγ.dist_eq a ha b hb
  have hsub1 : (a + t * (b - a)) - (a + s * (b - a)) = (t - s) * (b - a) := by ring
  rw [hsub1, abs_mul, abs_of_nonneg (sub_nonneg.2 hab)] at h1
  rw [zero_mul, add_zero, one_mul, add_sub_cancel, h2, abs_of_nonneg (sub_nonneg.2 hab)]
  linarith

/-- Point-on-side `1`-semiconcavity along a geodesic staying inside a `CBB0` subset `K`. -/
private theorem cbb0_sub_semiconcave {K : Set X} (hcbb : CBB0 K) {γ : ℝ → X} (hγ : IsGeodesic γ)
    (hγK : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K) {w : X} (hw : w ∈ K) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / 2 * dist (γ t) w ^ 2 ≥
      (1 - t) * (1 / 2 * dist (γ 0) w ^ 2) + t * (1 / 2 * dist (γ 1) w ^ 2) -
        1 / 2 * t * (1 - t) * dist (γ 0) (γ 1) ^ 2 := by
  classical
  let γK : ℝ → K := fun s =>
    if hs : s ∈ Icc (0 : ℝ) 1 then ⟨γ s, hγK s hs⟩ else ⟨γ 0, hγK 0 zero_mem_unit⟩
  have hγK_geod : IsGeodesic γK := ⟨fun s hs t' ht' => by
    simp only [γK, dite_eq_left hs, dite_eq_left ht', dite_eq_left zero_mem_unit,
      dite_eq_left one_mem_unit]
    exact hγ.dist_eq s hs t' ht'⟩
  have hsemi := cbb0_semiconcave_sqDist hcbb hγK_geod ⟨w, hw⟩ ht
  simp only [γK, dite_eq_left ht, dite_eq_left zero_mem_unit, dite_eq_left one_mem_unit] at hsemi
  change (1 - t) * dist (γ 0) w ^ 2 + t * dist (γ 1) w ^ 2 - t * (1 - t) * dist (γ 0) (γ 1) ^ 2 ≤
      dist (γ t) w ^ 2 at hsemi
  linarith

/-- Monotonicity of `Theta γ η s t` on `(0, δ] × (0, δ]` when `γ([0, δ]), η([0, δ]) ⊆ K` and
`CBB0 K` holds. -/
private theorem cbb0_Theta_mono {K : Set X} (hcbb : CBB0 K) {γ η : ℝ → X}
    (hγ : IsGeodesic γ) (hη : IsGeodesic η) (h0 : γ 0 = η 0) {δ : ℝ} (hδ1 : δ ≤ 1)
    (hγK : ∀ s ∈ Icc (0 : ℝ) δ, γ s ∈ K) (hηK : ∀ t ∈ Icc (0 : ℝ) δ, η t ∈ K)
    {s s' t t' : ℝ} (hs : 0 < s) (hss' : s ≤ s') (hs' : s' ≤ δ)
    (ht : 0 < t) (htt' : t ≤ t') (ht' : t' ≤ δ) :
    Theta γ η s t ≤ Theta γ η s' t' := by
  have hmono_left : ∀ {γ₁ η₁ : ℝ → X}, IsGeodesic γ₁ → IsGeodesic η₁ → γ₁ 0 = η₁ 0 →
      (∀ u ∈ Icc (0 : ℝ) δ, γ₁ u ∈ K) → (∀ v ∈ Icc (0 : ℝ) δ, η₁ v ∈ K) →
      ∀ {u u' v : ℝ}, 0 < u → u ≤ u' → u' ≤ δ → 0 < v → v ≤ δ →
        Theta γ₁ η₁ u v ≤ Theta γ₁ η₁ u' v := by
    intro γ₁ η₁ hγ₁ hη₁ h0₁ hγ₁K hη₁K u u' v hu huu' hu' hv hvδ
    have hu'pos : 0 < u' := lt_of_lt_of_le hu huu'
    have hsub := isGeodesic_subsegment hγ₁ zero_mem_unit ⟨hu'pos.le, hu'.trans hδ1⟩ hu'pos.le
    have hsubK : ∀ r ∈ Icc (0 : ℝ) 1, γ₁ (0 + r * (u' - 0)) ∈ K := fun r hr =>
      hγ₁K _ ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
    set θ : ℝ := u / u'
    have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hu.le hu'pos.le, (div_le_one hu'pos).2 huu'⟩
    have hsc := cbb0_sub_semiconcave hcbb hsub hsubK (hη₁K v ⟨hv.le, hvδ⟩) hθ
    have hθ_eq : 0 + θ * (u' - 0) = u := by dsimp only [θ]; field_simp [hu'pos.ne']; ring
    have h0_eq : 0 + (0 : ℝ) * (u' - 0) = 0 := by ring
    have h1_eq : 0 + (1 : ℝ) * (u' - 0) = u' := by ring
    rw [hθ_eq, h0_eq, h1_eq] at hsc
    have hdu : dist (γ₁ 0) (γ₁ u) = θ * dist (γ₁ 0) (γ₁ u') := by
      rw [hγ₁.dist_zero_left ⟨hu.le, huu'.trans (hu'.trans hδ1)⟩,
        hγ₁.dist_zero_left ⟨hu'pos.le, hu'.trans hδ1⟩]
      dsimp only [θ]; field_simp [hu'pos.ne']
    have hnum :
        dist (γ₁ 0) (γ₁ u) ^ 2 + dist (η₁ 0) (η₁ v) ^ 2 - dist (γ₁ u) (η₁ v) ^ 2 ≤
          θ * (dist (γ₁ 0) (γ₁ u') ^ 2 + dist (η₁ 0) (η₁ v) ^ 2 - dist (γ₁ u') (η₁ v) ^ 2) := by
      rw [hdu]
      rw [h0₁] at hsc ⊢
      nlinarith [sq_nonneg θ]
    unfold Theta
    have hden1 : 0 < 2 * u * v := by positivity
    have hden2 : 0 < 2 * u' * v := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    have heq : θ * (2 * u' * v) = 2 * u * v := by dsimp only [θ]; field_simp [hu'pos.ne']
    have hmul := mul_le_mul_of_nonneg_right hnum hden2.le
    have hrew : θ * (dist (γ₁ 0) (γ₁ u') ^ 2 + dist (η₁ 0) (η₁ v) ^ 2 - dist (γ₁ u') (η₁ v) ^ 2) *
        (2 * u' * v) =
        (dist (γ₁ 0) (γ₁ u') ^ 2 + dist (η₁ 0) (η₁ v) ^ 2 - dist (γ₁ u') (η₁ v) ^ 2) *
        (2 * u * v) := by
      calc θ * (dist (γ₁ 0) (γ₁ u') ^ 2 + dist (η₁ 0) (η₁ v) ^ 2 - dist (γ₁ u') (η₁ v) ^ 2) *
            (2 * u' * v)
          = (dist (γ₁ 0) (γ₁ u') ^ 2 + dist (η₁ 0) (η₁ v) ^ 2 - dist (γ₁ u') (η₁ v) ^ 2) *
            (θ * (2 * u' * v)) := by ring
        _ = (dist (γ₁ 0) (γ₁ u') ^ 2 + dist (η₁ 0) (η₁ v) ^ 2 - dist (γ₁ u') (η₁ v) ^ 2) *
            (2 * u * v) := by rw [heq]
    linarith
  have h1 := hmono_left hγ hη h0 hγK hηK hs hss' hs' ht (htt'.trans ht')
  have h2 := hmono_left hη hγ h0.symm hηK hγK ht htt' ht' (lt_of_lt_of_le hs hss') hs'
  rw [Theta_comm η γ, Theta_comm η γ] at h2
  exact h1.trans h2

/-- Under `CBB0 K` on a patch containing initial segments `γ([0, δ])` and `η([0, δ])`, the
diagonal `s ↦ Theta γ η s s` converges to `upProd γ η` as `s ↓ 0`. -/
private theorem cbb0_Theta_tendsto_upProd {K : Set X} (hcbb : CBB0 K) {γ η : ℝ → X}
    (hγ : IsGeodesic γ) (hη : IsGeodesic η) (h0 : γ 0 = η 0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγK : ∀ s ∈ Icc (0 : ℝ) δ, γ s ∈ K) (hηK : ∀ t ∈ Icc (0 : ℝ) δ, η t ∈ K) :
    Tendsto (fun s : ℝ => Theta γ η s s) (𝓝[>] (0 : ℝ)) (𝓝 (upProd γ η)) := by
  have hlb : ∀ s ∈ Ioc (0 : ℝ) δ, upProd γ η ≤ Theta γ η s s := by
    intro s hs
    refine Filter.liminf_le_of_frequently_le ?_ (isBoundedUnder_Theta_ge hγ hη h0)
    refine (Filter.eventually_of_mem (Filter.prod_mem_prod (Ioc_mem_nhdsGT hs.1)
      (Ioc_mem_nhdsGT hs.1)) fun p hp => ?_).frequently
    exact cbb0_Theta_mono hcbb hγ hη h0 hδ1 hγK hηK hp.1.1 hp.1.2 hs.2 hp.2.1 hp.2.2 hs.2
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hex : ∃ s₀ ∈ Ioc (0 : ℝ) δ, ∃ t₀ ∈ Ioc (0 : ℝ) δ, Theta γ η s₀ t₀ < upProd γ η + ε := by
    by_contra hall
    push Not at hall
    have hev : ∀ᶠ p : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
        upProd γ η + ε ≤ Theta γ η p.1 p.2 :=
      Filter.eventually_of_mem (Filter.prod_mem_prod (Ioc_mem_nhdsGT hδ0) (Ioc_mem_nhdsGT hδ0))
        fun p hp => hall p.1 hp.1 p.2 hp.2
    have hge : upProd γ η + ε ≤ upProd γ η :=
      Filter.le_liminf_of_le (isBoundedUnder_Theta_le hγ hη h0).isCoboundedUnder_ge hev
    linarith
  obtain ⟨s₀, hs₀, t₀, ht₀, hlt⟩ := hex
  set δ' : ℝ := min s₀ t₀
  have hδ' : 0 < δ' := lt_min hs₀.1 ht₀.1
  filter_upwards [Ioc_mem_nhdsGT hδ'] with s hs
  have hsδ : s ≤ δ := hs.2.trans ((min_le_left s₀ t₀).trans hs₀.2)
  have h1 := hlb s ⟨hs.1, hsδ⟩
  have h2 := cbb0_Theta_mono hcbb hγ hη h0 hδ1 hγK hηK hs.1
    (hs.2.trans (min_le_left _ _)) hs₀.2 hs.1 (hs.2.trans (min_le_right _ _)) ht₀.2
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h1)]
  linarith

/-- **Local angle condition on an open `CBB(0)` patch**: if `K` is open and `CBB0 K` holds,
then `LAC x` holds at every `x ∈ K`. -/
theorem cbb0_lac_of_open {K : Set X} (hopen : IsOpen K) (hcbb : CBB0 K) {x : X} (hx : x ∈ K) :
    LAC x := by
  intro γ₁ γ₂ γ₃ hγ₁ hγ₂ hγ₃ h0₁ h0₂ h0₃ hd₁ hd₂ hd₃
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen x hx
  have hseg : ∀ {γ : ℝ → X}, IsGeodesic γ → γ 0 = x →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ s ∈ Icc (0 : ℝ) δ, γ s ∈ K := by
    intro γ hγ h0
    set D : ℝ := dist (γ 0) (γ 1)
    set δ : ℝ := min 1 (r / (2 * (D + 1)))
    refine ⟨δ, lt_min zero_lt_one (div_pos hr (by positivity)), min_le_left _ _, fun s hs => ?_⟩
    apply hball
    rw [Metric.mem_ball, ← h0, dist_comm, hγ.dist_zero_left ⟨hs.1, hs.2.trans (min_le_left _ _)⟩]
    have hs1 : s ≤ r / (2 * (D + 1)) := hs.2.trans (min_le_right _ _)
    have hD1 : 0 < 2 * (D + 1) := by positivity
    have hmul : s * D ≤ (r / (2 * (D + 1))) * D := mul_le_mul_of_nonneg_right hs1 dist_nonneg
    have hlt : (r / (2 * (D + 1))) * D < r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hD1]
      nlinarith [dist_nonneg (x := γ 0) (y := γ 1)]
    linarith
  obtain ⟨δ₁, hδ₁0, hδ₁1, hK₁⟩ := hseg hγ₁ h0₁
  obtain ⟨δ₂, hδ₂0, hδ₂1, hK₂⟩ := hseg hγ₂ h0₂
  obtain ⟨δ₃, hδ₃0, hδ₃1, hK₃⟩ := hseg hγ₃ h0₃
  set δ : ℝ := min δ₁ (min δ₂ δ₃)
  have hδ0 : 0 < δ := lt_min hδ₁0 (lt_min hδ₂0 hδ₃0)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans hδ₁1
  have hK₁' : ∀ s ∈ Icc (0 : ℝ) δ, γ₁ s ∈ K :=
    fun s hs => hK₁ s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  have hK₂' : ∀ s ∈ Icc (0 : ℝ) δ, γ₂ s ∈ K :=
    fun s hs => hK₂ s ⟨hs.1, hs.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hK₃' : ∀ s ∈ Icc (0 : ℝ) δ, γ₃ s ∈ K :=
    fun s hs => hK₃ s ⟨hs.1, hs.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hang_tend : ∀ {α β : ℝ → X}, IsGeodesic α → IsGeodesic β → α 0 = x → β 0 = x →
      0 < dist (α 0) (α 1) → 0 < dist (β 0) (β 1) →
      (∀ s ∈ Icc (0 : ℝ) δ, α s ∈ K) → (∀ s ∈ Icc (0 : ℝ) δ, β s ∈ K) →
      Tendsto (fun s : ℝ => compAngle x (α s) (β s)) (𝓝[>] (0 : ℝ)) (𝓝 (upAngle α β)) := by
    intro α β hα hβ hα0 hβ0 hdα hdβ hαK hβK
    have ht := cbb0_Theta_tendsto_upProd hcbb hα hβ (by rw [hα0, hβ0]) hδ0 hδ1 hαK hβK
    have hdiv : Tendsto (fun s : ℝ => Theta α β s s / (dist (α 0) (α 1) * dist (β 0) (β 1)))
        (𝓝[>] (0 : ℝ)) (𝓝 (upProd α β / (dist (α 0) (α 1) * dist (β 0) (β 1)))) :=
      ht.div_const _
    have harc := (Real.continuous_arccos.tendsto _).comp hdiv
    refine harc.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hδ0] with s hs
    have hs1 : s ≤ 1 := hs.2.trans hδ1
    dsimp only [Function.comp_def, compAngle, Theta]
    congr 1
    rw [← hα0, hα.dist_zero_left ⟨hs.1.le, hs1⟩, hα0, ← hβ0,
      hβ.dist_zero_left ⟨hs.1.le, hs1⟩]
    have hsne : s ≠ 0 := hs.1.ne'
    have hdαne : dist (β 0) (α 1) ≠ 0 := by rw [hβ0, ← hα0]; exact hdα.ne'
    have hdβne : dist (β 0) (β 1) ≠ 0 := hdβ.ne'
    field_simp [hsne, hdαne, hdβne]
  have ht12 := hang_tend hγ₁ hγ₂ h0₁ h0₂ hd₁ hd₂ hK₁' hK₂'
  have ht23 := hang_tend hγ₂ hγ₃ h0₂ h0₃ hd₂ hd₃ hK₂' hK₃'
  have ht31 := hang_tend hγ₃ hγ₁ h0₃ h0₁ hd₃ hd₁ hK₃' hK₁'
  have hsum_tend := (ht12.add ht23).add ht31
  have hle_2pi : upAngle γ₁ γ₂ + upAngle γ₂ γ₃ + upAngle γ₃ γ₁ ≤ 2 * Real.pi := by
    refine le_of_tendsto hsum_tend ?_
    filter_upwards [Ioc_mem_nhdsGT hδ0] with s hs
    have hs1 : s ≤ 1 := hs.2.trans hδ1
    have h1 : dist x (γ₁ s) ≠ 0 := by
      rw [← h0₁, hγ₁.dist_zero_left ⟨hs.1.le, hs1⟩]; exact (mul_pos hs.1 hd₁).ne'
    have h2 : dist x (γ₂ s) ≠ 0 := by
      rw [← h0₂, hγ₂.dist_zero_left ⟨hs.1.le, hs1⟩]; exact (mul_pos hs.1 hd₂).ne'
    have h3 : dist x (γ₃ s) ≠ 0 := by
      rw [← h0₃, hγ₃.dist_zero_left ⟨hs.1.le, hs1⟩]; exact (mul_pos hs.1 hd₃).ne'
    exact hcbb ⟨x, hx⟩ ⟨γ₁ s, hK₁' s ⟨hs.1.le, hs.2⟩⟩ ⟨γ₂ s, hK₂' s ⟨hs.1.le, hs.2⟩⟩
      ⟨γ₃ s, hK₃' s ⟨hs.1.le, hs.2⟩⟩ h1 h2 h3
  rw [upAngle_comm γ₃ γ₁] at hle_2pi
  exact hle_2pi

/-- **Segmentwise `1`-semiconcavity on any `CBB(0)` patch (possibly closed)**: if `CBB0 K` holds,
`γ` is a geodesic contained in `K`, and `v ∈ K`, then `t ↦ ½ d²(γ t, v) - ½ d²(γ 0, γ 1) t²` is
concave on `[0, 1]`. No openness or global geodesic convexity of `K` is required. -/
theorem cbb0_concaveOn_of_subset {K : Set X} (hcbb : CBB0 K) {γ : ℝ → X} (hγ : IsGeodesic γ)
    (hγK : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K) {v : X} (hv : v ∈ K) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun t : ℝ => 1 / 2 * dist (γ t) v ^ 2 - 1 / 2 * dist (γ 0) (γ 1) ^ 2 * t ^ 2) := by
  refine ⟨convex_Icc 0 1, fun p hp q hq a b ha hb hab => ?_⟩
  have hsub_conc : ∀ {p' q' : ℝ}, p' ∈ Icc (0 : ℝ) 1 → q' ∈ Icc (0 : ℝ) 1 → p' ≤ q' →
      ∀ {α β : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 →
        α * (1 / 2 * dist (γ p') v ^ 2 - 1 / 2 * dist (γ 0) (γ 1) ^ 2 * p' ^ 2) +
          β * (1 / 2 * dist (γ q') v ^ 2 - 1 / 2 * dist (γ 0) (γ 1) ^ 2 * q' ^ 2) ≤
        1 / 2 * dist (γ (α * p' + β * q')) v ^ 2 -
          1 / 2 * dist (γ 0) (γ 1) ^ 2 * (α * p' + β * q') ^ 2 := by
    intro p' q' hp' hq' hpq α β hα hβ hαβ
    have hsub := isGeodesic_subsegment hγ hp' hq' hpq
    have hsubK : ∀ u ∈ Icc (0 : ℝ) 1, γ (p' + u * (q' - p')) ∈ K := fun u hu =>
      hγK _ ⟨by nlinarith [hp'.1, hu.1], by nlinarith [hq'.2, hu.2]⟩
    have hβ_mem : β ∈ Icc (0 : ℝ) 1 := ⟨hβ, by linarith⟩
    have hsc := cbb0_sub_semiconcave hcbb hsub hsubK hv hβ_mem
    have hα_eq : 1 - β = α := by linarith
    have hmid : p' + β * (q' - p') = α * p' + β * q' := by
      rw [← hα_eq]; ring
    have h0e : p' + (0 : ℝ) * (q' - p') = p' := by ring
    have h1e : p' + (1 : ℝ) * (q' - p') = q' := by ring
    have hd_sub : dist (γ p') (γ q') = (q' - p') * dist (γ 0) (γ 1) := by
      rw [hγ.dist_eq p' hp' q' hq', abs_of_nonneg (sub_nonneg.2 hpq)]
    rw [hmid, h0e, h1e, hα_eq, hd_sub] at hsc
    have halg : α * p' ^ 2 + β * q' ^ 2 - (α * p' + β * q') ^ 2 =
        α * β * (q' - p') ^ 2 := by
      have h1 : α = 1 - β := hα_eq.symm
      rw [h1]; ring
    nlinarith [sq_nonneg (dist (γ 0) (γ 1))]
  simp only [smul_eq_mul]
  rcases le_total p q with hpq | hqp
  · exact hsub_conc hp hq hpq ha hb hab
  · have h := hsub_conc hq hp hqp hb ha (by linarith)
    rw [add_comm (b * q) (a * p)] at h
    linarith

/-- **`GeomHyp 1 K` on an open geodesically convex `CBB(0)` patch**: if `K` is open,
geodesically convex (`geodCover K ⊆ K`), and satisfies `CBB0 K`, then `GeomHyp 1 K` holds
(`LAC` at every point of `K` and `1`-semiconcavity of `½ d²(·, v)` along every geodesic in `K`).
-/
theorem cbb0_geomHyp_of_open {K : Set X} (hopen : IsOpen K) (hconv : geodCover K ⊆ K)
    (hcbb : CBB0 K) : GeomHyp 1 K where
  nonneg := zero_le_one
  lac _x hx := cbb0_lac_of_open hopen hcbb hx
  concave γ hγ h0 h1 _v hv :=
    cbb0_concaveOn_of_subset hcbb hγ (fun t ht => hconv ⟨γ, hγ, h0, h1, t, ht, rfl⟩) (hconv hv)

/-- **Global `CBB(0)` implies `GeomHyp 1 Set.univ`**: every `CBB0` space satisfies `LAC`
everywhere and `1`-semiconcavity of `½ d²(·, v)` along every geodesic. -/
theorem cbb0_geomHyp (hcbb : CBB0 X) : GeomHyp 1 (Set.univ : Set X) := by
  refine cbb0_geomHyp_of_open isOpen_univ (subset_univ _) ?_
  intro m a b c hma hmb hmc
  exact hcbb m.1 a.1 b.1 c.1 hma hmb hmc

end CBB0Discharges

section DischargedBlends

variable {X : Type*} [MetricSpace X]

/-! #### Lemma `l:blend` (exact constant `K₀ = D * max (κ / 4) (μ / 6)`) -/

/-- **Lemma `l:blend` (pointwise)**: under diameter bound `d(x, a), d(x, b) ≤ D`, the backward
`CAT(κ)` quadratic-excess bound `(κ / 4) d(x, a)² (d(x, a) + d(x, v))²` on `{χ < 1}`, and
forward `zCoth (√μ (d(x, b) + d(x, v)))`-semiconcavity along `ζ` with `LAC x` on `{χ > 0}`,
the `χ`-weighted comparison inequality of Proposition `p:rate-M` holds with exact constant
`K₀ = D * max (κ / 4) (μ / 6)`. -/
theorem l_blend_pointwise {a x b v : X} {ξ ζ η : ℝ → X} {χ_val D κ μ : ℝ}
    (hξ : IsGeodesicBetween ξ x a) (hζ : IsGeodesicBetween ζ x b) (hη : IsGeodesicBetween η x v)
    (hχ0 : 0 ≤ χ_val) (hχ1 : χ_val ≤ 1)
    (hD : 0 ≤ D) (hκ : 0 ≤ κ) (hμ : 0 ≤ μ)
    (hdaD : dist x a ≤ D) (hdbD : dist x b ≤ D)
    (hback : χ_val < 1 →
      Fsq v x - Fsq v a + 1 / 2 * dist x a ^ 2 ≤
        upProd ξ η + κ / 4 * dist x a ^ 2 * (dist x a + dist x v) ^ 2)
    (hfwd : 0 < χ_val →
      LAC x ∧
        ConcaveOn ℝ (Icc (0 : ℝ) 1)
          (fun t : ℝ => 1 / 2 * dist (ζ t) v ^ 2 -
            zCoth (Real.sqrt μ * (dist x b + dist x v)) / 2 * dist (ζ 0) (ζ 1) ^ 2 * t ^ 2)) :
    (1 - χ_val) * (Fsq v x - Fsq v a + 1 / 2 * dist x a ^ 2) +
      χ_val * (Fsq v b - Fsq v x - 1 / 2 * dist x b ^ 2) ≤
    barDelta a η +
      χ_val * dist x v * Real.sqrt (DeltaSq ξ ζ) +
      (D * max (κ / 4) (μ / 6)) * (dist x a + dist x b) *
        (dist x a + dist x b + dist x v) ^ 2 := by
  have hmax : D * max (κ / 4) (μ / 6) = max (D * (κ / 4)) (D * (μ / 6)) :=
    mul_max_of_nonneg (κ / 4) (μ / 6) hD
  rw [hmax]
  refine blend_pointwise hχ0 hχ1 (by positivity) (by positivity) (fun hlt => ?_) (fun hgt => ?_)
  · have hb := hback hlt
    have hup := upProd_le_barDelta hξ hη
    have hda2 : dist x a ^ 2 ≤ D * dist x a := by
      have := mul_le_mul_of_nonneg_right hdaD (dist_nonneg (x := x) (y := a))
      linarith [sq (dist x a)]
    have hterm : κ / 4 * dist x a ^ 2 * (dist x a + dist x v) ^ 2 ≤
        D * (κ / 4) * dist x a * (dist x a + dist x v) ^ 2 := by
      have h1 : κ / 4 * dist x a ^ 2 ≤ κ / 4 * (D * dist x a) :=
        mul_le_mul_of_nonneg_left hda2 (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (dist x a + dist x v))
      linarith [show κ / 4 * (D * dist x a) * (dist x a + dist x v) ^ 2 =
        D * (κ / 4) * dist x a * (dist x a + dist x v) ^ 2 by ring]
    linarith
  · obtain ⟨hLAC, hconc⟩ := hfwd hgt
    set z₀ : ℝ := Real.sqrt μ * (dist x b + dist x v)
    have hz₀ : 0 ≤ z₀ := mul_nonneg (Real.sqrt_nonneg μ) (add_nonneg dist_nonneg dist_nonneg)
    have hk_nn : 0 ≤ zCoth z₀ := zero_le_one.trans (one_le_zCoth hz₀)
    have hk_le : zCoth z₀ ≤ 1 + 2 * (μ / 6) * (dist x b + dist x v) ^ 2 := by
      have hzc := zCoth_sub_one_le hz₀
      have hsq : z₀ ^ 2 = μ * (dist x b + dist x v) ^ 2 := by
        dsimp only [z₀]; rw [mul_pow, Real.sq_sqrt hμ]
      linarith
    have hf := forward_of_quad_semiconcave_lac hk_nn (by positivity) hdbD hk_le hLAC hξ hζ hη hconc
    linarith [show μ / 6 * D = D * (μ / 6) by ring]

/-- **Lemma `l:blend` plugged into Proposition `p:rate-M`**: produces the `p_rate_M` distance bound
with exact constant `K₀ = D * max (κ / 4) (μ / 6)`. -/
theorem l_blend {φ : X → EReal} {lam τ T D κ μ : ℝ}
    {U : ℕ → X} {back fwd : ℕ → ℝ → X} {u : ℝ → X} {χ : X → ℝ} {ω_χ : ℝ → ℝ}
    (hT : 0 < T) (hD : 0 ≤ D) (hκ : 0 ≤ κ) (hμ : 0 ≤ μ) (hlsc : LowerSemicontinuous φ)
    (hS : EStanding φ (max (-lam) 0) τ (Nat.ceil (T / τ) + 1) U)
    (hu : IsEVISolution φ lam u) (hustart : StartsAt u (U 0)) (hu0 : u 0 = U 0)
    (hω_mono : MonotoneOn ω_χ (Ici 0)) (hω_nn : ∀ r ≥ 0, 0 ≤ ω_χ r)
    (hχ_range : ∀ n ≤ Nat.ceil (T / τ) + 1, 0 ≤ χ (U n) ∧ χ (U n) ≤ 1)
    (hχ_mod : ∀ n ≤ Nat.ceil (T / τ), |χ (U (n + 1)) - χ (U n)| ≤ ω_χ (dist (U n) (U (n + 1))))
    (hback_g : ∀ n, 1 ≤ n → n ≤ Nat.ceil (T / τ) → IsGeodesicBetween (back n) (U n) (U (n - 1)))
    (hfwd_g : ∀ n, 1 ≤ n → n ≤ Nat.ceil (T / τ) → IsGeodesicBetween (fwd n) (U n) (U (n + 1)))
    (hgeom : ∀ n : ℕ, 1 ≤ n → n ≤ Nat.ceil (T / τ) →
      ∀ t ∈ Icc (((n - 1 : ℕ) : ℝ) * τ) (min ((n : ℝ) * τ) T),
        dist (U n) (U (n - 1)) ≤ D ∧ dist (U n) (U (n + 1)) ≤ D ∧
        ∃ η : ℝ → X, IsGeodesicBetween η (U n) (u t) ∧ EndpointInequality φ lam η ∧
          (χ (U n) < 1 →
            Fsq (u t) (U n) - Fsq (u t) (U (n - 1)) + 1 / 2 * dseq U n ^ 2 ≤
              upProd (back n) η + κ / 4 * dseq U n ^ 2 * (dseq U n + dist (U n) (u t)) ^ 2) ∧
          (0 < χ (U n) →
            LAC (U n) ∧
              ConcaveOn ℝ (Icc (0 : ℝ) 1)
                (fun s : ℝ => 1 / 2 * dist (fwd n s) (u t) ^ 2 -
                  zCoth (Real.sqrt μ * (dseq U (n + 1) + dist (U n) (u t))) / 2 *
                    dist (fwd n 0) (fwd n 1) ^ 2 * s ^ 2))) :
    let K₀ := D * max (κ / 4) (μ / 6)
    let L := slopeR φ (U 0)
    let M := rateM_M T lam L
    ∀ t ∈ Icc (0 : ℝ) T,
      dist (pcInterp τ U t) (u t) ≤
        rateM_C1 T lam L K₀ * τ +
        rateM_C2 T lam L K₀ * ω_χ (M * τ) +
        rateM_C3 T lam L K₀ *
          ∑ n ∈ Finset.Icc 1 (Nat.ceil (T / τ)),
            χ (U n) * Real.sqrt (DeltaSq (back n) (fwd n)) := by
  have hK₀ : 0 ≤ D * max (κ / 4) (μ / 6) :=
    mul_nonneg hD (le_max_of_le_left (by positivity))
  refine p_rate_M hT hK₀ hlsc hS hu hustart hu0 hω_mono hω_nn hχ_range hχ_mod ?_
  intro n hn1 hnN t ht
  obtain ⟨hdaD, hdbD, η, hη, hη_conv, hback, hfwd⟩ := hgeom n hn1 hnN t ht
  refine ⟨η, hη, hη_conv, ?_⟩
  have hχn := hχ_range n (by omega)
  have hd_n : dseq U n = dist (U n) (U (n - 1)) := by unfold dseq; rw [dist_comm]
  have hd_n1 : dseq U (n + 1) = dist (U n) (U (n + 1)) := by unfold dseq; simp
  rw [hd_n] at hback ⊢
  rw [hd_n1] at hfwd ⊢
  exact l_blend_pointwise (hback_g n hn1 hnN) (hfwd_g n hn1 hnN) hη hχn.1 hχn.2
    hD hκ hμ hdaD hdbD hback hfwd

/-! #### Discharged geometric blends (`CAT(0)` + semiconcave/LAC or `CBB(0)`) -/

/-- **Pointwise discharged blend (`CAT(0)` + segmentwise semiconcavity/LAC)**: on a space where
`CAT0On K_cat` holds on `K_cat` (covering `{χ < 1}`) and at `{χ > 0}` we have `LAC x` and
`κ`-semiconcavity along `ζ` with `κ ≤ 1 + 2 C_sc (d(x, b) + d(x, v))²` and `d(x, b) ≤ D`, the
`χ`-weighted node inequality of `p_rate_M` holds with `K₀ = C_sc * D`. -/
theorem blend_of_cat0_semiconcave {K_cat : Set X} (hcat : CAT0On K_cat)
    {a x b v : X} {ξ ζ η : ℝ → X} {χ_val κ C_sc D : ℝ}
    (hξ : IsGeodesicBetween ξ x a) (hζ : IsGeodesicBetween ζ x b) (hη : IsGeodesicBetween η x v)
    (hχ0 : 0 ≤ χ_val) (hχ1 : χ_val ≤ 1)
    (hC : 0 ≤ C_sc) (hD0 : 0 ≤ D)
    (hcat_mem : χ_val < 1 → a ∈ K_cat ∧ x ∈ K_cat ∧ v ∈ K_cat)
    (hfwd_geom : 0 < χ_val →
      0 ≤ κ ∧ dist x b ≤ D ∧ κ ≤ 1 + 2 * C_sc * (dist x b + dist x v) ^ 2 ∧ LAC x ∧
        ConcaveOn ℝ (Icc (0 : ℝ) 1)
          (fun t : ℝ => 1 / 2 * dist (ζ t) v ^ 2 - κ / 2 * dist (ζ 0) (ζ 1) ^ 2 * t ^ 2)) :
    (1 - χ_val) * (Fsq v x - Fsq v a + 1 / 2 * dist x a ^ 2) +
      χ_val * (Fsq v b - Fsq v x - 1 / 2 * dist x b ^ 2) ≤
    barDelta a η +
      χ_val * dist x v * Real.sqrt (DeltaSq ξ ζ) +
      (C_sc * D) * (dist x a + dist x b) * (dist x a + dist x b + dist x v) ^ 2 := by
  have hmax : max (0 : ℝ) (C_sc * D) = C_sc * D := max_eq_right (mul_nonneg hC hD0)
  rw [← hmax]
  refine blend_pointwise hχ0 hχ1 le_rfl (mul_nonneg hC hD0) (fun hlt => ?_) (fun hgt => ?_)
  · obtain ⟨ha, hx, hv⟩ := hcat_mem hlt
    have h := backward_of_cat0 hcat ha hx hv hξ hη
    linarith
  · obtain ⟨hκ, hD, hκle, hLAC, hconc⟩ := hfwd_geom hgt
    exact forward_of_quad_semiconcave_lac hκ hC hD hκle hLAC hξ hζ hη hconc

/-- **Pointwise discharged blend (`CAT(0)` + possibly closed `CBB(0)` patch with ambient `LAC`)**:
matches the `κ = μ = 0` case of Lemma `l:blend` without requiring openness of the `CBB(0)` patch
(the patch `K_cat` or `K_cbb` may be closed and may depend on the node and observer). -/
theorem blend_of_cat0_cbb0_lac {a x b v : X} {ξ ζ η : ℝ → X} {χ_val : ℝ}
    (hξ : IsGeodesicBetween ξ x a) (hζ : IsGeodesicBetween ζ x b) (hη : IsGeodesicBetween η x v)
    (hχ0 : 0 ≤ χ_val) (hχ1 : χ_val ≤ 1)
    (hcat_patch : χ_val < 1 →
      ∃ K_cat : Set X, CAT0On K_cat ∧ a ∈ K_cat ∧ x ∈ K_cat ∧ v ∈ K_cat)
    (hcbb_patch : 0 < χ_val →
      LAC x ∧ ∃ K_cbb : Set X, CBB0 K_cbb ∧ (∀ t ∈ Icc (0 : ℝ) 1, ζ t ∈ K_cbb) ∧ v ∈ K_cbb) :
    (1 - χ_val) * (Fsq v x - Fsq v a + 1 / 2 * dist x a ^ 2) +
      χ_val * (Fsq v b - Fsq v x - 1 / 2 * dist x b ^ 2) ≤
    barDelta a η + χ_val * dist x v * Real.sqrt (DeltaSq ξ ζ) := by
  have h := blend_pointwise (a := a) (x := x) (b := b) (v := v) (ξ := ξ) (ζ := ζ) (η := η)
    (K_back := 0) (K_fwd := 0) hχ0 hχ1 le_rfl le_rfl
    (fun hlt => by
      obtain ⟨K_cat, hcat, ha, hx, hv⟩ := hcat_patch hlt
      have hb := backward_of_cat0 hcat ha hx hv hξ hη
      linarith)
    (fun hgt => by
      obtain ⟨hLAC, K_cbb, hcbb, hζK, hv⟩ := hcbb_patch hgt
      have hconc := cbb0_concaveOn_of_subset hcbb hζ.1 hζK hv
      have hf := forward_of_one_semiconcave_lac hLAC hξ hζ hη hconc
      linarith)
  simpa using h

/-- **Pointwise discharged blend (`CAT(0)` + open geodesically convex `CBB(0)` patch)**: yields
the `χ`-weighted node inequality of `p_rate_M` with exact constant `K₀ = 0`. -/
theorem blend_of_cat0_cbb0 {K_cat K_cbb : Set X} (hcat : CAT0On K_cat)
    (hopen : IsOpen K_cbb) (hconv : geodCover K_cbb ⊆ K_cbb) (hcbb : CBB0 K_cbb)
    {a x b v : X} {ξ ζ η : ℝ → X} {χ_val : ℝ}
    (hξ : IsGeodesicBetween ξ x a) (hζ : IsGeodesicBetween ζ x b) (hη : IsGeodesicBetween η x v)
    (hχ0 : 0 ≤ χ_val) (hχ1 : χ_val ≤ 1)
    (hcat_mem : χ_val < 1 → a ∈ K_cat ∧ x ∈ K_cat ∧ v ∈ K_cat)
    (hcbb_mem : 0 < χ_val → x ∈ K_cbb ∧ b ∈ K_cbb ∧ v ∈ K_cbb) :
    (1 - χ_val) * (Fsq v x - Fsq v a + 1 / 2 * dist x a ^ 2) +
      χ_val * (Fsq v b - Fsq v x - 1 / 2 * dist x b ^ 2) ≤
    barDelta a η + χ_val * dist x v * Real.sqrt (DeltaSq ξ ζ) := by
  have hG := cbb0_geomHyp_of_open hopen hconv hcbb
  have h := blend_of_cat0_semiconcave hcat hξ hζ hη hχ0 hχ1 le_rfl dist_nonneg hcat_mem
    (fun hgt => by
      obtain ⟨hx, hb, hv⟩ := hcbb_mem hgt
      refine ⟨zero_le_one, le_rfl, by norm_num, hG.lac x hx, ?_⟩
      exact hG.concave ζ hζ.1 (by rw [hζ.2.1]; exact hx) (by rw [hζ.2.2]; exact hb)
        v (subset_geodCover K_cbb hv))
  simpa using h

end DischargedBlends

section DischargedRateM

variable {X : Type*} [MetricSpace X]

/-- **End-to-end `p:rate-M` on node-dependent (possibly closed) `CAT(0)` / `CBB(0)` patches with
ambient `LAC`**: discharges Lemma `l:blend` at `κ = μ = 0` (`K₀ = 0`) allowing each node/observer
pair to choose its own `CAT0On` / `CBB0` patch. -/
theorem p_rate_M_of_cat0_cbb0_lac_blend
    {φ : X → EReal} {lam τ T : ℝ} {U : ℕ → X} {back fwd : ℕ → ℝ → X}
    {u : ℝ → X} {χ : X → ℝ} {ω_χ : ℝ → ℝ}
    (hT : 0 < T) (hlsc : LowerSemicontinuous φ)
    (hS : EStanding φ (max (-lam) 0) τ (Nat.ceil (T / τ) + 1) U)
    (hu : IsEVISolution φ lam u) (hustart : StartsAt u (U 0)) (hu0 : u 0 = U 0)
    (hω_mono : MonotoneOn ω_χ (Ici 0)) (hω_nn : ∀ r ≥ 0, 0 ≤ ω_χ r)
    (hχ_range : ∀ n ≤ Nat.ceil (T / τ) + 1, 0 ≤ χ (U n) ∧ χ (U n) ≤ 1)
    (hχ_mod : ∀ n ≤ Nat.ceil (T / τ), |χ (U (n + 1)) - χ (U n)| ≤ ω_χ (dist (U n) (U (n + 1))))
    (hback_g : ∀ n, 1 ≤ n → n ≤ Nat.ceil (T / τ) → IsGeodesicBetween (back n) (U n) (U (n - 1)))
    (hfwd_g : ∀ n, 1 ≤ n → n ≤ Nat.ceil (T / τ) → IsGeodesicBetween (fwd n) (U n) (U (n + 1)))
    (hpatch : ∀ n : ℕ, 1 ≤ n → n ≤ Nat.ceil (T / τ) →
      ∀ t ∈ Icc (((n - 1 : ℕ) : ℝ) * τ) (min ((n : ℝ) * τ) T),
        (χ (U n) < 1 →
          ∃ K_cat : Set X, CAT0On K_cat ∧ U (n - 1) ∈ K_cat ∧ U n ∈ K_cat ∧ u t ∈ K_cat) ∧
        (0 < χ (U n) →
          LAC (U n) ∧ ∃ K_cbb : Set X, CBB0 K_cbb ∧
            (∀ s ∈ Icc (0 : ℝ) 1, fwd n s ∈ K_cbb) ∧ u t ∈ K_cbb))
    (hobs_adm : ∀ n : ℕ, 1 ≤ n → n ≤ Nat.ceil (T / τ) →
      ∀ t ∈ Icc (((n - 1 : ℕ) : ℝ) * τ) (min ((n : ℝ) * τ) T),
        ∃ η : ℝ → X, IsGeodesicBetween η (U n) (u t) ∧ EndpointInequality φ lam η) :
    let L := slopeR φ (U 0)
    let M := rateM_M T lam L
    ∀ t ∈ Icc (0 : ℝ) T,
      dist (pcInterp τ U t) (u t) ≤
        rateM_C1 T lam L 0 * τ +
        rateM_C2 T lam L 0 * ω_χ (M * τ) +
        rateM_C3 T lam L 0 *
          ∑ n ∈ Finset.Icc 1 (Nat.ceil (T / τ)),
            χ (U n) * Real.sqrt (DeltaSq (back n) (fwd n)) := by
  refine p_rate_M hT le_rfl hlsc hS hu hustart hu0 hω_mono hω_nn hχ_range hχ_mod ?_
  intro n hn1 hnN t ht
  obtain ⟨η, hη, hη_conv⟩ := hobs_adm n hn1 hnN t ht
  obtain ⟨hcat_m, hcbb_m⟩ := hpatch n hn1 hnN t ht
  refine ⟨η, hη, hη_conv, ?_⟩
  have hχn := hχ_range n (by omega)
  have hd_n : dseq U n = dist (U n) (U (n - 1)) := by unfold dseq; rw [dist_comm]
  have hd_n1 : dseq U (n + 1) = dist (U n) (U (n + 1)) := by unfold dseq; simp
  rw [hd_n, hd_n1]
  have h := blend_of_cat0_cbb0_lac (hback_g n hn1 hnN) (hfwd_g n hn1 hnN)
    hη hχn.1 hχn.2 hcat_m hcbb_m
  simpa using h

/-- **End-to-end `p:rate-M` on a `CAT(0)` / `CBB(0)` geometric blend**: if `{χ < 1}` stays in a
`CAT0On K_cat` patch and `{χ > 0}` stays in an open geodesically convex `CBB0 K_cbb` patch, then
Proposition `p:rate-M` holds with `K₀ = 0`. -/
theorem p_rate_M_of_cat0_cbb0_blend {K_cat K_cbb : Set X} (hcat : CAT0On K_cat)
    (hopen : IsOpen K_cbb) (hconv : geodCover K_cbb ⊆ K_cbb) (hcbb : CBB0 K_cbb)
    {φ : X → EReal} {lam τ T : ℝ} {U : ℕ → X} {back fwd : ℕ → ℝ → X}
    {u : ℝ → X} {χ : X → ℝ} {ω_χ : ℝ → ℝ}
    (hT : 0 < T) (hlsc : LowerSemicontinuous φ)
    (hS : EStanding φ (max (-lam) 0) τ (Nat.ceil (T / τ) + 1) U)
    (hu : IsEVISolution φ lam u) (hustart : StartsAt u (U 0)) (hu0 : u 0 = U 0)
    (hω_mono : MonotoneOn ω_χ (Ici 0)) (hω_nn : ∀ r ≥ 0, 0 ≤ ω_χ r)
    (hχ_range : ∀ n ≤ Nat.ceil (T / τ) + 1, 0 ≤ χ (U n) ∧ χ (U n) ≤ 1)
    (hχ_mod : ∀ n ≤ Nat.ceil (T / τ), |χ (U (n + 1)) - χ (U n)| ≤ ω_χ (dist (U n) (U (n + 1))))
    (hback_g : ∀ n, 1 ≤ n → n ≤ Nat.ceil (T / τ) → IsGeodesicBetween (back n) (U n) (U (n - 1)))
    (hfwd_g : ∀ n, 1 ≤ n → n ≤ Nat.ceil (T / τ) → IsGeodesicBetween (fwd n) (U n) (U (n + 1)))
    (hpatch : ∀ n : ℕ, 1 ≤ n → n ≤ Nat.ceil (T / τ) →
      ∀ t ∈ Icc (((n - 1 : ℕ) : ℝ) * τ) (min ((n : ℝ) * τ) T),
        (χ (U n) < 1 → U (n - 1) ∈ K_cat ∧ U n ∈ K_cat ∧ u t ∈ K_cat) ∧
        (0 < χ (U n) → U n ∈ K_cbb ∧ U (n + 1) ∈ K_cbb ∧ u t ∈ K_cbb))
    (hobs_adm : ∀ n : ℕ, 1 ≤ n → n ≤ Nat.ceil (T / τ) →
      ∀ t ∈ Icc (((n - 1 : ℕ) : ℝ) * τ) (min ((n : ℝ) * τ) T),
        ∃ η : ℝ → X, IsGeodesicBetween η (U n) (u t) ∧ EndpointInequality φ lam η) :
    let L := slopeR φ (U 0)
    let M := rateM_M T lam L
    ∀ t ∈ Icc (0 : ℝ) T,
      dist (pcInterp τ U t) (u t) ≤
        rateM_C1 T lam L 0 * τ +
        rateM_C2 T lam L 0 * ω_χ (M * τ) +
        rateM_C3 T lam L 0 *
          ∑ n ∈ Finset.Icc 1 (Nat.ceil (T / τ)),
            χ (U n) * Real.sqrt (DeltaSq (back n) (fwd n)) := by
  refine p_rate_M hT le_rfl hlsc hS hu hustart hu0 hω_mono hω_nn hχ_range hχ_mod ?_
  intro n hn1 hnN t ht
  obtain ⟨η, hη, hη_conv⟩ := hobs_adm n hn1 hnN t ht
  obtain ⟨hcat_m, hcbb_m⟩ := hpatch n hn1 hnN t ht
  refine ⟨η, hη, hη_conv, ?_⟩
  have hχn := hχ_range n (by omega)
  have hd_n : dseq U n = dist (U n) (U (n - 1)) := by unfold dseq; rw [dist_comm]
  have hd_n1 : dseq U (n + 1) = dist (U n) (U (n + 1)) := by unfold dseq; simp
  rw [hd_n, hd_n1]
  have h := blend_of_cat0_cbb0 hcat hopen hconv hcbb (hback_g n hn1 hnN) (hfwd_g n hn1 hnN)
    hη hχn.1 hχn.2 hcat_m hcbb_m
  simpa using h

end DischargedRateM

end CurvatureSign
