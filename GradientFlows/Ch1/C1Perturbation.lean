module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 1.
   Written by antigravity (Google DeepMind) under the direction of Vaios Laschos. -/

public import Mathlib
public import GradientFlows.Ch1.ConvexSubdiff
public import GradientFlows.Ch1.VectorDerivative

/-!
# AGS Chapter 1.4: Corollary 1.4.5 — `C¹` perturbations of convex functions

Formalises `AGS-1.4.5` (Corollary 1.4.5, pp. 36–37): for `φ = φ₁ + φ₂` with `φ₁ : B → (-∞, +∞]`
convex lsc and `φ₂ : B → ℝ` of class `C¹`:

* `mem_frechetSubdiff_add_hasFDerivAt_iff` : sum rule `∂(φ₁ + φ₂)(v) = ∂φ₁(v) + Dφ₂(v)` (for any
  `NeverBot φ₁` and Fréchet differentiable `φ₂` at `v`).
* `metricSlope_add_hasFDerivAt_zero` : adding a function with `Dφ₂(v) = 0` preserves `|∂φ|(v)`.
* `metricSlope_add_hasFDerivAt_eq_subdiffNorm`, `nonempty_minimalSection_add_hasFDerivAt` :
  `|∂φ|(v) = min {‖ξ‖_* : ξ ∈ ∂φ(v)} = ‖∂°φ(v)‖_*` (AGS (1.4.18) for `φ = φ₁ + φ₂`, holding on
  any real normed space whenever `φ₁` is convex and `φ₂` is Fréchet differentiable at `v`).
* `frechetSubdiff_add_c1_graph_seqClosed` : sequential strong–weak* closedness of the graph of
  `∂φ` with energy convergence `φ(v_n) → φ(v)` (AGS (1.4.17) for `φ = φ₁ + φ₂`, on a Banach space
  with `φ₁` convex lsc and `φ₂ ∈ C¹`).
* `lowerSemicontinuous_metricSlope_add_c1` : `|∂(φ₁ + φ₂)|` is lower semicontinuous.
* `isStrongUpperGradient_metricSlope_add_c1`, `isStrongUpperGradient_subdiffNorm_add_c1` :
  `|∂(φ₁ + φ₂)|` and `‖∂°(φ₁ + φ₂)‖_*` are strong upper gradients of `φ₁ + φ₂`.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

private theorem neverBot_add_coe {X : Type*} {φ₁ : X → EReal} (hnb : NeverBot φ₁) (φ₂ : X → ℝ) :
    NeverBot (fun x => φ₁ x + (φ₂ x : EReal)) := by
  intro x hbot
  change φ₁ x + (φ₂ x : EReal) = ⊥ at hbot
  have h1 := hnb x
  induction h : φ₁ x with
  | bot => exact h1 h
  | coe a =>
    rw [h, ← EReal.coe_add] at hbot
    exact EReal.coe_ne_bot _ hbot
  | top =>
    rw [h, EReal.top_add_coe] at hbot
    exact top_ne_bot hbot

private theorem ereal_add_coe_assoc (x : EReal) (a b : ℝ) :
    x + (a : EReal) + (b : EReal) = x + ((a + b : ℝ) : EReal) := by
  induction x with
  | bot => simp
  | coe c =>
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
    congr 1
    ring
  | top => simp

private theorem ereal_coe_max' (a b : ℝ) :
    ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.2 h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.2 h)]

section NormedSpace

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- **AGS Corollary 1.4.5, sum rule (`∂(φ₁ + φ₂)(v) = ∂φ₁(v) + Dφ₂(v)`):**
for any `NeverBot φ₁` and any `φ₂ : B → ℝ` Fréchet differentiable at `v` with derivative `D`,
`ξ ∈ ∂(φ₁ + φ₂)(v) ↔ ξ - D ∈ ∂φ₁(v)`. -/
theorem mem_frechetSubdiff_add_hasFDerivAt_iff {φ₁ : B → EReal} (hnb : NeverBot φ₁)
    {φ₂ : B → ℝ} {D : StrongDual ℝ B} {v : B} (hD : HasFDerivAt φ₂ D v)
    {ξ : StrongDual ℝ B} :
    ξ ∈ frechetSubdiff (fun x => φ₁ x + (φ₂ x : EReal)) v ↔
      ξ - D ∈ frechetSubdiff φ₁ v := by
  have hnb' := neverBot_add_coe hnb φ₂
  rw [mem_frechetSubdiff_iff hnb', mem_frechetSubdiff_iff hnb, dom_add_coe]
  constructor
  · rintro ⟨hv, hε⟩
    refine ⟨hv, fun ε hεpos => ?_⟩
    have h1 := hε (ε / 2) (half_pos hεpos)
    have h2 := hD.isLittleO.bound (half_pos hεpos)
    filter_upwards [h1, h2] with w hw₁ hw₂
    by_cases hwdom : w ∈ dom φ₁
    · have hw₁_eq : φ₁ w = ((φ₁ w).toReal : EReal) := (EReal.coe_toReal hwdom.ne (hnb w)).symm
      have hw'_eq : φ₁ w + (φ₂ w : EReal) = (((φ₁ w).toReal + φ₂ w : ℝ) : EReal) := by
        conv_lhs => rw [hw₁_eq]
        rw [← EReal.coe_add]
      rw [hw'_eq, EVIPaper.Sec2.toReal_add_coe hv.ne (hnb v) (φ₂ v), EReal.coe_le_coe_iff] at hw₁
      rw [Real.norm_eq_abs] at hw₂
      have habs := le_of_abs_le hw₂
      rw [hw₁_eq, EReal.coe_le_coe_iff]
      change (φ₁ v).toReal + (ξ (w - v) - D (w - v)) - ε * ‖w - v‖ ≤ (φ₁ w).toReal
      linarith
    · have hwtop : φ₁ w = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hwdom
      rw [hwtop]
      exact le_top
  · rintro ⟨hv, hε⟩
    refine ⟨hv, fun ε hεpos => ?_⟩
    have h1 := hε (ε / 2) (half_pos hεpos)
    have h2 := hD.isLittleO.bound (half_pos hεpos)
    filter_upwards [h1, h2] with w hw₁ hw₂
    by_cases hwdom : w ∈ dom φ₁
    · have hw₁_eq : φ₁ w = ((φ₁ w).toReal : EReal) := (EReal.coe_toReal hwdom.ne (hnb w)).symm
      have hw'_eq : φ₁ w + (φ₂ w : EReal) = (((φ₁ w).toReal + φ₂ w : ℝ) : EReal) := by
        conv_lhs => rw [hw₁_eq]
        rw [← EReal.coe_add]
      rw [hw₁_eq, EReal.coe_le_coe_iff] at hw₁
      change (φ₁ v).toReal + (ξ (w - v) - D (w - v)) - (ε / 2) * ‖w - v‖ ≤ (φ₁ w).toReal at hw₁
      rw [Real.norm_eq_abs] at hw₂
      have habs := neg_le_of_abs_le hw₂
      rw [hw'_eq, EVIPaper.Sec2.toReal_add_coe hv.ne (hnb v) (φ₂ v), EReal.coe_le_coe_iff]
      linarith
    · have hwtop : φ₁ w = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hwdom
      rw [hwtop, EReal.top_add_coe]
      exact le_top

/-- Set-equality form of the sum rule: `∂(φ₁ + φ₂)(v) = (· + D) '' ∂φ₁(v)`. -/
theorem frechetSubdiff_add_hasFDerivAt {φ₁ : B → EReal} (hnb : NeverBot φ₁)
    {φ₂ : B → ℝ} {D : StrongDual ℝ B} {v : B} (hD : HasFDerivAt φ₂ D v) :
    frechetSubdiff (fun x => φ₁ x + (φ₂ x : EReal)) v =
      (fun ξ₁ => ξ₁ + D) '' frechetSubdiff φ₁ v := by
  ext ξ
  rw [mem_frechetSubdiff_add_hasFDerivAt_iff hnb hD]
  constructor
  · intro h
    exact ⟨ξ - D, h, sub_add_cancel ξ D⟩
  · rintro ⟨ξ₁, hξ₁, rfl⟩
    simpa using hξ₁

/-- One direction of slope invariance under a perturbation with zero derivative at `v`. -/
private theorem metricSlope_le_add_hasFDerivAt_zero {ψ : B → EReal} (hnb : NeverBot ψ)
    {f : B → ℝ} {v : B} (hf : HasFDerivAt f (0 : StrongDual ℝ B) v) :
    metricSlope ψ v ≤ metricSlope (fun x => ψ x + (f x : EReal)) v := by
  by_cases hv : v ∈ dom ψ
  · have hv' : v ∈ dom (fun x => ψ x + (f x : EReal)) := by rwa [dom_add_coe]
    by_cases htop : metricSlope (fun x => ψ x + (f x : EReal)) v = ⊤
    · rw [htop]; exact le_top
    have hnb' := neverBot_add_coe hnb f
    have hms_ne_bot : metricSlope (fun x => ψ x + (f x : EReal)) v ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (metricSlope_nonneg _ v))
    set r : ℝ := (metricSlope (fun x => ψ x + (f x : EReal)) v).toReal with hr_def
    have hr_eq : metricSlope (fun x => ψ x + (f x : EReal)) v = (r : EReal) :=
      (EReal.coe_toReal htop hms_ne_bot).symm
    have hr0 : 0 ≤ r := by
      have := metricSlope_nonneg (fun x => ψ x + (f x : EReal)) v
      rw [hr_eq] at this
      exact EReal.coe_nonneg.1 this
    rw [hr_eq]
    -- Show `metricSlope ψ v ≤ r + ε` for every `ε > 0`
    have hle_eps : ∀ ε : ℝ, 0 < ε → metricSlope ψ v ≤ ((r + ε : ℝ) : EReal) := by
      intro ε hε
      have hlt_ms : metricSlope (fun x => ψ x + (f x : EReal)) v < ((r + ε / 2 : ℝ) : EReal) := by
        rw [hr_eq, EReal.coe_lt_coe_iff]
        linarith
      rw [metricSlope_eq_of_mem_dom hv'] at hlt_ms
      have hlimsup_lt : Filter.limsup
          (fun y : B => max ((ψ v + (f v : EReal)) - (ψ y + (f y : EReal))) 0 /
            ((dist v y : ℝ) : EReal)) (𝓝[≠] v) < ((r + ε / 2 : ℝ) : EReal) :=
        lt_of_le_of_lt (le_max_right _ _) hlt_ms
      have hev1 : ∀ᶠ y in 𝓝[≠] v,
          max ((ψ v + (f v : EReal)) - (ψ y + (f y : EReal))) 0 /
            ((dist v y : ℝ) : EReal) < ((r + ε / 2 : ℝ) : EReal) :=
        Filter.eventually_lt_of_limsup_lt hlimsup_lt
      have hev2 : ∀ᶠ y in 𝓝[≠] v, ‖f y - f v‖ ≤ (ε / 2) * ‖y - v‖ := by
        have hbd := hf.isLittleO.bound (half_pos hε)
        filter_upwards [nhdsWithin_le_nhds hbd] with y hy
        simpa using hy
      rw [metricSlope_eq_of_mem_dom hv]
      refine max_le (EReal.coe_nonneg.2 (by linarith)) ?_
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      have hv_eq : ψ v = ((ψ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
      filter_upwards [hev1, hev2, self_mem_nhdsWithin] with y hy1 hy2 hyv
      have hnorm : 0 < ‖y - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hyv)
      have hdist : dist v y = ‖y - v‖ := by rw [dist_comm, dist_eq_norm]
      by_cases hy : y ∈ dom ψ
      · have hy_eq : ψ y = ((ψ y).toReal : EReal) := (EReal.coe_toReal hy.ne (hnb y)).symm
        have hv'_eq : ψ v + (f v : EReal) = (((ψ v).toReal + f v : ℝ) : EReal) := by
          conv_lhs => rw [hv_eq]
          rw [← EReal.coe_add]
        have hy'_eq : ψ y + (f y : EReal) = (((ψ y).toReal + f y : ℝ) : EReal) := by
          conv_lhs => rw [hy_eq]
          rw [← EReal.coe_add]
        rw [hv'_eq, hy'_eq, hdist, ← EReal.coe_sub, ← EReal.coe_zero, ← ereal_coe_max',
          ← EReal.coe_div, EReal.coe_lt_coe_iff, div_lt_iff₀ hnorm] at hy1
        have h1 : (ψ v).toReal + f v - ((ψ y).toReal + f y) ≤ (r + ε / 2) * ‖y - v‖ :=
          (le_max_left _ _).trans hy1.le
        rw [Real.norm_eq_abs] at hy2
        have h2 := le_of_abs_le hy2
        have hsub : (ψ v).toReal - (ψ y).toReal ≤ (r + ε) * ‖y - v‖ := by linarith
        have hmax : max ((ψ v).toReal - (ψ y).toReal) 0 ≤ (r + ε) * ‖y - v‖ :=
          max_le hsub (mul_nonneg (by linarith) (norm_nonneg _))
        rw [hv_eq, hy_eq, hdist, ← EReal.coe_sub, ← EReal.coe_zero, ← ereal_coe_max',
          ← EReal.coe_div, EReal.coe_le_coe_iff, div_le_iff₀ hnorm]
        exact hmax
      · have hytop : ψ y = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hy
        have hsub : ψ v - ψ y = ⊥ := by rw [hv_eq, hytop]; rfl
        rw [hsub, max_eq_right bot_le, EReal.zero_div]
        exact EReal.coe_nonneg.2 (by linarith)
    by_contra hgt
    push Not at hgt
    obtain ⟨M, hM1, hM2⟩ := EReal.exists_between_coe_real hgt
    rw [EReal.coe_lt_coe_iff] at hM1
    have hle := hle_eps (M - r) (sub_pos.2 hM1)
    have hMr : r + (M - r) = M := by ring
    rw [hMr] at hle
    exact not_lt.2 hle hM2
  · have hv' : v ∉ dom (fun x => ψ x + (f x : EReal)) := by rwa [dom_add_coe]
    rw [metricSlope_of_not_mem_dom _ hv']
    exact le_top

/-- **AGS Corollary 1.4.5, slope invariance:** adding a function with `Df(v) = 0` preserves
the local metric slope `|∂(ψ + f)|(v) = |∂ψ|(v)`. -/
theorem metricSlope_add_hasFDerivAt_zero {ψ : B → EReal} (hnb : NeverBot ψ)
    {f : B → ℝ} {v : B} (hf : HasFDerivAt f (0 : StrongDual ℝ B) v) :
    metricSlope (fun x => ψ x + (f x : EReal)) v = metricSlope ψ v := by
  refine le_antisymm ?_ (metricSlope_le_add_hasFDerivAt_zero hnb hf)
  have hnb' := neverBot_add_coe hnb f
  have hneg : HasFDerivAt (fun x => -f x) (0 : StrongDual ℝ B) v := by
    have h := hf.neg
    rwa [neg_zero] at h
  have h := metricSlope_le_add_hasFDerivAt_zero hnb' hneg
  have hcancel : (fun x => (ψ x + (f x : EReal)) + ((-f x : ℝ) : EReal)) = ψ := by
    funext x
    rw [ereal_add_coe_assoc, add_neg_cancel, EReal.coe_zero, add_zero]
  rwa [hcancel] at h

/-- Helper: adding a continuous linear functional to a convex `φ₁ : B → (-∞, +∞]` preserves
convexity. -/
private theorem convexOn_add_continuousLinearMap {φ₁ : B → EReal} (hnb : NeverBot φ₁)
    (hconv : ConvexOn ℝ (dom φ₁) (fun x => (φ₁ x).toReal)) (D : StrongDual ℝ B) :
    ConvexOn ℝ (dom (fun x => φ₁ x + (D x : EReal)))
      (fun x => (φ₁ x + (D x : EReal)).toReal) := by
  rw [dom_add_coe]
  refine ⟨hconv.1, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : a • x + b • y ∈ dom φ₁ := hconv.1 hx hy ha hb hab
  dsimp only
  rw [EVIPaper.Sec2.toReal_add_coe hxy.ne (hnb _) (D _),
    EVIPaper.Sec2.toReal_add_coe hx.ne (hnb _) (D _),
    EVIPaper.Sec2.toReal_add_coe hy.ne (hnb _) (D _)]
  have hcv := hconv.2 hx hy ha hb hab
  simp only [smul_eq_mul, map_add, map_smul] at hcv ⊢
  linarith

/-- **AGS Corollary 1.4.5, (1.4.18):** for `φ = φ₁ + φ₂` with `φ₁` convex and `φ₂` Fréchet
differentiable at `v`, `|∂φ|(v) = ‖∂°φ(v)‖_* = inf {‖ξ‖_* : ξ ∈ ∂φ(v)}`. -/
theorem metricSlope_add_hasFDerivAt_eq_subdiffNorm {φ₁ : B → EReal} (hnb : NeverBot φ₁)
    (hconv : ConvexOn ℝ (dom φ₁) (fun x => (φ₁ x).toReal))
    {φ₂ : B → ℝ} {D : StrongDual ℝ B} {v : B} (hD : HasFDerivAt φ₂ D v) :
    metricSlope (fun x => φ₁ x + (φ₂ x : EReal)) v =
      subdiffNorm (fun x => φ₁ x + (φ₂ x : EReal)) v := by
  let ψ : B → EReal := fun x => φ₁ x + (D x : EReal)
  let f : B → ℝ := fun x => φ₂ x - D x
  have hdecomp : (fun x => φ₁ x + (φ₂ x : EReal)) = (fun x => ψ x + (f x : EReal)) := by
    funext x
    simp only [ψ, f, ereal_add_coe_assoc, add_sub_cancel]
  have hf : HasFDerivAt f (0 : StrongDual ℝ B) v := by
    have h := hD.sub D.hasFDerivAt
    rwa [sub_self] at h
  have hnbψ : NeverBot ψ := neverBot_add_coe hnb D
  have hconvψ : ConvexOn ℝ (dom ψ) (fun x => (ψ x).toReal) :=
    convexOn_add_continuousLinearMap hnb hconv D
  have hsub_eq : frechetSubdiff (fun x => ψ x + (f x : EReal)) v = frechetSubdiff ψ v := by
    ext ξ
    simpa using mem_frechetSubdiff_add_hasFDerivAt_iff hnbψ hf (ξ := ξ)
  rw [hdecomp, metricSlope_add_hasFDerivAt_zero hnbψ hf,
    metricSlope_eq_subdiffNorm_of_convex hnbψ hconvψ v]
  simp only [subdiffNorm, hsub_eq]

/-- **AGS Corollary 1.4.5, attainment of the minimum in (1.4.18):** whenever `|∂(φ₁ + φ₂)|(v) < ∞`,
the minimal section `∂°(φ₁ + φ₂)(v)` is nonempty. -/
theorem nonempty_minimalSection_add_hasFDerivAt {φ₁ : B → EReal} (hnb : NeverBot φ₁)
    (hconv : ConvexOn ℝ (dom φ₁) (fun x => (φ₁ x).toReal))
    {φ₂ : B → ℝ} {D : StrongDual ℝ B} {v : B} (hD : HasFDerivAt φ₂ D v)
    (hfin : metricSlope (fun x => φ₁ x + (φ₂ x : EReal)) v < ⊤) :
    (minimalSection (fun x => φ₁ x + (φ₂ x : EReal)) v).Nonempty := by
  let ψ : B → EReal := fun x => φ₁ x + (D x : EReal)
  let f : B → ℝ := fun x => φ₂ x - D x
  have hdecomp : (fun x => φ₁ x + (φ₂ x : EReal)) = (fun x => ψ x + (f x : EReal)) := by
    funext x
    simp only [ψ, f, ereal_add_coe_assoc, add_sub_cancel]
  have hf : HasFDerivAt f (0 : StrongDual ℝ B) v := by
    have h := hD.sub D.hasFDerivAt
    rwa [sub_self] at h
  have hnbψ : NeverBot ψ := neverBot_add_coe hnb D
  have hconvψ : ConvexOn ℝ (dom ψ) (fun x => (ψ x).toReal) :=
    convexOn_add_continuousLinearMap hnb hconv D
  have hsub_eq : frechetSubdiff (fun x => ψ x + (f x : EReal)) v = frechetSubdiff ψ v := by
    ext ξ
    simpa using mem_frechetSubdiff_add_hasFDerivAt_iff hnbψ hf (ξ := ξ)
  have hmin_eq : minimalSection (fun x => ψ x + (f x : EReal)) v = minimalSection ψ v := by
    simp only [minimalSection, hsub_eq]
  rw [hdecomp, hmin_eq]
  rw [hdecomp, metricSlope_add_hasFDerivAt_zero hnbψ hf] at hfin
  exact nonempty_minimalSection_of_convex hnbψ hconvψ hfin

/-- **AGS Corollary 1.4.5 (`ContDiff ℝ 1` wrapper for (1.4.18)):**
`|∂(φ₁ + φ₂)|(v) = ‖∂°(φ₁ + φ₂)(v)‖_*` for every `v ∈ B`. -/
theorem metricSlope_add_c1_eq_subdiffNorm {φ₁ : B → EReal} (hnb : NeverBot φ₁)
    (hconv : ConvexOn ℝ (dom φ₁) (fun x => (φ₁ x).toReal))
    {φ₂ : B → ℝ} (hφ₂ : ContDiff ℝ 1 φ₂) (v : B) :
    metricSlope (fun x => φ₁ x + (φ₂ x : EReal)) v =
      subdiffNorm (fun x => φ₁ x + (φ₂ x : EReal)) v :=
  metricSlope_add_hasFDerivAt_eq_subdiffNorm hnb hconv
    ((hφ₂.differentiable one_ne_zero v).hasFDerivAt)

end NormedSpace

section BanachSpace

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- **AGS Corollary 1.4.5, (1.4.17):** for `φ = φ₁ + φ₂` on a Banach space `B`, with `φ₁` convex
and lsc and `φ₂ ∈ C¹(B; ℝ)`, the graph of `∂φ` is sequentially strong–weak* closed with energy
convergence `φ(v_n) → φ(v)`. -/
theorem frechetSubdiff_add_c1_graph_seqClosed {φ₁ : B → EReal} (hnb : NeverBot φ₁)
    (hlsc : LowerSemicontinuous φ₁)
    (hconv : ConvexOn ℝ (dom φ₁) (fun x => (φ₁ x).toReal))
    {φ₂ : B → ℝ} (hφ₂ : ContDiff ℝ 1 φ₂)
    {vn : ℕ → B} {v : B} {ξn : ℕ → StrongDual ℝ B} {ξ : StrongDual ℝ B}
    (hmem : ∀ n, ξn n ∈ frechetSubdiff (fun x => φ₁ x + (φ₂ x : EReal)) (vn n))
    (hvn : Tendsto vn atTop (𝓝 v))
    (hξn : ∀ x : B, Tendsto (fun n => ξn n x) atTop (𝓝 (ξ x))) :
    ξ ∈ frechetSubdiff (fun x => φ₁ x + (φ₂ x : EReal)) v ∧
      Tendsto (fun n => φ₁ (vn n) + (φ₂ (vn n) : EReal)) atTop
        (𝓝 (φ₁ v + (φ₂ v : EReal))) := by
  have hD : ∀ x : B, HasFDerivAt φ₂ (fderiv ℝ φ₂ x) x :=
    fun x => (hφ₂.differentiable one_ne_zero x).hasFDerivAt
  have hmem₁ : ∀ n, ξn n - fderiv ℝ φ₂ (vn n) ∈ frechetSubdiff φ₁ (vn n) :=
    fun n => (mem_frechetSubdiff_add_hasFDerivAt_iff hnb (hD (vn n))).1 (hmem n)
  have hcontD : Continuous (fderiv ℝ φ₂) := hφ₂.continuous_fderiv one_ne_zero
  have hξn₁ : ∀ x : B, Tendsto (fun n => (ξn n - fderiv ℝ φ₂ (vn n)) x) atTop
      (𝓝 ((ξ - fderiv ℝ φ₂ v) x)) := by
    intro x
    have hD_eval : Tendsto (fun n => fderiv ℝ φ₂ (vn n) x) atTop (𝓝 (fderiv ℝ φ₂ v x)) :=
      ((ContinuousLinearMap.apply ℝ ℝ x).continuous.comp hcontD).tendsto v |>.comp hvn
    exact (hξn x).sub hD_eval
  obtain ⟨hξ₁, hφ₁_tend⟩ :=
    frechetSubdiff_graph_seqClosed hnb hlsc hconv hmem₁ hvn hξn₁
  have hξ : ξ ∈ frechetSubdiff (fun x => φ₁ x + (φ₂ x : EReal)) v :=
    (mem_frechetSubdiff_add_hasFDerivAt_iff hnb (hD v)).2 hξ₁
  have hv₁ : v ∈ dom φ₁ := hξ₁.1
  have hφ₁_real : Tendsto (fun n => (φ₁ (vn n)).toReal) atTop (𝓝 (φ₁ v).toReal) := by
    have hfun : (fun n => φ₁ (vn n)) = (fun n => ((φ₁ (vn n)).toReal : EReal)) := by
      funext n
      exact (EReal.coe_toReal (hmem₁ n).1.ne (hnb (vn n))).symm
    rw [hfun, ← EReal.coe_toReal hv₁.ne (hnb v), EReal.tendsto_coe] at hφ₁_tend
    exact hφ₁_tend
  have hφ₂_tend : Tendsto (fun n => φ₂ (vn n)) atTop (𝓝 (φ₂ v)) :=
    (hφ₂.continuous.tendsto v).comp hvn
  have hsum_real : Tendsto (fun n => (φ₁ (vn n)).toReal + φ₂ (vn n)) atTop
      (𝓝 ((φ₁ v).toReal + φ₂ v)) :=
    hφ₁_real.add hφ₂_tend
  refine ⟨hξ, ?_⟩
  have hfun' : (fun n => φ₁ (vn n) + (φ₂ (vn n) : EReal)) =
      (fun n => (((φ₁ (vn n)).toReal + φ₂ (vn n) : ℝ) : EReal)) := by
    funext n
    conv_lhs => rw [← EReal.coe_toReal (hmem₁ n).1.ne (hnb (vn n))]
    rw [← EReal.coe_add]
  have hlim' : φ₁ v + (φ₂ v : EReal) = (((φ₁ v).toReal + φ₂ v : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hv₁.ne (hnb v)]
    rw [← EReal.coe_add]
  rw [hfun', hlim', EReal.tendsto_coe]
  exact hsum_real

end BanachSpace

section StrongUpperGradient

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

omit [NormedSpace ℝ B] in
/-- Adding a continuous real-valued function to a lower semicontinuous `NeverBot` functional
preserves lower semicontinuity. -/
private theorem lowerSemicontinuous_add_coe {φ₁ : B → EReal} (hlsc : LowerSemicontinuous φ₁)
    (hnb : NeverBot φ₁) {g : B → ℝ} (hg : Continuous g) :
    LowerSemicontinuous (fun x => φ₁ x + (g x : EReal)) := by
  intro x₀ c hc
  induction c with
  | bot =>
    exact Eventually.of_forall fun x => bot_lt_iff_ne_bot.2 (neverBot_add_coe hnb g x)
  | top => exact absurd hc (not_lt.2 le_top)
  | coe r =>
    change (r : EReal) < φ₁ x₀ + (g x₀ : EReal) at hc
    have hlt : ((r - g x₀ : ℝ) : EReal) < φ₁ x₀ := by
      have hnb0 := hnb x₀
      induction h : φ₁ x₀ with
      | bot => exact absurd h hnb0
      | top => exact EReal.coe_lt_top _
      | coe a =>
        rw [h, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hc
        rw [EReal.coe_lt_coe_iff]
        linarith
    obtain ⟨M, hM1, hM2⟩ := EReal.exists_between_coe_real hlt
    rw [EReal.coe_lt_coe_iff] at hM1
    filter_upwards [hlsc x₀ (M : EReal) hM2,
      hg.continuousAt.eventually (lt_mem_nhds (show g x₀ - (M - (r - g x₀)) < g x₀ by linarith))]
      with x hx₁ hx₂
    change (M : EReal) < φ₁ x at hx₁
    change (r : EReal) < φ₁ x + (g x : EReal)
    have hnbx := hnb x
    induction h : φ₁ x with
    | bot => exact absurd h hnbx
    | top => rw [EReal.top_add_coe]; exact EReal.coe_lt_top _
    | coe a =>
      rw [h, EReal.coe_lt_coe_iff] at hx₁
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith

/-- Perturbation bound on the local slope of a convex functional plus a differentiable function:
`|∂φ₁|(x) ≤ |∂(φ₁ + φ₂)|(x) + ‖Dφ₂(x)‖`. -/
private theorem metricSlope_le_add_norm_fderiv {φ₁ : B → EReal} (hnb : NeverBot φ₁)
    (hconv : ConvexOn ℝ (dom φ₁) (fun x => (φ₁ x).toReal))
    {φ₂ : B → ℝ} {D : StrongDual ℝ B} {x : B} (hD : HasFDerivAt φ₂ D x) :
    metricSlope φ₁ x ≤ metricSlope (fun y => φ₁ y + (φ₂ y : EReal)) x + ((‖D‖ : ℝ) : EReal) := by
  rw [metricSlope_eq_subdiffNorm_of_convex hnb hconv x,
    metricSlope_add_hasFDerivAt_eq_subdiffNorm hnb hconv hD]
  set φ : B → EReal := fun y => φ₁ y + (φ₂ y : EReal)
  by_cases htop : subdiffNorm φ x = ⊤
  · rw [htop, EReal.top_add_coe]; exact le_top
  have hnb_sn : subdiffNorm φ x ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (subdiffNorm_nonneg φ x))
  set r : ℝ := (subdiffNorm φ x).toReal
  have hr_eq : subdiffNorm φ x = (r : EReal) := (EReal.coe_toReal htop hnb_sn).symm
  rw [hr_eq, ← EReal.coe_add]
  have hle_eps : ∀ ε > 0, subdiffNorm φ₁ x ≤ ((r + ‖D‖ + ε : ℝ) : EReal) := by
    intro ε hε
    have hlt : subdiffNorm φ x < ((r + ε : ℝ) : EReal) := by
      rw [hr_eq, EReal.coe_lt_coe_iff]; linarith
    unfold subdiffNorm at hlt
    rw [iInf_lt_iff] at hlt
    obtain ⟨ξ, hξlt⟩ := hlt
    rw [iInf_lt_iff] at hξlt
    obtain ⟨hξ, hξnorm⟩ := hξlt
    rw [EReal.coe_lt_coe_iff] at hξnorm
    have hξ₁ : ξ - D ∈ frechetSubdiff φ₁ x := (mem_frechetSubdiff_add_hasFDerivAt_iff hnb hD).1 hξ
    refine (subdiffNorm_le_of_mem hξ₁).trans (EReal.coe_le_coe_iff.2 ?_)
    have htri : ‖ξ - D‖ ≤ ‖ξ‖ + ‖D‖ := norm_sub_le ξ D
    linarith
  by_contra hgt
  push Not at hgt
  obtain ⟨M, hM1, hM2⟩ := EReal.exists_between_coe_real hgt
  rw [EReal.coe_lt_coe_iff] at hM1
  have hle := hle_eps (M - (r + ‖D‖)) (sub_pos.2 hM1)
  have hMr : r + ‖D‖ + (M - (r + ‖D‖)) = M := by ring
  rw [hMr] at hle
  exact not_lt.2 hle hM2

/-- **AGS Corollary 1.4.5, lower semicontinuity of `|∂(φ₁ + φ₂)|`:**
if `φ₁ : B → (-∞, +∞]` is convex and lsc and `φ₂ : B → ℝ` is `C¹`, then
`x ↦ |∂(φ₁ + φ₂)|(x)` is lower semicontinuous on `B`. -/
theorem lowerSemicontinuous_metricSlope_add_c1 {φ₁ : B → EReal}
    (hlsc : LowerSemicontinuous φ₁) (hnb : NeverBot φ₁)
    (hconv : ConvexOn ℝ (dom φ₁) (fun x => (φ₁ x).toReal))
    {φ₂ : B → ℝ} (hφ₂ : ContDiff ℝ 1 φ₂) :
    LowerSemicontinuous (metricSlope (fun x => φ₁ x + (φ₂ x : EReal))) := by
  set φ : B → EReal := fun x => φ₁ x + (φ₂ x : EReal)
  intro x₀ c hc
  induction c with
  | bot =>
    exact Eventually.of_forall fun x =>
      lt_of_lt_of_le (EReal.bot_lt_coe 0) (metricSlope_nonneg φ x)
  | top => exact absurd hc (not_lt.2 le_top)
  | coe r =>
    set D₀ : StrongDual ℝ B := fderiv ℝ φ₂ x₀
    set ψ : B → EReal := fun x => φ₁ x + (D₀ x : EReal)
    set f : B → ℝ := fun x => φ₂ x - D₀ x
    have hdecomp : φ = fun x => ψ x + (f x : EReal) := by
      funext x
      simp only [φ, ψ, f, ereal_add_coe_assoc, add_sub_cancel]
    have hD : ∀ x : B, HasFDerivAt φ₂ (fderiv ℝ φ₂ x) x :=
      fun x => (hφ₂.differentiable one_ne_zero x).hasFDerivAt
    have hfD : ∀ x : B, HasFDerivAt f (fderiv ℝ φ₂ x - D₀) x :=
      fun x => (hD x).sub D₀.hasFDerivAt
    have hf0 : HasFDerivAt f (0 : StrongDual ℝ B) x₀ := by
      simpa [D₀] using hfD x₀
    have hnbψ : NeverBot ψ := neverBot_add_coe hnb D₀
    have hconvψ : ConvexOn ℝ (dom ψ) (fun x => (ψ x).toReal) :=
      convexOn_add_continuousLinearMap hnb hconv D₀
    have hlscψ : LowerSemicontinuous ψ :=
      lowerSemicontinuous_add_coe hlsc hnb D₀.continuous
    have hmsψ_lsc : LowerSemicontinuous (metricSlope ψ) := by
      have heq : metricSlope ψ = globalSlope ψ := by
        ext x; exact metricSlope_eq_globalSlope_of_convex hnbψ hconvψ x
      rw [heq]
      exact lowerSemicontinuous_globalSlope hlscψ hnbψ
    have hms_eq0 : metricSlope φ x₀ = metricSlope ψ x₀ := by
      rw [hdecomp]
      exact metricSlope_add_hasFDerivAt_zero hnbψ hf0
    rw [hms_eq0] at hc
    obtain ⟨M, hM1, hM2⟩ := EReal.exists_between_coe_real hc
    rw [EReal.coe_lt_coe_iff] at hM1
    have hε : 0 < M - r := sub_pos.2 hM1
    have hcontD : Continuous (fun x => ‖fderiv ℝ φ₂ x - D₀‖) :=
      ((hφ₂.continuous_fderiv one_ne_zero).sub continuous_const).norm
    have hD_small : ∀ᶠ x in 𝓝 x₀, ‖fderiv ℝ φ₂ x - D₀‖ < M - r :=
      hcontD.continuousAt.eventually (gt_mem_nhds (by simpa [D₀] using hε))
    filter_upwards [hmsψ_lsc x₀ (M : EReal) hM2, hD_small] with x hx₁ hx₂
    have hle := metricSlope_le_add_norm_fderiv hnbψ hconvψ (hfD x)
    rw [← hdecomp] at hle
    have hlt : (M : EReal) < metricSlope φ x + ((‖fderiv ℝ φ₂ x - D₀‖ : ℝ) : EReal) :=
      lt_of_lt_of_le hx₁ hle
    have hnb_ms : metricSlope φ x ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (metricSlope_nonneg φ x))
    induction h : metricSlope φ x with
    | bot => exact absurd h hnb_ms
    | top => exact EReal.coe_lt_top r
    | coe a =>
      rw [h, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hlt
      exact EReal.coe_lt_coe_iff.2 (by linarith)

/-- Local uniform Lipschitz bound for a `C¹` scalar function on a compact set. -/
private theorem exists_lipschitz_bound_c1_on_compact {φ₂ : B → ℝ} (hφ₂ : ContDiff ℝ 1 φ₂)
    {K : Set B} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ η : ℝ, 0 < η ∧
      ∀ x ∈ K, ∀ y ∈ Metric.ball x η, |φ₂ y - φ₂ x| ≤ M * dist y x := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, le_rfl, 1, zero_lt_one, fun _ h => False.elim h⟩
  have hcontD : Continuous (fderiv ℝ φ₂) := hφ₂.continuous_fderiv one_ne_zero
  have hδ : ∀ x ∈ K, ∃ δ > 0, ∀ z ∈ Metric.ball x δ, ‖fderiv ℝ φ₂ z‖ ≤ ‖fderiv ℝ φ₂ x‖ + 1 := by
    intro x _
    have h1 : ∀ᶠ z in 𝓝 x, ‖fderiv ℝ φ₂ z‖ < ‖fderiv ℝ φ₂ x‖ + 1 :=
      hcontD.norm.continuousAt.eventually (gt_mem_nhds (show ‖fderiv ℝ φ₂ x‖ < ‖fderiv ℝ φ₂ x‖ + 1 by linarith))
    obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.1 h1
    exact ⟨δ, hδpos, fun z hz => (hball hz).le⟩
  choose δ hδpos hδbd using hδ
  classical
  let r : B → ℝ := fun x => if hx : x ∈ K then δ x hx else 1
  have hr_pos : ∀ x, 0 < r x := fun x => by
    dsimp only [r]; split_ifs with hx
    · exact hδpos x hx
    · exact zero_lt_one
  have hr_bd : ∀ x ∈ K, ∀ z ∈ Metric.ball x (r x), ‖fderiv ℝ φ₂ z‖ ≤ ‖fderiv ℝ φ₂ x‖ + 1 := by
    intro x hx z hz
    dsimp only [r] at hz
    rw [dite_eq_left hx] at hz
    exact hδbd x hx z hz
  obtain ⟨tset, htK, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image
    (fun x _ => Metric.isOpen_ball (x := x) (ε := r x / 2))
    (fun x hx => mem_biUnion hx (Metric.mem_ball_self (half_pos (hr_pos x))))
  let s : Finset B := ht_fin.toFinset
  have hsK : ∀ c ∈ s, c ∈ K := fun c hc => htK (ht_fin.mem_toFinset.1 hc)
  have hs_cov : ∀ x ∈ K, ∃ c ∈ s, x ∈ Metric.ball c (r c / 2) := by
    intro x hx
    obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.1 (ht_cov hx)
    exact ⟨c, ht_fin.mem_toFinset.2 hct, hxc⟩
  have hsne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hKne
    obtain ⟨c, hcs, _⟩ := hs_cov x₀ hx₀
    exact ⟨c, hcs⟩
  set M : ℝ := s.sup' hsne (fun c => ‖fderiv ℝ φ₂ c‖ + 1)
  set η : ℝ := s.inf' hsne (fun c => r c / 2)
  have hM0 : 0 ≤ M := by
    obtain ⟨c, hc⟩ := hsne
    exact le_trans (by positivity : (0 : ℝ) ≤ ‖fderiv ℝ φ₂ c‖ + 1)
      (Finset.le_sup' (fun c => ‖fderiv ℝ φ₂ c‖ + 1) hc)
  have hη0 : 0 < η := (Finset.lt_inf'_iff hsne).2 fun c _ => half_pos (hr_pos c)
  refine ⟨M, hM0, η, hη0, fun x hx y hy => ?_⟩
  obtain ⟨c, hcs, hxc⟩ := hs_cov x hx
  have hη_le : η ≤ r c / 2 := Finset.inf'_le (fun c => r c / 2) hcs
  have hM_ge : ‖fderiv ℝ φ₂ c‖ + 1 ≤ M := Finset.le_sup' (fun c => ‖fderiv ℝ φ₂ c‖ + 1) hcs
  have hx_in : x ∈ Metric.ball c (r c) := by
    rw [Metric.mem_ball] at hxc ⊢; linarith
  have hy_in : y ∈ Metric.ball c (r c) := by
    rw [Metric.mem_ball] at hy hxc ⊢
    exact (dist_triangle y x c).trans_lt (by linarith)
  have hderiv_bd : ∀ z ∈ Metric.ball c (r c), ‖fderiv ℝ φ₂ z‖ ≤ M :=
    fun z hz => (hr_bd c (hsK c hcs) z hz).trans hM_ge
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hφ₂.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
    hderiv_bd (convex_ball c (r c)) hx_in hy_in
  simpa [Real.norm_eq_abs, dist_eq_norm] using hmv

/-- For a `C¹` scalar function `φ₂` and an `AC` curve `v` on `[s, t] ⊆ I`, `φ₂ ∘ v` is
absolutely continuous on `[s, t]` with a uniform linear speed bound `M * |v'|`. -/
private theorem c1_comp_ac_bound {φ₂ : B → ℝ} (hφ₂ : ContDiff ℝ 1 φ₂)
    {I : Set ℝ} (hI : I.OrdConnected) {v : ℝ → B} (hv : IsACp 1 v I)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ ⦃a⦄, a ∈ Icc s t → ∀ ⦃b⦄, b ∈ Icc s t → a ≤ b →
        |φ₂ (v b) - φ₂ (v a)| ≤ M * ∫ r in a..b, (metricDeriv v r).toReal) ∧
      AbsolutelyContinuousOnInterval (fun r => φ₂ (v r)) s t ∧
      (∀ᵐ r, r ∈ Ioo s t → |deriv (fun x => φ₂ (v x)) r| ≤ M * (metricDeriv v r).toReal) := by
  have hsub : Icc s t ⊆ I := hI.out hs ht
  have hvcont : ContinuousOn v (Icc s t) := (hv.continuousOn hI le_rfl).mono hsub
  have hK : IsCompact (v '' Icc s t) := isCompact_Icc.image_of_continuousOn hvcont
  obtain ⟨M, hM0, η, hη0, hLip⟩ := exists_lipschitz_bound_c1_on_compact hφ₂ hK
  have hvuc : UniformContinuousOn v (Icc s t) := isCompact_Icc.uniformContinuousOn_of_continuous hvcont
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.1 hvuc η hη0
  -- Choose `n ≥ 1` with `(t - s) / n < δ`
  obtain ⟨n, hn⟩ := exists_nat_gt ((t - s) / δ)
  have hnpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hstep_lt : (t - s) / ((n + 1 : ℕ) : ℝ) < δ := by
    rw [div_lt_iff₀ hnpos]
    have h1 : t - s < n * δ := (div_lt_iff₀ hδ0).1 hn
    have h2 : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  have hmi : IntervalIntegrable (fun r => (metricDeriv v r).toReal) volume s t :=
    hv.intervalIntegrable_metricDeriv hI le_rfl hs ht
  have hbound : ∀ ⦃a⦄, a ∈ Icc s t → ∀ ⦃b⦄, b ∈ Icc s t → a ≤ b →
      |φ₂ (v b) - φ₂ (v a)| ≤ M * ∫ r in a..b, (metricDeriv v r).toReal := by
    intro a ha b hb hab
    set N : ℕ := n + 1
    set x : ℕ → ℝ := fun k => a + (k : ℝ) / (N : ℝ) * (b - a)
    have hx_mem : ∀ k ≤ N, x k ∈ Icc s t := fun k hk => by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) := by positivity
      have hk1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hnpos).2 (Nat.cast_le.2 hk)
      constructor <;> nlinarith [ha.1, hb.2]
    have hx_mono : ∀ k, x k ≤ x (k + 1) := fun k => by
      dsimp only [x]
      have hinc : (k : ℝ) / (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hnpos.le
      nlinarith
    have hx0 : x 0 = a := by simp [x]
    have hxN : x N = b := by
      simp only [x, div_self hnpos.ne', one_mul, add_sub_cancel]
    have hpiece : ∀ k ∈ Finset.range N,
        |φ₂ (v (x (k + 1))) - φ₂ (v (x k))| ≤
          M * ∫ r in x k..x (k + 1), (metricDeriv v r).toReal := by
      intro k hk
      have hkN : k + 1 ≤ N := Finset.mem_range.1 hk
      have hxk := hx_mem k (Nat.le_of_succ_le hkN)
      have hxk1 := hx_mem (k + 1) hkN
      have hdist_x : dist (x (k + 1)) (x k) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hx_mono k))]
        have hdiff : x (k + 1) - x k = (b - a) / (N : ℝ) := by
          dsimp only [x]; push_cast; ring
        rw [hdiff]
        have hba : b - a ≤ t - s := by linarith [ha.1, hb.2]
        exact (div_le_div_of_nonneg_right hba hnpos.le).trans_lt hstep_lt
      have hball : v (x (k + 1)) ∈ Metric.ball (v (x k)) η := by
        rw [Metric.mem_ball]
        exact hδ (x (k + 1)) hxk1 (x k) hxk hdist_x
      have h1 := hLip (v (x k)) (mem_image_of_mem v hxk) (v (x (k + 1))) hball
      have h2 := hv.dist_le_integral_metricDeriv hI le_rfl (hsub hxk) (hsub hxk1) (hx_mono k)
      rw [dist_comm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hM0)
    have htele : φ₂ (v b) - φ₂ (v a) = ∑ k ∈ Finset.range N, (φ₂ (v (x (k + 1))) - φ₂ (v (x k))) := by
      rw [Finset.sum_range_sub (fun k => φ₂ (v (x k))) N, hxN, hx0]
    have hint_sum : ∑ k ∈ Finset.range N, ∫ r in x k..x (k + 1), (metricDeriv v r).toReal =
        ∫ r in a..b, (metricDeriv v r).toReal := by
      rw [← hx0, ← hxN]
      exact intervalIntegral.sum_integral_adjacent_intervals fun k hk =>
        hv.intervalIntegrable_metricDeriv hI le_rfl (hsub (hx_mem k (Nat.le_of_lt hk)))
          (hsub (hx_mem (k + 1) hk))
    calc |φ₂ (v b) - φ₂ (v a)|
        = |∑ k ∈ Finset.range N, (φ₂ (v (x (k + 1))) - φ₂ (v (x k)))| := by rw [htele]
      _ ≤ ∑ k ∈ Finset.range N, |φ₂ (v (x (k + 1))) - φ₂ (v (x k))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, M * ∫ r in x k..x (k + 1), (metricDeriv v r).toReal :=
          Finset.sum_le_sum hpiece
      _ = M * ∑ k ∈ Finset.range N, ∫ r in x k..x (k + 1), (metricDeriv v r).toReal := by
          rw [← Finset.mul_sum]
      _ = M * ∫ r in a..b, (metricDeriv v r).toReal := by rw [hint_sum]
  -- Deduce `AbsolutelyContinuousOnInterval` from the integral bound
  have hac : AbsolutelyContinuousOnInterval (fun r => φ₂ (v r)) s t := by
    let G : ℝ → ℝ := fun x => M * ∫ r in s..x, (metricDeriv v r).toReal
    have hG_ac : AbsolutelyContinuousOnInterval G s t :=
      (hmi.const_mul M).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc |>.congr
        fun x _ => intervalIntegral.integral_const_mul M _
    have hle_G : ∀ ⦃x y : ℝ⦄, x ∈ uIcc s t → y ∈ uIcc s t → dist (φ₂ (v x)) (φ₂ (v y)) ≤ dist (G x) (G y) := by
      intro x y hx hy
      rw [uIcc_of_le hst] at hx hy
      rw [Real.dist_eq, Real.dist_eq]
      have hGsub : G x - G y = M * ∫ r in y..x, (metricDeriv v r).toReal := by
        dsimp only [G]
        rw [← mul_sub, intervalIntegral.integral_interval_sub_left
          (hv.intervalIntegrable_metricDeriv hI le_rfl hs (hsub hx))
          (hv.intervalIntegrable_metricDeriv hI le_rfl hs (hsub hy))]
      rw [hGsub, abs_mul, abs_of_nonneg hM0]
      rcases le_total x y with hxy | hyx
      · rw [abs_sub_comm (φ₂ (v x)), intervalIntegral.integral_symm x y, abs_neg,
          abs_of_nonneg (intervalIntegral.integral_nonneg hxy fun _ _ => ENNReal.toReal_nonneg)]
        exact hbound hx hy hxy
      · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hyx fun _ _ => ENNReal.toReal_nonneg)]
        exact hbound hy hx hyx
    rw [absolutelyContinuousOnInterval_iff] at hG_ac ⊢
    intro ε hε
    obtain ⟨δ', hδ'0, hlen⟩ := hG_ac ε hε
    exact ⟨δ', hδ'0, fun E hE hδ'' =>
      lt_of_le_of_lt (Finset.sum_le_sum fun i hi => hle_G (hE.1 i hi).1 (hE.1 i hi).2) (hlen E hE hδ'')⟩
  -- Pointwise a.e. derivative bound on `Ioo s t`
  have hderiv_ae : ∀ᵐ r, r ∈ Ioo s t → |deriv (fun x => φ₂ (v x)) r| ≤ M * (metricDeriv v r).toReal := by
    filter_upwards [hv.ae_tendsto_dist_div hI le_rfl] with r hR hr
    by_cases hd : DifferentiableAt ℝ (fun x => φ₂ (v x)) r
    · have hslope : Tendsto (fun x => |slope (fun y => φ₂ (v y)) r x|) (𝓝[≠] r)
          (𝓝 |deriv (fun y => φ₂ (v y)) r|) :=
        (hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt).abs
      have hR' := (hR (hsub (Ioo_subset_Icc_self hr))).const_mul M
      refine le_of_tendsto_of_tendsto hslope hR' ?_
      have hv_cont_r : ContinuousAt v r :=
        hvcont.continuousAt (Icc_mem_nhds hr.1 hr.2)
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hv_cont_r.eventually (Metric.ball_mem_nhds (v r) hη0))] with x hxr hxball
      have hpos : 0 < |x - r| := abs_pos.2 (sub_ne_zero.2 hxr)
      rw [slope_def_field, abs_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (hLip (v r) (mem_image_of_mem v (Ioo_subset_Icc_self hr)) (v x) hxball) hpos.le
    · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]
      exact mul_nonneg hM0 ENNReal.toReal_nonneg
  exact ⟨M, hM0, hbound, hac, hderiv_ae⟩

/-- **AGS Corollary 1.4.5, strong upper gradient (`|∂(φ₁ + φ₂)|`):**
for `φ = φ₁ + φ₂` on any real normed space `B`, with `φ₁ : B → (-∞, +∞]` convex, lower
semicontinuous, `NeverBot`, and `φ₂ : B → ℝ` of class `C¹`, the local metric slope
`|∂(φ₁ + φ₂)|` is a strong upper gradient of `φ₁ + φ₂`. -/
theorem isStrongUpperGradient_metricSlope_add_c1 {φ₁ : B → EReal}
    (hlsc : LowerSemicontinuous φ₁) (hnb : NeverBot φ₁)
    (hconv : ConvexOn ℝ (dom φ₁) (fun x => (φ₁ x).toReal))
    {φ₂ : B → ℝ} (hφ₂ : ContDiff ℝ 1 φ₂) :
    IsStrongUpperGradient (fun x => φ₁ x + (φ₂ x : EReal))
      (fun x => (metricSlope (fun y => φ₁ y + (φ₂ y : EReal)) x).toENNReal) := by
  set φ : B → EReal := fun x => φ₁ x + (φ₂ x : EReal)
  set g : B → ℝ≥0∞ := fun x => (metricSlope φ x).toENNReal
  have hglsc : LowerSemicontinuous g :=
    EReal.continuous_toENNReal.comp_lowerSemicontinuous
      (lowerSemicontinuous_metricSlope_add_c1 hlsc hnb hconv hφ₂)
      (fun _ _ h => EReal.toENNReal_le_toENNReal h)
  intro I hIo hI v hv
  have hvc : ContinuousOn v I := hv.continuousOn hI le_rfl
  refine ⟨(hglsc.comp (continuousOn_iff_continuous_domRestrict.1 hvc)).measurable, ?_⟩
  intro s hs t ht hst
  set E : ℝ≥0∞ := ∫⁻ r in Ioc s t, g (v r) * metricDeriv v r
  rcases eq_or_ne E ⊤ with hEtop | hEtop
  · rw [hEtop]; exact le_top
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact EReal.sub_self_le_zero.trans (EReal.coe_ennreal_nonneg _)
  rcases eq_or_ne (φ (v s)) ⊤ with hφs_top | hφs_top
  · rw [hφs_top, EReal.sub_top]; exact bot_le
  have hvs_dom₁ : v s ∈ dom φ₁ := by
    have : v s ∈ dom φ := lt_top_iff_ne_top.2 hφs_top
    rwa [dom_add_coe] at this
  have hsub : Icc s t ⊆ I := hI.out hs ht
  have hsub_oo : Ioo s t ⊆ I := Ioo_subset_Icc_self.trans hsub
  have hvcont_st : ContinuousOn v (Icc s t) := hvc.mono hsub
  -- Uniform bound on `‖Dφ₂(v r)‖` on `[s, t]`
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hφ₂.continuous_fderiv one_ne_zero).comp_continuousOn hvcont_st)
  set M₁' : ℝ := max M₁ 0
  have hM₁'0 : 0 ≤ M₁' := le_max_right _ _
  have hD_bd : ∀ r ∈ Icc s t, ‖fderiv ℝ φ₂ (v r)‖ ≤ M₁' :=
    fun r hr => (hM₁ r hr).trans (le_max_left _ _)
  -- Step A: `∫⁻_{Ioc s t} |∂φ₁|(v) * |v'| < ⊤`, so `φ₁ ∘ v` is AC on `[s, t]`
  set g₁ : B → ℝ≥0∞ := fun x => (metricSlope φ₁ x).toENNReal
  have hg₁_le : ∀ r ∈ Icc s t, g₁ (v r) ≤ g (v r) + ENNReal.ofReal M₁' := by
    intro r hr
    have h1 := metricSlope_le_add_norm_fderiv hnb hconv
      ((hφ₂.differentiable one_ne_zero (v r)).hasFDerivAt)
    have h2 : metricSlope φ₁ (v r) ≤ metricSlope φ (v r) + (M₁' : EReal) :=
      h1.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2 (hD_bd r hr)))
    have h3 : g₁ (v r) ≤ (metricSlope φ (v r) + (M₁' : EReal)).toENNReal :=
      EReal.toENNReal_le_toENNReal h2
    refine h3.trans ?_
    have hnn := metricSlope_nonneg φ (v r)
    rw [EReal.toENNReal_add hnn (EReal.coe_nonneg.2 hM₁'0)]
    simp [g]
  have hmd_aem : AEMeasurable (metricDeriv v) (volume.restrict I) := by
    have h1 := (hv.memLp_metricDeriv hI le_rfl).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    refine h1.congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' hI.measurableSet]
    filter_upwards [hv.ae_tendsto_metricDeriv hI le_rfl] with r hr hrI
    exact ENNReal.ofReal_toReal (hr hrI).1.ne
  have hmd_lint : ∫⁻ r in Ioc s t, metricDeriv v r < ⊤ := by
    have hmi := hv.intervalIntegrable_metricDeriv hI le_rfl hs ht
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst] at hmi
    have hlint := hmi.hasFiniteIntegral
    have hae : (fun r => metricDeriv v r) =ᵐ[volume.restrict (Ioc s t)]
        (fun r => ‖(metricDeriv v r).toReal‖ₑ) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hv.ae_tendsto_metricDeriv hI le_rfl] with r hr hrIoc
      rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hr (hsub (Ioc_subset_Icc_self hrIoc))).1.ne]
    rw [lintegral_congr_ae hae]
    exact hlint
  have hint₁ : ∫⁻ r in Ioc s t, g₁ (v r) * metricDeriv v r < ⊤ := by
    have hmono : ∫⁻ r in Ioc s t, g₁ (v r) * metricDeriv v r ≤
        ∫⁻ r in Ioc s t, (g (v r) * metricDeriv v r + ENNReal.ofReal M₁' * metricDeriv v r) := by
      refine lintegral_mono_ae ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with r hr
      calc g₁ (v r) * metricDeriv v r
          ≤ (g (v r) + ENNReal.ofReal M₁') * metricDeriv v r :=
            mul_le_mul' (hg₁_le r (Ioc_subset_Icc_self hr)) le_rfl
        _ = g (v r) * metricDeriv v r + ENNReal.ofReal M₁' * metricDeriv v r := add_mul _ _ _
    have hmeas_g : AEMeasurable (fun r => g (v r) * metricDeriv v r) (volume.restrict (Ioc s t)) := by
      have h1 : Measurable (I.domRestrict (g ∘ v)) :=
        (hglsc.comp (continuousOn_iff_continuous_domRestrict.1 hvc)).measurable
      exact ((aemeasurable_of_measurable_restrict hIo.measurableSet h1).mul hmd_aem).mono_measure
        (Measure.restrict_mono (Ioc_subset_Icc_self.trans hsub) le_rfl)
    calc ∫⁻ r in Ioc s t, g₁ (v r) * metricDeriv v r
        ≤ ∫⁻ r in Ioc s t, (g (v r) * metricDeriv v r + ENNReal.ofReal M₁' * metricDeriv v r) := hmono
      _ = E + ∫⁻ r in Ioc s t, ENNReal.ofReal M₁' * metricDeriv v r :=
          lintegral_add_left' hmeas_g _
      _ = E + ENNReal.ofReal M₁' * ∫⁻ r in Ioc s t, metricDeriv v r := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hEtop,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmd_lint⟩
  have hstrong₁ : IsStrongUpperGradient φ₁ g₁ :=
    isStrongUpperGradient_metricSlope_of_convex hlsc hnb hconv
  -- Every `r ∈ [s, t]` lies in `dom φ₁`
  have hdom₁_all : ∀ r ∈ Icc s t, v r ∈ dom φ₁ := by
    intro r hr
    have h1 := (hstrong₁ hIo hI hv).2 hs (hsub hr) hr.1
    have hfin : ∫⁻ x in Ioc s r, g₁ (v x) * metricDeriv v x < ⊤ :=
      lt_of_le_of_lt (lintegral_mono_set (Ioc_subset_Ioc_right hr.2)) hint₁
    have hlt_top : φ₁ (v r) - φ₁ (v s) < ⊤ :=
      lt_of_le_of_lt h1 (EReal.coe_ennreal_strictMono hfin)
    by_contra hnt
    have htop : φ₁ (v r) = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hnt
    have hvs_eq : φ₁ (v s) = ((φ₁ (v s)).toReal : EReal) := (EReal.coe_toReal hvs_dom₁.ne (hnb _)).symm
    rw [htop, hvs_eq, EReal.top_sub_coe] at hlt_top
    exact lt_irrefl _ hlt_top
  -- `ϕ₁ := (φ₁ ∘ v).toReal` is AC on `[s, t]`
  set ϕ₁ : ℝ → ℝ := fun r => (φ₁ (v r)).toReal
  have hprod₁_meas : AEMeasurable (fun r => g₁ (v r) * metricDeriv v r) (volume.restrict (Ioc s t)) :=
    ((aemeasurable_of_measurable_restrict hIo.measurableSet (hstrong₁ hIo hI hv).1).mul
      hmd_aem).mono_measure
      (Measure.restrict_mono (Ioc_subset_Icc_self.trans hsub) le_rfl)
  have hprod₁_int : IntervalIntegrable (fun r => (g₁ (v r) * metricDeriv v r).toReal) volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    exact integrable_toReal_of_lintegral_ne_top hprod₁_meas hint₁.ne
  have hϕ₁_ac : AbsolutelyContinuousOnInterval ϕ₁ s t := by
    let G₁ : ℝ → ℝ := fun x => ∫ r in s..x, (g₁ (v r) * metricDeriv v r).toReal
    have hG₁_ac : AbsolutelyContinuousOnInterval G₁ s t :=
      hprod₁_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hle_G₁ : ∀ ⦃a b : ℝ⦄, a ∈ uIcc s t → b ∈ uIcc s t →
        dist (ϕ₁ a) (ϕ₁ b) ≤ dist (G₁ a) (G₁ b) := by
      intro a b ha hb
      rw [uIcc_of_le hst] at ha hb
      have hsub_ab : ∀ ⦃x y : ℝ⦄, x ∈ Icc s t → y ∈ Icc s t → x ≤ y →
          |ϕ₁ y - ϕ₁ x| ≤ ∫ r in x..y, (g₁ (v r) * metricDeriv v r).toReal := by
        intro x y hx hy hxy
        have habs := hstrong₁.abs_sub_le hnb hIo hI hv (hsub hx) (hsub hy) hxy
          (hdom₁_all x hx) (hdom₁_all y hy)
        have hIoc_sub : Ioc x y ⊆ Ioc s t := Ioc_subset_Ioc hx.1 hy.2
        have hfin_xy : ∫⁻ r in Ioc x y, g₁ (v r) * metricDeriv v r ≠ ⊤ :=
          (lt_of_le_of_lt (lintegral_mono_set hIoc_sub) hint₁).ne
        have hpm_xy := hprod₁_meas.mono_measure (Measure.restrict_mono hIoc_sub le_rfl)
        have hint_xy : ∫ r in x..y, (g₁ (v r) * metricDeriv v r).toReal =
            (∫⁻ r in Ioc x y, g₁ (v r) * metricDeriv v r).toReal := by
          rw [intervalIntegral.integral_of_le hxy]
          exact integral_toReal hpm_xy (ae_lt_top' hpm_xy hfin_xy)
        rw [hint_xy]
        simpa [ϕ₁, ENNReal.toReal_ofReal (abs_nonneg _)] using
          (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin_xy).2 habs
      rw [Real.dist_eq, Real.dist_eq]
      have hG₁_sub : G₁ a - G₁ b = ∫ r in b..a, (g₁ (v r) * metricDeriv v r).toReal := by
        dsimp only [G₁]
        exact intervalIntegral.integral_interval_sub_left
          (hprod₁_int.mono_set (by rw [uIcc_of_le ha.1, uIcc_of_le hst]; exact Icc_subset_Icc_right ha.2))
          (hprod₁_int.mono_set (by rw [uIcc_of_le hb.1, uIcc_of_le hst]; exact Icc_subset_Icc_right hb.2))
      rw [hG₁_sub]
      rcases le_total a b with hab | hba
      · rw [abs_sub_comm (ϕ₁ a), intervalIntegral.integral_symm a b, abs_neg,
          abs_of_nonneg (intervalIntegral.integral_nonneg hab fun _ _ => ENNReal.toReal_nonneg)]
        exact hsub_ab ha hb hab
      · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hba fun _ _ => ENNReal.toReal_nonneg)]
        exact hsub_ab hb ha hba
    rw [absolutelyContinuousOnInterval_iff] at hG₁_ac ⊢
    intro ε hε
    obtain ⟨δ', hδ'0, hlen⟩ := hG₁_ac ε hε
    exact ⟨δ', hδ'0, fun F hF hδ'' =>
      lt_of_le_of_lt (Finset.sum_le_sum fun i hi => hle_G₁ (hF.1 i hi).1 (hF.1 i hi).2) (hlen F hF hδ'')⟩
  -- Derivative bound for `ϕ₁` on `Ioo s t`
  have hv_oo : IsACp 1 v (Ioo s t) := by
    obtain ⟨m, hm, hdist⟩ := hv
    exact ⟨m, hm.mono_measure (Measure.restrict_mono hsub_oo le_rfl),
      fun a ha b hb hab => hdist (hsub_oo ha) (hsub_oo hb) hab⟩
  have hmid : (s + t) / 2 ∈ Ioo s t := ⟨by linarith, by linarith⟩
  have hint₁_oo : ∫⁻ r in Ioo s t, g₁ (v r) * metricDeriv v r < ⊤ :=
    lt_of_le_of_lt (lintegral_mono_set Ioo_subset_Ioc_self) hint₁
  have hderiv₁_ae : ∀ᵐ r, r ∈ Ioo s t → ENNReal.ofReal |deriv ϕ₁ r| ≤ g₁ (v r) * metricDeriv v r :=
    hstrong₁.ae_abs_deriv_le hnb isOpen_Ioo ordConnected_Ioo hv_oo hint₁_oo hmid
      (hdom₁_all _ (Ioo_subset_Icc_self hmid))
  -- Step B: `φ₂ ∘ v` is AC on `[s, t]` with derivative bound `M₂ * |v'|`
  obtain ⟨M₂, hM₂0, _, hϕ₂_ac, hderiv₂_ae⟩ := c1_comp_ac_bound hφ₂ hI hv hs ht hst
  -- Step C: combine `ϕ = ϕ₁ + φ₂ ∘ v` and apply `isWeakUpperGradient_metricSlope φ` on `Ioo s t`
  set ϕ : ℝ → ℝ := fun r => ϕ₁ r + φ₂ (v r)
  have hϕ_ac : AbsolutelyContinuousOnInterval ϕ s t := hϕ₁_ac.add hϕ₂_ac
  have hϕ_eq : ∀ r ∈ Icc s t, φ (v r) = (ϕ r : EReal) := fun r hr => by
    have h1 : φ₁ (v r) = (ϕ₁ r : EReal) := (EReal.coe_toReal (hdom₁_all r hr).ne (hnb _)).symm
    change φ₁ (v r) + (φ₂ (v r) : EReal) = ((ϕ₁ r + φ₂ (v r) : ℝ) : EReal)
    rw [h1, EReal.coe_add]
  have hint_oo : ∫⁻ r in Ioo s t, g (v r) * metricDeriv v r < ⊤ :=
    lt_of_le_of_lt (lintegral_mono_set Ioo_subset_Ioc_self) (lt_top_iff_ne_top.2 hEtop)
  have hϕ_bv : BoundedVariationOn ϕ (Ioo s t) := by
    have h1 := hϕ_ac.boundedVariationOn
    rw [uIcc_of_le hst] at h1
    exact h1.mono Ioo_subset_Icc_self
  have hweak := isWeakUpperGradient_metricSlope φ isOpen_Ioo ordConnected_Ioo hv_oo hint_oo hϕ_bv
    (Eventually.of_forall fun r hr => hϕ_eq r (Ioo_subset_Icc_self hr))
  -- Almost every `r ∈ Icc s t` satisfies `deriv ϕ r ≤ (g (v r) * metricDeriv v r).toReal`
  have hprod_meas : AEMeasurable (fun r => g (v r) * metricDeriv v r) (volume.restrict (Ioc s t)) := by
    have h1 : Measurable (I.domRestrict (g ∘ v)) :=
      (hglsc.comp (continuousOn_iff_continuous_domRestrict.1 hvc)).measurable
    exact ((aemeasurable_of_measurable_restrict hIo.measurableSet h1).mul hmd_aem).mono_measure
      (Measure.restrict_mono (Ioc_subset_Icc_self.trans hsub) le_rfl)
  have hprod_fin : ∀ᵐ r, r ∈ Ioc s t → g (v r) * metricDeriv v r < ⊤ :=
    (ae_restrict_iff' measurableSet_Ioc).1 (ae_lt_top' hprod_meas hEtop)
  have hd₁ : ∀ᵐ r, r ∈ Ioo s t → DifferentiableAt ℝ ϕ₁ r := by
    have hbv₁ := hϕ₁_ac.boundedVariationOn
    rw [uIcc_of_le hst] at hbv₁
    filter_upwards [hbv₁.locallyBoundedVariationOn.ae_differentiableWithinAt_of_mem_real] with r hr hroo
    exact (hr (Ioo_subset_Icc_self hroo)).differentiableAt (Icc_mem_nhds hroo.1 hroo.2)
  have hd₂ : ∀ᵐ r, r ∈ Ioo s t → DifferentiableAt ℝ (fun x => φ₂ (v x)) r := by
    have hbv₂ := hϕ₂_ac.boundedVariationOn
    rw [uIcc_of_le hst] at hbv₂
    filter_upwards [hbv₂.locallyBoundedVariationOn.ae_differentiableWithinAt_of_mem_real] with r hr hroo
    exact (hr (Ioo_subset_Icc_self hroo)).differentiableAt (Icc_mem_nhds hroo.1 hroo.2)
  have hderiv_le : ∀ᵐ r, r ∈ Icc s t → deriv ϕ r ≤ (g (v r) * metricDeriv v r).toReal := by
    have hrs : ∀ᵐ r : ℝ, r ≠ s := by simp [ae_iff, measure_singleton]
    have hrt : ∀ᵐ r : ℝ, r ≠ t := by simp [ae_iff, measure_singleton]
    filter_upwards [hweak, hprod_fin, hderiv₁_ae, hderiv₂_ae, hd₁, hd₂, hrs, hrt] with
      r hw hpf hd1b hd2b hdiff1 hdiff2 hnes hnet hrIcc
    have hroo : r ∈ Ioo s t := ⟨lt_of_le_of_ne hrIcc.1 (Ne.symm hnes), lt_of_le_of_ne hrIcc.2 hnet⟩
    have hfin_r := hpf (Ioo_subset_Ioc_self hroo)
    have hofReal : ENNReal.ofReal |deriv ϕ r| ≤ g (v r) * metricDeriv v r := by
      by_cases hmd0 : metricDeriv v r = 0
      · have h1 : ENNReal.ofReal |deriv ϕ₁ r| ≤ 0 := by
          have := hd1b hroo
          rwa [hmd0, mul_zero] at this
        have h1' : deriv ϕ₁ r = 0 := abs_eq_zero.1 (le_antisymm
          (ENNReal.ofReal_eq_zero.1 (le_antisymm h1 zero_le)) (abs_nonneg _))
        have h2 : |deriv (fun x => φ₂ (v x)) r| ≤ 0 := by
          have := hd2b hroo
          rwa [hmd0, ENNReal.toReal_zero, mul_zero] at this
        have h2' : deriv (fun x => φ₂ (v x)) r = 0 := abs_eq_zero.1 (le_antisymm h2 (abs_nonneg _))
        have hsum : deriv ϕ r = deriv ϕ₁ r + deriv (fun x => φ₂ (v x)) r :=
          deriv_add (hdiff1 hroo) (hdiff2 hroo)
        rw [hsum, h1', h2', add_zero, abs_zero, ENNReal.ofReal_zero]
        exact zero_le
      · have hg_lt : g (v r) < ⊤ := by
          by_contra hgtop
          rw [not_lt, top_le_iff] at hgtop
          rw [hgtop, ENNReal.top_mul hmd0] at hfin_r
          exact lt_irrefl _ hfin_r
        exact hw hroo hg_lt
    exact (le_abs_self _).trans ((ENNReal.ofReal_le_iff_le_toReal hfin_r.ne).1 hofReal)
  -- Integrate `deriv ϕ` over `[s, t]` via FTC
  have hprod_int : IntervalIntegrable (fun r => (g (v r) * metricDeriv v r).toReal) volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    exact integrable_toReal_of_lintegral_ne_top hprod_meas hEtop
  have hE_eq : ∫ r in s..t, (g (v r) * metricDeriv v r).toReal = E.toReal := by
    rw [intervalIntegral.integral_of_le hst]
    exact integral_toReal hprod_meas (ae_lt_top' hprod_meas hEtop)
  have hsub_real : ϕ t - ϕ s ≤ E.toReal := by
    calc ϕ t - ϕ s = ∫ r in s..t, deriv ϕ r := hϕ_ac.integral_deriv_eq_sub.symm
      _ ≤ ∫ r in s..t, (g (v r) * metricDeriv v r).toReal :=
          intervalIntegral.integral_mono_ae_restrict hst hϕ_ac.intervalIntegrable_deriv hprod_int
            (by rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]; exact hderiv_le)
      _ = E.toReal := hE_eq
  rw [hϕ_eq t (right_mem_Icc.2 hst), hϕ_eq s (left_mem_Icc.2 hst), ← EReal.coe_sub,
    ← EReal.coe_ennreal_toReal hEtop, EReal.coe_le_coe_iff]
  exact hsub_real

/-- **AGS Corollary 1.4.5, strong upper gradient (`‖∂°(φ₁ + φ₂)‖_*`):**
for `φ = φ₁ + φ₂` on any real normed space `B`, with `φ₁ : B → (-∞, +∞]` convex, lower
semicontinuous, `NeverBot`, and `φ₂ : B → ℝ` of class `C¹`, `x ↦ ‖∂°(φ₁ + φ₂)(x)‖_*` is a
strong upper gradient of `φ₁ + φ₂`. -/
theorem isStrongUpperGradient_subdiffNorm_add_c1 {φ₁ : B → EReal}
    (hlsc : LowerSemicontinuous φ₁) (hnb : NeverBot φ₁)
    (hconv : ConvexOn ℝ (dom φ₁) (fun x => (φ₁ x).toReal))
    {φ₂ : B → ℝ} (hφ₂ : ContDiff ℝ 1 φ₂) :
    IsStrongUpperGradient (fun x => φ₁ x + (φ₂ x : EReal))
      (fun x => (subdiffNorm (fun y => φ₁ y + (φ₂ y : EReal)) x).toENNReal) := by
  have heq : (fun x => (subdiffNorm (fun y => φ₁ y + (φ₂ y : EReal)) x).toENNReal) =
      (fun x => (metricSlope (fun y => φ₁ y + (φ₂ y : EReal)) x).toENNReal) := by
    ext x
    rw [metricSlope_add_c1_eq_subdiffNorm hnb hconv hφ₂ x]
  rw [heq]
  exact isStrongUpperGradient_metricSlope_add_c1 hlsc hnb hconv hφ₂

end StrongUpperGradient

end GradientFlows
