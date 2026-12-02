module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 2.
   Written by antigravity (Google DeepMind) under the direction of Vaios Laschos. -/

public import Mathlib
public import GradientFlows.Ch2.Scheme

/-!
# AGS Section 2.4: Geodesic convexity, Assumption 2.4.5, and coercivity (Lemma 2.4.8)

Formalises `AGS-2.4.1` (Definitions 2.4.1–2.4.3 and Remark 2.4.4, pp. 49–50),
`AGS-2.4.5` (Assumption 2.4.5 and Remarks 2.4.6–2.4.7, pp. 50–52), and
`AGS-2.4.8` (Lemma 2.4.8, pp. 52–53, (2.4.10)–(2.4.13)).

## Reused definitions from `EVIPaper.Sec2`
* `EVIPaper.Sec2.EndpointInequality φ lam γ` : AGS Definition 2.4.1, (2.4.2)
  (`λ`-convexity on a curve `γ`).
* `EVIPaper.Sec2.IsGeodesic γ`, `EVIPaper.Sec2.IsGeodesicBetween γ v₀ v₁` :
  AGS Definition 2.4.2, (2.4.3) (constant speed geodesics).
* `EVIPaper.Sec2.mmFunctional φ τ v₀ v` : `Φ(τ, v₀; v)` for `p = 2` (and
  `GradientFlows.mmFunctionalP` for general `p`).

## Main definitions and theorems
* `IsGeodesicallyConvex` : AGS Definition 2.4.3 (`λ`-geodesic convexity using (2.4.2)).
* `hilbert_norm_sq_convex_identity`, `hilbert_lamConvex_iff_convexOn_sub_sq`,
  `parallelogram_of_half_norm_sq_oneConvex` : AGS Remark 2.4.4, (2.4.4).
* `HasConvexMMFunctional` : AGS Assumption 2.4.5, (2.4.6).
* `IsGeodesicallyConvex.hasConvexMMFunctional` : computation (2.4.5).
* `endpointInequality_mmFunctional_iff`, `HasConvexMMFunctional.ineq_247b`,
  `HasConvexMMFunctional.ineq_247c` : (2.4.7a,b,c).
* `dist_le_mul_of_hasConvexMMFunctional`, `endpointInequality_of_hasConvexMMFunctional_nonneg`,
  `ineq_249_of_nonneg`, `hasConvexMMFunctional_zero_iff` : Remarks 2.4.6 and 2.4.7, (2.4.8)–(2.4.9).
* `HasConvexMMFunctional.quadratic_lower_bound`, `HasConvexMMFunctional.le_tauStar`,
  `HasConvexMMFunctional.tauStar_eq_top_of_nonneg`, `HasConvexMMFunctional.tauStar_eq_top_of_zero`,
  `HasConvexMMFunctional.bddBelow_of_pos`, `HasConvexMMFunctional.existsUnique_minimizer_of_pos` :
  AGS Lemma 2.4.8, (2.4.10)–(2.4.13).
-/

@[expose] public section

namespace GradientFlows

open Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### `AGS-2.4.1`: Geodesic `λ`-convexity (Definitions 2.4.1–2.4.3) -/

section GeodesicConvexity

variable {X : Type*} [PseudoMetricSpace X]

/-- **AGS Definition 2.4.3 (`λ`-geodesically convex functional):**
for any `v₀, v₁ ∈ D(φ)`, there exists a constant-speed geodesic `γ` from `v₀` to `v₁` along which
`φ` is `λ`-convex in the sense of (2.4.2) (`EVIPaper.Sec2.EndpointInequality`). -/
def IsGeodesicallyConvex (φ : X → EReal) (lam : ℝ) : Prop :=
  ∀ v₀ ∈ dom φ, ∀ v₁ ∈ dom φ,
    ∃ γ : ℝ → X, IsGeodesicBetween γ v₀ v₁ ∧ EndpointInequality φ lam γ

/-- `EVIPaper.Sec2.WeaklyGeodesicallyConvex` (subinterval convexity) implies AGS Definition 2.4.3. -/
theorem weaklyGeodesicallyConvex_imp_isGeodesicallyConvex {φ : X → EReal} {lam : ℝ}
    (h : WeaklyGeodesicallyConvex φ lam) : IsGeodesicallyConvex φ lam := by
  intro v₀ hv₀ v₁ hv₁
  obtain ⟨γ, hγ, hconv⟩ := h v₀ hv₀ v₁ hv₁
  exact ⟨γ, hγ, hconv.endpointInequality⟩

/-- `λ`-convexity along a curve is antitone in `λ`: if `lam' ≤ lam`, then `λ`-convexity implies
`λ'`-convexity. -/
theorem endpointInequality_mono {φ : X → EReal} {lam lam' : ℝ} {γ : ℝ → X}
    (h : EndpointInequality φ lam γ) (hle : lam' ≤ lam) :
    EndpointInequality φ lam' γ := by
  intro h0 h1 t ht
  refine (h h0 h1 t ht).trans (EReal.coe_le_coe_iff.2 ?_)
  have hq : 0 ≤ t * (1 - t) * dist (γ 0) (γ 1) ^ 2 :=
    mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
  have hmul : lam' / 2 * (t * (1 - t) * dist (γ 0) (γ 1) ^ 2) ≤
      lam / 2 * (t * (1 - t) * dist (γ 0) (γ 1) ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hq
  linarith

/-- `λ`-geodesic convexity implies `λ'`-geodesic convexity for every `λ' ≤ λ`. -/
theorem IsGeodesicallyConvex.mono {φ : X → EReal} {lam lam' : ℝ}
    (h : IsGeodesicallyConvex φ lam) (hle : lam' ≤ lam) :
    IsGeodesicallyConvex φ lam' := by
  intro v₀ hv₀ v₁ hv₁
  obtain ⟨γ, hγ, hc⟩ := h v₀ hv₀ v₁ hv₁
  exact ⟨γ, hγ, endpointInequality_mono hc hle⟩

/-- Along a curve satisfying `EndpointInequality`, intermediate points lie in `dom φ`. -/
theorem mem_dom_of_endpointInequality {φ : X → EReal} {lam : ℝ} {γ : ℝ → X}
    (h : EndpointInequality φ lam γ) (h0 : γ 0 ∈ dom φ) (h1 : γ 1 ∈ dom φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ dom φ :=
  lt_of_le_of_lt (h h0 h1 t ht) (EReal.coe_lt_top _)

/-- Real-valued form of `EndpointInequality` under `NeverBot φ`. -/
theorem toReal_le_of_endpointInequality {φ : X → EReal} (hnb : NeverBot φ) {lam : ℝ} {γ : ℝ → X}
    (h : EndpointInequality φ lam γ) (h0 : γ 0 ∈ dom φ) (h1 : γ 1 ∈ dom φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (φ (γ t)).toReal ≤ (1 - t) * (φ (γ 0)).toReal + t * (φ (γ 1)).toReal
      - lam / 2 * t * (1 - t) * dist (γ 0) (γ 1) ^ 2 := by
  have hle := h h0 h1 t ht
  have hR := EReal.toReal_le_toReal hle (hnb _) (EReal.coe_ne_top _)
  rwa [EReal.toReal_coe] at hR

end GeodesicConvexity

/-! ### `AGS-2.4.1`, Remark 2.4.4: Euclidean / Hilbert case and parallelogram characterization -/

section Remark244

/-- **AGS (2.4.4):** in any real inner product space, for all `v₀, v₁, w` and `t ∈ ℝ`,
`‖(1 - t) • v₀ + t • v₁ - w‖² = (1 - t) ‖v₀ - w‖² + t ‖v₁ - w‖² - t (1 - t) ‖v₀ - v₁‖²`. -/
theorem hilbert_norm_sq_convex_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v₀ v₁ w : H) (t : ℝ) :
    ‖(1 - t) • v₀ + t • v₁ - w‖ ^ 2 =
      (1 - t) * ‖v₀ - w‖ ^ 2 + t * ‖v₁ - w‖ ^ 2 - t * (1 - t) * ‖v₀ - v₁‖ ^ 2 := by
  have hdecomp : (1 - t) • v₀ + t • v₁ - w = (1 - t) • (v₀ - w) + t • (v₁ - w) := by module
  have hdiff : v₀ - v₁ = (v₀ - w) - (v₁ - w) := by abel
  rw [hdecomp, hdiff, norm_add_sq_real, norm_sub_sq_real (v₀ - w) (v₁ - w), norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  ring

/-- **AGS Remark 2.4.4:** in a real inner product space, `φ` is `λ`-convex along every segment
connecting points of `dom φ` iff `v ↦ φ(v) - (λ / 2) ‖v‖²` is convex on `dom φ`. -/
theorem hilbert_lamConvex_iff_convexOn_sub_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} (hnb : NeverBot φ) (lam : ℝ) :
    (∀ v₀ ∈ dom φ, ∀ v₁ ∈ dom φ,
      EndpointInequality φ lam (fun t => (1 - t) • v₀ + t • v₁)) ↔
    ConvexOn ℝ (dom φ) (fun v => (φ v).toReal - lam / 2 * ‖v‖ ^ 2) := by
  have hid : ∀ v₀ v₁ : H, ∀ t : ℝ,
      ‖(1 - t) • v₀ + t • v₁‖ ^ 2 =
        (1 - t) * ‖v₀‖ ^ 2 + t * ‖v₁‖ ^ 2 - t * (1 - t) * ‖v₀ - v₁‖ ^ 2 := fun v₀ v₁ t => by
    simpa using hilbert_norm_sq_convex_identity v₀ v₁ 0 t
  constructor
  · intro h
    refine ⟨fun v₀ hv₀ v₁ hv₁ a b ha hb hab => ?_, fun v₀ hv₀ v₁ hv₁ a b ha hb hab => ?_⟩
    · have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
      have hseg := h v₀ hv₀ v₁ hv₁
      exact mem_dom_of_endpointInequality hseg (by simpa using hv₀) (by simpa using hv₁)
        ⟨hb, by linarith⟩
    · have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
      have hseg := h v₀ hv₀ v₁ hv₁
      have hR := toReal_le_of_endpointInequality hnb hseg (by simpa using hv₀)
        (by simpa using hv₁) ⟨hb, by linarith⟩
      simp only [sub_zero, one_smul, zero_smul, add_zero, zero_add, sub_self, dist_eq_norm] at hR
      have hsq := hid v₀ v₁ b
      simp only [smul_eq_mul]
      rw [hsq]
      linarith
  · intro hconv v₀ hv₀ v₁ hv₁ _ _ t ht
    have hmem : (1 - t) • v₀ + t • v₁ ∈ dom φ :=
      hconv.1 hv₀ hv₁ (sub_nonneg.2 ht.2) ht.1 (by ring)
    have hcv := hconv.2 hv₀ hv₁ (sub_nonneg.2 ht.2) ht.1 (by ring)
    simp only [smul_eq_mul] at hcv
    have hsq := hid v₀ v₁ t
    have hEq : φ ((1 - t) • v₀ + t • v₁) = ((φ ((1 - t) • v₀ + t • v₁)).toReal : EReal) :=
      (EReal.coe_toReal hmem.ne (hnb _)).symm
    rw [hEq, EReal.coe_le_coe_iff]
    simp only [sub_zero, one_smul, zero_smul, add_zero, zero_add, sub_self, dist_eq_norm]
    rw [hsq] at hcv
    linarith

/-- **AGS Remark 2.4.4 (Jordan–von Neumann):** in any real normed space `B`, if `v ↦ ½ ‖v‖²`
satisfies the 1-convexity midpoint inequality along segments, then the norm satisfies the exact
parallelogram law. -/
theorem parallelogram_of_half_norm_sq_oneConvex {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (h : ∀ v₀ v₁ : B,
      1 / 2 * ‖(1 / 2 : ℝ) • v₀ + (1 / 2 : ℝ) • v₁‖ ^ 2 ≤
        (1 / 2) * (1 / 2 * ‖v₀‖ ^ 2) + (1 / 2) * (1 / 2 * ‖v₁‖ ^ 2) -
          1 / 2 * (1 / 2) * (1 / 2) * ‖v₀ - v₁‖ ^ 2)
    (x y : B) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have hineq : ∀ u v : B, ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    intro u v
    have h1 := h u v
    have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = (1 / 2 : ℝ) • (u + v) := (smul_add _ u v).symm
    rw [hmid, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow] at h1
    linarith
  have h1 := hineq x y
  have h2 := hineq (x + y) (x - y)
  have hadd : (x + y) + (x - y) = (2 : ℝ) • x := by
    rw [two_smul]; abel
  have hsub : (x + y) - (x - y) = (2 : ℝ) • y := by
    rw [two_smul]; abel
  rw [hadd, hsub, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    mul_pow, mul_pow] at h2
  linarith

end Remark244

/-! ### `AGS-2.4.5`: Assumption 2.4.5 (Convexity of `Φ`) and Remarks 2.4.6–2.4.7 -/

section Assumption245

variable {X : Type*} [PseudoMetricSpace X]

/-- **AGS Assumption 2.4.5 (Convexity of `Φ`, (2.4.6)):**
for a given `λ ∈ ℝ`, for any `v₀, v₁ ∈ D(φ)` there exists a curve `γ` from `v₀` to `v₁`
(independent of `τ`) such that `v ↦ Φ(τ, v₀; v)` (`EVIPaper.Sec2.mmFunctional φ τ v₀`) is
`(1/τ + λ)`-convex on `γ` for every `τ > 0` with `1 + λ τ > 0` (i.e. `0 < τ < 1 / λ⁻`). -/
def HasConvexMMFunctional (φ : X → EReal) (lam : ℝ) : Prop :=
  ∀ v₀ ∈ dom φ, ∀ v₁ ∈ dom φ, ∃ γ : ℝ → X, γ 0 = v₀ ∧ γ 1 = v₁ ∧
    ∀ τ : ℝ, 0 < τ → 0 < 1 + lam * τ →
      EndpointInequality (mmFunctional φ τ v₀) (1 / τ + lam) γ

/-- **AGS (2.4.7a,b):** explicit characterization of `(1/τ + λ)`-convexity of `Φ(τ, v₀; ·)` along
a curve `γ` connecting `v₀` to `v₁` in `dom φ`. -/
theorem endpointInequality_mmFunctional_iff {φ : X → EReal} (hnb : NeverBot φ)
    {v₀ v₁ : X} (hv₀ : v₀ ∈ dom φ) (hv₁ : v₁ ∈ dom φ) {γ : ℝ → X}
    (hγ0 : γ 0 = v₀) (hγ1 : γ 1 = v₁) {lam τ : ℝ} (hτ : 0 < τ) :
    EndpointInequality (mmFunctional φ τ v₀) (1 / τ + lam) γ ↔
      ∀ t ∈ Icc (0 : ℝ) 1,
        φ (γ t) + ((dist v₀ (γ t) ^ 2 / (2 * τ) : ℝ) : EReal) ≤
          (((1 - t) * (φ v₀).toReal + t * (φ v₁).toReal +
            t / (2 * τ) * (t - lam * τ * (1 - t)) * dist v₀ v₁ ^ 2 : ℝ) : EReal) := by
  have hdom0 : γ 0 ∈ dom (mmFunctional φ τ v₀) := by
    rw [hγ0, mem_dom, mmFunctional_self]; exact hv₀
  have hdom1 : γ 1 ∈ dom (mmFunctional φ τ v₀) := by
    rw [hγ1, mem_dom, mmFunctional, add_coe_lt_top_iff]; exact hv₁
  have htoR0 : (mmFunctional φ τ v₀ (γ 0)).toReal = (φ v₀).toReal := by
    rw [hγ0, mmFunctional_self]
  have htoR1 : (mmFunctional φ τ v₀ (γ 1)).toReal =
      (φ v₁).toReal + dist v₀ v₁ ^ 2 / (2 * τ) := by
    rw [hγ1, mmFunctional, toReal_add_coe hv₁.ne (hnb v₁)]
  have halg : ∀ t : ℝ,
      (1 - t) * (φ v₀).toReal + t * ((φ v₁).toReal + dist v₀ v₁ ^ 2 / (2 * τ)) -
        (1 / τ + lam) / 2 * t * (1 - t) * dist v₀ v₁ ^ 2 =
      (1 - t) * (φ v₀).toReal + t * (φ v₁).toReal +
        t / (2 * τ) * (t - lam * τ * (1 - t)) * dist v₀ v₁ ^ 2 := fun t => by
    field_simp [hτ.ne']
    ring
  constructor
  · intro h t ht
    have h1 := h hdom0 hdom1 t ht
    rw [htoR0, htoR1, hγ0, hγ1, halg t] at h1
    exact h1
  · intro h _ _ t ht
    rw [htoR0, htoR1, hγ0, hγ1, halg t]
    exact h t ht

/-- **AGS (2.4.5):** every `λ`-geodesically convex functional satisfies Assumption 2.4.5. -/
theorem IsGeodesicallyConvex.hasConvexMMFunctional {φ : X → EReal} (hnb : NeverBot φ) {lam : ℝ}
    (h : IsGeodesicallyConvex φ lam) : HasConvexMMFunctional φ lam := by
  intro v₀ hv₀ v₁ hv₁
  obtain ⟨γ, ⟨hγ, hγ0, hγ1⟩, hconv⟩ := h v₀ hv₀ v₁ hv₁
  refine ⟨γ, hγ0, hγ1, fun τ hτ _ => ?_⟩
  rw [endpointInequality_mmFunctional_iff hnb hv₀ hv₁ hγ0 hγ1 hτ]
  intro t ht
  have hd : dist v₀ (γ t) = t * dist v₀ v₁ := by
    rw [← hγ0, ← hγ1]; exact hγ.dist_zero_left ht
  have hφ := hconv (hγ0.symm ▸ hv₀) (hγ1.symm ▸ hv₁) t ht
  rw [hγ0, hγ1] at hφ
  have hadd := add_le_add hφ (le_refl ((dist v₀ (γ t) ^ 2 / (2 * τ) : ℝ) : EReal))
  refine hadd.trans_eq ?_
  rw [← EReal.coe_add, hd]
  congr 1
  field_simp [hτ.ne']
  ring

/-- Assumption 2.4.5 is antitone in `λ`: if `lam' ≤ lam`, then `HasConvexMMFunctional φ lam`
implies `HasConvexMMFunctional φ lam'`. -/
theorem HasConvexMMFunctional.mono {φ : X → EReal} {lam lam' : ℝ}
    (h : HasConvexMMFunctional φ lam) (hle : lam' ≤ lam) :
    HasConvexMMFunctional φ lam' := by
  intro v₀ hv₀ v₁ hv₁
  obtain ⟨γ, hγ0, hγ1, hconv⟩ := h v₀ hv₀ v₁ hv₁
  refine ⟨γ, hγ0, hγ1, fun τ hτ hpos => ?_⟩
  have hpos' : 0 < 1 + lam * τ := by nlinarith
  exact endpointInequality_mono (hconv τ hτ hpos') (by linarith)

/-- **AGS (2.4.7c):** dropping the distance term on the LHS of (2.4.7a,b) and dividing by `t > 0`. -/
theorem ineq_247c_of_endpointInequality {φ : X → EReal} (hnb : NeverBot φ)
    {v₀ v₁ : X} (hv₀ : v₀ ∈ dom φ) (hv₁ : v₁ ∈ dom φ) {γ : ℝ → X}
    (hγ0 : γ 0 = v₀) (hγ1 : γ 1 = v₁) {lam τ : ℝ} (hτ : 0 < τ)
    (h : EndpointInequality (mmFunctional φ τ v₀) (1 / τ + lam) γ)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    γ t ∈ dom φ ∧
      ((φ (γ t)).toReal - (φ v₀).toReal) / t ≤
        (φ v₁).toReal - (φ v₀).toReal +
          1 / (2 * τ) * (t - lam * τ * (1 - t)) * dist v₀ v₁ ^ 2 := by
  have h247b := (endpointInequality_mmFunctional_iff hnb hv₀ hv₁ hγ0 hγ1 hτ).1 h t ⟨ht.1.le, ht.2⟩
  have hdom : γ t ∈ dom φ := by
    have hlt : φ (γ t) + ((dist v₀ (γ t) ^ 2 / (2 * τ) : ℝ) : EReal) < ⊤ :=
      lt_of_le_of_lt h247b (EReal.coe_lt_top _)
    rwa [add_coe_lt_top_iff] at hlt
  refine ⟨hdom, ?_⟩
  have hR := EReal.toReal_le_toReal h247b
    (fun hbot => by
      rcases EReal.add_eq_bot_iff.1 hbot with h1 | h1
      · exact hnb _ h1
      · exact EReal.coe_ne_bot _ h1)
    (EReal.coe_ne_top _)
  rw [toReal_add_coe hdom.ne (hnb _), EReal.toReal_coe] at hR
  have hdn : 0 ≤ dist v₀ (γ t) ^ 2 / (2 * τ) := div_nonneg (sq_nonneg _) (by linarith)
  rw [div_le_iff₀ ht.1]
  have halg : (1 - t) * (φ v₀).toReal + t * (φ v₁).toReal +
      t / (2 * τ) * (t - lam * τ * (1 - t)) * dist v₀ v₁ ^ 2 - (φ v₀).toReal =
      ((φ v₁).toReal - (φ v₀).toReal +
        1 / (2 * τ) * (t - lam * τ * (1 - t)) * dist v₀ v₁ ^ 2) * t := by ring
  linarith

/-- **AGS Remark 2.4.6, (2.4.8):** multiplying (2.4.7a,b) by `τ` and sending `τ ↓ 0` yields
`d(v₀, γ_t) ≤ t d(v₀, v₁)` for every `t ∈ [0, 1]`. -/
theorem dist_le_mul_of_endpointInequality {φ : X → EReal} (hnb : NeverBot φ)
    {v₀ v₁ : X} (hv₀ : v₀ ∈ dom φ) (hv₁ : v₁ ∈ dom φ) {γ : ℝ → X}
    (hγ0 : γ 0 = v₀) (hγ1 : γ 1 = v₁) {lam : ℝ}
    (h : ∀ τ : ℝ, 0 < τ → 0 < 1 + lam * τ →
      EndpointInequality (mmFunctional φ τ v₀) (1 / τ + lam) γ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist v₀ (γ t) ≤ t * dist v₀ v₁ := by
  -- Pick one valid `τ₀ > 0` to know `γ t ∈ dom φ`
  have hτ₀ : ∃ τ₀ : ℝ, 0 < τ₀ ∧ 0 < 1 + lam * τ₀ := by
    by_cases hlam : 0 ≤ lam
    · exact ⟨1, zero_lt_one, by nlinarith⟩
    · have hne : lam ≠ 0 := by linarith
      refine ⟨1 / (2 * (-lam)), div_pos zero_lt_one (by linarith), ?_⟩
      have : lam * (1 / (2 * (-lam))) = -(1 / 2) := by field_simp [hne]
      linarith
  obtain ⟨τ₀, hτ₀_pos, hτ₀_adm⟩ := hτ₀
  have hdom : γ t ∈ dom φ := by
    have h247b := (endpointInequality_mmFunctional_iff hnb hv₀ hv₁ hγ0 hγ1 hτ₀_pos).1
      (h τ₀ hτ₀_pos hτ₀_adm) t ht
    have hlt := lt_of_le_of_lt h247b (EReal.coe_lt_top _)
    rwa [add_coe_lt_top_iff] at hlt
  have hsq : dist v₀ (γ t) ^ 2 ≤ (t * dist v₀ v₁) ^ 2 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set C : ℝ := |(1 - t) * (φ v₀).toReal + t * (φ v₁).toReal - (φ (γ t)).toReal| +
      |lam| * t * (1 - t) * dist v₀ v₁ ^ 2
    have hC0 : 0 ≤ C := add_nonneg (abs_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) ht.1) (sub_nonneg.2 ht.2)) (sq_nonneg _))
    set τ : ℝ := min (τ₀ / 2) (ε / (2 * (C + 1)))
    have hτpos : 0 < τ := lt_min (half_pos hτ₀_pos) (div_pos hε (by linarith))
    have hτadm : 0 < 1 + lam * τ := by
      have hτle : τ ≤ τ₀ := (min_le_left _ _).trans (by linarith)
      by_cases hlam : 0 ≤ lam
      · nlinarith
      · nlinarith
    have h247b := (endpointInequality_mmFunctional_iff hnb hv₀ hv₁ hγ0 hγ1 hτpos).1
      (h τ hτpos hτadm) t ht
    have hR := EReal.toReal_le_toReal h247b
      (fun hbot => by
        rcases EReal.add_eq_bot_iff.1 hbot with h1 | h1
        · exact hnb _ h1
        · exact EReal.coe_ne_bot _ h1)
      (EReal.coe_ne_top _)
    rw [toReal_add_coe hdom.ne (hnb _), EReal.toReal_coe] at hR
    have hmul := mul_le_mul_of_nonneg_left hR (show 0 ≤ 2 * τ by linarith)
    have h1 : 2 * τ * (dist v₀ (γ t) ^ 2 / (2 * τ)) = dist v₀ (γ t) ^ 2 :=
      mul_div_cancel₀ _ (by linarith)
    have h2 : 2 * τ * (t / (2 * τ) * (t - lam * τ * (1 - t)) * dist v₀ v₁ ^ 2) =
        (t * dist v₀ v₁) ^ 2 - lam * τ * t * (1 - t) * dist v₀ v₁ ^ 2 := by
      field_simp [hτpos.ne']
    have h3 : dist v₀ (γ t) ^ 2 ≤ (t * dist v₀ v₁) ^ 2 +
        2 * τ * ((1 - t) * (φ v₀).toReal + t * (φ v₁).toReal - (φ (γ t)).toReal) -
        lam * τ * t * (1 - t) * dist v₀ v₁ ^ 2 := by linarith
    have h4 : 2 * τ * ((1 - t) * (φ v₀).toReal + t * (φ v₁).toReal - (φ (γ t)).toReal) -
        lam * τ * t * (1 - t) * dist v₀ v₁ ^ 2 ≤ 2 * τ * C := by
      have ha : (1 - t) * (φ v₀).toReal + t * (φ v₁).toReal - (φ (γ t)).toReal ≤
          |(1 - t) * (φ v₀).toReal + t * (φ v₁).toReal - (φ (γ t)).toReal| := le_abs_self _
      have hb : -lam ≤ |lam| := neg_le_abs lam
      have hq : 0 ≤ τ * t * (1 - t) * dist v₀ v₁ ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg hτpos.le ht.1) (sub_nonneg.2 ht.2)) (sq_nonneg _)
      have h2t : -lam * (τ * t * (1 - t) * dist v₀ v₁ ^ 2) ≤
          |lam| * (τ * t * (1 - t) * dist v₀ v₁ ^ 2) :=
        mul_le_mul_of_nonneg_right hb hq
      have h2t' : |lam| * (τ * t * (1 - t) * dist v₀ v₁ ^ 2) ≤
          2 * τ * (|lam| * t * (1 - t) * dist v₀ v₁ ^ 2) := by
        have : 0 ≤ |lam| * τ * t * (1 - t) * dist v₀ v₁ ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hτpos.le) ht.1)
            (sub_nonneg.2 ht.2)) (sq_nonneg _)
        linarith
      nlinarith
    have h5 : 2 * τ * C ≤ ε := by
      have hle : τ ≤ ε / (2 * (C + 1)) := min_le_right _ _
      have h6 : 2 * τ * (C + 1) ≤ ε := by
        have := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * (C + 1) by linarith)
        rw [mul_div_cancel₀ ε (by linarith)] at this
        linarith
      nlinarith
    linarith
  nlinarith [dist_nonneg (x := v₀) (y := γ t), mul_nonneg ht.1 (dist_nonneg (x := v₀) (y := v₁))]

/-- **AGS Remark 2.4.6 (`λ ≥ 0`):** sending `τ → +∞` in (2.4.7a,b) shows that `φ` itself is
`λ`-convex along `γ`. -/
theorem endpointInequality_of_hasConvexMMFunctional_nonneg {φ : X → EReal} (hnb : NeverBot φ)
    {v₀ v₁ : X} (hv₀ : v₀ ∈ dom φ) (hv₁ : v₁ ∈ dom φ) {γ : ℝ → X}
    (hγ0 : γ 0 = v₀) (hγ1 : γ 1 = v₁) {lam : ℝ} (hlam : 0 ≤ lam)
    (h : ∀ τ : ℝ, 0 < τ → 0 < 1 + lam * τ →
      EndpointInequality (mmFunctional φ τ v₀) (1 / τ + lam) γ) :
    EndpointInequality φ lam γ := by
  intro _ _ t ht
  have h1 := (endpointInequality_mmFunctional_iff hnb hv₀ hv₁ hγ0 hγ1 zero_lt_one).1
    (h 1 zero_lt_one (by linarith)) t ht
  have hdom : γ t ∈ dom φ := by
    have hlt := lt_of_le_of_lt h1 (EReal.coe_lt_top _)
    rwa [add_coe_lt_top_iff] at hlt
  have hEq : φ (γ t) = ((φ (γ t)).toReal : EReal) := (EReal.coe_toReal hdom.ne (hnb _)).symm
  rw [hEq, hγ0, hγ1, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set τ : ℝ := (dist v₀ v₁ ^ 2 + 1) / (2 * ε)
  have hτpos : 0 < τ := div_pos (by positivity) (by linarith)
  have hτadm : 0 < 1 + lam * τ := by nlinarith
  have h247b := (endpointInequality_mmFunctional_iff hnb hv₀ hv₁ hγ0 hγ1 hτpos).1
    (h τ hτpos hτadm) t ht
  have hR := EReal.toReal_le_toReal h247b
    (fun hbot => by
      rcases EReal.add_eq_bot_iff.1 hbot with h1 | h1
      · exact hnb _ h1
      · exact EReal.coe_ne_bot _ h1)
    (EReal.coe_ne_top _)
  rw [toReal_add_coe hdom.ne (hnb _), EReal.toReal_coe] at hR
  have hdn : 0 ≤ dist v₀ (γ t) ^ 2 / (2 * τ) := div_nonneg (sq_nonneg _) (by linarith)
  have hrem : t ^ 2 / (2 * τ) * dist v₀ v₁ ^ 2 ≤ ε := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hbound : dist v₀ v₁ ^ 2 / (2 * τ) ≤ ε := by
      rw [div_le_iff₀ (by linarith : 0 < 2 * τ)]
      have hmul : 2 * τ * ε = dist v₀ v₁ ^ 2 + 1 := by
        dsimp only [τ]; field_simp [hε.ne']
      linarith
    have : t ^ 2 / (2 * τ) * dist v₀ v₁ ^ 2 = t ^ 2 * (dist v₀ v₁ ^ 2 / (2 * τ)) := by ring
    rw [this]
    exact (mul_le_mul_of_nonneg_right ht2 (div_nonneg (sq_nonneg _) (by linarith))).trans
      (by simpa using hbound)
  have halg : t / (2 * τ) * (t - lam * τ * (1 - t)) * dist v₀ v₁ ^ 2 =
      t ^ 2 / (2 * τ) * dist v₀ v₁ ^ 2 - lam / 2 * t * (1 - t) * dist v₀ v₁ ^ 2 := by
    field_simp [hτpos.ne']
  rw [halg] at hR
  linarith

/-- **AGS Remark 2.4.6, (2.4.9):** when `λ ≥ 0`, dividing `λ`-convexity along `γ` by `t > 0`. -/
theorem ineq_249_of_nonneg {φ : X → EReal} (hnb : NeverBot φ)
    {v₀ v₁ : X} (hv₀ : v₀ ∈ dom φ) (hv₁ : v₁ ∈ dom φ) {γ : ℝ → X}
    (hγ0 : γ 0 = v₀) (hγ1 : γ 1 = v₁) {lam : ℝ} (hlam : 0 ≤ lam)
    (h : ∀ τ : ℝ, 0 < τ → 0 < 1 + lam * τ →
      EndpointInequality (mmFunctional φ τ v₀) (1 / τ + lam) γ)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ((φ (γ t)).toReal - (φ v₀).toReal) / t ≤
      (φ v₁).toReal - (φ v₀).toReal - lam / 2 * (1 - t) * dist v₀ v₁ ^ 2 := by
  have hc := endpointInequality_of_hasConvexMMFunctional_nonneg hnb hv₀ hv₁ hγ0 hγ1 hlam h
  have hR := toReal_le_of_endpointInequality hnb hc (hγ0.symm ▸ hv₀) (hγ1.symm ▸ hv₁) ⟨ht.1.le, ht.2⟩
  rw [hγ0, hγ1] at hR
  rw [div_le_iff₀ ht.1]
  linarith

/-- **AGS Remark 2.4.7 (`λ = 0` characterization):** `HasConvexMMFunctional φ 0` is equivalent to
joining any `v₀, v₁ ∈ dom φ` by a curve `γ` with `d(v₀, γ_t) ≤ t d(v₀, v₁)` and `0`-convexity of
`φ` along `γ`; this gives the `p`-convexity inequality for `mmFunctionalP φ p` for every `p > 1`. -/
theorem hasConvexMMFunctional_zero_iff {φ : X → EReal} (hnb : NeverBot φ) :
    HasConvexMMFunctional φ 0 ↔
      ∀ v₀ ∈ dom φ, ∀ v₁ ∈ dom φ, ∃ γ : ℝ → X, γ 0 = v₀ ∧ γ 1 = v₁ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, dist v₀ (γ t) ≤ t * dist v₀ v₁) ∧
        EndpointInequality φ 0 γ := by
  constructor
  · intro h v₀ hv₀ v₁ hv₁
    obtain ⟨γ, hγ0, hγ1, hconv⟩ := h v₀ hv₀ v₁ hv₁
    exact ⟨γ, hγ0, hγ1,
      fun t ht => dist_le_mul_of_endpointInequality hnb hv₀ hv₁ hγ0 hγ1 hconv ht,
      endpointInequality_of_hasConvexMMFunctional_nonneg hnb hv₀ hv₁ hγ0 hγ1 le_rfl hconv⟩
  · intro h v₀ hv₀ v₁ hv₁
    obtain ⟨γ, hγ0, hγ1, hd, hconv⟩ := h v₀ hv₀ v₁ hv₁
    refine ⟨γ, hγ0, hγ1, fun τ hτ _ => ?_⟩
    rw [endpointInequality_mmFunctional_iff hnb hv₀ hv₁ hγ0 hγ1 hτ]
    intro t ht
    have hφ := hconv (hγ0.symm ▸ hv₀) (hγ1.symm ▸ hv₁) t ht
    rw [hγ0, hγ1] at hφ
    have hdsq : dist v₀ (γ t) ^ 2 / (2 * τ) ≤ t ^ 2 * dist v₀ v₁ ^ 2 / (2 * τ) := by
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have := mul_self_le_mul_self dist_nonneg (hd t ht)
      nlinarith
    have hadd := add_le_add hφ (EReal.coe_le_coe_iff.2 hdsq)
    refine hadd.trans_eq ?_
    rw [← EReal.coe_add]
    congr 1
    ring

end Assumption245

/-! ### `AGS-2.4.8`: Lemma 2.4.8 (Coercivity and existence/uniqueness of minimisers) -/

section Lemma248

variable {X : Type*} [MetricSpace X]

/-- **AGS Lemma 2.4.8 (linear lower bound outside the ball `B(u_*, r_*)`):**
under Assumption 2.4.5 and the local lower bound (2.4.10), for any admissible `τ > 0`
(`0 < 1 + lam * τ`) and any `v ∈ dom φ` with `r_* < dist v u_*`,
`φ(v) - (lam / 2) d²(v, u_*) ≥ φ(u_*) + c_* d(v, u_*)`, where
`c_* = (m_* - φ(u_*) - (1/2)(1/τ + lam) r_*²) / r_*`. -/
theorem HasConvexMMFunctional.linear_lower_bound_outside_ball {φ : X → EReal}
    (hnb : NeverBot φ) {lam : ℝ} (hconv : HasConvexMMFunctional φ lam)
    {uStar : X} (huStar : uStar ∈ dom φ) {rStar mStar : ℝ} (hrStar : 0 < rStar)
    (hmStar : ∀ v : X, dist v uStar ≤ rStar → (mStar : EReal) ≤ φ v)
    {τ : ℝ} (hτ : 0 < τ) (hτadm : 0 < 1 + lam * τ)
    {v : X} (hv : v ∈ dom φ) (hfar : rStar < dist v uStar) :
    (φ uStar).toReal +
      ((mStar - (φ uStar).toReal - (1 / τ + lam) / 2 * rStar ^ 2) / rStar) * dist v uStar ≤
      (φ v).toReal - lam / 2 * dist v uStar ^ 2 := by
  obtain ⟨γ, hγ0, hγ1, hΦ⟩ := hconv uStar huStar v hv
  have hd_pos : 0 < dist uStar v := by rw [dist_comm]; exact hrStar.trans hfar
  set t : ℝ := rStar / dist uStar v
  have ht_mem : t ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hrStar hd_pos, (div_le_one hd_pos).2 (by rw [dist_comm]; exact hfar.le)⟩
  have h247c := (ineq_247c_of_endpointInequality hnb huStar hv hγ0 hγ1 hτ (hΦ τ hτ hτadm) ht_mem).2
  have hdom_t := (ineq_247c_of_endpointInequality hnb huStar hv hγ0 hγ1 hτ (hΦ τ hτ hτadm) ht_mem).1
  have hd_t : dist (γ t) uStar ≤ rStar := by
    rw [dist_comm]
    have h1 := dist_le_mul_of_endpointInequality hnb huStar hv hγ0 hγ1 hΦ ⟨ht_mem.1.le, ht_mem.2⟩
    have h2 : t * dist uStar v = rStar := div_mul_cancel₀ rStar hd_pos.ne'
    linarith
  have hm_t : mStar ≤ (φ (γ t)).toReal := by
    have h1 := hmStar (γ t) hd_t
    rw [← EReal.coe_toReal hdom_t.ne (hnb _), EReal.coe_le_coe_iff] at h1
    exact h1
  have ht_mul : t * dist uStar v = rStar := div_mul_cancel₀ rStar hd_pos.ne'
  have hstep1 : (mStar - (φ uStar).toReal) / t ≤
      (φ v).toReal - (φ uStar).toReal +
        1 / (2 * τ) * (t - lam * τ * (1 - t)) * dist uStar v ^ 2 :=
    (div_le_div_of_nonneg_right (by linarith) ht_mem.1.le).trans h247c
  have halg1 : (mStar - (φ uStar).toReal) / t =
      (mStar - (φ uStar).toReal) / rStar * dist v uStar := by
    rw [dist_comm v uStar]; dsimp only [t]; field_simp [hrStar.ne', hd_pos.ne']
  have halg2 : 1 / (2 * τ) * (t - lam * τ * (1 - t)) * dist uStar v ^ 2 =
      (1 / τ + lam) / 2 * rStar * dist v uStar - lam / 2 * dist v uStar ^ 2 := by
    rw [dist_comm v uStar]; dsimp only [t]; field_simp [hτ.ne', hd_pos.ne']; ring
  have halg3 : ((mStar - (φ uStar).toReal - (1 / τ + lam) / 2 * rStar ^ 2) / rStar) * dist v uStar =
      (mStar - (φ uStar).toReal) / rStar * dist v uStar -
        (1 / τ + lam) / 2 * rStar * dist v uStar := by
    field_simp [hrStar.ne']
  rw [halg1, halg2] at hstep1
  linarith

/-- **AGS Lemma 2.4.8 (corrected global form of (2.4.13)):**
under Assumption 2.4.5 and (2.4.10), for every `ε > 0`, there exists `A : ℝ` such that for ALL
`v : X`, `A + ((lam - ε) / 2) d²(v, u_*) ≤ φ(v)`. (Taking the minimum of the exterior Young bound
and the interior ball bound corrects the missing ball case in AGS (2.4.13), p. 52.) -/
theorem HasConvexMMFunctional.quadratic_lower_bound {φ : X → EReal}
    (hnb : NeverBot φ) {lam : ℝ} (hconv : HasConvexMMFunctional φ lam)
    {uStar : X} (huStar : uStar ∈ dom φ) {rStar mStar : ℝ} (hrStar : 0 < rStar)
    (hmStar : ∀ v : X, dist v uStar ≤ rStar → (mStar : EReal) ≤ φ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, ∀ v : X, ((A + (lam - ε) / 2 * dist v uStar ^ 2 : ℝ) : EReal) ≤ φ v := by
  -- Pick one admissible `τ > 0`
  have hτex : ∃ τ : ℝ, 0 < τ ∧ 0 < 1 + lam * τ := by
    by_cases hlam : 0 ≤ lam
    · exact ⟨1, zero_lt_one, by nlinarith⟩
    · have hne : lam ≠ 0 := by linarith
      refine ⟨1 / (2 * (-lam)), div_pos zero_lt_one (by linarith), ?_⟩
      have : lam * (1 / (2 * (-lam))) = -(1 / 2) := by field_simp [hne]
      linarith
  obtain ⟨τ, hτ, hτadm⟩ := hτex
  set cStar : ℝ := (mStar - (φ uStar).toReal - (1 / τ + lam) / 2 * rStar ^ 2) / rStar
  set A : ℝ := min ((φ uStar).toReal - cStar ^ 2 / (2 * ε))
    (mStar - max (lam - ε) 0 / 2 * rStar ^ 2)
  refine ⟨A, fun v => ?_⟩
  by_cases hv : v ∈ dom φ
  · have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
    rw [hv_eq, EReal.coe_le_coe_iff]
    by_cases hfar : rStar < dist v uStar
    · have hlin := hconv.linear_lower_bound_outside_ball hnb huStar hrStar hmStar hτ hτadm hv hfar
      have hYoung : -(ε / 2 * dist v uStar ^ 2 + cStar ^ 2 / (2 * ε)) ≤ cStar * dist v uStar := by
        have hsq : 0 ≤ (Real.sqrt ε * dist v uStar + cStar / Real.sqrt ε) ^ 2 := sq_nonneg _
        have hsq' : (Real.sqrt ε * dist v uStar + cStar / Real.sqrt ε) ^ 2 =
            ε * dist v uStar ^ 2 + 2 * cStar * dist v uStar + cStar ^ 2 / ε := by
          rw [add_sq, mul_pow, div_pow, Real.sq_sqrt hε.le]
          have hne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.2 hε).ne'
          field_simp [hne]
        have hdiv : cStar ^ 2 / (2 * ε) = cStar ^ 2 / ε / 2 := by ring
        linarith
      have hA : A ≤ (φ uStar).toReal - cStar ^ 2 / (2 * ε) := min_le_left _ _
      linarith
    · push Not at hfar
      have hm := hmStar v hfar
      rw [hv_eq, EReal.coe_le_coe_iff] at hm
      have hA : A ≤ mStar - max (lam - ε) 0 / 2 * rStar ^ 2 := min_le_right _ _
      have hdsq : dist v uStar ^ 2 ≤ rStar ^ 2 := by nlinarith [dist_nonneg (x := v) (y := uStar)]
      have h1 : (lam - ε) / 2 * dist v uStar ^ 2 ≤ max (lam - ε) 0 / 2 * rStar ^ 2 := by
        calc (lam - ε) / 2 * dist v uStar ^ 2
            ≤ max (lam - ε) 0 / 2 * dist v uStar ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith [le_max_left (lam - ε) 0]) (sq_nonneg _)
          _ ≤ max (lam - ε) 0 / 2 * rStar ^ 2 :=
              mul_le_mul_of_nonneg_left hdsq (by linarith [le_max_right (lam - ε) 0])
      linarith
  · have htop : φ v = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hv
    rw [htop]; exact le_top

/-- **AGS Lemma 2.4.8:** every admissible `τ > 0` (`0 < 1 + lam * τ`) satisfies
`φ_τ(u_*) > -∞` (so `φ` is coercive). -/
theorem HasConvexMMFunctional.bot_lt_moreauYosidaP_two {φ : X → EReal}
    (hnb : NeverBot φ) {lam : ℝ} (hconv : HasConvexMMFunctional φ lam)
    {uStar : X} (huStar : uStar ∈ dom φ) {rStar mStar : ℝ} (hrStar : 0 < rStar)
    (hmStar : ∀ v : X, dist v uStar ≤ rStar → (mStar : EReal) ≤ φ v)
    {τ : ℝ} (hτ : 0 < τ) (hτadm : 0 < 1 + lam * τ) :
    ⊥ < moreauYosidaP φ 2 τ uStar := by
  have hε : 0 < 1 / τ + lam := by
    have : 1 / τ + lam = (1 + lam * τ) / τ := by field_simp [hτ.ne']
    rw [this]; exact div_pos hτadm hτ
  obtain ⟨A, hA⟩ := hconv.quadratic_lower_bound hnb huStar hrStar hmStar hε
  refine lt_of_lt_of_le (EReal.bot_lt_coe A) (le_iInf fun v => ?_)
  rw [mmFunctionalP_two, mmFunctional]
  have hv := hA v
  have hadd := add_le_add hv (le_refl ((dist uStar v ^ 2 / (2 * τ) : ℝ) : EReal))
  refine le_trans ?_ hadd
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, dist_comm v uStar]
  have halg : A + (lam - (1 / τ + lam)) / 2 * dist uStar v ^ 2 + dist uStar v ^ 2 / (2 * τ) = A := by
    field_simp [hτ.ne']; ring
  linarith

/-- **AGS Lemma 2.4.8, (2.4.11) (`λ < 0`):** `ENNReal.ofReal (-λ)⁻¹ ≤ τ_*(φ)`. -/
theorem HasConvexMMFunctional.le_tauStar_of_neg {φ : X → EReal}
    (hnb : NeverBot φ) {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) (hlam : lam < 0)
    {uStar : X} (huStar : uStar ∈ dom φ) {rStar mStar : ℝ} (hrStar : 0 < rStar)
    (hmStar : ∀ v : X, dist v uStar ≤ rStar → (mStar : EReal) ≤ φ v) :
    ENNReal.ofReal (-lam)⁻¹ ≤ tauStar φ 2 := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  have hc_lt : c.toReal < (-lam)⁻¹ := by
    have hc_ne : c ≠ ⊤ := ne_top_of_lt (hc.trans_le le_top)
    rw [← ENNReal.ofReal_toReal hc_ne] at hc
    exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 (neg_pos.2 hlam))).1 hc
  set τ : ℝ := max (c.toReal + ((-lam)⁻¹ - c.toReal) / 2) (((-lam)⁻¹) / 2)
  have hτpos : 0 < τ := lt_of_lt_of_le (half_pos (inv_pos.2 (neg_pos.2 hlam))) (le_max_right _ _)
  have hτlt : τ < (-lam)⁻¹ := max_lt (by linarith) (half_lt_self (inv_pos.2 (neg_pos.2 hlam)))
  have hτadm : 0 < 1 + lam * τ := by
    have h1 : (-lam) * τ < 1 := by
      have := mul_lt_mul_of_pos_left hτlt (neg_pos.2 hlam)
      rwa [mul_inv_cancel₀ (neg_pos.2 hlam).ne'] at this
    linarith
  have hmy := hconv.bot_lt_moreauYosidaP_two hnb huStar hrStar hmStar hτpos hτadm
  have hle : ENNReal.ofReal τ ≤ tauStar φ 2 :=
    le_iSup_of_le τ (le_iSup_of_le hτpos (le_iSup_of_le ⟨uStar, hmy⟩ le_rfl))
  have hc_le : c ≤ ENNReal.ofReal τ := by
    have hc_ne : c ≠ ⊤ := ne_top_of_lt (hc.trans_le le_top)
    rw [← ENNReal.ofReal_toReal hc_ne]
    exact ENNReal.ofReal_le_ofReal (le_trans (by linarith) (le_max_left _ _))
  exact hc_le.trans hle

/-- **AGS Lemma 2.4.8, (2.4.11) (`λ ≥ 0`):** `τ_*(φ) = +∞` for `p = 2`. -/
theorem HasConvexMMFunctional.tauStar_eq_top_of_nonneg {φ : X → EReal}
    (hnb : NeverBot φ) {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) (hlam : 0 ≤ lam)
    {uStar : X} (huStar : uStar ∈ dom φ) {rStar mStar : ℝ} (hrStar : 0 < rStar)
    (hmStar : ∀ v : X, dist v uStar ≤ rStar → (mStar : EReal) ≤ φ v) :
    tauStar φ 2 = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  have hc_ne : c ≠ ⊤ := hc.ne
  set τ : ℝ := c.toReal + 1
  have hτpos : 0 < τ := by linarith [ENNReal.toReal_nonneg (a := c)]
  have hτadm : 0 < 1 + lam * τ := by nlinarith
  have hmy := hconv.bot_lt_moreauYosidaP_two hnb huStar hrStar hmStar hτpos hτadm
  have hle : ENNReal.ofReal τ ≤ tauStar φ 2 :=
    le_iSup_of_le τ (le_iSup_of_le hτpos (le_iSup_of_le ⟨uStar, hmy⟩ le_rfl))
  refine le_trans ?_ hle
  rw [← ENNReal.ofReal_toReal hc_ne]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **AGS Lemma 2.4.8, (2.4.11) for general `p > 1` with `λ = 0` (Remark 2.4.7):**
`τ_*(φ) = +∞` for every `1 < p`. -/
theorem HasConvexMMFunctional.tauStar_eq_top_of_zero {φ : X → EReal}
    (hnb : NeverBot φ) (hconv : HasConvexMMFunctional φ 0)
    {p : ℝ} (hp : 1 < p)
    {uStar : X} (huStar : uStar ∈ dom φ) {rStar mStar : ℝ} (hrStar : 0 < rStar)
    (hmStar : ∀ v : X, dist v uStar ≤ rStar → (mStar : EReal) ≤ φ v) :
    tauStar φ p = ⊤ := by
  -- Global linear lower bound `φ(v) ≥ A₀ - C₀ * dist v uStar`
  set cStar : ℝ := (mStar - (φ uStar).toReal - 1 / 2 * rStar ^ 2) / rStar
  set C₀ : ℝ := max (-cStar) 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  set A₀ : ℝ := min (φ uStar).toReal mStar
  have hlin_all : ∀ v : X, ((A₀ - C₀ * dist v uStar : ℝ) : EReal) ≤ φ v := by
    intro v
    by_cases hv : v ∈ dom φ
    · have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
      rw [hv_eq, EReal.coe_le_coe_iff]
      by_cases hfar : rStar < dist v uStar
      · have h1 := hconv.linear_lower_bound_outside_ball hnb huStar hrStar hmStar
          zero_lt_one (by norm_num) hv hfar
        simp only [one_div, inv_one, add_zero, zero_div, zero_mul, sub_zero] at h1
        have hA : A₀ ≤ (φ uStar).toReal := min_le_left _ _
        have hC : -C₀ ≤ cStar := by linarith [le_max_left (-cStar) 0]
        have hmul := mul_le_mul_of_nonneg_right hC (dist_nonneg (x := v) (y := uStar))
        linarith
      · push Not at hfar
        have hm := hmStar v hfar
        rw [hv_eq, EReal.coe_le_coe_iff] at hm
        have hA : A₀ ≤ mStar := min_le_right _ _
        nlinarith [dist_nonneg (x := v) (y := uStar)]
    · have htop : φ v = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hv
      rw [htop]; exact le_top
  -- For every `τ > 0`, Young's inequality bounds `φ(v) + d(uStar, v)^p / (p τ^{p-1})` below
  have hmy_all : ∀ τ : ℝ, 0 < τ → ⊥ < moreauYosidaP φ p τ uStar := by
    intro τ hτ
    set q : ℝ := p.conjExponent
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
    have hq0 : 0 < q := hpq.symm.pos
    have hτpow : 0 < τ ^ (p - 1) := Real.rpow_pos_of_pos hτ (p - 1)
    set α : ℝ := τ ^ ((p - 1) / p)
    have hαpos : 0 < α := Real.rpow_pos_of_pos hτ _
    have hαp : α ^ p = τ ^ (p - 1) := by
      dsimp only [α]
      rw [← Real.rpow_mul hτ.le, div_mul_cancel₀ _ (by linarith)]
    set B : ℝ := A₀ - (C₀ * α) ^ q / q
    refine lt_of_lt_of_le (EReal.bot_lt_coe B) (le_iInf fun v => ?_)
    unfold mmFunctionalP
    have hadd := add_le_add (hlin_all v) (le_refl ((dist uStar v ^ p / (p * τ ^ (p - 1)) : ℝ) : EReal))
    refine le_trans ?_ hadd
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, dist_comm v uStar]
    have hY := Real.young_inequality (dist uStar v / α) (C₀ * α) hpq
    rw [abs_of_nonneg (div_nonneg dist_nonneg hαpos.le),
      abs_of_nonneg (mul_nonneg hC₀ hαpos.le)] at hY
    have hprod : dist uStar v / α * (C₀ * α) = C₀ * dist uStar v := by
      field_simp [hαpos.ne']
    have hpow : (dist uStar v / α) ^ p / p = dist uStar v ^ p / (p * τ ^ (p - 1)) := by
      rw [Real.div_rpow dist_nonneg hαpos.le, hαp, div_div, mul_comm (τ ^ (p - 1)) p]
    rw [hprod, hpow] at hY
    dsimp only [B]
    linarith
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  have hc_ne : c ≠ ⊤ := hc.ne
  set τ : ℝ := c.toReal + 1
  have hτpos : 0 < τ := by linarith [ENNReal.toReal_nonneg (a := c)]
  have hle : ENNReal.ofReal τ ≤ tauStar φ p :=
    le_iSup_of_le τ (le_iSup_of_le hτpos (le_iSup_of_le ⟨uStar, hmy_all τ hτpos⟩ le_rfl))
  refine le_trans ?_ hle
  rw [← ENNReal.ofReal_toReal hc_ne]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **AGS Lemma 2.4.8 (`λ > 0` boundedness below):** if `λ > 0` and (2.4.10) holds, then `φ` is
uniformly bounded below on `X`. -/
theorem HasConvexMMFunctional.bddBelow_of_pos {φ : X → EReal}
    (hnb : NeverBot φ) {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) (hlam : 0 < lam)
    {uStar : X} (huStar : uStar ∈ dom φ) {rStar mStar : ℝ} (hrStar : 0 < rStar)
    (hmStar : ∀ v : X, dist v uStar ≤ rStar → (mStar : EReal) ≤ φ v) :
    ∃ M : ℝ, ∀ v : X, (M : EReal) ≤ φ v := by
  obtain ⟨A, hA⟩ := hconv.quadratic_lower_bound hnb huStar hrStar hmStar hlam
  refine ⟨A, fun v => ?_⟩
  simpa using hA v

/-- **AGS Lemma 2.4.8, (2.4.12):** on a complete metric space, if `φ` is `d`-lower semicontinuous,
satisfies Assumption 2.4.5 with `λ > 0`, and satisfies the local lower bound (2.4.10), then `φ`
admits a unique global minimiser `uBar ∈ dom φ` (without any compactness assumption). -/
theorem HasConvexMMFunctional.existsUnique_minimizer_of_pos [CompleteSpace X] {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) (hlam : 0 < lam)
    {uStar : X} (huStar : uStar ∈ dom φ) {rStar mStar : ℝ} (hrStar : 0 < rStar)
    (hmStar : ∀ v : X, dist v uStar ≤ rStar → (mStar : EReal) ≤ φ v) :
    ∃! uBar : X, uBar ∈ dom φ ∧ ∀ v : X, φ uBar ≤ φ v := by
  obtain ⟨M, hM⟩ := hconv.bddBelow_of_pos hnb hlam huStar hrStar hmStar
  have hinf_ge : (M : EReal) ≤ ⨅ v : X, φ v := le_iInf hM
  have hinf_lt : ⨅ v : X, φ v < ⊤ := (iInf_le φ uStar).trans_lt huStar
  have hinf_ne_bot : (⨅ v : X, φ v) ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe M) hinf_ge)
  set m : ℝ := (⨅ v : X, φ v).toReal
  have hm_eq : (m : EReal) = ⨅ v : X, φ v := EReal.coe_toReal hinf_lt.ne hinf_ne_bot
  have hm_le : ∀ v : X, (m : EReal) ≤ φ v := fun v => hm_eq.symm ▸ iInf_le φ v
  -- Midpoint distance bound for any two points of `dom φ`
  have hmid_dist : ∀ x ∈ dom φ, ∀ y ∈ dom φ,
      lam / 8 * dist x y ^ 2 ≤ ((φ x).toReal - m) / 2 + ((φ y).toReal - m) / 2 := by
    intro x hx y hy
    obtain ⟨γ, hγ0, hγ1, hΦ⟩ := hconv x hx y hy
    have hc := endpointInequality_of_hasConvexMMFunctional_nonneg hnb hx hy hγ0 hγ1 hlam.le hΦ
    have hdom_half : γ (1 / 2) ∈ dom φ :=
      mem_dom_of_endpointInequality hc (hγ0.symm ▸ hx) (hγ1.symm ▸ hy) (by norm_num)
    have hR := toReal_le_of_endpointInequality hnb hc (hγ0.symm ▸ hx) (hγ1.symm ▸ hy)
      (t := 1 / 2) (by norm_num)
    rw [hγ0, hγ1] at hR
    have hm_half : m ≤ (φ (γ (1 / 2))).toReal := by
      have h1 := hm_le (γ (1 / 2))
      rw [← EReal.coe_toReal hdom_half.ne (hnb _), EReal.coe_le_coe_iff] at h1
      exact h1
    linarith
  -- Extract a minimizing sequence `v_n` with `φ(v_n) < m + 1 / (n + 1)`
  have hex_seq : ∀ n : ℕ, ∃ x : X, φ x < ((m + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
    intro n
    have hlt : ⨅ v : X, φ v < ((m + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      rw [← hm_eq, EReal.coe_lt_coe_iff]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    exact iInf_lt_iff.1 hlt
  choose v hv_lt using hex_seq
  have hv_dom : ∀ n, v n ∈ dom φ := fun n => lt_trans (hv_lt n) (EReal.coe_lt_top _)
  have hv_toR : ∀ n, (φ (v n)).toReal < m + 1 / ((n : ℝ) + 1) := fun n => by
    have h1 := hv_lt n
    rw [← EReal.coe_toReal (hv_dom n).ne (hnb _), EReal.coe_lt_coe_iff] at h1
    exact h1
  -- Show `v` is Cauchy
  have hcauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / (lam * ε ^ 2))
    refine ⟨N, fun n hn k hk => ?_⟩
    have hbd := hmid_dist (v n) (hv_dom n) (v k) (hv_dom k)
    have hn1 : 1 / ((n : ℝ) + 1) < lam * ε ^ 2 / 8 := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hNle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
      have hgt : 8 / (lam * ε ^ 2) < (n : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ (by positivity : 0 < lam * ε ^ 2)] at hgt
      rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 8)]
      linarith
    have hk1 : 1 / ((k : ℝ) + 1) < lam * ε ^ 2 / 8 := by
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hNle : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
      have hgt : 8 / (lam * ε ^ 2) < (k : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ (by positivity : 0 < lam * ε ^ 2)] at hgt
      rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 8)]
      linarith
    have hsq : dist (v n) (v k) ^ 2 < ε ^ 2 := by
      have h1 : lam / 8 * dist (v n) (v k) ^ 2 < lam * ε ^ 2 / 8 := by
        linarith [hv_toR n, hv_toR k]
      nlinarith
    nlinarith [dist_nonneg (x := v n) (y := v k)]
  obtain ⟨uBar, huBar_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have huBar_le_m : φ uBar ≤ (m : EReal) := by
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    induction c using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd hc (not_lt.2 le_top)
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hev1 : ∀ᶠ n in atTop, (r : EReal) < φ (v n) :=
        huBar_lim.eventually (hlsc uBar (r : EReal) hc)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hev2 : ∀ᶠ n in atTop, (φ (v n)).toReal < m + ε := by
        filter_upwards [eventually_ge_atTop N] with n hn
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hNle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
        have h1 : 1 / ((n : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ hpos]
          have h2 : 1 < N * ε := (div_lt_iff₀ hε).1 hN
          nlinarith
        linarith [hv_toR n]
      obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
      rw [← EReal.coe_toReal (hv_dom n).ne (hnb _), EReal.coe_lt_coe_iff] at hn1
      linarith
  have huBar_dom : uBar ∈ dom φ := lt_of_le_of_lt huBar_le_m (EReal.coe_lt_top m)
  refine ⟨uBar, ⟨huBar_dom, fun v => huBar_le_m.trans (hm_le v)⟩, ?_⟩
  rintro u' ⟨hu'_dom, hu'_min⟩
  have hu'_eq : (φ u').toReal = m := by
    have h1 := le_antisymm (hu'_min uBar |>.trans huBar_le_m) (hm_le u')
    rw [h1, EReal.toReal_coe]
  have huBar_eq : (φ uBar).toReal = m := by
    have h1 := le_antisymm huBar_le_m (hm_le uBar)
    rw [h1, EReal.toReal_coe]
  have hd0 := hmid_dist u' hu'_dom uBar huBar_dom
  rw [hu'_eq, huBar_eq] at hd0
  have hsq0 : dist u' uBar ^ 2 ≤ 0 := by nlinarith
  exact dist_eq_zero.1 (by nlinarith [dist_nonneg (x := u') (y := uBar)])

end Lemma248

end GradientFlows
