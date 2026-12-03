module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 4.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch2.ConvexFunctional

/-!
# AGS Assumption 4.0.1 and Remarks 4.0.2–4.0.3

Formalises `AGS-4.0.1` (pp. 76–77, (4.0.7)–(4.0.10)).

* `HasConvexMMFunctionalAllBases φ λ` : AGS Assumption 4.0.1. For all `w, v₀, v₁ ∈ D(φ)` there is a
  curve `γ` from `v₀` to `v₁` such that `Φ(τ, w; ·)` is `(1/τ + λ)`-convex on `γ` (4.0.10) for every
  `τ > 0` with `1 + λτ > 0`. As in the book, one curve serves all `τ`.
* `HasConvexMMFunctionalAllBases.hasConvexMMFunctional` : Remark 4.0.3, it implies Assumption 2.4.5.
* `HasConvexMMFunctionalAllBases.mono` : antitone in `λ`.
* `hasConvexMMFunctionalAllBases_of_sqDist` : Remark 4.0.2. If `φ` is `λ`-convex along a curve `γ`
  joining any two points of `D(φ)`, and `½ d²(·, w)` is `1`-convex along the same `γ` for every
  `w ∈ D(φ)` (the situation of nonpositively curved spaces, (4.0.7)), then Assumption 4.0.1 holds.
-/

@[expose] public section

namespace GradientFlows

open Set Filter Topology EVIPaper.Sec2

variable {X : Type*} [PseudoMetricSpace X]

/-- **AGS Assumption 4.0.1 (`(τ⁻¹ + λ)`-convexity of `Φ(τ, w; ·)`):** for every `w, v₀, v₁ ∈ D(φ)`
there is a curve `γ` with `γ 0 = v₀`, `γ 1 = v₁` such that `v ↦ Φ(τ, w; v)` is `(1/τ + λ)`-convex
on `γ` ((4.0.9)–(4.0.10)) for every `τ > 0` with `1 + λτ > 0`, i.e. `0 < τ < 1/λ⁻`. -/
def HasConvexMMFunctionalAllBases (φ : X → EReal) (lam : ℝ) : Prop :=
  ∀ w ∈ dom φ, ∀ v₀ ∈ dom φ, ∀ v₁ ∈ dom φ, ∃ γ : ℝ → X, γ 0 = v₀ ∧ γ 1 = v₁ ∧
    ∀ τ : ℝ, 0 < τ → 0 < 1 + lam * τ →
      EndpointInequality (mmFunctional φ τ w) (1 / τ + lam) γ

/-- **AGS Remark 4.0.3:** Assumption 4.0.1 implies Assumption 2.4.5 (take the base `w = v₀`). -/
theorem HasConvexMMFunctionalAllBases.hasConvexMMFunctional {φ : X → EReal} {lam : ℝ}
    (h : HasConvexMMFunctionalAllBases φ lam) : HasConvexMMFunctional φ lam :=
  fun v₀ hv₀ v₁ hv₁ => h v₀ hv₀ v₀ hv₀ v₁ hv₁

/-- Assumption 4.0.1 is antitone in `λ`. -/
theorem HasConvexMMFunctionalAllBases.mono {φ : X → EReal} {lam lam' : ℝ}
    (h : HasConvexMMFunctionalAllBases φ lam) (hle : lam' ≤ lam) :
    HasConvexMMFunctionalAllBases φ lam' := by
  intro w hw v₀ hv₀ v₁ hv₁
  obtain ⟨γ, hγ0, hγ1, hconv⟩ := h w hw v₀ hv₀ v₁ hv₁
  refine ⟨γ, hγ0, hγ1, fun τ hτ hpos => ?_⟩
  have hpos' : 0 < 1 + lam * τ := by nlinarith
  exact endpointInequality_mono (hconv τ hτ hpos') (by linarith)

/-- **AGS Remark 4.0.2 ((4.0.7)–(4.0.8)):** suppose that any two points `v₀, v₁` of `D(φ)` are joined
by a curve `γ` along which `φ` is `λ`-convex and along which `½ d²(w, ·)` is `1`-convex for every
`w ∈ D(φ)` (in a nonpositively curved space every geodesic has the second property). Then
Assumption 4.0.1 holds. -/
theorem hasConvexMMFunctionalAllBases_of_sqDist {φ : X → EReal} (hnb : NeverBot φ) {lam : ℝ}
    (h : ∀ v₀ ∈ dom φ, ∀ v₁ ∈ dom φ, ∃ γ : ℝ → X, γ 0 = v₀ ∧ γ 1 = v₁ ∧
      EndpointInequality φ lam γ ∧
      ∀ w ∈ dom φ, ∀ t ∈ Icc (0 : ℝ) 1,
        dist w (γ t) ^ 2 ≤ (1 - t) * dist w (γ 0) ^ 2 + t * dist w (γ 1) ^ 2 -
          t * (1 - t) * dist (γ 0) (γ 1) ^ 2) :
    HasConvexMMFunctionalAllBases φ lam := by
  intro w hw v₀ hv₀ v₁ hv₁
  obtain ⟨γ, hγ0, hγ1, hφ, hd⟩ := h v₀ hv₀ v₁ hv₁
  refine ⟨γ, hγ0, hγ1, fun τ hτ _ => ?_⟩
  intro _ _ t ht
  have hφt := hφ (hγ0.symm ▸ hv₀) (hγ1.symm ▸ hv₁) t ht
  have hdt := hd w hw t ht
  have h0 : (mmFunctional φ τ w (γ 0)).toReal = (φ (γ 0)).toReal + dist w (γ 0) ^ 2 / (2 * τ) := by
    rw [mmFunctional, toReal_add_coe (hγ0.symm ▸ hv₀ : γ 0 ∈ dom φ).ne (hnb _)]
  have h1 : (mmFunctional φ τ w (γ 1)).toReal = (φ (γ 1)).toReal + dist w (γ 1) ^ 2 / (2 * τ) := by
    rw [mmFunctional, toReal_add_coe (hγ1.symm ▸ hv₁ : γ 1 ∈ dom φ).ne (hnb _)]
  rw [h0, h1, mmFunctional]
  have hd' : ((dist w (γ t) ^ 2 / (2 * τ) : ℝ) : EReal) ≤
      (((1 - t) * (dist w (γ 0) ^ 2 / (2 * τ)) + t * (dist w (γ 1) ^ 2 / (2 * τ)) -
        1 / τ / 2 * t * (1 - t) * dist (γ 0) (γ 1) ^ 2 : ℝ) : EReal) := by
    refine EReal.coe_le_coe_iff.2 ?_
    have h2τ : 0 < 2 * τ := by positivity
    rw [div_le_iff₀ h2τ]
    have : ((1 - t) * (dist w (γ 0) ^ 2 / (2 * τ)) + t * (dist w (γ 1) ^ 2 / (2 * τ)) -
        1 / τ / 2 * t * (1 - t) * dist (γ 0) (γ 1) ^ 2) * (2 * τ) =
        (1 - t) * dist w (γ 0) ^ 2 + t * dist w (γ 1) ^ 2 -
          t * (1 - t) * dist (γ 0) (γ 1) ^ 2 := by
      field_simp
    rw [this]; exact hdt
  refine (add_le_add hφt hd').trans_eq ?_
  rw [← EReal.coe_add]
  congr 1
  ring

end GradientFlows
