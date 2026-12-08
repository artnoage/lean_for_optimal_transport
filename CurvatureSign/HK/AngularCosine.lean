module

public import EVIPaper.Found.G.RadialCosineLine
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# The angular cosine on a Euclidean line

Adding half the squared norm makes the radial cosine convex. The scalar function
z ↦ cos z + z²/2 is convex and increasing for z ≥ 0. This gives the transverse
curvature estimate without dividing by the distance to the observer.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.HK

open Set Real

private theorem cosine_norm_quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ univ (fun x : E ↦ cos ‖x‖ + ‖x‖^2/2) := by
  let g := fun z : ℝ ↦ cos z + z^2/2
  have d₁ (z : ℝ) : HasDerivAt g (-sin z + z) z := by
    convert (Real.hasDerivAt_cos z).add (((hasDerivAt_id z).pow 2).div_const 2) using 1
    · funext y
      rfl
    · simp
  have d₂ (z : ℝ) : HasDerivAt (fun y ↦ -sin y+y) (1-cos z) z := by
    convert (Real.hasDerivAt_sin z).fun_neg.add (hasDerivAt_id z) using 1
    · funext y
      rfl
    · ring
  have hg : ConvexOn ℝ univ g := convexOn_of_hasDerivWithinAt2_nonneg (f' := fun y ↦ -sin y+y)
    (f'' := fun y ↦ 1-cos y) convex_univ (fun x _ ↦ (d₁ x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (d₁ x).hasDerivWithinAt) (fun x _ ↦ (d₂ x).hasDerivWithinAt)
    (fun x _ ↦ sub_nonneg.mpr (cos_le_one x))
  have hm : MonotoneOn g (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun x _ ↦ (d₁ x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (d₁ x).differentiableAt.differentiableWithinAt) (by
      intro x hx
      rw [(d₁ x).deriv]
      linarith only [sin_le (show 0 ≤ x from interior_subset hx)])
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hnorm := convexOn_univ_norm.2 (mem_univ x) (mem_univ y) ha hb hab
  exact (hm (norm_nonneg _) (add_nonneg (mul_nonneg ha (norm_nonneg _))
    (mul_nonneg hb (norm_nonneg _))) hnorm).trans (hg.2 (mem_univ _) (mem_univ _) ha hb hab)

/-- Along each unit line the second derivative of the radial cosine is at least
−1 everywhere. The constant direction has the same bound. -/
theorem radial_cosine_derivative_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b e : E) (he : e = 0 ∨ ‖e‖ = 1) :
    ∃ k₁ k₂ : ℝ → ℝ, (∀ s, HasDerivAt (fun u : ℝ ↦ cos ‖b+u • e‖) (k₁ s) s) ∧
      (∀ s, HasDerivAt k₁ (k₂ s) s) ∧ ∀ s, -1 ≤ k₂ s := by
  rcases he with rfl | he
  · exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun s ↦ by simpa using hasDerivAt_const s (cos ‖b‖),
      fun s ↦ hasDerivAt_const s 0, fun _ ↦ by norm_num⟩
  obtain ⟨k₁, k₂, hk₁, hk₂, _⟩ := EVIPaper.radialCosineLine_derivatives b e he
  let F := fun s : ℝ ↦ cos ‖b+s • e‖ + ‖b+s • e‖^2/2
  let c := inner ℝ b e
  have hs (s : ℝ) : ‖b+s • e‖^2 = ‖b‖^2 + 2*s*c + s^2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
    dsimp only [c]
    ring
  have dF (s : ℝ) : HasDerivAt F (k₁ s+c+s) s := by
    have d := (((((hasDerivAt_id s).const_mul 2).mul_const c).const_add (‖b‖^2)).add
      ((hasDerivAt_id s).pow 2)).div_const 2
    dsimp only [F]
    simp_rw [hs]
    convert (hk₁ s).add d using 1
    · funext y
      rfl
    · simp
      ring
  have hF : ConvexOn ℝ univ F := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ u v hu hv huv
    have eqn : b+(u • x+v • y) • e = u • (b+x • e)+v • (b+y • e) := by
      rw [smul_add, smul_add, ← smul_assoc, ← smul_assoc, add_add_add_comm,
        ← add_smul, huv, one_smul, ← add_smul]
    dsimp only [F]
    rw [eqn]
    exact cosine_norm_quadratic.2 (mem_univ _) (mem_univ _) hu hv huv
  have mono := hF.monotoneOn_deriv (fun s _ ↦ (dF s).differentiableAt)
  rw [show deriv F = (fun s ↦ k₁ s+c+s) from funext fun s ↦ (dF s).deriv] at mono
  refine ⟨k₁, k₂, hk₁, hk₂, fun s ↦ ?_⟩
  have h := (((hk₂ s).add_const c).add (hasDerivAt_id s)).nonneg_of_monotone
    (monotoneOn_univ.mp mono)
  linarith only [h]

end CurvatureSign.HK

