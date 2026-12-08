module

public import CurvatureSign.HK.AngularCosine
public import EVIPaper.Found.G.PhysicalChordPolarCalculus
public import EVIPaper.Found.G.PhysicalChordGeometry

/-!
# Convexity of the compensated projection of a planar chord

For a radius r and polar angle θ on an affine chord the mixed derivative terms
of r(1+k(θ)) cancel. Its remaining curvature is r θ'² (1+k+k'').

Author: codex
-/

@[expose] public section

namespace CurvatureSign.HK

open Set Real EVIPaper EVIPaper.Sec3 EVIPaper.PhysicalChord

private theorem convex_polar_projection (r θ v q k k₁ k₂ : ℝ → ℝ)
    (hpolar : ∀ t ∈ Icc (0:ℝ) 1, 0 < r t ∧
      HasDerivAt r (v t) t ∧ HasDerivAt θ (q t) t ∧
      HasDerivAt v (r t*q t^2) t ∧ HasDerivAt q (-2*v t*q t/r t) t)
    (hk₁ : ∀ s, HasDerivAt k (k₁ s) s) (hk₂ : ∀ s, HasDerivAt k₁ (k₂ s) s)
    (hk : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ 1+k (θ t)+k₂ (θ t)) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (fun t ↦ r t*(1+k (θ t))) := by
  let f₁ := fun t ↦ v t*(1+k (θ t)) + r t*k₁ (θ t)*q t
  let f₂ := fun t ↦ (r t*q t^2)*(1+k (θ t)+k₂ (θ t))
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt (fun t ↦ r t*(1+k (θ t))) (f₁ t) t := by
    obtain ⟨_, hr, hθ, _, _⟩ := hpolar t ht
    convert hr.mul (((hk₁ (θ t)).comp t hθ).const_add 1) using 1
    · funext y
      rfl
    · dsimp [f₁]
      ring
  have hd' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f₁ (f₂ t) t := by
    obtain ⟨hp, hr, hθ, hv, hq⟩ := hpolar t ht
    have d := (hv.mul (((hk₁ (θ t)).comp t hθ).const_add 1)).add
      ((hr.mul ((hk₂ (θ t)).comp t hθ)).mul hq)
    convert d using 1
    · funext y
      rfl
    · dsimp [f₂]
      field_simp [hp.ne']
      ring
  exact convexOn_of_hasDerivWithinAt2_nonneg (f' := f₁) (f'' := f₂) (convex_Icc 0 1)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ (hd' t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ mul_nonneg (mul_nonneg (hpolar t (interior_subset ht)).1.le (sq_nonneg _))
      (hk t (interior_subset ht)))

/-- The compensated observer projection is convex along a Euclidean cone chord
in a right half-plane when the base-to-observer distances are at most π/2. -/
theorem affine_chord_projection_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z₀ z₁ : ℂ) (b e : E) (he : e = 0 ∨ ‖e‖ = 1)
    (hre : ∀ t ∈ Icc (0:ℝ) 1, 0 < (seg z₀ z₁ t).re)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ‖b+(seg z₀ z₁ t).arg • e‖ ≤ π/2) :
    ConvexOn ℝ (Icc (0:ℝ) 1)
      (fun t ↦ ‖seg z₀ z₁ t‖*(1+cos ‖b+(seg z₀ z₁ t).arg • e‖)) := by
  let c := z₁.re - z₀.re
  let d := z₁.im - z₀.im
  have re (t : ℝ) : (seg z₀ z₁ t).re = z₀.re + t*c := by
    simp only [seg, Complex.add_re, Complex.smul_re, smul_eq_mul, c]
    ring
  have im (t : ℝ) : (seg z₀ z₁ t).im = z₀.im + t*d := by
    simp only [seg, Complex.add_im, Complex.smul_im, smul_eq_mul, d]
    ring
  have hnorm (t : ℝ) : radius z₀.re z₀.im c d t = ‖seg z₀ z₁ t‖ := by
    rw [radius, Complex.norm_def, Complex.normSq_apply, re, im]
    simp only [sq]
  have harg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : angle z₀.re z₀.im c d t = (seg z₀ z₁ t).arg := by
    rw [angle, ← re, ← im, ← Complex.tan_arg]
    exact arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (.inl (hre t ht)))
      (Complex.arg_lt_pi_div_two_iff.mpr (.inl (hre t ht)))
  obtain ⟨k₁, k₂, hk₁, hk₂, hk⟩ := radial_cosine_derivative_bound b e he
  have hconv := convex_polar_projection (radius z₀.re z₀.im c d) (angle z₀.re z₀.im c d)
    (radialVelocity z₀.re z₀.im c d) (angularVelocity z₀.re z₀.im c d)
    (fun s : ℝ ↦ cos ‖b+s • e‖) k₁ k₂ (by
      intro t ht
      have hp := (hre t ht).trans_eq (re t)
      exact ⟨radius_pos _ _ _ _ t hp, hasDerivAt_radius _ _ _ _ t hp, hasDerivAt_angle _ _ _ _ t hp,
        hasDerivAt_radialVelocity _ _ _ _ t hp, hasDerivAt_angularVelocity _ _ _ _ t hp⟩) hk₁ hk₂ (by
      intro t ht
      rw [harg t ht]
      have hcos := cos_nonneg_of_mem_Icc ⟨(by linarith [pi_pos] : -(π/2) ≤ 0).trans (norm_nonneg _),
        hd t ht⟩
      linarith only [hcos, hk (seg z₀ z₁ t).arg])
  exact hconv.congr fun t ht ↦ by simp only [hnorm, harg t ht]

end CurvatureSign.HK

