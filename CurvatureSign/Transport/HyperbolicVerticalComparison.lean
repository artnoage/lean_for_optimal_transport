module

public import CurvatureSign.Transport.HyperbolicLines
public import CurvatureSign.Transport.HyperbolicRadialConvexity

/-!
# Squared-distance comparison on vertical hyperbolic segments

For a fixed observer the hyperbolic cosine of its distance to a vertical
line is a linear combination of two exponentials of logarithmic height. This yields
the Euclidean upper comparison with its full negative squared-chord term.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Real EVIPaper.Sec2
open scoped UpperHalfPlane

/-- The distance profile along a vertical line satisfies the hyperbolic
cosine equation in its arclength parameter. -/
theorem cosh_dist_verticalPoint (z : ℍ) (a u : ℝ) :
    cosh (dist z (verticalPoint a u)) =
      ((z.re - a)^2 + z.im^2) / (2*z.im) * exp (-u) + 1 / (2*z.im) * exp u := by
  rw [UpperHalfPlane.cosh_dist']
  change ((z.re-a)^2 + z.im^2 + (exp u)^2) / (2*z.im*exp u) = _
  rw [exp_neg]
  field_simp [z.im_ne_zero, exp_ne_zero u]

/-- Squared distance to any observer, corrected by the square of logarithmic
height, is convex along each vertical line. -/
theorem vertical_sq_dist_convex (z : ℍ) (a : ℝ) :
    ConvexOn ℝ univ (fun u ↦ dist z (verticalPoint a u)^2 - u^2) := by
  by_cases same : z.re = a
  · have E (u : ℝ) : dist z (verticalPoint a u) = |log z.im - u| := by
      rw [UpperHalfPlane.dist_of_re_eq (show z.re = (verticalPoint a u).re from same)]
      change |log z.im - log (exp u)| = _
      rw [log_exp]
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ s t _ _ hst
    simp only [smul_eq_mul, E, sq_abs]
    nlinarith only [congrArg (fun w : ℝ ↦ w * (log z.im)^2) hst]
  let F := fun u ↦ dist z (verticalPoint a u)
  let A := ((z.re-a)^2 + z.im^2) / (2*z.im)
  let B := 1 / (2*z.im)
  let G := fun u ↦ B*exp u - A*exp (-u)
  have formula (u : ℝ) : cosh (F u) = A*exp (-u) + B*exp u := cosh_dist_verticalPoint z a u
  have dn (u : ℝ) : HasDerivAt (fun t : ℝ ↦ exp (-t)) (-exp (-u)) u := by
    simpa only [Pi.neg_apply, id_eq, mul_neg_one] using (hasDerivAt_id u).neg.exp
  apply convex_sq_sub_sq_of_cosh_ode (F := F) (G := G)
  · intro u
    exact dist_pos.mpr (fun e ↦ same (congrArg UpperHalfPlane.re e))
  · exact LipschitzWith.mk_one fun u v ↦
      (dist_dist_dist_le_right z _ _).trans_eq ((verticalPoint_isometry a).dist_eq u v)
  · intro u
    rw [show (fun t ↦ cosh (F t)) = _ from funext formula]
    apply (((dn u).const_mul A).add ((hasDerivAt_exp u).const_mul B)).congr_deriv
    dsimp [G]
    ring
  · intro u
    rw [formula]
    apply (((hasDerivAt_exp u).const_mul B).sub ((dn u).const_mul A)).congr_deriv
    ring

/-- The CAT(0) vertex-to-side inequality for the selected vertical segment. -/
theorem verticalChord_anchor_sq (z : ℍ) (a u v : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    dist z (verticalChord a u v t)^2 ≤ (1-t)*dist z (verticalPoint a u)^2 +
      t*dist z (verticalPoint a v)^2 - t*(1-t)*dist (verticalPoint a u) (verticalPoint a v)^2 := by
  have H := (vertical_sq_dist_convex z a).2 (mem_univ u) (mem_univ v)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at H
  rw [(verticalPoint_isometry a).dist_eq, Real.dist_eq, sq_abs]
  unfold verticalChord
  nlinarith only [H]

end CurvatureSign.Transport
