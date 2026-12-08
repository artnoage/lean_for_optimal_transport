module

public import CurvatureSign.Transport.HyperbolicRightTriangle

/-!
# Extra cost of a distant observer site

The extra cost is nondecreasing with the absolute arclength coordinate when the far
site is at least as distant from the foot as the near site. At a switch, the extra-cost
derivative at one grows at least linearly with the far-site distance.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Real

/-- The factor multiplying tanh u in the derivative of half the squared distance. -/
noncomputable def radialFactor (v : ℝ) : ℝ := v * cosh v / sinh v

theorem radialFactor_strictMono : StrictMonoOn radialFactor (Ioi 0) := by
  have H (v : ℝ) (hv : 0 < v) : HasDerivAt radialFactor
      ((sinh v * cosh v - v) / sinh v ^ 2) v := by
    apply (((hasDerivAt_id v).mul (hasDerivAt_cosh v)).div
      (hasDerivAt_sinh v) (sinh_pos_iff.mpr hv).ne').congr_deriv
    dsimp
    congr 1
    nlinarith only [congrArg (fun w : ℝ ↦ v*w) (cosh_sq_sub_sinh_sq v)]
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun v hv ↦ (H v hv).continuousAt.continuousWithinAt)
  intro v hv
  have hv' : 0 < v := interior_subset hv
  rw [(H v hv').deriv]
  exact div_pos (sub_pos.mpr
    ((self_le_sinh_iff.mpr hv'.le).trans_lt
      (lt_mul_of_one_lt_right (sinh_pos_iff.mpr hv') (one_lt_cosh.mpr hv'.ne'))))
    (sq_pos_of_pos (sinh_pos_iff.mpr hv'))

/-- For v>0 the radial factor lies between v and v+1. -/
theorem radialFactor_bounds {v : ℝ} (hv : 0 < v) : v ≤ radialFactor v ∧ radialFactor v ≤ v+1 := by
  have hs := sinh_pos_iff.mpr hv
  have he : exp (-v) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hv.le)
  have he' : v * exp (-v) ≤ sinh v :=
    (mul_le_of_le_one_right hv.le he).trans (self_le_sinh_iff.mpr hv.le)
  rw [← cosh_sub_sinh] at he'
  have hsc : sinh v ≤ cosh v := by linarith only [cosh_sub_sinh v, (exp_pos (-v)).le]
  exact ⟨(le_div_iff₀ hs).mpr (mul_le_mul_of_nonneg_left hsc hv.le),
    (div_le_iff₀ hs).mpr (by linarith only [he'])⟩

/-- The particle cost for an axis site. -/
noncomputable def transverseCost (B u : ℝ) : ℝ := transverseDist B u ^ 2 / 2

/-- Derivative of half the squared distance along the moving line. -/
theorem hasDerivAt_transverseCost {B : ℝ} (hB : 0 < B) (u : ℝ) :
    HasDerivAt (transverseCost B) (tanh u * radialFactor (transverseDist B u)) u := by
  let d := transverseDist B
  have pos (x : ℝ) : 0 < d x :=
    (lt_of_lt_of_le hB (le_abs_self B)).trans_le (transverseDist_bounds B x).1
  have C : HasDerivAt (fun x ↦ cosh (d x)) (cosh B * sinh u) u := by
    simpa only [d, cosh_transverseDist] using (hasDerivAt_cosh u).const_mul (cosh B)
  have hd : DifferentiableAt ℝ d u := by
    simpa only [Function.comp_def, arcosh_cosh (pos _).le] using
      (differentiableAt_arcosh (one_lt_cosh.mpr (pos u).ne')).comp u C.differentiableAt
  have eqn := hd.hasDerivAt.cosh.unique C
  have H := (hd.hasDerivAt.pow 2).div_const 2
  apply H.congr_deriv
  change 2 * d u ^ 1 * deriv d u / 2 = tanh u * radialFactor (d u)
  rw [tanh_eq_sinh_div_cosh, radialFactor]
  field_simp [(cosh_pos u).ne', (sinh_pos_iff.mpr (pos u)).ne']
  have pyth : cosh (d u) = cosh B * cosh u := cosh_transverseDist B u
  nlinarith only [congrArg (fun r : ℝ ↦ r * d u * cosh u) eqn,
    congrArg (fun r : ℝ ↦ r * sinh u * d u) pyth]

/-- Difference between assigning the particle to the far and near sites. -/
noncomputable def switchCost (Z E u : ℝ) : ℝ := transverseCost E u - transverseCost Z u

/-- Slope of the extra assignment cost. -/
noncomputable def switchSlope (Z E u : ℝ) : ℝ :=
  tanh u * (radialFactor (transverseDist E u) - radialFactor (transverseDist Z u))

theorem hasDerivAt_switchCost {Z E : ℝ} (hZ : 0 < Z) (hE : 0 < E) (u : ℝ) :
    HasDerivAt (switchCost Z E) (switchSlope Z E u) u := by
  apply ((hasDerivAt_transverseCost hE u).sub (hasDerivAt_transverseCost hZ u)).congr_deriv
  unfold switchSlope
  ring

theorem switchCost_even (Z E u : ℝ) : switchCost Z E (-u) = switchCost Z E u := by
  simp only [switchCost, transverseCost, transverseDist_even]

theorem switchSlope_odd (Z E u : ℝ) : switchSlope Z E (-u) = -switchSlope Z E u := by
  simp only [switchSlope, transverseDist_even, tanh_neg, neg_mul]

/-- The closest moving particle minimizes the extra cost of the far site. -/
theorem switchCost_mono_abs {Z E : ℝ} (hZ : 0 < Z) (hZE : Z ≤ E) {u v : ℝ}
    (huv : |u| ≤ |v|) : switchCost Z E u ≤ switchCost Z E v := by
  have abs_eq (w : ℝ) : switchCost Z E |w| = switchCost Z E w := by
    rcases le_total 0 w with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, switchCost_even]
  rw [← abs_eq u, ← abs_eq v]
  have hE := hZ.trans_le hZE
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun w _ ↦ (hasDerivAt_switchCost hZ hE w).continuousAt.continuousWithinAt)
    (fun w _ ↦ (hasDerivAt_switchCost hZ hE w).differentiableAt.differentiableWithinAt) _
    (abs_nonneg u) (abs_nonneg v) huv
  intro w hw
  have hw' : 0 ≤ w := interior_subset hw
  rw [(hasDerivAt_switchCost hZ hE w).deriv, switchSlope, tanh_eq_sinh_div_cosh]
  apply mul_nonneg (div_nonneg (sinh_nonneg_iff.mpr hw') (cosh_pos w).le)
  apply sub_nonneg.mpr (radialFactor_strictMono.monotoneOn _ _ (transverseDist_mono_axis hZ.le hZE w))
  · exact hZ.trans_le ((le_abs_self Z).trans (transverseDist_bounds Z w).1)
  · exact hE.trans_le ((le_abs_self E).trans (transverseDist_bounds E w).1)

/-- The slope at distance one from a particle is at least half the far-site distance
times tanh(1) when E is at least twice Z+2. -/
theorem switchSlope_one_lower {Z E : ℝ} (hZ : 0 < Z) (hE : 2*(Z+2) ≤ E) :
    tanh 1 * (E/2) ≤ switchSlope Z E 1 := by
  have hE' : 0 < E := by linarith
  have far := (transverseDist_bounds E 1).1
  rw [abs_of_pos hE'] at far
  have near := (transverseDist_bounds Z 1).2
  rw [abs_of_pos hZ, abs_one] at near
  have posZ := hZ.trans_le ((le_abs_self Z).trans (transverseDist_bounds Z 1).1)
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ tanh 1 by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.mpr zero_le_one) (cosh_pos 1).le)
  linarith only [hE, far, near, (radialFactor_bounds (hE'.trans_le far)).1,
    (radialFactor_bounds posZ).2]

end CurvatureSign.Transport
