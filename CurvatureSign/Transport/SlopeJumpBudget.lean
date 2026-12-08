module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Total downward derivative jumps under a spatial split

A semiconvex summand can only increase the derivative at an interior kink.
The semiconcave, Lipschitz summand pays for all downward jumps on an interval.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Finset
open scoped NNReal

private theorem sum_interlaced {n : ℕ} (l r : ℕ → ℝ)
    (between : ∀ i < n, r i ≤ l (i+1)) :
    ∑ i ∈ range (n+1), (r i - l i) ≤ r n - l 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith only [ih (fun i hi ↦ between i (by omega)), between n (by omega)]

private theorem quadratic_hasDerivAt (k x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ k*t^2/2) (k*x) x := by
  apply ((((hasDerivAt_id x).pow 2).const_mul k).div_const 2).congr_deriv
  dsimp
  ring

private theorem split_jump {P Q R : ℝ → ℝ} {a b x l r : ℝ}
    (convP : ConvexOn ℝ (Icc a b) P) (convQ : ConvexOn ℝ (Icc a b) Q)
    (smooth : DifferentiableAt ℝ R x) (hx : x ∈ interior (Icc a b))
    (hl : HasDerivWithinAt (fun t ↦ P t - Q t + R t) l (Iio x) x)
    (hr : HasDerivWithinAt (fun t ↦ P t - Q t + R t) r (Ioi x) x) :
    l-r ≤ derivWithin Q (Ioi x) x - derivWithin Q (Iio x) x := by
  have aL := convP.hasDerivWithinAt_leftDeriv_of_mem_interior hx
  have aR := convP.hasDerivWithinAt_rightDeriv_of_mem_interior hx
  have gL := convQ.hasDerivWithinAt_leftDeriv_of_mem_interior hx
  have gR := convQ.hasDerivWithinAt_rightDeriv_of_mem_interior hx
  have L := (hl.derivWithin (uniqueDiffWithinAt_Iio x)).symm.trans
    (((aL.sub gL).add smooth.hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Iio x))
  have U := (hr.derivWithin (uniqueDiffWithinAt_Ioi x)).symm.trans
    (((aR.sub gR).add smooth.hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ioi x))
  linarith only [L, U, convP.leftDeriv_le_rightDeriv_of_mem_interior hx]

private theorem corrected_secant {G : ℝ → ℝ} {K : ℝ} {L : ℝ≥0} {a b x y : ℝ}
    (lip : LipschitzOnWith L G (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hxy : x < y) : let S := slope (fun t ↦ K*t^2/2-G t) x y
    K*(x+y)/2-L ≤ S ∧ S ≤ K*(x+y)/2+L := by
  have h := lip.dist_le_mul y hy x hx
  rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hxy), abs_le] at h
  dsimp only
  rw [slope_def_field]
  constructor
  · apply (le_div_iff₀ (sub_pos.mpr hxy)).mpr
    linarith only [h.2]
  · apply (div_le_iff₀ (sub_pos.mpr hxy)).mpr
    linarith only [h.1]

/-- At any finite ordered selection of interior points of [a,b], the sum of the
left derivatives minus the right derivatives is at most 2L + KG(b-a).
The semiconvexity constant of A does not enter the bound. -/
theorem sum_downward_jumps_le {A G : ℝ → ℝ} {a b KA KG : ℝ} {L : ℝ≥0}
    (hab : a ≤ b) (hK : 0 ≤ KG) (lip : LipschitzOnWith L G (Icc a b))
    (convA : ConvexOn ℝ (Icc a b) (fun t ↦ A t + KA*t^2/2))
    (concG : ConcaveOn ℝ (Icc a b) (fun t ↦ G t - KG*t^2/2))
    {n : ℕ} (x l r : ℕ → ℝ) (inside : ∀ i < n, x i ∈ Ioo a b)
    (order : ∀ i, i+1 < n → x i < x (i+1))
    (left : ∀ i < n, HasDerivWithinAt (fun t ↦ A t + G t) (l i) (Iio (x i)) (x i))
    (right : ∀ i < n, HasDerivWithinAt (fun t ↦ A t + G t) (r i) (Ioi (x i)) (x i)) :
    ∑ i ∈ range n, (l i-r i) ≤ 2*(L:ℝ) + KG*(b-a) := by
  cases n with
  | zero =>
    simp only [Finset.range_zero, sum_empty]
    exact add_nonneg (by positivity) (mul_nonneg hK (sub_nonneg.mpr hab))
  | succ n =>
    let P := fun t ↦ A t + KA*t^2/2
    let Q := fun t ↦ KG*t^2/2-G t
    let R := fun t : ℝ ↦ (KG-KA)*t^2/2
    have convexQ : ConvexOn ℝ (Icc a b) Q := by
      simpa only [Q, Pi.neg_apply, Pi.neg_def, neg_sub] using concG.neg
    have repr : (fun t ↦ P t - Q t + R t) = (fun t ↦ A t + G t) := by
      funext t
      dsimp [P,Q,R]
      ring
    let dL := fun i ↦ derivWithin Q (Iio (x i)) (x i)
    let dR := fun i ↦ derivWithin Q (Ioi (x i)) (x i)
    have hint (i : ℕ) (hi : i < n+1) : x i ∈ interior (Icc a b) := by
      simpa only [interior_Icc] using inside i hi
    have inter (i : ℕ) (hi : i < n) : dR i ≤ dL (i+1) := by
      have lt := order i (by omega)
      exact (convexQ.rightDeriv_le_slope_of_mem_interior (hint i (by omega))
        (interior_subset (hint (i+1) (by omega))) lt).trans
        (convexQ.slope_le_leftDeriv_of_mem_interior (interior_subset (hint i (by omega)))
          (hint (i+1) (by omega)) lt)
    have at0 := inside 0 (Nat.zero_lt_succ n)
    have atn := inside n (Nat.lt_succ_self n)
    have zmem := Ioo_subset_Icc_self at0
    have nmem := Ioo_subset_Icc_self atn
    have low := convexQ.slope_le_leftDeriv_of_mem_interior (left_mem_Icc.mpr hab)
      (hint 0 (Nat.zero_lt_succ n)) at0.1
    have high := convexQ.rightDeriv_le_slope_of_mem_interior (hint n (Nat.lt_succ_self n))
      (right_mem_Icc.mpr hab) atn.2
    have lower := (corrected_secant (K := KG) lip (left_mem_Icc.mpr hab) zmem at0.1).1
    have upper := (corrected_secant (K := KG) lip nmem (right_mem_Icc.mpr hab) atn.2).2
    calc
      _ ≤ ∑ i ∈ range (n+1), (dR i-dL i) := by
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        exact split_jump convA convexQ (quadratic_hasDerivAt (KG-KA) (x i)).differentiableAt
          (hint i hi') (repr ▸ left i hi') (repr ▸ right i hi')
      _ ≤ dR n - dL 0 := sum_interlaced dL dR inter
      _ ≤ _ := by
        change slope Q a (x 0) ≤ dL 0 at low
        change dR n ≤ slope Q (x n) b at high
        change KG*(a+x 0)/2-L ≤ slope Q a (x 0) at lower
        change slope Q (x n) b ≤ KG*(x n+b)/2+L at upper
        linarith only [low, high, lower, upper, mul_nonneg hK (sub_nonneg.mpr at0.1.le),
          mul_nonneg hK (sub_nonneg.mpr atn.2.le)]

end CurvatureSign.Transport
