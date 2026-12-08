module

public import CurvatureSign.Transport.HyperbolicSwitchCost
public import CurvatureSign.Transport.SlopeJumpBudget

/-!
# Switching derivatives of the finite hyperbolic cost profile

In the time coordinate translated to [0,2n], the n+1 particles have vertical
coordinates t−2i. At each odd time the optimal extra assignment cost switches
between the particles on its two sides.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Real Filter
open scoped Topology BigOperators NNReal

/-- Least extra cost among n+1 particles. -/
noncomputable def trainMin (n : ℕ) (Z E t : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin (n+1) ↦ switchCost Z E (t-2*i.val)

/-- At distance at most one from a center the corresponding particle attains the minimum. -/
theorem trainMin_eq {n : ℕ} (i : Fin (n+1)) {Z E t : ℝ} (hZ : 0 < Z) (hZE : Z ≤ E)
    (ht : |t-2*i.val| ≤ 1) : trainMin n Z E t = switchCost Z E (t-2*i.val) := by
  apply le_antisymm (Finset.inf'_le _ (Finset.mem_univ i))
  refine Finset.le_inf' _ _ (fun j _ ↦ switchCost_mono_abs hZ hZE ?_)
  rcases lt_trichotomy i.val j.val with h | h | h
  · have H : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
    have sep : 1 ≤ 2*j.val-t := by linarith only [H, (abs_le.mp ht).2]
    rw [abs_sub_comm t (2*j.val)]
    exact ht.trans (sep.trans (le_abs_self _))
  · simp only [h, le_refl]
  · have H : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
    exact ht.trans ((show 1 ≤ t-2*j.val by linarith only [H, (abs_le.mp ht).1]).trans
      (le_abs_self _))

/-- The contribution if all mobile particles were sent to the near axis site. -/
noncomputable def trainBaseline (n : ℕ) (Z t : ℝ) : ℝ :=
  ∑ i : Fin (n+1), transverseCost Z (t-2*i.val)

/-- Baseline and minimum extra cost, with mass w at each mobile site. -/
noncomputable def trainProfile (n : ℕ) (Z E w t : ℝ) : ℝ :=
  w * (trainBaseline n Z t + trainMin n Z E t)

private theorem trainBaseline_diff (n : ℕ) {Z : ℝ} (hZ : 0 < Z) :
    Differentiable ℝ (trainBaseline n Z) := by
  intro t
  apply DifferentiableAt.fun_sum
  intro i _
  exact ((hasDerivAt_transverseCost hZ _).comp t ((hasDerivAt_id t).sub_const _)).differentiableAt

private theorem shifted_switch (Z E c t : ℝ) (hZ : 0 < Z) (hE : 0 < E) :
    HasDerivAt (fun s : ℝ ↦ switchCost Z E (s-c)) (switchSlope Z E (t-c)) t := by
  simpa only [Function.comp_def, id_eq, mul_one] using
    (hasDerivAt_switchCost hZ hE (t-c)).comp t ((hasDerivAt_id t).sub_const c)

/-- At the i-th switch the left and right derivatives differ by 2w times the
extra-cost derivative at 1. This includes all n adjacent pairs. -/
theorem trainProfile_switch {n : ℕ} {Z E : ℝ} (w : ℝ) (hZ : 0 < Z) (hZE : Z ≤ E)
    (i : ℕ) (hi : i < n) :
    let t := 2*(i:ℝ)+1
    let D := deriv (trainBaseline n Z) t
    let p := switchSlope Z E 1
    HasDerivWithinAt (trainProfile n Z E w) (w*(D+p)) (Iio t) t ∧
    HasDerivWithinAt (trainProfile n Z E w) (w*(D-p)) (Ioi t) t := by
  dsimp only
  let c : ℝ := 2*i
  let t := c+1
  let P := trainProfile n Z E w
  have smooth := (trainBaseline_diff n hZ t).hasDerivAt
  have branch (j : Fin (n+1)) (s : ℝ) (hs : |s-2*j.val| ≤ 1) :
      P s = w * (trainBaseline n Z s + switchCost Z E (s-2*j.val)) := by
    simp only [P, trainProfile, trainMin_eq j hZ hZE hs]
  constructor
  · have H := (smooth.add (shifted_switch Z E c t hZ (hZ.trans_le hZE))).const_mul w
    rw [show t-c = 1 by dsimp [t]; ring] at H
    apply H.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (show c < t by dsimp [t]; linarith))] with s hst hcs
      exact branch ⟨i, by omega⟩ s (abs_le.mpr ⟨by linarith [show c < s from hcs],
        by linarith [show s < c+1 from hst]⟩)
    · exact branch ⟨i, by omega⟩ t (by change |c+1-c| ≤ 1; simp)
  · have H := (smooth.add (shifted_switch Z E (c+2) t hZ (hZ.trans_le hZE))).const_mul w
    rw [show t-(c+2) = -1 by dsimp [t]; ring, switchSlope_odd, ← sub_eq_add_neg] at H
    have hc : 2*((i+1:ℕ):ℝ) = c+2 := by dsimp [c]; push_cast; ring
    have branch' (s : ℝ) (hs : |s-(c+2)| ≤ 1) :
        P s = w * (trainBaseline n Z s + switchCost Z E (s-(c+2))) := by
      rw [← hc] at hs ⊢
      exact branch ⟨i+1, by omega⟩ s hs
    apply H.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show t < c+2 by dsimp [t]; linarith))] with s hts hsc
      exact branch' s (abs_le.mpr ⟨by linarith [show c+1 < s from hts],
        by linarith [show s < c+2 from hsc]⟩)
    · exact branch' t (by change |c+1-(c+2)| ≤ 1; rw [show c+1-(c+2) = -1 by ring]; norm_num)

/-- A split of the scalar cost profile on the particle time interval must pay
for every one of its n switches. Only its values on the interval are prescribed. -/
theorem trainProfile_split_budget {n : ℕ} {Z E w KA KG : ℝ} {L : ℝ≥0}
    (hZ : 0 < Z) (hZE : Z ≤ E) (hK : 0 ≤ KG) {A G : ℝ → ℝ}
    (split : EqOn (fun t ↦ A t + G t) (trainProfile n Z E w) (Icc 0 (2*(n:ℝ))))
    (lip : LipschitzOnWith L G (Icc 0 (2*(n:ℝ))))
    (convA : ConvexOn ℝ (Icc 0 (2*(n:ℝ))) (fun t ↦ A t + KA*t^2/2))
    (concG : ConcaveOn ℝ (Icc 0 (2*(n:ℝ))) (fun t ↦ G t - KG*t^2/2)) :
    2*n*w*switchSlope Z E 1 ≤ 2*(L:ℝ) + KG*(2*n) := by
  let x := fun i : ℕ ↦ 2*(i:ℝ)+1
  let D := fun i ↦ deriv (trainBaseline n Z) (x i)
  let p := switchSlope Z E 1
  have inside (i : ℕ) (hi : i < n) : x i ∈ Ioo 0 (2*(n:ℝ)) := by
    have H : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
    exact ⟨by dsimp [x]; positivity, by dsimp [x]; linarith only [H]⟩
  have loc (i : ℕ) (hi : i < n) : (fun t ↦ A t+G t) =ᶠ[𝓝 (x i)] trainProfile n Z E w :=
    Filter.mem_of_superset (Icc_mem_nhds (inside i hi).1 (inside i hi).2) fun _ ht ↦ split ht
  have H := sum_downward_jumps_le (a := 0) (b := 2*n) (n := n) (by positivity) hK lip convA concG
    x (fun i ↦ w*(D i+p)) (fun i ↦ w*(D i-p)) inside
    (fun i _ ↦ by dsimp [x]; push_cast; linarith)
    (fun i hi ↦ (trainProfile_switch w hZ hZE i hi).1.congr_of_eventuallyEq
      ((loc i hi).filter_mono nhdsWithin_le_nhds) (split (Ioo_subset_Icc_self (inside i hi))))
    (fun i hi ↦ (trainProfile_switch w hZ hZE i hi).2.congr_of_eventuallyEq
      ((loc i hi).filter_mono nhdsWithin_le_nhds) (split (Ioo_subset_Icc_self (inside i hi))))
  simp only [show ∀ i, w*(D i+p)-w*(D i-p) = 2*w*p from fun _ ↦ by ring, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, sub_zero] at H
  dsimp [p] at H
  linarith only [H]

end CurvatureSign.Transport
