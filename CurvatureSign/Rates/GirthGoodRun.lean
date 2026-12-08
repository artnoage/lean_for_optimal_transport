module

public import CurvatureSign.Rates.GirthGoodCell

/-!
# Uniform distance comparison along a run of good cells

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {ell h M : ℝ} {U : ℕ → X} {u : ℝ → X}

/-- Distance between the exact scheme node and the flow at the same time. -/
noncomputable def gridFlowError (h : ℝ) (U : ℕ → X) (u : ℝ → X) (j : ℕ) :=
  dist (u ((j : ℝ)*h)) (U j)

namespace GridSpeedBounds

/-- On a closed cell each flow point lies within one step-speed allowance
of either grid-time value of the flow. -/
theorem cell_displacements {N j : ℕ} (H : GridSpeedBounds φ h M U u N) (hh : 0 < h) (hj : j < N)
    {t : ℝ} (ht : t ∈ Icc ((j : ℝ)*h) (((j+1 : ℕ) : ℝ)*h)) :
    dist (u t) (u ((j : ℝ)*h)) ≤ M*h ∧ dist (u t) (u (((j+1 : ℕ) : ℝ)*h)) ≤ M*h := by
  have heq : ((j+1 : ℕ) : ℝ)*h = (j : ℝ)*h+h := by rw [Nat.cast_succ]; ring
  have hN : ((j+1 : ℕ) : ℝ)*h ≤ (N : ℝ)*h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh.le
  have ht0 : 0 ≤ (j : ℝ)*h := by positivity
  have h0 := H.flow _ t ht0 ht.1 (ht.2.trans hN)
  have h1 := H.flow t _ (ht0.trans ht.1) ht.2 hN
  rw [dist_comm] at h0
  exact ⟨h0.trans (mul_le_mul_of_nonneg_left (by linarith only [ht.2, heq]) H.nonneg),
    h1.trans (mul_le_mul_of_nonneg_left (by linarith only [ht.1, heq]) H.nonneg)⟩

end GridSpeedBounds

namespace ExactFlowComparison

/-- The good-run estimate at the nodes. An unrestricted run at zero
curvature costs at most one Mh. On a short run at any nonnegative ell
the terminal error is at most twice the entering error plus two Mh. -/
theorem good_run_nodes (P : ExactFlowComparison φ ell h U u) {N i k : ℕ}
    (H : GridSpeedBounds φ h M U u N) (hik : i ≤ k) (hkN : k ≤ N)
    (hg : ∀ j, i ≤ j → j < k → GoodCell φ ell h U u j) :
    (ell = 0 → gridFlowError h U u k ≤ gridFlowError h U u i + M*h) ∧
    (ell*(((k : ℝ)-(i : ℝ))*h) ≤ 1/10000 →
      gridFlowError h U u k ≤ 2*gridFlowError h U u i + 2*M*h) := by
  let d := gridFlowError h U u
  let Q := M*h
  have hh := P.step_pos
  have hM := H.nonneg
  have he := P.ell_nonneg
  have hQ : 0 ≤ Q := mul_nonneg hM hh.le
  have hd0 (n : ℕ) : 0 ≤ d n := dist_nonneg
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.Icc i k) d
    ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hik⟩⟩
  have hj' := Finset.mem_Icc.mp hj
  let C := Q^2/4 + (d j+Q)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hstep (n : ℕ) (hin : i ≤ n) (hnk : n < k) :
      d (n+1)^2/2 + h^2*slopeR φ (U (n+1))^2/4 ≤
        d n^2/2 + h^2*slopeR φ (U n)^2/4 + ell*h*C := by
    have hnN := hnk.trans_le hkN
    have hb (t : ℝ) (ht : t ∈ Icc ((n : ℝ)*h) (((n+1 : ℕ) : ℝ)*h)) :
        dist (u t) (U n) ≤ d j+Q ∧ dist (u t) (U (n+1)) ≤ d j+Q := by
      obtain ⟨h0, h1⟩ := H.cell_displacements hh hnN ht
      have htri (m : ℕ) : dist (u t) (U m) ≤ dist (u t) (u ((m : ℝ)*h)) + d m :=
        dist_triangle _ _ _
      have ha := hmax n (Finset.mem_Icc.mpr ⟨hin, hnk.le⟩)
      have hz := hmax (n+1) (Finset.mem_Icc.mpr ⟨by omega, hnk⟩)
      exact ⟨by linarith only [htri n, ha, h0], by linarith only [htri (n+1), hz, h1]⟩
    have hinc := P.good_cell_increment (hg n hin hnk) hb
    change 1/2*d (n+1)^2 - 1/2*d n^2 ≤ _ at hinc
    have hres := (P.cell_residual_bounds n).2
    have hstep2 := (sq_le_sq₀ dist_nonneg hQ).mpr (H.step n hnN)
    dsimp only [C]
    linarith only [hinc, hres, mul_le_mul_of_nonneg_left hstep2 (mul_nonneg he hh.le)]
  have hs (n : ℕ) (hin : i ≤ n) (hnk : n ≤ k) :
      d n^2/2 + h^2*slopeR φ (U n)^2/4 ≤ d i^2/2 + h^2*slopeR φ (U i)^2/4 +
        ((n : ℝ)-(i : ℝ))*ell*h*C := by
    induction n, hin using Nat.le_induction with
    | base => simp
    | succ n hin ih =>
      have h0 := ih (by omega)
      have h1 := hstep n hin (by omega)
      rw [Nat.cast_succ]
      linarith only [h0, h1]
  have hiSq := (sq_le_sq₀ (slopeR_nonneg _ _) hM).mpr (H.slope i (hik.trans hkN))
  have hkmax := hmax k (Finset.mem_Icc.mpr ⟨hik, le_rfl⟩)
  have htime : ((j : ℝ)-(i : ℝ))*h ≤ ((k : ℝ)-(i : ℝ))*h :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hj'.2) _) hh.le
  have hbound : d j^2/2 ≤ d i^2/2 + Q^2/4 + (ell*(((k : ℝ)-(i : ℝ))*h))*C := by
    have hQsq : Q^2 = M^2*h^2 := by dsimp [Q]; ring
    nlinarith only [hs j hj'.1 hj'.2, mul_le_mul_of_nonneg_left hiSq (sq_nonneg h),
      mul_nonneg (sq_nonneg h) (sq_nonneg (slopeR φ (U j))), hQsq,
      mul_le_mul_of_nonneg_right htime (mul_nonneg he hC)]
  constructor
  · intro hzero
    rw [hzero, zero_mul, zero_mul, add_zero] at hbound
    apply hkmax.trans
    apply (sq_le_sq₀ (hd0 j) (add_nonneg (hd0 i) hQ)).mp
    nlinarith only [hbound, mul_nonneg (hd0 i) hQ, sq_nonneg Q]
  · intro hsmall
    have hx := mul_le_mul_of_nonneg_right hsmall hC
    dsimp only [C] at hbound hx
    apply hkmax.trans
    rw [mul_assoc (2:ℝ) M h]
    apply (sq_le_sq₀ (hd0 j) (show 0 ≤ 2*d i + 2*Q by nlinarith only [hd0 i,hQ])).mp
    nlinarith only [hbound, hx, sq_nonneg (d j-Q), sq_nonneg (d i), sq_nonneg Q,
      mul_nonneg (hd0 i) hQ]

/-- Equation (e:good) for the right-endpoint interpolant throughout a
good run, including its initial grid time. -/
theorem good_run_error (P : ExactFlowComparison φ ell h U u) {N i k : ℕ}
    (H : GridSpeedBounds φ h M U u N) (hkN : k ≤ N)
    (hg : ∀ j, i ≤ j → j < k → GoodCell φ ell h U u j) {t : ℝ}
    (ht : t ∈ Icc ((i : ℝ)*h) ((k : ℝ)*h)) :
    (ell = 0 → dist (u t) (U ⌈t/h⌉₊) ≤ gridFlowError h U u i + 3*M*h) ∧
    (ell*(((k : ℝ)-(i : ℝ))*h) ≤ 1/10000 →
      dist (u t) (U ⌈t/h⌉₊) ≤ 2*gridFlowError h U u i + 5*M*h) := by
  let n := ⌈t/h⌉₊
  have hh := P.step_pos
  have hQ := mul_nonneg H.nonneg hh.le
  have ht0 : 0 ≤ t := (show 0 ≤ (i : ℝ)*h by positivity).trans ht.1
  have hnk : n ≤ k := ceil_div_le_of_le hh ht.2
  have hnt : t ≤ (n : ℝ)*h := le_ceil_div_mul hh t
  have hin : i ≤ n := by
    exact_mod_cast (le_of_mul_le_mul_right (ht.1.trans hnt) hh)
  have hnN := hnk.trans hkN
  have htimeN := mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ (N : ℝ) by exact_mod_cast hnN) hh.le
  have htime := H.flow t ((n : ℝ)*h) ht0 hnt htimeN
  have hnear := ceil_div_mul_lt hh ht0
  have hflow : dist (u t) (u ((n : ℝ)*h)) ≤ M*h :=
    htime.trans (mul_le_mul_of_nonneg_left (by dsimp [n]; linarith) H.nonneg)
  have htri : dist (u t) (U n) ≤ M*h + gridFlowError h U u n :=
    (dist_triangle _ (u ((n : ℝ)*h)) _).trans (add_le_add hflow (le_refl _))
  have hnodes := P.good_run_nodes H hin hnN (fun j hj hjn ↦ hg j hj (hjn.trans_le hnk))
  constructor
  · intro hzero
    linarith only [htri, hnodes.1 hzero, hQ]
  · intro hsmall
    have hlen : ell*(((n : ℝ)-(i : ℝ))*h) ≤ ell*(((k : ℝ)-(i : ℝ))*h) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hnk) _) hh.le) P.ell_nonneg
    linarith only [htri, hnodes.2 (hlen.trans hsmall), hQ]

end ExactFlowComparison
end CurvatureSign
