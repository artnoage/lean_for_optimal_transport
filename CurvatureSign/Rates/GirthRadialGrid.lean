module

public import CurvatureSign.Rates.GirthDefect
public import MetricFlows.Endpoint

/-!
# Radial comparison on a block of exact minimizing movements

The endpoint energy controls all radii in the block. When that energy is
near the apex energy, a node in the second half also has controlled slope.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows EVIPaper.PhysicalCone

variable {Γ : Type*} [MetricSpace Γ] {φ : PhysicalCone Γ → EReal}
  {U : ℕ → PhysicalCone Γ} {m : ℕ} {h ell : ℝ}

private theorem grid_energy_order (hbot : NeverBot φ) (hh : 0 < h)
    (hS : IsMMSchemeUpTo φ h m U) {i j : ℕ} (hij : i ≤ j) (hjm : j ≤ m) :
    (φ (U j)).toReal ≤ (φ (U i)).toReal := by
  have H : φ (U j) ≤ φ (U i) := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact ((hS.step k hjm).energy_le hh).trans (ih (by omega))
  rwa [← coe_toReal_of_mem_dom hbot (hS.mem_dom hh j hjm),
    ← coe_toReal_of_mem_dom hbot (hS.mem_dom hh i (hij.trans hjm)), EReal.coe_le_coe_iff] at H

/-- Summing the radial step inequality up to a node controls its energy
excess by the initial squared radius and the accumulated curvature term. -/
theorem radial_grid_sum (hbot : NeverBot φ) (hφ : MSConvex φ (-ell)) (hell : 0 ≤ ell)
    (hh : 0 < h) (ho : apex ∈ dom φ) (hS : IsMMSchemeUpTo φ h m U)
    {k : ℕ} (hkm : k ≤ m) {C : ℝ} (hC : ∀ i ≤ k, radius (U i)^2 / 2 ≤ C) :
    radius (U k)^2 / 2 - radius (U 0)^2 / 2 +
      ((k : ℝ)*h)*((φ (U k)).toReal - (φ apex).toReal) ≤ ell*((k : ℝ)*h)*C := by
  have H (j : ℕ) (hj : j ≤ k) :
      radius (U j)^2 / 2 - radius (U 0)^2 / 2 +
        ((j : ℝ)*h)*((φ (U k)).toReal - (φ apex).toReal) ≤ ell*((j : ℝ)*h)*C := by
    induction j with
    | zero => simp
    | succ i ih =>
      have hi := ih (by omega)
      have hd := exact_step_radial hbot hφ hh (hS.mem_dom hh _ (hj.trans hkm)) ho
        (hS.step i (by omega))
      have he := mul_le_mul_of_nonneg_left (grid_energy_order hbot hh hS hj hkm) hh.le
      have hc := mul_le_mul_of_nonneg_left (hC (i+1) hj) (mul_nonneg hell hh.le)
      rw [Nat.cast_succ]
      nlinarith only [hi, hd, he, hc, sq_nonneg (dist (U i) (U (i+1)))]
  exact H k le_rfl

/-- Any upper bound for the final energy deficit from the apex bounds
every squared radius in a short block, including its initial node. -/
theorem radial_grid_radius_sq (hbot : NeverBot φ) (hφ : MSConvex φ (-ell)) (hell : 0 ≤ ell)
    (hh : 0 < h) (ho : apex ∈ dom φ) (hS : IsMMSchemeUpTo φ h m U)
    (hsmall : ell*((m : ℝ)*h) ≤ 1/2) {g : ℝ} (hg : 0 ≤ g)
    (hend : (φ apex).toReal - (φ (U m)).toReal ≤ g) {i : ℕ} (hi : i ≤ m) :
    radius (U i)^2 ≤ 2*radius (U 0)^2 + 4*((m : ℝ)*h)*g := by
  let Y (j : ℕ) := radius (U j)^2 / 2
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (m+1)) Y
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hc (k : ℕ) (hk : k ≤ m) : Y k ≤ Y j := hmax k (Finset.mem_range.mpr (by omega))
  have hs := radial_grid_sum hbot hφ hell hh ho hS hjm (fun k hk ↦ hc k (hk.trans hjm))
  have ht : (j : ℝ)*h ≤ (m : ℝ)*h := mul_le_mul_of_nonneg_right (by exact_mod_cast hjm) hh.le
  have ht0 : 0 ≤ (j : ℝ)*h := by positivity
  have he := grid_energy_order hbot hh hS hjm le_rfl
  have hgap := mul_le_mul_of_nonneg_left (show (φ apex).toReal - (φ (U j)).toReal ≤ g by
    linarith only [he, hend]) ht0
  have hcurv := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ht hell).trans hsmall)
    (show 0 ≤ Y j by dsimp [Y]; positivity)
  have htime := mul_le_mul_of_nonneg_right ht hg
  have hnode := hc i hi
  dsimp [Y] at hcurv hs hnode
  linarith only [hs, hgap, hcurv, htime, hnode]

/-- At least one increment on a nonempty interval is at most an upper
bound for the average energy loss over the interval. -/
private theorem exists_small_drop (E : ℕ → ℝ) {k m : ℕ} (hkm : k < m) {q : ℝ}
    (havg : E k - E m ≤ ((m : ℝ) - (k : ℝ))*q) :
    ∃ j, k ≤ j ∧ j < m ∧ E j - E (j+1) ≤ q := by
  by_contra! hbad
  have H (j : ℕ) (hj : k+1 ≤ j) (hjm : j ≤ m) :
      ((j : ℝ) - (k : ℝ))*q < E k - E j := by
    induction j, hj using Nat.le_induction with
    | base => simpa using hbad k le_rfl hkm
    | succ j hj ih =>
      have hprev := ih (by omega)
      have hnext := hbad j (by omega) (by omega)
      rw [Nat.cast_succ]
      linarith only [hprev, hnext]
  exact (H m hkm le_rfl).not_ge havg

/-- In a high-energy discrete block there is a second-half node with the
reference radius, energy and slope required for the two-trajectory estimate. -/
theorem radial_grid_reference (hbot : NeverBot φ) (hφ : MSConvex φ (-ell)) (hell : 0 ≤ ell)
    (hh : 0 < h) (ho : apex ∈ dom φ) (hS : IsMMSchemeUpTo φ h m U) (hm : 2 ≤ m)
    {δ r₀ ε B : ℝ} (hδ : δ = (m : ℝ)*h) (hsmall : ell*δ ≤ 1/32)
    (hr₀ : radius (U 0) ≤ r₀) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hsq : B^2 = r₀^2 + 2*δ*ε) (hend : (φ apex).toReal - (φ (U m)).toReal ≤ ε) :
    ∃ j, m/2 ≤ j ∧ j < m ∧ radius (U (j+1)) ≤ 2*B ∧
      (φ apex).toReal - (φ (U (j+1))).toReal ≤ ε ∧ metricSlope φ (U (j+1)) < ⊤ ∧
      (metricSlope φ (U (j+1))).toReal ≤ 4*B/δ := by
  let k := m/2
  have hk : k < m := by dsimp [k]; omega
  have hδpos : 0 < δ := by rw [hδ]; exact mul_pos (Nat.cast_pos.mpr (by omega)) hh
  have hδε := mul_nonneg hδpos.le hε
  have hs0 := (sq_le_sq₀ (radius_nonneg _) ((radius_nonneg _).trans hr₀)).mpr hr₀
  have hrad {n : ℕ} (hn : n ≤ m) : radius (U n)^2 / 2 ≤ B^2 := by
    have H := radial_grid_radius_sq hbot hφ hell hh ho hS (by rw [← hδ]; linarith)
      hε hend hn
    rw [← hδ] at H
    linarith only [H, hs0, hsq]
  have hsum := radial_grid_sum hbot hφ hell hh ho hS hk.le (fun n hn ↦ hrad (hn.trans hk.le))
  have hk3 : δ ≤ 3*((k : ℝ)*h) := by
    have H : (m : ℝ) ≤ 3*(k : ℝ) := by exact_mod_cast (show m ≤ 3*k by dsimp [k]; omega)
    rw [hδ]; linarith only [mul_le_mul_of_nonneg_right H hh.le]
  have hk2 : 2*((k : ℝ)*h) ≤ δ := by
    have H : 2*(k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2*k ≤ m by dsimp [k]; omega)
    rw [hδ]; linarith only [mul_le_mul_of_nonneg_right H hh.le]
  have hkt : (k : ℝ)*h ≤ δ := by rw [hδ]; gcongr
  have hcurv := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hkt hell).trans hsmall)
    (sq_nonneg B)
  have hmid : (k : ℝ)*h*((φ (U k)).toReal - (φ apex).toReal) ≤ B^2 := by
    nlinarith only [hsum, hs0, hsq, hδε, hcurv, sq_nonneg (radius (U k)), sq_nonneg B]
  have hmid' : δ*((φ (U k)).toReal - (φ apex).toReal) ≤ 3*B^2 := by
    rcases le_total 0 ((φ (U k)).toReal - (φ apex).toReal) with hpos | hneg
    · linarith only [hmid, mul_le_mul_of_nonneg_right hk3 hpos]
    · linarith only [mul_nonpos_of_nonneg_of_nonpos hδpos.le hneg, sq_nonneg B]
  have hdrop : δ*((φ (U k)).toReal - (φ (U m)).toReal) ≤ 7*B^2/2 := by
    nlinarith only [hmid', mul_le_mul_of_nonneg_left hend hδpos.le, hsq, sq_nonneg r₀]
  let S := 4*B/δ
  have hscale : δ*S = 4*B := by dsimp [S]; field_simp
  have havg : (φ (U k)).toReal - (φ (U m)).toReal ≤ ((m : ℝ)-(k : ℝ))*(h*S^2/2) := by
    apply le_of_mul_le_mul_left _ hδpos
    have havail : δ/2 ≤ ((m : ℝ)-(k : ℝ))*h := by linarith only [hδ, hk2]
    have H := mul_le_mul_of_nonneg_right havail (show 0 ≤ δ*S^2 by positivity)
    have hunit := congrArg (fun x : ℝ ↦ x^2) hscale
    nlinarith only [H, hdrop, hunit, sq_nonneg B]
  obtain ⟨j, hkj, hj, hjdrop⟩ := exists_small_drop (fun n ↦ (φ (U n)).toReal) hk havg
  have hstep := hS.step j hj
  have hx := hS.mem_dom hh j hj.le
  have hd := hstep.dist_sq_le hh hx (hbot _)
  have hS0 : 0 ≤ S := div_nonneg (by positivity) hδpos.le
  have ha : dist (U j) (U (j+1)) ≤ S*h := by
    apply (sq_le_sq₀ dist_nonneg (mul_nonneg hS0 hh.le)).mp
    nlinarith only [hd, mul_le_mul_of_nonneg_left hjdrop (show 0 ≤ 2*h by positivity)]
  refine ⟨j, hkj, hj, (sq_le_sq₀ (radius_nonneg _) (by positivity)).mp ?_, ?_,
    (cp_euler_slope_step hbot hh hstep hx).trans_lt (EReal.coe_lt_top _),
    (ms_step_slope_toReal_le hbot hh hstep hx).trans ((div_le_iff₀ hh).mpr ha)⟩
  · nlinarith only [hrad hj, sq_nonneg B]
  · linarith only [hend, grid_energy_order hbot hh hS (i := j+1) hj le_rfl]

end CurvatureSign.GraphCone
