module

public import CurvatureSign.Rates.GirthRadialGrid

/-!
# Comparing a minimizing-movement block and an EVI trajectory with the apex

The continuous estimate uses the integrated exponential EVI with the other
endpoint as observer. This gives a direct bound for its energy deficit even
when the block starts at time zero.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows EVIPaper.PhysicalCone

variable {Γ : Type*} [MetricSpace Γ] {φ : PhysicalCone Γ → EReal}
  {u : ℝ → PhysicalCone Γ} {ell δ s : ℝ}

private theorem short_block_weights (hell : 0 ≤ ell) (hδ : 0 < δ) (hsmall : ell*δ ≤ 1/32) :
    δ ≤ expWeight (-ell) δ ∧ expWeight (-ell) δ ≤ 2*δ ∧
      exp (ell*δ) ≤ 2 ∧ exp (ell*δ) ≤ 1 + 2*ell*δ := by
  have he := Real.add_one_le_exp (-(ell*δ))
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at he
  have hexp : exp (ell*δ) ≤ 2 := by
    have H := mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ 1-ell*δ by linarith)
      (Real.exp_pos (ell*δ)).le
    linarith only [he, H]
  have hid := exp_eq_one_sub_mul_expWeight (-ell) δ
  simp only [neg_neg, neg_mul, sub_neg_eq_add] at hid
  have hupper := expWeight_le (-ell) hδ.le
  rw [abs_neg, abs_of_nonneg hell] at hupper
  have hM : expWeight (-ell) δ ≤ 2*δ := by
    linarith only [hupper, mul_le_mul_of_nonneg_left hexp hδ.le]
  refine ⟨?_, hM, hexp, ?_⟩
  · rcases eq_or_lt_of_le hell with hz | hp
    · subst ell
      simp [expWeight]
    · apply le_of_mul_le_mul_left _ hp
      linarith only [Real.add_one_le_exp (ell*δ), hid]
  · linarith only [hid, mul_le_mul_of_nonneg_left hM hell]

private theorem block_exp_evi (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ (-ell) u) (hstart : StartsAt u (u 0)) (hs : 0 ≤ s)
    (hδ : 0 < δ) {z : PhysicalCone Γ} (hz : z ∈ dom φ) :
    dist (u (s+δ)) z ^ 2 / 2 ≤ exp (ell*δ)*dist (u s) z ^ 2 / 2 +
      expWeight (-ell) δ*((φ z).toReal - (φ (u (s+δ))).toReal) := by
  rcases hs.eq_or_lt with hzero | hpos
  · subst s
    simpa only [zero_add, neg_neg, one_div, one_mul, mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv]
      using prelim_eq_expEVI_start hbot hlsc hu hstart hz hδ
  · have H := prelim_eq_expEVI hbot hlsc hu hz hpos (le_add_of_nonneg_right hδ.le)
    simpa only [ExpEVIInequality, add_sub_cancel_left, neg_neg, one_div, one_mul, mul_assoc, mul_comm,
      mul_left_comm, div_eq_mul_inv] using H

/-- A bound on the final energy deficit yields a squared-radius estimate
for an EVI block starting at any nonnegative time. -/
theorem radial_flow_radius_sq (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ (-ell) u) (hstart : StartsAt u (u 0)) (hs : 0 ≤ s)
    (ho : apex ∈ dom φ) (hell : 0 ≤ ell) (hδ : 0 < δ) (hsmall : ell*δ ≤ 1/32)
    {g : ℝ} (hg : 0 ≤ g) (hend : (φ apex).toReal - (φ (u (s+δ))).toReal ≤ g) :
    radius (u (s+δ))^2 ≤ 2*radius (u s)^2 + 4*δ*g := by
  obtain ⟨_, hM, he, _⟩ := short_block_weights hell hδ hsmall
  have H := block_exp_evi hbot hlsc hu hstart hs hδ ho
  simp only [dist_apex_right] at H
  linarith only [H, mul_le_mul_of_nonneg_right he (sq_nonneg (radius (u s))),
    mul_le_mul_of_nonneg_left hend (expWeight_nonneg (-ell) hδ.le),
    mul_le_mul_of_nonneg_right hM hg]

private theorem dist_le_radii (p z : PhysicalCone Γ) : dist p z ≤ radius p + radius z := by
  simpa only [dist_apex_left, dist_apex_right] using dist_triangle p apex z

/-- A high-energy continuous endpoint controls the deficit at every finite
observer by testing the exponential EVI against that observer. -/
theorem radial_flow_reference (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ (-ell) u) (hstart : StartsAt u (u 0)) (hs : 0 ≤ s)
    (ho : apex ∈ dom φ) (hell : 0 ≤ ell) (hδ : 0 < δ) (hsmall : ell*δ ≤ 1/32)
    {r₀ ε B : ℝ} (hr₀ : radius (u s) ≤ r₀) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hsq : B^2 = r₀^2 + 2*δ*ε) (hend : (φ apex).toReal - (φ (u (s+δ))).toReal ≤ ε) :
    radius (u (s+δ)) ≤ 2*B ∧ ∀ z ∈ dom φ,
      δ*((φ apex).toReal - (φ z).toReal) ≤
        δ*ε + 4*B*(2*B + radius z) + (ell*δ)*(2*B + radius z)^2 := by
  have hδε := mul_nonneg hδ.le hε
  have hrB : r₀ ≤ B := (sq_le_sq₀ ((radius_nonneg _).trans hr₀) hB).mp
    (by linarith only [hsq, hδε])
  have hr2 := radial_flow_radius_sq hbot hlsc hu hstart hs ho hell hδ hsmall hε hend
  have hr : radius (u (s+δ)) ≤ 2*B := by
    apply (sq_le_sq₀ (radius_nonneg _) (by positivity)).mp
    nlinarith only [hr2, (sq_le_sq₀ (radius_nonneg _) ((radius_nonneg _).trans hr₀)).mpr hr₀,
      hsq, sq_nonneg B]
  refine ⟨hr, ?_⟩
  intro z hz
  let P := dist (u s) z
  let Q := dist (u (s+δ)) z
  let R := radius z
  have hR : 0 ≤ R := radius_nonneg z
  have hP : P ≤ B+R := (dist_le_radii _ _).trans (add_le_add (hr₀.trans hrB) (le_refl _))
  have hQ : Q ≤ 2*B+R := (dist_le_radii _ _).trans (add_le_add hr (le_refl _))
  have hdiff : P-Q ≤ 3*B := by
    linarith only [dist_triangle (u s) (u (s+δ)) z, dist_le_radii (u s) (u (s+δ)),
      hr₀, hrB, hr]
  have hsum : P+Q ≤ 3*B+2*R := by linarith
  have hsum0 : 0 ≤ P+Q := add_nonneg dist_nonneg dist_nonneg
  have hdiff2 : P^2-Q^2 ≤ 3*B*(3*B+2*R) := by
    nlinarith only [mul_le_mul_of_nonneg_right hdiff hsum0,
      mul_le_mul_of_nonneg_left hsum (show 0 ≤ 3*B by positivity)]
  have hη := mul_nonneg hell hδ.le
  have hP2 : P^2 ≤ (2*B+R)^2 := (sq_le_sq₀ dist_nonneg (by positivity)).mpr
    (by linarith only [hP, hB])
  obtain ⟨hlo, _, _, hfactor⟩ := short_block_weights hell hδ hsmall
  have he := block_exp_evi hbot hlsc hu hstart hs hδ hz
  change Q^2/2 ≤ exp (ell*δ)*P^2/2 + _ at he
  change δ*((φ apex).toReal - (φ z).toReal) ≤ δ*ε + 4*B*(2*B+R) + (ell*δ)*(2*B+R)^2
  rcases le_total 0 ((φ apex).toReal - (φ z).toReal - ε) with hpos | hneg
  · have H := mul_le_mul_of_nonneg_right hlo hpos
    have hgap := mul_le_mul_of_nonneg_left hend (expWeight_nonneg (-ell) hδ.le)
    have hBR := mul_nonneg hB (radius_nonneg z)
    nlinarith only [H, hgap, he, hdiff2, mul_le_mul_of_nonneg_right hfactor (sq_nonneg P),
      mul_le_mul_of_nonneg_left hP2 hη, hBR, sq_nonneg B]
  · have hBR : 0 ≤ B*(2*B+R) := mul_nonneg hB (by positivity)
    linarith only [mul_nonpos_of_nonneg_of_nonpos hδ.le hneg, hBR,
      mul_nonneg hη (sq_nonneg (2*B+R))]

/-- The selected discrete reference controls the energy deficit at any
finite observer by the slope form of weak convexity. -/
private theorem reference_point_comparison {v z : PhysicalCone Γ} {ε B : ℝ}
    (hbot : NeverBot φ) (hφ : MSConvex φ (-ell)) (hell : 0 ≤ ell) (hδ : 0 < δ)
    (hB : 0 ≤ B) (hv : v ∈ dom φ) (hz : z ∈ dom φ) (hr : radius v ≤ 2*B)
    (he : (φ apex).toReal - (φ v).toReal ≤ ε) (hf : metricSlope φ v < ⊤)
    (hsl : (metricSlope φ v).toReal ≤ 4*B/δ) :
    δ*((φ apex).toReal - (φ z).toReal) ≤
      δ*ε + 4*B*(2*B + radius z) + (ell*δ)*(2*B + radius z)^2 := by
  obtain ⟨γ, hγ, hadm⟩ := hφ v hv z hz
  have H := ms_slope_inequality_endpoint hbot (neg_nonpos.mpr hell) hv hf hz hγ hadm
  have hd := (dist_le_radii v z).trans (add_le_add hr (le_refl _))
  have hR := radius_nonneg z
  have hd2 := (sq_le_sq₀ dist_nonneg (by positivity)).mpr hd
  have hs := (le_div_iff₀ hδ).mp hsl
  have hlin := mul_le_mul_of_nonneg_right hs (dist_nonneg (x := v) (y := z))
  have hη := mul_nonneg hell hδ.le
  nlinarith only [mul_le_mul_of_nonneg_left H hδ.le, mul_le_mul_of_nonneg_left he hδ.le, hlin,
    mul_le_mul_of_nonneg_left hd (show 0 ≤ 4*B by positivity),
    mul_le_mul_of_nonneg_left hd2 hη, mul_nonneg hη (sq_nonneg (2*B + radius z))]

private theorem other_radius_le {r₀ ε B R G : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hell : 0 ≤ ell) (hδ : 0 < δ) (hsmall : ell*δ ≤ 1/32) (hsq : B^2 = r₀^2 + 2*δ*ε)
    (hr : R^2 ≤ 2*r₀^2 + 4*δ*(max 0 G))
    (hgap : δ*G ≤ δ*ε + 4*B*(2*B+R) + (ell*δ)*(2*B+R)^2) : R ≤ 22*B := by
  have H : δ*(max 0 G) ≤ δ*ε + 4*B*(2*B+R) + (ell*δ)*(2*B+R)^2 := by
    rcases le_total 0 G with hp | hn
    · rwa [max_eq_right hp]
    · rw [max_eq_left hn, mul_zero]; positivity
  apply (sq_le_sq₀ hR (by positivity)).mp
  nlinarith only [hr, H, hsq, mul_le_mul_of_nonneg_right hsmall (sq_nonneg (2*B+R)),
    sq_nonneg (R-(33/2)*B), sq_nonneg B]

/-- Lemma `l:radial`. On a block of at
least two exact steps, if either final energy is within ε of the apex
energy from below, the sum of the final radii is at most 24 B. -/
theorem radial_block {lam h : ℝ} {m : ℕ} {U : ℕ → PhysicalCone Γ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hφ : MSConvex φ lam)
    (hu : IsEVISolution φ lam u) (hstart : StartsAt u (u 0)) (hs : 0 ≤ s)
    (ho : apex ∈ dom φ) (hell : 0 ≤ ell) (hmod : -ell ≤ lam)
    (hh : 0 < h) (hS : IsMMSchemeUpTo φ h m U) (hm : 2 ≤ m)
    {r₀ ε B : ℝ} (hδ : δ = (m : ℝ)*h) (hsmall : ell*δ ≤ 1/32)
    (hx₀ : radius (U 0) ≤ r₀) (hu₀ : radius (u s) ≤ r₀) (hε : 0 ≤ ε)
    (hB : 0 ≤ B) (hsq : B^2 = r₀^2 + 2*δ*ε)
    (hend : (φ apex).toReal - ε ≤ max (φ (U m)).toReal (φ (u (s+δ))).toReal) :
    radius (U m) + radius (u (s+δ)) ≤ 24*B := by
  have hδpos : 0 < δ := by rw [hδ]; exact mul_pos (Nat.cast_pos.mpr (by omega)) hh
  have hcv := msConvex_mono hφ hmod
  have hflow := hu.mono_lam hmod
  have hxSq := (sq_le_sq₀ (radius_nonneg _) ((radius_nonneg _).trans hx₀)).mpr hx₀
  have huSq := (sq_le_sq₀ (radius_nonneg _) ((radius_nonneg _).trans hu₀)).mpr hu₀
  have grid_bound {g : ℝ} (hg : 0 ≤ g) (he : (φ apex).toReal - (φ (U m)).toReal ≤ g) :
      radius (U m)^2 ≤ 2*r₀^2 + 4*δ*g := by
    have H := radial_grid_radius_sq hbot hcv hell hh ho hS (by rw [← hδ]; linarith)
      hg he (i := m) le_rfl
    rw [← hδ] at H
    linarith only [H, hxSq]
  have flow_bound {g : ℝ} (hg : 0 ≤ g) (he : (φ apex).toReal - (φ (u (s+δ))).toReal ≤ g) :
      radius (u (s+δ))^2 ≤ 2*r₀^2 + 4*δ*g := by
    linarith only [radial_flow_radius_sq hbot hlsc hflow hstart hs ho hell hδpos hsmall hg he, huSq]
  rcases le_max_iff.mp hend with hx | hf
  · have hedge : (φ apex).toReal - (φ (U m)).toReal ≤ ε := by linarith
    have href : radius (U m) ≤ 2*B := by
      apply (sq_le_sq₀ (radius_nonneg _) (by positivity)).mp
      nlinarith only [grid_bound hε hedge, hsq, sq_nonneg B]
    obtain ⟨j, _, hj, hr, he, hfin, hslope⟩ :=
      radial_grid_reference hbot hcv hell hh ho hS hm hδ hsmall hx₀ hε hB hsq hedge
    have hgap := reference_point_comparison hbot hcv hell hδpos hB (hS.mem_dom hh (j+1) hj)
      (hu.mem_dom (s+δ) (by linarith)) hr he hfin hslope
    have hother := other_radius_le hB (radius_nonneg _) hε hell hδpos hsmall hsq
      (flow_bound (le_max_left 0 _) (le_max_right 0 _)) hgap
    linarith only [href, hother]
  · obtain ⟨href, htest⟩ := radial_flow_reference hbot hlsc hflow hstart hs ho hell hδpos
      hsmall hu₀ hε hB hsq (by linarith)
    have hother := other_radius_le hB (radius_nonneg _) hε hell hδpos hsmall hsq
      (grid_bound (le_max_left 0 _) (le_max_right 0 _)) (htest (U m) (hS.mem_dom hh m le_rfl))
    linarith only [href, hother]

/-- The synchronized grid form of Lemma `l:radial` for a block starting at the
actual node i of a longer finite minimizing-movement scheme. -/
theorem radial_block_at_nodes {lam h : ℝ} {i m N : ℕ} {U : ℕ → PhysicalCone Γ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hφ : MSConvex φ lam)
    (hu : IsEVISolution φ lam u) (hstart : StartsAt u (u 0)) (ho : apex ∈ dom φ)
    (hell : 0 ≤ ell) (hmod : -ell ≤ lam) (hh : 0 < h) (hS : IsMMSchemeUpTo φ h N U)
    (hi : i+m ≤ N) (hm : 2 ≤ m) {r₀ ε B : ℝ}
    (hδ : δ = (m : ℝ)*h) (hsmall : ell*δ ≤ 1/32)
    (hx₀ : radius (U i) ≤ r₀) (hu₀ : radius (u ((i : ℝ)*h)) ≤ r₀) (hε : 0 ≤ ε)
    (hB : 0 ≤ B) (hsq : B^2 = r₀^2 + 2*δ*ε)
    (hend : (φ apex).toReal - ε ≤ max (φ (U (i+m))).toReal (φ (u ((i+m : ℕ)*h))).toReal) :
    radius (U (i+m)) + radius (u ((i+m : ℕ)*h)) ≤ 24*B := by
  have H : IsMMSchemeUpTo φ h m (fun j ↦ U (i+j)) := by
    refine ⟨by simpa using hS.mem_dom hh i (by omega), fun j hj ↦ ?_⟩
    exact hS.step (i+j) (by omega)
  have heq : ((i+m : ℕ) : ℝ)*h = (i : ℝ)*h+δ := by rw [hδ, Nat.cast_add, add_mul]
  rw [heq] at hend ⊢
  exact radial_block hbot hlsc hφ hu hstart (by positivity) ho hell hmod hh H hm
    hδ hsmall (by simpa using hx₀) hu₀ hε hB hsq hend

end CurvatureSign.GraphCone
