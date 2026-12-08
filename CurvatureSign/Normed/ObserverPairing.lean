module

public import CurvatureSign.Normed.AffineDifferential
public import CurvatureSign.Complexes.Observer

/-!
# The independent two-parameter pairing on straight arms

For straight arms the cosine quotient depends only on the ratio of
their times. Every positive ratio bounds the lower limit from above.
The resulting pairing is upper semicontinuous in the observer displacement.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Normed

open Filter Set EVIPaper EVIPaper.Sec2 EVIPaper.Sec5
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The straight arm from x with displacement v at unit time. -/
def straightArm (x v : V) (t : ℝ) : V := x+t • v

theorem straightArm_between (x v : V) : IsGeodesicBetween (straightArm x v) x (x+v) := by
  refine ⟨⟨fun s _ t _ ↦ ?_⟩,by simp [straightArm],by simp [straightArm]⟩
  simp only [straightArm,dist_add_left,zero_smul,one_smul,dist_zero_left]
  rw [dist_eq_norm, ← sub_smul,norm_smul,Real.norm_eq_abs,abs_sub_comm]

/-- Cosine quotient of two displacements at a fixed positive time ratio. -/
noncomputable def rayQuot (v z : V) (r : ℝ) : ℝ :=
  (halfNormSq v+r^2*halfNormSq z-halfNormSq (v-r • z))/r

private theorem theta_ratio (x v z : V) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    Theta (straightArm x v) (straightArm x z) s (s*r) = rayQuot v z r := by
  have diff : s • v-(s*r) • z = s • (v-r • z) := by rw [smul_sub,smul_smul]
  simp only [Theta,straightArm,dist_add_left,zero_smul,dist_zero_left]
  rw [dist_eq_norm,diff]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,rayQuot,halfNormSq]
  field_simp [hs.ne',hr.ne']

/-- Each fixed ratio of sampling times bounds the independent lower limit. -/
theorem straight_upProd_le_ratio (x v z : V) {r : ℝ} (hr : 0 < r) :
    upProd (straightArm x v) (straightArm x z) ≤ rayQuot v z r := by
  by_contra! h
  obtain ⟨δ,hδ,H⟩ := exists_delta_of_lt_upProd (straightArm_between x v).1
    (straightArm_between x z).1 (by simp [straightArm]) h
  let s := min (δ/2) (δ/(2*r))
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hsδ : s < δ := (min_le_left _ _).trans_lt (by linarith only [hδ])
  have hsr : s*r < δ := by
    have H := mul_le_mul_of_nonneg_right (min_le_right (δ/2) (δ/(2*r))) hr.le
    have e : δ/(2*r)*r = δ/2 := by field_simp
    rw [e] at H
    exact H.trans_lt (by linarith only [hδ])
  have bad := H s ⟨hs,hsδ⟩ (s*r) ⟨mul_pos hs hr,hsr⟩
  rw [theta_ratio x v z hs hr] at bad
  exact lt_irrefl _ bad

private theorem exists_rayQuot_lt (x v z : V) {k : ℝ}
    (hk : upProd (straightArm x v) (straightArm x z) < k) :
    ∃ r : ℝ, 0 < r ∧ rayQuot v z r < k := by
  by_contra! hn
  apply hk.not_ge
  apply le_liminf_of_le (isBoundedUnder_Theta_le (straightArm_between x v).1
    (straightArm_between x z).1 (by simp [straightArm])).isCoboundedUnder_ge
  filter_upwards [eventually_dbl_mem] with p hp
  have ht := hp.2.1
  have hs := hp.1.1
  have eq := theta_ratio x v z hs (div_pos ht hs)
  rw [show p.1*(p.2/p.1) = p.2 by field_simp [hs.ne']] at eq
  rw [eq]
  exact hn (p.2/p.1) (div_pos ht hs)

/-- Upper semicontinuity in the observer vector follows from the continuity
of the quotient at each fixed ratio of times. -/
theorem upperSemicontinuous_straight_upProd (x v : V) :
    UpperSemicontinuous (fun z : V ↦ upProd (straightArm x v) (straightArm x z)) := by
  intro z k hk
  obtain ⟨r,hr,hq⟩ := exists_rayQuot_lt x v z hk
  have hc : Continuous (fun z : V ↦ rayQuot v z r) := by unfold rayQuot halfNormSq; fun_prop
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hq] with z' hz'
  exact (straight_upProd_le_ratio x v z' hr).trans_lt hz'

/-- The pairing is independent of the common starting point of the arms. -/
theorem straight_upProd_base (x y v z : V) :
    upProd (straightArm x v) (straightArm x z) = upProd (straightArm y v) (straightArm y z) := by
  unfold upProd
  congr 1
  ext p
  simp only [Theta, straightArm, dist_add_left]

/-- Rescaling one displacement by a positive factor rescales the pairing. -/
theorem straight_upProd_smul (x v z : V) {h : ℝ} (hh : 0 < h) :
    upProd (straightArm x v) (straightArm x (h • z)) =
      h*upProd (straightArm x v) (straightArm x z) := by
  have he : straightArm x (h • z) = fun t ↦ straightArm x z (h*t) := by
    ext t
    simp [straightArm,smul_smul,mul_comm]
  rw [he,upProd_shorten_observer (straightArm_between x v) (straightArm_between x z) hh]

/-- Opposite displacements of the same length have exactly zero turn. -/
theorem straight_opposite_delta_zero (x v : V) :
    DeltaSq (straightArm x (-v)) (straightArm x v) = 0 := by
  have he : -v-(1:ℝ) • v = (-2:ℝ) • v := by simp [two_smul,sub_eq_add_neg]
  have hq : rayQuot (-v) v 1 = -‖v‖^2 := by
    rw [rayQuot,he,halfNormSq_smul]
    simp [halfNormSq]
    ring
  have hp := (straight_upProd_le_ratio x (-v) v zero_lt_one).trans_eq hq
  have len (u : V) : dist (straightArm x u 0) (straightArm x u 1) = ‖u‖ := by
    simp [straightArm]
  apply le_antisymm _ (DeltaSq_nonneg (straightArm_between x (-v)).1
    (straightArm_between x v).1 (by simp [straightArm]))
  rw [DeltaSq,len,len,norm_neg]
  linarith only [hp]

end CurvatureSign.Normed

