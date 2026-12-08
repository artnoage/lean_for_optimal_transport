module

public import CurvatureSign.Transport.HyperbolicTrainLaws

/-!
# Third moments of the two-site observers

At the scales used for the obstruction there are k² moving sites. Their
individual mass is δ²/(48² k⁶) and the far site is at distance
k²(10+24k) from the prescribed center. This gives divergent third moments
in a fixed quadratic Wasserstein ball.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Filter MeasureTheory GradientFlows
open scoped UpperHalfPlane

/-- At every scale the sum of the mobile weights is at most one. -/
theorem scaledTrainObserver_mass_bound {δ : ℝ} (hδ : δ ∈ Ioc 0 1) (j : ℕ) :
    (δ/(48*((j:ℝ)+1)^2))^2 ≤ 1 := by
  have large : 1 ≤ 48*((j:ℝ)+1)^2 := by
    nlinarith only [sq_nonneg (j:ℝ),Nat.cast_nonneg (α := ℝ) j]
  have hq : 0 ≤ δ/(48*((j:ℝ)+1)^2) := div_nonneg hδ.1.le (by positivity)
  have bound : δ/(48*((j:ℝ)+1)^2) ≤ 1 := (div_le_one (by positivity)).mpr (hδ.2.trans large)
  simpa using pow_le_pow_left₀ hq bound 2

/-- The observer from the obstruction with k=j+1, the specified Dirac center,
and the fixed positive parameter δ≤1. -/
noncomputable def scaledTrainObserver (z : ℍ) {δ : ℝ} (hδ : δ ∈ Ioc 0 1) (j : ℕ) :
    Wasserstein ℍ 2 :=
  let k := (j:ℝ)+1
  let Z := 10*k^2
  trainObserver (j*(j+2)) (scaledTrainObserver_mass_bound hδ j) (exists_trainAnchor z Z).choose Z (24*k^3)

/-- Every observer lies in the open δ-ball, and its third moment has the displayed cubic value. -/
theorem scaledTrainObserver_moments (z : ℍ) {δ : ℝ} (hδ : δ ∈ Ioc 0 1) (j : ℕ) :
    scaledTrainObserver z hδ j ∈ Metric.ball (Wasserstein.dirac 2 z) δ ∧
    ∫ y, dist y z^3 ∂(scaledTrainObserver z hδ j).toProbabilityMeasure.toMeasure =
      δ^2/48^2*(10+24*((j:ℝ)+1))^3 := by
  let k := (j:ℝ)+1
  let e := (exists_trainAnchor z (10*k^2)).choose
  have center : trainAnchor e (10*k^2) = z := (exists_trainAnchor z (10*k^2)).choose_spec
  have hk : 1 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have kp : 0 < k := by linarith only [hk]
  have count : (↑(j*(j+2)):ℝ)+1 = k^2 := by push_cast; dsimp [k]; ring
  have m : trainWeight (j*(j+2)) (δ/(48*k^2)) = δ^2/(48^2*k^6) := by
    rw [trainWeight,count]
    field_simp
  have qbound : (δ/(48*k^2))^2 ≤ 1 := scaledTrainObserver_mass_bound hδ j
  change trainObserver (j*(j+2)) qbound e (10*k^2) (24*k^3) ∈ Metric.ball (Wasserstein.dirac 2 z) δ ∧
    ∫ y, dist y z^3 ∂(trainObserver (j*(j+2)) qbound e (10*k^2) (24*k^3)).toProbabilityMeasure.toMeasure = _
  constructor
  · rw [Metric.mem_ball,← center]
    apply (sq_lt_sq₀ dist_nonneg hδ.1.le).mp
    rw [trainObserver_dirac_sq qbound e (by positivity) (by positivity),m]
    have small : 10*k^2+24*k^3 < 48*k^3 := by
      nlinarith only [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hk),sq_pos_of_pos kp]
    have power := (sq_lt_sq₀ (by positivity) (by positivity)).mpr small
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_left power (sq_pos_of_pos hδ.1)]
  · rw [← center,trainObserver_moment qbound e (by positivity) (by positivity) (by decide),m]
    change δ^2/(48^2*k^6)*(10*k^2+24*k^3)^3 = δ^2/48^2*(10+24*k)^3
    field_simp

/-- The third moments of these actual observer laws about their common Dirac center tend to infinity. -/
theorem scaledTrainObserver_thirdMoment_tendsto (z : ℍ) {δ : ℝ} (hδ : δ ∈ Ioc 0 1) :
    Tendsto (fun j : ℕ ↦ ∫ y, dist y z^3 ∂(scaledTrainObserver z hδ j).toProbabilityMeasure.toMeasure)
      atTop atTop := by
  have hd : 0 < δ := hδ.1
  have linear : Tendsto (fun j : ℕ ↦ 10+24*((j:ℝ)+1)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num : (0:ℝ) < 24))
  have cubic := (tendsto_pow_atTop (α := ℝ) (by decide : (3:ℕ) ≠ 0)).comp linear
  exact (cubic.const_mul_atTop (by positivity : 0 < δ^2/48^2)).congr
    (fun j ↦ (scaledTrainObserver_moments z hδ j).2.symm)

end CurvatureSign.Transport
