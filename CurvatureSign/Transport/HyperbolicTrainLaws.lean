module

public import CurvatureSign.Transport.TrainLabelLaws
public import CurvatureSign.Transport.HyperbolicRightTriangle
public import CurvatureSign.Transport.QuadraticLowerBound

/-!
# Moving hyperbolic laws and their Dirac neighborhoods

All sites are carried by the same upper half-plane isometry. The stationary site can
therefore be placed at any prescribed Dirac center. The train and the two-site observer
have the second-moment bounds used in the ordinary-chord example.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Real MeasureTheory GradientFlows
open scoped UpperHalfPlane MatrixGroups BigOperators

/-- Arclength coordinate of the i-th moving particle. -/
def trainCoord {n : ℕ} (t : ℝ) (i : Fin (n+1)) : ℝ := t-2*i.val

theorem trainCoord_bound {n : ℕ} {t : ℝ} (ht : t ∈ Icc 0 (2*(n:ℝ))) (i : Fin (n+1)) :
    |trainCoord t i| ≤ 2*n := by
  have hi : (i.val:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  unfold trainCoord
  exact abs_le.mpr ⟨by linarith only [hi,ht.1], by linarith [ht.2, Nat.cast_nonneg (α := ℝ) i.val]⟩

/-- Every time on the moving interval has some particle within distance one of the foot. -/
theorem exists_near_trainCoord {n : ℕ} {t : ℝ} (ht : t ∈ Icc 0 (2*(n:ℝ))) :
    ∃ i : Fin (n+1), |trainCoord t i| ≤ 1 := by
  let k := ⌊(t+1)/2⌋₊
  have lo : (k : ℝ) ≤ (t+1)/2 := Nat.floor_le (by linarith [ht.1])
  have hi : (t+1)/2 < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have small : (k : ℝ) < (n : ℝ)+1 := by linarith only [lo,ht.2]
  refine ⟨⟨k,by exact_mod_cast small⟩,?_⟩
  change |t-2*(k:ℝ)| ≤ 1
  exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩

/-- The stationary site on the opposite side of the foot from the far observer site. -/
noncomputable def trainAnchor (e : ℍ ≃ᵢ ℍ) (Z : ℝ) : ℍ := e (semicirclePoint (-Z))

/-- The train can be placed with its stationary site at any point in the actual upper half-plane. -/
theorem exists_trainAnchor (z : ℍ) (Z : ℝ) : ∃ e : ℍ ≃ᵢ ℍ, trainAnchor e Z = z := by
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq SL(2,ℝ) (semicirclePoint (-Z)) z
  exact ⟨IsometryEquiv.constSMul g,hg⟩

/-- The stationary and mobile sites at time t. -/
noncomputable def trainSite {n : ℕ} (e : ℍ ≃ᵢ ℍ) (Z t : ℝ) : TrainLabel n → ℍ :=
  Sum.elim (fun _ ↦ trainAnchor e Z) (fun i ↦ e (verticalPoint 0 (trainCoord t i)))

theorem trainSite_anchor_dist {n : ℕ} (e : ℍ ≃ᵢ ℍ) (Z t : ℝ) (i : Fin (n+1)) :
    dist (trainAnchor e Z) (trainSite e Z t (.inr i)) = transverseDist Z (trainCoord t i) := by
  change dist (e (semicirclePoint (-Z))) (e (verticalPoint 0 (trainCoord t i))) = _
  rw [e.dist_eq]
  change transverseDist (-Z) (trainCoord t i) = _
  rw [← transverseDist_abs (-Z),abs_neg,transverseDist_abs]

theorem trainSite_mobile_dist {n : ℕ} (e : ℍ ≃ᵢ ℍ) (Z s t : ℝ) (i j : Fin (n+1)) :
    dist (trainSite e Z s (.inr i)) (trainSite e Z t (.inr j)) =
      |trainCoord s i-trainCoord t j| := by
  change dist (e (verticalPoint 0 _)) (e (verticalPoint 0 _)) = _
  rw [e.dist_eq,(verticalPoint_isometry 0).dist_eq, Real.dist_eq]

theorem trainAnchor_far_dist (e : ℍ ≃ᵢ ℍ) {Z E : ℝ} (hz : 0 ≤ Z) (he : 0 ≤ E) :
    dist (trainAnchor e Z) (e (semicirclePoint E)) = Z+E := by
  rw [trainAnchor,e.dist_eq,semicirclePoint_isometry.dist_eq,Real.dist_eq,
    abs_of_nonpos (by linarith only [hz,he] : -Z-E ≤ 0)]
  ring

theorem trainSite_injective {n : ℕ} (e : ℍ ≃ᵢ ℍ) {Z : ℝ} (hZ : 0 < Z) (t : ℝ) :
    Function.Injective (trainSite (n := n) e Z t) := by
  have sep (i : Fin (n+1)) : trainAnchor e Z ≠ trainSite e Z t (.inr i) := by
    apply dist_pos.mp
    rw [trainSite_anchor_dist]
    exact hZ.trans_le ((le_abs_self Z).trans (transverseDist_bounds _ _).1)
  rintro (a|i) (b|j) h
  · rfl
  · exact (sep j h).elim
  · exact (sep i h.symm).elim
  · have eq := congrArg (dist (trainSite e Z t (.inr i))) h
    rw [dist_self,trainSite_mobile_dist] at eq
    have h' := sub_eq_zero.mp (abs_eq_zero.mp eq.symm)
    apply congrArg Sum.inr
    apply Fin.ext
    have : (i.val : ℝ) = j.val := by dsimp [trainCoord] at h'; linarith
    exact_mod_cast this

/-- Actual quadratic Wasserstein law of the moving train. -/
noncomputable def trainLaw (n : ℕ) {q : ℝ} (hq : q^2 ≤ 1) (e : ℍ ≃ᵢ ℍ) (Z t : ℝ) :
    Wasserstein ℍ 2 := labelLaw (trainWeights n q hq) (trainSite e Z t)

/-- The observer is independent of time. Its far atom has the mass of one mobile particle. -/
noncomputable def trainObserver (n : ℕ) {q : ℝ} (hq : q^2 ≤ 1) (e : ℍ ≃ᵢ ℍ) (Z E : ℝ) :
    Wasserstein ℍ 2 :=
  labelLaw (trainWeights n q hq) (trainAssignment (trainAnchor e Z) (e (semicirclePoint E)) 0)

private theorem label_dirac_cost {n : ℕ} {q : ℝ} (hq : q^2 ≤ 1) (x : TrainLabel n → ℍ) (z : ℍ) :
    dist (labelLaw (trainWeights n q hq) x) (Wasserstein.dirac 2 z)^2 =
      (1-q^2)*dist (x (.inl ())) z^2 + trainWeight n q * ∑ i : Fin (n+1), dist (x (.inr i)) z^2 := by
  rw [← integral_radius_eq_dist_dirac_sq]
  change ∫ y, dist y z^2 ∂((trainWeights n q hq : Measure (TrainLabel n)).map x) = _
  rw [integral_map (measurable_of_finite x).aemeasurable
    (show AEStronglyMeasurable (fun y ↦ dist y z^2) _ from (by fun_prop : Measurable _).aestronglyMeasurable)]
  exact integral_trainWeights _ _ _ _

theorem trainLaw_dirac_bound {n : ℕ} {q Z t : ℝ} (hq : q^2 ≤ 1) (hq₀ : 0 ≤ q)
    (e : ℍ ≃ᵢ ℍ) (hZ : 0 ≤ Z) (ht : t ∈ Icc 0 (2*(n:ℝ))) :
    dist (trainLaw n hq e Z t) (Wasserstein.dirac 2 (trainAnchor e Z)) ≤ q*(Z+2*n) := by
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [trainLaw,label_dirac_cost]
  have bound (i : Fin (n+1)) : dist (trainSite e Z t (.inr i)) (trainAnchor e Z)^2 ≤ (Z+2*n)^2 := by
    apply pow_le_pow_left₀ dist_nonneg _ 2
    rw [dist_comm,trainSite_anchor_dist]
    exact (transverseDist_bounds _ _).2.trans (add_le_add (abs_of_nonneg hZ).le
      (trainCoord_bound ht i))
  have mpos : 0 ≤ trainWeight n q := by unfold trainWeight; positivity
  have H := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ bound i)) mpos
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one] at H
  change (1-q^2)*dist (trainAnchor e Z) (trainAnchor e Z)^2 + _ ≤ _
  rw [dist_self]
  nlinarith only [H, congrArg (fun z : ℝ ↦ z*(Z+2*n)^2) (trainWeight_total n q)]

/-- Every positive integer moment of the two-site observer about the stationary
site is exactly its far mass times the corresponding power of the site distance. -/
theorem trainObserver_moment {n : ℕ} {q Z E : ℝ} (hq : q^2 ≤ 1) (e : ℍ ≃ᵢ ℍ)
    (hZ : 0 ≤ Z) (hE : 0 ≤ E) {p : ℕ} (hp : 0 < p) :
    ∫ y, dist y (trainAnchor e Z)^p ∂(trainObserver n hq e Z E).toProbabilityMeasure.toMeasure =
      trainWeight n q * (Z+E)^p := by
  let x := trainAssignment (n := n) (trainAnchor e Z) (e (semicirclePoint E)) 0
  change ∫ y, dist y (trainAnchor e Z)^p ∂((trainWeights n q hq : Measure (TrainLabel n)).map x) = _
  rw [integral_map (measurable_of_finite x).aemeasurable
    (show AEStronglyMeasurable (fun y ↦ dist y (trainAnchor e Z)^p) _ from
      (by fun_prop : Measurable _).aestronglyMeasurable),integral_trainWeights]
  have H (i : Fin (n+1)) : dist (x (.inr i)) (trainAnchor e Z)^p =
      if i = 0 then (Z+E)^p else 0 := by
    by_cases h : i = 0
    · simp [x,trainAssignment,h,dist_comm (e (semicirclePoint E)),trainAnchor_far_dist e hZ hE]
    · simp [x,trainAssignment,h,zero_pow hp.ne']
  simp only [H]
  simp [x,trainAssignment,zero_pow hp.ne']

theorem trainObserver_dirac_sq {n : ℕ} {q Z E : ℝ} (hq : q^2 ≤ 1) (e : ℍ ≃ᵢ ℍ)
    (hZ : 0 ≤ Z) (hE : 0 ≤ E) :
    dist (trainObserver n hq e Z E) (Wasserstein.dirac 2 (trainAnchor e Z))^2 =
      trainWeight n q * (Z+E)^2 := by
  rw [← integral_radius_eq_dist_dirac_sq]
  exact trainObserver_moment hq e hZ hE (by decide)

end CurvatureSign.Transport
