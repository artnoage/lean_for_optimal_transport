module

public import CurvatureSign.Transport.FiniteLabelDuality
public import CurvatureSign.Transport.HyperbolicTrainLaws
public import CurvatureSign.Transport.HyperbolicTrainProfile

/-!
# Exact distance from the hyperbolic train to its observer

The extra price of the far site is the least extra cost among all mobile
labels. A label within one unit of the foot attains this price, including at a
switch where two labels attain it. The resulting coupling is optimal among all
Borel couplings of the actual laws.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Real MeasureTheory GradientFlows
open scoped UpperHalfPlane BigOperators

private theorem trainSite_far_sq {n : ℕ} (e : ℍ ≃ᵢ ℍ) (Z E t : ℝ) (i : Fin (n+1)) :
    dist (trainSite e Z t (.inr i)) (e (semicirclePoint E))^2 = 2*transverseCost E (trainCoord t i) := by
  change dist (e (verticalPoint 0 _)) (e (semicirclePoint E))^2 = _
  rw [e.dist_eq, dist_comm]
  unfold transverseCost transverseDist
  ring

/-- At every time the observer's true half squared Wasserstein distance equals the
weighted baseline plus the least extra cost of assigning one particle to the far site. -/
theorem trainLaw_observer_cost {n : ℕ} {q Z E t : ℝ} (hq : q^2 ≤ 1) (e : ℍ ≃ᵢ ℍ)
    (hZ : 1 ≤ Z) (hZE : Z ≤ E) (ht : t ∈ Icc 0 (2*(n:ℝ))) :
    dist (trainLaw n hq e Z t) (trainObserver n hq e Z E)^2/2 =
      trainProfile n Z E (trainWeight n q) t := by
  obtain ⟨k,near⟩ := exists_near_trainCoord ht
  let z := trainAnchor e Z
  let far := e (semicirclePoint E)
  let x := trainSite (n := n) e Z t
  let y := trainAssignment z far k
  let g := switchCost Z E (trainCoord t k)
  let a := fun i ↦ dist (x i) z^2
  let b := trainAssignment (0:ℝ) (2*g) k
  have min_eq : trainMin n Z E t = g := trainMin_eq k (by linarith only [hZ]) hZE near
  have lower (i : Fin (n+1)) : g ≤ switchCost Z E (trainCoord t i) := by
    rw [← min_eq]
    exact Finset.inf'_le _ (Finset.mem_univ i)
  have anchor_sq (i : Fin (n+1)) : a (.inr i) = 2*transverseCost Z (trainCoord t i) := by
    change dist (trainSite e Z t (.inr i)) (trainAnchor e Z)^2 = _
    rw [dist_comm,trainSite_anchor_dist]
    unfold transverseCost
    ring
  have extra (i : Fin (n+1)) : dist (x (.inr i)) far^2 =
      a (.inr i) + 2*switchCost Z E (trainCoord t i) := by
    rw [anchor_sq,trainSite_far_sq,switchCost]
    ring
  have fixed_le : 2*g ≤ dist z far^2 := by
    have e_nonneg : 0 ≤ E := by linarith only [hZ,hZE]
    have hi := (transverseDist_bounds E (trainCoord t k)).2
    rw [abs_of_nonneg e_nonneg] at hi
    have bound := pow_le_pow_left₀ (transverseDist_nonneg E (trainCoord t k))
      (show transverseDist E (trainCoord t k) ≤ Z+E by linarith only [hi,near,hZ]) 2
    rw [trainAnchor_far_dist e (by linarith only [hZ]) e_nonneg]
    dsimp [g,switchCost,transverseCost]
    linarith only [bound,sq_nonneg (transverseDist Z (trainCoord t k))]
  have to_far (i : TrainLabel n) : a i+2*g ≤ dist (x i) far^2 := by
    cases i with
    | inl u => simpa [a,x,trainSite,z] using fixed_le
    | inr i => rw [extra]; linarith only [lower i]
  have feasible (i j : TrainLabel n) : a i + b j ≤ dist (x i) (y j)^2 := by
    cases j with
    | inl u => simp [a,b,y,trainAssignment]
    | inr j =>
      by_cases h : j = k
      · simpa [b,y,trainAssignment,h] using to_far i
      · simp [a,b,y,trainAssignment,h]
  have tight (i : TrainLabel n) : a i + b i = dist (x i) (y i)^2 := by
    cases i with
    | inl u => simp [a,b,y,trainAssignment]
    | inr i =>
      by_cases h : i = k
      · subst i
        simpa [b,y,trainAssignment,g] using (extra k).symm
      · simp [a,b,y,trainAssignment,h]
  have opt := (labelPlan_optimal_of_prices (trainWeights n q hq) x y a b feasible tight).1
  have cost := (optimal_iff_coupling_cost_eq opt.1).mp opt
  rw [labelPlan_real_cost,labelCost,integral_trainWeights] at cost
  have observer : labelLaw (trainWeights n q hq) y = trainObserver n hq e Z E :=
    trainAssignment_law hq z far k 0
  change _ = dist (trainLaw n hq e Z t) (labelLaw (trainWeights n q hq) y)^2 at cost
  rw [observer] at cost
  rw [← cost]
  have mobile (i : Fin (n+1)) : dist (x (.inr i)) (y (.inr i))^2 =
      2*transverseCost Z (trainCoord t i) + (if i = k then 2*g else 0) := by
    rw [← tight,anchor_sq]
    rfl
  change ((1-q^2)*dist z z^2 + _)/2 = _
  simp only [dist_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,mobile,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [trainProfile,min_eq]
  unfold trainBaseline trainCoord
  ring

end CurvatureSign.Transport
