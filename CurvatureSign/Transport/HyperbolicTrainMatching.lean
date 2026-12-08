module

public import CurvatureSign.Transport.FiniteLabelDuality
public import CurvatureSign.Transport.HyperbolicTrainLaws
public import CurvatureSign.Transport.HyperbolicCAT0
public import CurvatureSign.Transport.GeodesicRigidity

/-!
# Unique ordinary Wasserstein chords for the moving train

Translation on the mobile labels attains equality in a finite quadratic dual
certificate. Every move between the anchor and a mobile site has strictly positive
slack. This determines the only optimal coupling on every subinterval.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Real MeasureTheory GradientFlows EVIPaper.Sec2
open scoped UpperHalfPlane BigOperators

private theorem abs_time_sub {n : ℕ} {s t : ℝ} (hs : s ∈ Icc 0 (2*(n:ℝ)))
    (ht : t ∈ Icc 0 (2*(n:ℝ))) : |t-s| ≤ 2*n :=
  abs_le.mpr ⟨by linarith only [hs.2,ht.1], by linarith only [ht.2,hs.1]⟩

private theorem price_lt_axis_sq {n : ℕ} {Z d u : ℝ} (hZ : Z = 10*((n:ℝ)+1))
    (hd : |d| ≤ 2*n) (hu : |u| ≤ 2*n) : 2*|d*u| < Z^2 := by
  rw [abs_mul,hZ]
  have H := mul_le_mul hd hu (abs_nonneg u) (by positivity)
  nlinarith only [H, sq_nonneg (n:ℝ), Nat.cast_nonneg (α := ℝ) n]

private theorem trainSite_same_sq {n : ℕ} (e : ℍ ≃ᵢ ℍ) (Z s t : ℝ) (i : Fin (n+1)) :
    dist (trainSite e Z s (.inr i)) (trainSite e Z t (.inr i))^2 = (t-s)^2 := by
  rw [trainSite_mobile_dist,sq_abs]
  unfold trainCoord
  ring

/-- On any pair of train times the same-label plan is the unique optimal coupling,
even among arbitrary Borel plans that can split each atom. -/
theorem trainLabel_matching {n : ℕ} {q Z s t : ℝ} (hq : q^2 ≤ 1) (e : ℍ ≃ᵢ ℍ)
    (hZ : Z = 10*((n:ℝ)+1)) (hs : s ∈ Icc 0 (2*(n:ℝ))) (ht : t ∈ Icc 0 (2*(n:ℝ))) :
    let m := trainWeights n q hq
    let x := trainSite (n := n) e Z s
    let y := trainSite (n := n) e Z t
    let opts := optimalPlans (distPowCost 2) (trainLaw n hq e Z s).toProbabilityMeasure
      (trainLaw n hq e Z t).toProbabilityMeasure
    labelPlan m x y ∈ opts ∧ ∀ plan ∈ opts, plan = labelPlan m x y := by
  let d := t-s
  let a : TrainLabel n → ℝ := Sum.elim (fun _ ↦ 0) (fun i ↦ -2*d*trainCoord s i)
  let b : TrainLabel n → ℝ := Sum.elim (fun _ ↦ 0) (fun j ↦ 2*d*trainCoord t j-d^2)
  have hz : 0 < Z := by rw [hZ]; positivity
  have far (u : ℝ) (i : Fin (n+1)) :
      Z^2 ≤ dist (trainAnchor e Z) (trainSite e Z u (.inr i))^2 := by
    rw [trainSite_anchor_dist]
    exact pow_le_pow_left₀ hz.le ((le_abs_self Z).trans (transverseDist_bounds _ _).1) 2
  have cross₁ (i : Fin (n+1)) :
      a (.inr i) < dist (trainSite e Z s (.inr i)) (trainAnchor e Z)^2 := by
    rw [dist_comm]
    have H := price_lt_axis_sq hZ (abs_time_sub hs ht) (trainCoord_bound hs i)
    change -2*d*trainCoord s i < _
    linarith only [H, neg_abs_le (d*trainCoord s i), far s i]
  have cross₂ (j : Fin (n+1)) :
      b (.inr j) < dist (trainAnchor e Z) (trainSite e Z t (.inr j))^2 := by
    have H := price_lt_axis_sq hZ (abs_time_sub hs ht) (trainCoord_bound ht j)
    change 2*d*trainCoord t j-d^2 < _
    linarith only [H, le_abs_self (d*trainCoord t j), sq_nonneg d, far t j]
  have residual (i j : Fin (n+1)) :
      dist (trainSite e Z s (.inr i)) (trainSite e Z t (.inr j))^2 - (a (.inr i)+b (.inr j)) =
        (2*((i.val:ℝ)-j.val))^2 := by
    rw [trainSite_mobile_dist,sq_abs]
    dsimp [a,b,d,trainCoord]
    ring
  apply unique_labelPlan_of_prices (trainWeights n q hq) _ _ a b (trainSite_injective e hz s)
  · rintro (u|i) (v|j)
    · simp [a,b,trainSite]
    · simpa only [a,trainSite,Sum.elim_inl,Sum.elim_inr,zero_add] using (cross₂ j).le
    · simpa only [b,trainSite,Sum.elim_inl,Sum.elim_inr,add_zero] using (cross₁ i).le
    · linarith only [residual i j, sq_nonneg (2*((i.val:ℝ)-j.val))]
  · rintro (u|i)
    · simp [a,b,trainSite]
    · linarith only [residual i i]
  · rintro (u|i) (v|j) heq
    · rfl
    · exact ((cross₂ j).ne (by simpa only [a,trainSite,Sum.elim_inl,Sum.elim_inr,zero_add] using heq)).elim
    · exact ((cross₁ i).ne (by simpa only [b,trainSite,Sum.elim_inl,Sum.elim_inr,add_zero] using heq)).elim
    · have h : (2*((i.val:ℝ)-j.val))^2 = 0 := by linarith only [residual i j,heq]
      have h' := sq_eq_zero_iff.mp h
      have eq : i = j := Fin.ext (by exact_mod_cast (show (i.val:ℝ) = j.val by linarith only [h']))
      rw [eq]

/-- The train travels at the constant Wasserstein speed q on the full time interval. -/
theorem trainLaw_dist {n : ℕ} {q Z s t : ℝ} (hq : q^2 ≤ 1) (hq₀ : 0 ≤ q) (e : ℍ ≃ᵢ ℍ)
    (hZ : Z = 10*((n:ℝ)+1)) (hs : s ∈ Icc 0 (2*(n:ℝ))) (ht : t ∈ Icc 0 (2*(n:ℝ))) :
    dist (trainLaw n hq e Z s) (trainLaw n hq e Z t) = q*|t-s| := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hq₀ (abs_nonneg _))).mp
  have ho := (trainLabel_matching hq e hZ hs ht).1
  have H := (optimal_iff_coupling_cost_eq ho.1).mp ho
  rw [labelPlan_real_cost, labelCost, integral_trainWeights] at H
  simp only [trainSite_same_sq, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at H
  rw [← H,mul_pow,sq_abs]
  change (1-q^2)*dist (trainAnchor e Z) (trainAnchor e Z)^2 + _ = _
  rw [dist_self]
  nlinarith only [congrArg (fun z : ℝ ↦ z*(t-s)^2) (trainWeight_total n q)]

private theorem time_between {n : ℕ} {s t u : ℝ} (hs : s ∈ Icc 0 (2*(n:ℝ)))
    (ht : t ∈ Icc 0 (2*(n:ℝ))) (hu : u ∈ Icc 0 1) : (1-u)*s+u*t ∈ Icc 0 (2*(n:ℝ)) := by
  simpa only [smul_eq_mul] using (convex_Icc 0 (2*(n:ℝ))) hs ht (sub_nonneg.mpr hu.2) hu.1
    (sub_add_cancel 1 u)

/-- The affine restriction between any two allowed times is an ordinary Wasserstein chord. -/
theorem trainLaw_between {n : ℕ} {q Z s t : ℝ} (hq : q^2 ≤ 1) (hq₀ : 0 ≤ q) (e : ℍ ≃ᵢ ℍ)
    (hZ : Z = 10*((n:ℝ)+1)) (hs : s ∈ Icc 0 (2*(n:ℝ))) (ht : t ∈ Icc 0 (2*(n:ℝ))) :
    IsGeodesicBetween (fun u ↦ trainLaw n hq e Z ((1-u)*s+u*t))
      (trainLaw n hq e Z s) (trainLaw n hq e Z t) := by
  refine ⟨⟨fun u hu v hv ↦ ?_⟩,by simp,by simp⟩
  simp only [sub_zero,one_mul,zero_mul,add_zero,sub_self,zero_add]
  rw [trainLaw_dist hq hq₀ e hZ (time_between hs ht hu) (time_between hs ht hv),
    trainLaw_dist hq hq₀ e hZ hs ht,
    show (1-v)*s+v*t-((1-u)*s+u*t) = (v-u)*(t-s) by ring, abs_mul]
  ring

/-- Every ordinary geodesic between any two train times agrees, including at the endpoints. -/
theorem trainLaw_unique_chord {n : ℕ} {q Z s t : ℝ} (hq : q^2 ≤ 1) (hq₀ : 0 ≤ q) (e : ℍ ≃ᵢ ℍ)
    (hZ : Z = 10*((n:ℝ)+1)) (hs : s ∈ Icc 0 (2*(n:ℝ))) (ht : t ∈ Icc 0 (2*(n:ℝ)))
    {γ : ℝ → Wasserstein ℍ 2} (hγ : IsGeodesicBetween γ (trainLaw n hq e Z s) (trainLaw n hq e Z t))
    (u : unitInterval) : γ u = trainLaw n hq e Z ((1-(u:ℝ))*s+u*t) := by
  obtain ⟨opt,unique⟩ := trainLabel_matching hq e hZ hs ht
  exact (geodesic_eq_couplingChord_of_unique hyperbolic_cat0 opt unique hγ u).trans
    (geodesic_eq_couplingChord_of_unique hyperbolic_cat0 opt unique
      (trainLaw_between hq hq₀ e hZ hs ht) u).symm

end CurvatureSign.Transport
