module

public import CurvatureSign.Transport.CommonBaseCurve
public import EVIPaper.Found.G.GeodesicCriterion

/-!
# Interpolation of arbitrary quadratic couplings on a CAT(0) base

At every fraction of the interval the particle interpolation has a finite
second moment. Optimal endpoint couplings give ordinary Wasserstein geodesics.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set MeasureTheory TopologicalSpace GradientFlows EVIPaper EVIPaper.Sec2
open scoped ENNReal

variable {Y : Type*} [MetricSpace Y] [GeodesicSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SeparableSpace Y]

/-- Position at a fixed fraction along the segment joining a pair. -/
noncomputable def couplingPoint (t : unitInterval) (p : Y × Y) : Y := baseChord p.1 p.2 t

variable (C : CAT0On (univ : Set Y)) {μ ν : Wasserstein Y 2} {π : ProbabilityMeasure (Y × Y)}

include C in
theorem measurable_couplingPoint (t : unitInterval) : Measurable (couplingPoint (Y := Y) t) :=
  (cat0_endpoint_lipschitz C t.2).continuous.measurable

omit [GeodesicSpace Y] [BorelSpace Y] [SeparableSpace Y] in
private theorem marginal_moments (hπ : π ∈ transportPlans μ.toProbabilityMeasure ν.toProbabilityMeasure) :
    HasFiniteMoment 2 ((π.map Prod.fst : ProbabilityMeasure Y) : Measure Y) ∧
    HasFiniteMoment 2 ((π.map Prod.snd : ProbabilityMeasure Y) : Measure Y) := by
  change HasFiniteMoment 2 (π : Measure (Y × Y)).fst ∧ HasFiniteMoment 2 (π : Measure (Y × Y)).snd
  rw [hπ.1,hπ.2]
  exact ⟨μ.hasFiniteMoment,ν.hasFiniteMoment⟩

include C in
/-- Pushing any coupling of two quadratic Wasserstein laws along the
base segments preserves finiteness of the second moment. -/
theorem moment_couplingPoint (hπ : π ∈ transportPlans μ.toProbabilityMeasure ν.toProbabilityMeasure)
    (t : unitInterval) :
    HasFiniteMoment 2 ((π.map (couplingPoint t) : ProbabilityMeasure Y) : Measure Y) := by
  obtain ⟨o⟩ := μ.toProbabilityMeasure.nonempty
  obtain ⟨h₀,h₁⟩ := marginal_moments hπ
  have I₀ := integrable_mapped_radius π measurable_fst h₀ o
  have I₁ := integrable_mapped_radius π measurable_snd h₁ o
  have hm := measurable_couplingPoint C t
  apply hasFiniteMoment_of_mapped_radius π hm o
  apply ((I₀.const_mul (1-(t:ℝ))).add (I₁.const_mul (t:ℝ))).mono'
    ((hm.dist measurable_const).pow_const (2:ℕ)).aestronglyMeasurable
  apply ae_of_all
  intro p
  have B := cat0_anchor_sq C o (baseChord_between p.1 p.2) t.2
  rw [dist_comm o (baseChord p.1 p.2 t),dist_comm o p.1,dist_comm o p.2] at B
  have N := mul_nonneg (mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)) (sq_nonneg (dist p.1 p.2))
  simp only [couplingPoint,Pi.add_apply,Real.norm_eq_abs,abs_sq]
  linarith only [B,N]

/-- The Wasserstein law obtained by interpolating the pairs of a coupling. -/
noncomputable def couplingChord (hπ : π ∈ transportPlans μ.toProbabilityMeasure ν.toProbabilityMeasure)
    (t : unitInterval) : Wasserstein Y 2 :=
  ⟨π.map (couplingPoint t), moment_couplingPoint C hπ t⟩

theorem couplingChord_zero (hπ : π ∈ transportPlans μ.toProbabilityMeasure ν.toProbabilityMeasure) :
    couplingChord C hπ 0 = μ := by
  apply Wasserstein.ext'
  apply Subtype.ext
  change (π : Measure (Y × Y)).map (couplingPoint 0) = _
  rw [show couplingPoint (Y := Y) 0 = Prod.fst from funext fun p ↦ (baseChord_between p.1 p.2).2.1]
  exact hπ.1

theorem couplingChord_one (hπ : π ∈ transportPlans μ.toProbabilityMeasure ν.toProbabilityMeasure) :
    couplingChord C hπ 1 = ν := by
  apply Wasserstein.ext'
  apply Subtype.ext
  change (π : Measure (Y × Y)).map (couplingPoint 1) = _
  rw [show couplingPoint (Y := Y) 1 = Prod.snd from funext fun p ↦ (baseChord_between p.1 p.2).2.2]
  exact hπ.2

variable [CompleteSpace Y]

/-- Squared time increments are bounded by the squared time separation
times the actual cost of the coupling. -/
theorem couplingChord_dist_sq_le (hπ : π ∈ transportPlans μ.toProbabilityMeasure ν.toProbabilityMeasure)
    (s t : unitInterval) : dist (couplingChord C hπ s) (couplingChord C hπ t)^2 ≤
      ((t:ℝ)-(s:ℝ))^2 * ∫ p, dist p.1 p.2^2 ∂(π : Measure (Y × Y)) := by
  apply (wasserstein_sq_le_particle_cost π (measurable_couplingPoint C s) (measurable_couplingPoint C t)
    (μ := couplingChord C hπ s) (ν := couplingChord C hπ t) rfl rfl).trans_eq
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  have h := baseChord_between p.1 p.2
  simpa only [couplingPoint,h.2.1,h.2.2] using h.1.dist_sq s.2 t.2

omit [GeodesicSpace Y] in
/-- A coupling on an unbounded base is optimal exactly when its expected
squared displacement equals the squared Wasserstein distance. -/
theorem optimal_iff_coupling_cost_eq (hπ : π ∈ transportPlans μ.toProbabilityMeasure ν.toProbabilityMeasure) :
    π ∈ optimalPlans (distPowCost 2) μ.toProbabilityMeasure ν.toProbabilityMeasure ↔
      (∫ p, dist p.1 p.2^2 ∂(π : Measure (Y × Y))) = dist μ ν^2 := by
  obtain ⟨h₀,h₁⟩ := marginal_moments hπ
  have I := integrable_mapped_distance π measurable_fst measurable_snd h₀ h₁
  have K : ENNReal.ofReal (∫ p, dist p.1 p.2^2 ∂(π : Measure (Y × Y))) = planCost (distPowCost 2) π := by
    rw [ofReal_integral_eq_lintegral_ofReal I (ae_of_all _ fun p ↦ sq_nonneg (dist p.1 p.2))]
    simp only [planCost,distPowCost,edist_dist,ENNReal.rpow_two,ENNReal.ofReal_pow dist_nonneg]
  have D : ENNReal.ofReal (dist μ ν^2) = wassersteinPow 2 μ.toProbabilityMeasure ν.toProbabilityMeasure := by
    rw [ENNReal.ofReal_pow dist_nonneg,← edist_dist,Wasserstein.edist_eq,wasserstein,
      ← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  constructor
  · intro h
    apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)).mp
    rw [K,D]
    exact h.2
  · intro h
    exact ⟨hπ,K.symm.trans ((congrArg ENNReal.ofReal h).trans D)⟩

/-- An optimal coupling gives a constant-speed Wasserstein geodesic on
the entire unit interval, including when its endpoints coincide. -/
theorem couplingChord_geodesic (ho : π ∈ optimalPlans (distPowCost 2) μ.toProbabilityMeasure ν.toProbabilityMeasure) :
    IsGeodesicBetween (fun t ↦ couplingChord C ho.1 (projIcc 0 1 zero_le_one t)) μ ν := by
  have e₀ : projIcc 0 1 zero_le_one (0:ℝ) = 0 := projIcc_of_mem zero_le_one zero_mem_unit
  have e₁ : projIcc 0 1 zero_le_one (1:ℝ) = 1 := projIcc_of_mem zero_le_one one_mem_unit
  refine ⟨IsGeodesic.of_dist_le ?_,(congrArg (couplingChord C ho.1) e₀).trans (couplingChord_zero C ho.1),
    (congrArg (couplingChord C ho.1) e₁).trans (couplingChord_one C ho.1)⟩
  intro s hs t ht
  simp only [e₀,e₁,couplingChord_zero,couplingChord_one,projIcc_of_mem zero_le_one hs,projIcc_of_mem zero_le_one ht]
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
  rw [mul_pow,sq_abs,← (optimal_iff_coupling_cost_eq ho.1).mp ho]
  exact couplingChord_dist_sq_le C ho.1 ⟨s,hs⟩ ⟨t,ht⟩

end CurvatureSign.Transport

