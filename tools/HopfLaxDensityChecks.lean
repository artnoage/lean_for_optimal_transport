/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.HopfLaxInteriorDensity
import EVIPaper.Found.E.HopfLaxGeodesicEndpointDensity
import EVIPaper.Found.M.NonsingularArea
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic

/-! codex. Two-branch multiplicity and the almost-everywhere quantifier for
arbitrary Borel density representatives in the HK density formulas. -/

namespace EVIPaper.HopfLaxDensityChecks

open Filter MeasureTheory Metric Set LogEntropyTransport
open scoped ENNReal Topology

/-- Two open intervals folded onto (0,1) by the absolute value. -/
def foldDomain : Set ℝ := (abs : ℝ → ℝ) ⁻¹' Ioo 0 1

/-- The negative branch carries weight two and the positive branch carries weight one. -/
noncomputable def foldWeight (x : ℝ) : ℝ≥0∞ := if x < 0 then 2 else 1

/-- The fibre sum adds both distinct branches and vanishes at the excluded endpoints. -/
theorem weighted_fold_fibre (y : ℝ) :
    (∑' x : ↥(foldDomain ∩ (abs : ℝ → ℝ) ⁻¹' {y}), foldWeight x) =
      (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (3 : ℝ≥0∞)) y := by
  classical
  by_cases hy : y ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hy]
    let p : ↥(foldDomain ∩ (abs : ℝ → ℝ) ⁻¹' {y}) :=
      ⟨y, by simpa [foldDomain, abs_of_pos hy.1] using hy, abs_of_pos hy.1⟩
    let n : ↥(foldDomain ∩ (abs : ℝ → ℝ) ⁻¹' {y}) :=
      ⟨-y, by simpa [foldDomain, abs_of_pos hy.1] using hy, by simp [abs_of_pos hy.1]⟩
    have hnp : n ≠ p := fun h ↦ (ne_of_lt (neg_lt_self hy.1)) (congrArg Subtype.val h)
    have hall (x : ↥(foldDomain ∩ (abs : ℝ → ℝ) ⁻¹' {y})) : x = p ∨ x = n := by
      have he : |(x : ℝ)| = y := x.2.2
      rcases le_or_gt 0 (x : ℝ) with hx | hx
      · exact Or.inl (Subtype.ext ((abs_of_nonneg hx).symm.trans he))
      · apply Or.inr ∘ Subtype.ext
        change (x : ℝ) = -y
        linarith only [(abs_of_neg hx).symm.trans he]
    rw [ENNReal.tsum_eq_add_tsum_ite p, tsum_eq_single n]
    · norm_num [foldWeight, hnp, p, n, not_lt.mpr hy.1.le, neg_lt_zero.mpr hy.1]
    · intro x hne
      rcases hall x with hxp | hxn
      · simp [hxp]
      · exact (hne hxn).elim
  · have hnone : foldDomain ∩ (abs : ℝ → ℝ) ⁻¹' {y} = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      rintro x ⟨hx, he⟩
      exact hy ((show |x| = y from he) ▸ hx)
    rw [hnone, tsum_empty, indicator_of_notMem hy]

/-- Both sides of the nonsingular area formula equal three for this fold. -/
theorem weighted_fold_area :
    (∫⁻ y, ∑' x : ↥(foldDomain ∩ (abs : ℝ → ℝ) ⁻¹' {y}), foldWeight x) = 3 ∧
      (∫⁻ x in foldDomain, foldWeight x) = 3 := by
  have hm : MeasurableSet foldDomain := measurable_abs measurableSet_Ioo
  let A (x : ℝ) : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ (SignType.sign x : ℝ)
  have hd (x : ℝ) (hx : x ∈ foldDomain) : HasFDerivWithinAt abs (A x) foldDomain x := by
    have hx' : x ≠ 0 := abs_pos.mp hx.1
    simpa only [A, ← ContinuousLinearMap.smulRight_id] using
      (hasDerivAt_abs hx').hasFDerivAt.hasFDerivWithinAt (s := foldDomain)
  have hdet (x : ℝ) (hx : x ∈ foldDomain) : |(A x).det| = 1 := by
    have hx' : x ≠ 0 := abs_pos.mp hx.1
    rcases hx'.lt_or_gt with hx | hx <;> simp [A, hx]
  have hh : Measurable foldWeight :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  have harea := (weighted_nonsingular_area volume hm hd
    (fun x hx hzero ↦ by simpa only [hzero, abs_zero, zero_ne_one] using hdet x hx)
    (hh.comp measurable_subtype_coe)).2
  have hmasses : (∫⁻ y, ∑' x : ↥(foldDomain ∩ (abs : ℝ → ℝ) ⁻¹' {y}), foldWeight x) = 3 := by
    simp_rw [weighted_fold_fibre]
    rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
    norm_num
  refine ⟨hmasses, ?_⟩
  rw [← hmasses, harea]
  apply setLIntegral_congr_fun hm
  intro x hx
  change foldWeight x = ENNReal.ofReal |(A x).det| * foldWeight x
  rw [hdet x hx, ENNReal.ofReal_one, one_mul]

/-- The value seven at the origin changes a Borel density only on a null set. -/
noncomputable def spike : ℝ → ℝ≥0∞ := ({0} : Set ℝ).indicator (fun _ ↦ 7)

/-- For the diagonal step of the zero HK geodesic, the two representatives agree
almost everywhere under the actual characteristic, yet they disagree at a point
in its full-density differentiability domain. -/
theorem diagonal_null_change_of_representative :
    let s : ℝ := 1 / 2
    let u := fun _ : ℝ ↦ dualSourcePotential 1 0
    let v := fun _ : ℝ ↦ dualTargetPotential 1 0
    (∀ᵐ x ∂volume.restrict (hopfLaxContactSet s u v),
      spike (hopfLaxCharacteristicMap s s u x) = hopfLaxTransportedDensity s s u v 0 x) ∧
      0 ∈ hopfLaxDifferentiabilitySet volume s u v ∧
      spike (hopfLaxCharacteristicMap s s u 0) ≠ hopfLaxTransportedDensity s s u v 0 0 := by
  intro s u v
  let γ : ℝ → HKMeasure ℝ := fun _ ↦ ⟨0⟩
  let z : ℝ → EReal := fun _ ↦ 0
  have h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 z z :=
    isTightOptimalDualPair_zero_self 0 zero_lt_one
  have hs : 0 < s := by norm_num [s]
  have hs' : s < 1 := by norm_num [s]
  have hsp : spike =ᵐ[volume] 0 := by
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hne] with x hx
    exact indicator_of_notMem (show x ∉ ({0} : Set ℝ) from hx) (fun _ : ℝ ↦ (7 : ℝ≥0∞))
  have hzero : volume.withDensity spike = (γ s).toFiniteMeasure.toMeasure := by
    rw [withDensity_congr_ae hsp]
    simp [γ]
  refine ⟨h.characteristic_density_ae (Sec2.isGeodesic_const (⟨0⟩ : HKMeasure ℝ)) volume hs hs' hs hs'
    (cs := 0) (ct := spike) measurable_zero (measurable_const.indicator (measurableSet_singleton 0))
    (by simp [γ]) hzero, ?_, ?_⟩
  · have hC : hopfLaxContactSet s u v = univ := by
      apply eq_univ_of_forall
      intro a
      let p : HKMeasure ℝ := ⟨⟨Measure.dirac a, inferInstance⟩⟩
      have hp := isTightOptimalDualPair_zero_self p.toFiniteMeasure zero_lt_one
      have hc := hp.ae_mem_hopfLaxContactSet (γ := fun _ ↦ p) (Sec2.isGeodesic_const p)
        (r := s) ⟨hs.le, hs'.le⟩
      change ∀ᵐ x ∂Measure.dirac a, x ∈ hopfLaxContactSet s u v at hc
      simpa only [ae_dirac_eq, Filter.eventually_pure] using hc
    have hc (x : ℝ) : (forwardHopfLax s u x).toReal =
        (hopfLaxKernel s 1 (dualSourcePotential 1 0)).toReal :=
      congrArg EReal.toReal (forwardHopfLax_const hs _ x)
    refine ⟨⟨hC ▸ mem_univ _, ?_⟩, ?_⟩
    · rw [hC]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      change 1 = volume (univ ∩ closedBall (0 : ℝ) r) / volume (closedBall (0 : ℝ) r)
      rw [univ_inter]
      exact (ENNReal.div_self (measure_closedBall_pos volume (0 : ℝ) hr).ne'
        measure_closedBall_lt_top.ne).symm
    · rw [hopfLaxContactGradient, funext hc, gradient_fun_const']
      exact differentiableWithinAt_const (0 : ℝ)
  · simp [spike, hopfLaxTransportedDensity]

/-- The characteristic fibre sum at the initial endpoint of the stationary uniform
measure on [0,1] is its interval density and carries total mass one. -/
theorem stationary_interval_endpoint_fibre :
    let s : ℝ := 1 / 2
    let u := fun _ : ℝ ↦ dualSourcePotential 1 0
    let v := fun _ : ℝ ↦ dualTargetPotential 1 0
    let c := (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞)
    let G := hopfLaxRationalDifferentiabilitySet volume s u v ∩ {x | 0 < c x}
    let S := hopfLaxRegularDensitySet G s 0 u v
    let T := hopfLaxCharacteristicMap s 0 u
    let total := fun y ↦ ∑' x : ↥(S ∩ T ⁻¹' {y}), hopfLaxTransportedDensity s 0 u v c x
    total =ᵐ[volume] c ∧ (∫⁻ y, total y) = 1 := by
  intro s u v c G S T total
  let μ : FiniteMeasure ℝ :=
    ⟨volume.restrict (Icc (0 : ℝ) 1), isFiniteMeasure_restrict.mpr (by simp)⟩
  let γ : ℝ → HKMeasure ℝ := fun _ ↦ ⟨μ⟩
  let z : ℝ → EReal := fun _ ↦ 0
  have h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 z z :=
    isTightOptimalDualPair_zero_self μ zero_lt_one
  have hc : Measurable c := measurable_const.indicator measurableSet_Icc
  have hd : volume.withDensity c = μ.toMeasure := withDensity_indicator_one measurableSet_Icc
  have heq : total =ᵐ[volume] c :=
    (h.characteristic_endpoint_density_sum (Sec2.isGeodesic_const (⟨μ⟩ : HKMeasure ℝ)) volume
      (s := s) (t := 0) (by norm_num [s]) (by norm_num [s]) (by norm_num [mem_Icc])
      hc hc hd hd).2.2.1.symm
  refine ⟨heq, ?_⟩
  rw [lintegral_congr_ae heq]
  change (∫⁻ y, (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) y) = 1
  rw [lintegral_indicator measurableSet_Icc]
  simp [Real.volume_Icc]

#print axioms weighted_fold_fibre
#print axioms weighted_fold_area
#print axioms diagonal_null_change_of_representative
#print axioms stationary_interval_endpoint_fibre

end EVIPaper.HopfLaxDensityChecks
