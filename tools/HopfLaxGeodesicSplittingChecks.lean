/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.HopfLaxGeodesicSplitting
import EVIPaper.Found.E.ReactionGeodesic
import Mathlib.Tactic

/-! codex. Lebesgue splitting on a stationary HK curve with two nonzero components
and on the reaction curve from a unit atom to the zero measure. -/

namespace EVIPaper.HopfLaxGeodesicSplittingChecks

open MeasureTheory Set HKMeasure FiniteMeasureOps LogEntropyTransport
open scoped ENNReal NNReal

/-- Lebesgue measure on the unit interval, of total mass one. -/
noncomputable def interval : FiniteMeasure ℝ :=
  ⟨volume.restrict (Icc (0 : ℝ) 1), isFiniteMeasure_restrict.mpr (by simp)⟩

/-- The atom belongs to the support of both summands. -/
noncomputable def mixed : HKMeasure ℝ := ⟨interval + pointMass 0⟩

private theorem mixed_parts :
    volume.withDensity (mixed.toFiniteMeasure.toMeasure.rnDeriv volume) = interval.toMeasure ∧
      mixed.toFiniteMeasure.toMeasure.singularPart volume = Measure.dirac 0 := by
  let w := (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞)
  have hw : Measurable w := measurable_const.indicator measurableSet_Icc
  have he : volume.withDensity w = interval.toMeasure := withDensity_indicator_one measurableSet_Icc
  have hs := mutuallySingular_dirac (0 : ℝ) volume
  have hadd : mixed.toFiniteMeasure.toMeasure = Measure.dirac 0 + volume.withDensity w := by
    rw [he]
    exact add_comm _ _
  exact ⟨(Measure.eq_withDensity_rnDeriv hw hs hadd).symm.trans he,
    (Measure.eq_singularPart hw hs hadd).symm⟩

private theorem stationary_of_interior {X : Type*} [MetricSpace X] {c : ℝ → X}
    (h : Sec2.IsGeodesic c) {p : X} (hc : ∀ t ∈ Ioo (0 : ℝ) 1, c t = p) :
    ∀ t ∈ Icc (0 : ℝ) 1, c t = p := by
  have hα := hc (1 / 3) (by norm_num [mem_Ioo])
  have hβ := hc (2 / 3) (by norm_num [mem_Ioo])
  have hd := h.dist_eq (1 / 3) (by norm_num [mem_Icc]) (2 / 3) (by norm_num [mem_Icc])
  rw [hα, hβ, dist_self] at hd
  norm_num at hd
  intro t ht
  apply dist_eq_zero.mp
  rw [← hα, h.dist_eq t ht (1 / 3) (by norm_num [mem_Icc]), hd, dist_self, mul_zero]

/-- The unit atom undergoing pure annihilation. -/
noncomputable def annihilation : ℝ → HKMeasure ℝ :=
  reactionCurve ⟨pointMass 0⟩ ⟨0⟩

private theorem annihilation_geodesic : Sec2.IsGeodesic annihilation :=
  (isGeodesicBetween_reactionCurve_of_sq (⟨pointMass 0⟩ : HKMeasure ℝ) ⟨0⟩
    (by simp [hkDistance_zero_right_sq])).1

private theorem annihilation_measure (t : ℝ) :
    (annihilation t).toFiniteMeasure.toMeasure = (1 - t).toNNReal ^ 2 • Measure.dirac 0 := by
  change (((1 - t).toNNReal ^ 2 • pointMass (0 : ℝ) +
    t.toNNReal ^ 2 • (0 : FiniteMeasure ℝ)) : FiniteMeasure ℝ).toMeasure = _
  rw [smul_zero, add_zero, FiniteMeasure.toMeasure_smul]
  rfl

private theorem annihilation_half :
    (annihilation (1 / 2)).toFiniteMeasure.toMeasure = (1 / 4 : ℝ≥0∞) • Measure.dirac 0 := by
  have h : (1 - 1 / 2 : ℝ).toNNReal = (1 / 2 : ℝ≥0) := by
    ext
    norm_num [Real.coe_toNNReal]
  rw [annihilation_measure, h]
  change ((↑((1 / 2 : ℝ≥0) ^ 2) : ℝ≥0∞) • Measure.dirac (0 : ℝ)) = _
  norm_num

private theorem hk_eq_of_measure_eq {μ ν : HKMeasure ℝ}
    (h : μ.toFiniteMeasure.toMeasure = ν.toFiniteMeasure.toMeasure) : μ = ν :=
  HKMeasure.equiv.injective (FiniteMeasure.toMeasure_injective h)

/-- Transport from the midpoint using the constant zero log potential. -/
noncomputable def stationaryImage (μ : HKMeasure ℝ) : ℝ → HKMeasure ℝ :=
  hopfLaxRestrictionMeasure (s := 1 / 2) (by norm_num) (by norm_num)
    (fun _ : ℝ ↦ half_floor_le_dualSourcePotential_one 0) μ

/-- The characteristic transports of the two parts are the stationary uniform and atomic
curves. Both have mass one, and the endpoint atom remains singular. -/
theorem stationary_interval_plus_atom :
    let a := stationaryImage (mixed.acPart volume)
    let b := stationaryImage (mixed.singularPart volume)
    Sec2.IsGeodesic a ∧ Sec2.IsGeodesic b ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (a t).toFiniteMeasure.toMeasure = interval.toMeasure ∧
        (b t).toFiniteMeasure.toMeasure = Measure.dirac 0) ∧
      (a (1 / 2)).toFiniteMeasure.toMeasure univ = 1 ∧
      (b 0).toFiniteMeasure.toMeasure {0} = 1 ∧ (b 0).toFiniteMeasure.toMeasure ⟂ₘ volume := by
  intro a b
  let γ := fun _ : ℝ ↦ mixed
  let z := fun _ : ℝ ↦ (0 : EReal)
  have h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 z z :=
    isTightOptimalDualPair_zero_self mixed.toFiniteMeasure zero_lt_one
  obtain ⟨ha, hb, hclosed, hinterior⟩ := h.characteristic_lebesgue_splitting
    (Sec2.isGeodesic_const mixed) volume (s := 1 / 2) (by norm_num) (by norm_num)
  have hA : ∀ t ∈ Icc (0 : ℝ) 1, a t = (⟨interval⟩ : HKMeasure ℝ) := by
    apply stationary_of_interior ha
    intro t ht
    exact (hinterior t ht).2.1.trans (hk_eq_of_measure_eq mixed_parts.1)
  have hB : ∀ t ∈ Icc (0 : ℝ) 1, b t = (⟨pointMass 0⟩ : HKMeasure ℝ) := by
    apply stationary_of_interior hb
    intro t ht
    exact (hinterior t ht).2.2.trans (hk_eq_of_measure_eq mixed_parts.2)
  refine ⟨ha, hb, fun t ht ↦ ⟨?_, ?_⟩, ?_, ?_, (hclosed 0 (by norm_num [mem_Icc])).2⟩
  · rw [hA t ht]
  · rw [hB t ht]
    rfl
  · rw [hA _ (by norm_num [mem_Icc])]
    simp [interval, Real.volume_Icc]
  · rw [hB _ (by norm_num [mem_Icc])]
    simp [pointMass]

/-- Pure annihilation has zero absolutely continuous component. The singular component
is the original reaction curve, with atomic masses one, one quarter and zero at times
zero, one half and one. -/
theorem annihilating_atom_singular_curve :
    ∃ a b : ℝ → HKMeasure ℝ, Sec2.IsGeodesic a ∧ Sec2.IsGeodesic b ∧
      (∀ t ∈ Icc (0 : ℝ) 1, a t = ⟨0⟩ ∧ b t = annihilation t ∧
        (b t).toFiniteMeasure.toMeasure ⟂ₘ volume) ∧
      (b 0).toFiniteMeasure.toMeasure {0} = 1 ∧
      (b (1 / 2)).toFiniteMeasure.toMeasure {0} = 1 / 4 ∧ (b 1).toFiniteMeasure.toMeasure = 0 := by
  obtain ⟨a, b, ha, hb, hclosed, hinterior⟩ := exists_geodesic_lebesgue_splitting
    annihilation_geodesic volume (s := 1 / 2) (by norm_num) (by norm_num)
  have hA : ∀ t ∈ Icc (0 : ℝ) 1, a t = ⟨0⟩ := by
    apply stationary_of_interior ha
    intro t ht
    rw [(hinterior t ht).2.1]
    apply hk_eq_of_measure_eq
    apply (Measure.withDensity_rnDeriv_eq_zero _ _).mpr
    rw [annihilation_measure]
    exact (mutuallySingular_dirac (0 : ℝ) volume).smul_nnreal _
  have hB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : b t = annihilation t := by
    apply hk_eq_of_measure_eq
    simpa only [hA t ht, FiniteMeasure.toMeasure_zero, zero_add] using (hclosed t ht).1.symm
  refine ⟨a, b, ha, hb, fun t ht ↦ ⟨hA t ht, hB t ht, (hclosed t ht).2⟩, ?_, ?_, ?_⟩
  · rw [hB _ (by norm_num [mem_Icc])]
    simp [annihilation, pointMass]
  · rw [hB _ (by norm_num [mem_Icc]), annihilation_half]
    simp
  · rw [hB _ (by norm_num [mem_Icc])]
    simp [annihilation]

#print axioms stationary_interval_plus_atom
#print axioms annihilating_atom_singular_curve

end EVIPaper.HopfLaxGeodesicSplittingChecks
