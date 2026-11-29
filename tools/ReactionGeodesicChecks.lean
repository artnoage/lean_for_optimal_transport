/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec3.ReactionGeodesic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Author: codex. Boundary tests for the concrete reaction geodesics of Section 3. -/

namespace ReactionGeodesicChecks

open EVIPaper MeasureTheory Set

/-- The HK assertion also covers creation of an arbitrary finite measure from zero. -/
theorem creation_from_zero {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X] (μ : HKMeasure X) :
    Sec2.IsGeodesicBetween (HKMeasure.reactionCurve ⟨0⟩ μ) ⟨0⟩ μ := by
  apply HKMeasure.isGeodesicBetween_reactionCurve_of_sq
  simpa using hkDistance_zero_left_sq μ

private abbrev Segment := Icc (0 : ℝ) (Real.pi / 2)

/-- Extend the segment parametrization constantly outside the unit time interval. -/
private noncomputable def segment (t : ℝ) : Segment :=
  projIcc 0 (Real.pi / 2) (by positivity) (t * (Real.pi / 2))

private theorem segment_coe {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (segment t : ℝ) = t * (Real.pi / 2) := by
  have hmem : t * (Real.pi / 2) ∈ Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨mul_nonneg ht.1 (by positivity), mul_le_of_le_one_left (by positivity) ht.2⟩
  exact congrArg Subtype.val (projIcc_of_mem (h := show 0 ≤ Real.pi / 2 by positivity) hmem)

private theorem segment_length : dist (segment 0) (segment 1) = Real.pi / 2 := by
  change |(segment 0 : ℝ) - (segment 1 : ℝ)| = _
  rw [segment_coe Sec2.zero_mem_unit, segment_coe Sec2.one_mem_unit]
  simp only [zero_mul, one_mul, zero_sub, abs_neg, abs_of_nonneg (show 0 ≤ Real.pi / 2 by positivity)]

private theorem segment_geodesic : Sec2.IsGeodesic segment := by
  constructor
  intro s hs t ht
  rw [segment_length]
  change |(segment s : ℝ) - (segment t : ℝ)| = _
  rw [segment_coe hs, segment_coe ht, ← sub_mul, abs_mul, abs_sub_comm s t,
    abs_of_nonneg (show 0 ≤ Real.pi / 2 by positivity)]

/-- Two different SHK geodesics with the same endpoints in the paper's compact,
convex one-dimensional base. -/
theorem compact_interval_shk :
    ∃ x y : Segment, dist x y = Real.pi / 2 ∧
      ∃ σ τ : ℝ → SHKMeasure Segment,
        Sec2.IsGeodesicBetween σ (SHKMeasure.dirac x) (SHKMeasure.dirac y) ∧
        Sec2.IsGeodesicBetween τ (SHKMeasure.dirac x) (SHKMeasure.dirac y) ∧ σ (1 / 2) ≠ τ (1 / 2) :=
  ⟨segment 0, segment 1, segment_length, _, _,
    SHKMeasure.isGeodesicBetween_reactionCurve_of_dist _ _
      (SHKMeasure.dist_dirac_eq_pi_div_two segment_length.ge),
    SHKMeasure.isGeodesicBetween_movingDirac_at_cutoff segment_geodesic segment_length,
    SHKMeasure.reaction_midpoint_ne_movingDirac segment_geodesic segment_length⟩

/-- The same compact interval has distinct HK geodesics between its endpoint atoms. -/
theorem compact_interval_hk :
    ∃ x y : Segment, dist x y = Real.pi / 2 ∧
      ∃ Γ Δ : ℝ → HKMeasure Segment,
        Sec2.IsGeodesicBetween Γ (SHKMeasure.dirac x).toHKMeasure (SHKMeasure.dirac y).toHKMeasure ∧
        Sec2.IsGeodesicBetween Δ (SHKMeasure.dirac x).toHKMeasure (SHKMeasure.dirac y).toHKMeasure ∧
        ¬ EqOn Γ Δ (Icc (0 : ℝ) 1) := by
  obtain ⟨Γ, hΓ, hne⟩ := SHKMeasure.exists_other_hkGeodesic_at_cutoff segment_geodesic segment_length
  refine ⟨segment 0, segment 1, segment_length, Γ, _, hΓ, ?_, hne⟩
  apply HKMeasure.isGeodesicBetween_reactionCurve_of_separated (measurableSet_singleton (segment 0))
    (measurableSet_singleton (segment 1))
  · simpa only [mem_singleton_iff, forall_eq] using segment_length.ge
  · change Measure.dirac (segment 0) {segment 0}ᶜ = 0
    simp
  · change Measure.dirac (segment 1) {segment 1}ᶜ = 0
    simp

/-! codex. Boundary tests for the rigidity statement. -/

/-- Creation from zero has a unique HK geodesic on every supported base, including an empty base. -/
theorem unique_creation_from_zero {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X] (μ : HKMeasure X)
    {Γ : ℝ → HKMeasure X} (hΓ : Sec2.IsGeodesicBetween Γ ⟨0⟩ μ) :
    EqOn Γ (HKMeasure.reactionCurve ⟨0⟩ μ) (Icc (0 : ℝ) 1) := by
  apply HKMeasure.eqOn_reactionCurve_of_strictly_separated (S := ∅) (F := univ) _ _ _ hΓ <;> simp

/-- Lebesgue measure on (−1,0) and the atom at π/2 have supports at distance
exactly π/2. Both geodesics are unique because the boundary point 0 has zero mass. -/
theorem unique_at_critical_support_distance :
    ∃ μ ν : SHKMeasure ℝ,
      (μ.toProbabilityMeasure : Measure ℝ).support = Icc (-1) 0 ∧
      (ν.toProbabilityMeasure : Measure ℝ).support = {Real.pi / 2} ∧
      Sec2.IsGeodesicBetween (SHKMeasure.reactionCurve μ ν) μ ν ∧
      (∀ σ : ℝ → SHKMeasure ℝ, Sec2.IsGeodesicBetween σ μ ν →
        EqOn σ (SHKMeasure.reactionCurve μ ν) (Icc (0 : ℝ) 1)) ∧
      Sec2.IsGeodesicBetween (HKMeasure.reactionCurve μ.toHKMeasure ν.toHKMeasure) μ.toHKMeasure ν.toHKMeasure ∧
      ∀ Γ : ℝ → HKMeasure ℝ, Sec2.IsGeodesicBetween Γ μ.toHKMeasure ν.toHKMeasure →
        EqOn Γ (HKMeasure.reactionCurve μ.toHKMeasure ν.toHKMeasure) (Icc (0 : ℝ) 1) := by
  let S := Ioo (-1 : ℝ) 0
  let y := Real.pi / 2
  let μ : SHKMeasure ℝ := ⟨⟨volume.restrict S, ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩⟩⟩
  let ν := SHKMeasure.dirac y
  have hμ : (μ.toProbabilityMeasure : Measure ℝ) Sᶜ = 0 := by
    change volume.restrict S Sᶜ = 0
    have hS : MeasurableSet S := isOpen_Ioo.measurableSet
    simp [Measure.restrict_apply hS.compl]
  have hν : (ν.toProbabilityMeasure : Measure ℝ) {y}ᶜ = 0 := by
    change Measure.dirac y {y}ᶜ = 0
    simp
  have hsep : ∀ x ∈ S, ∀ z ∈ ({y} : Set ℝ), Real.pi / 2 < dist x z := by
    rintro x hx z rfl
    have hx' : x < 0 := hx.2
    have hy : 0 < y := half_pos Real.pi_pos
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hx'.trans hy))]
    change y < -(x - y)
    linarith
  have hsμ : (μ.toProbabilityMeasure : Measure ℝ).support = Icc (-1) 0 := by
    change (volume.restrict S).support = _
    rw [← closure_Ioo (show (-1 : ℝ) ≠ 0 by norm_num)]
    refine subset_antisymm (fun x hx ↦ (Measure.support_restrict_subset hx).1) (closure_minimal ?_ Measure.isClosed_support)
    simpa only [S, isOpen_Ioo.interior_eq, Measure.support_eq_univ, inter_univ] using
      ((volume : Measure ℝ).interior_inter_support (s := Ioo (-1) 0))
  have hsν : (ν.toProbabilityMeasure : Measure ℝ).support = {y} := by
    change (Measure.dirac y).support = {y}
    apply subset_antisymm (Measure.support_subset_of_isClosed isClosed_singleton hν)
    rintro x rfl
    rw [Measure.mem_support_iff_forall]
    intro U hU
    exact (show 0 < (1 : ENNReal) from zero_lt_one).trans_eq
      (Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)).symm
  have weak := fun x hx z hz ↦ (hsep x hx z hz).le
  exact ⟨μ, ν, hsμ, hsν, (SHKMeasure.reaction_of_separated_carriers weak μ ν hμ hν).2,
    fun _ hσ ↦ SHKMeasure.eqOn_reactionCurve_of_strictly_separated hsep hμ hν hσ,
    (HKMeasure.reaction_of_separated_carriers weak μ.toHKMeasure ν.toHKMeasure hμ hν).2,
    fun _ hΓ ↦ HKMeasure.eqOn_reactionCurve_of_strictly_separated
      (μ := μ.toHKMeasure) (ν := ν.toHKMeasure) hsep hμ hν hΓ⟩

end ReactionGeodesicChecks

#print axioms ReactionGeodesicChecks.creation_from_zero
#print axioms ReactionGeodesicChecks.compact_interval_shk
#print axioms ReactionGeodesicChecks.compact_interval_hk
#print axioms ReactionGeodesicChecks.unique_creation_from_zero
#print axioms ReactionGeodesicChecks.unique_at_critical_support_distance
