/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.HopfLaxCutoffCharacteristic
import EVIPaper.Found.E.HopfLaxCutoffGradient
import EVIPaper.Found.E.HopfLaxRestrictionGeodesic
import EVIPaper.Found.E.ReactionGeodesic
import Mathlib.Tactic

/-! codex. Tests of LMS23, Theorem 5.4 for a moving atom, an annihilating atom,
and a zero initial measure. -/

namespace EVIPaper.HopfLaxRestrictionChecks

open HKMeasure HopfLaxCutoff FiniteMeasureOps Real Set Filter MeasureTheory
open scoped ENNReal

private theorem initial_floor (x : ℝ) : ((-1 / 2 : ℝ) : EReal) ≤ initial x := (endpoint_bounds x).1

private noncomputable abbrev unitAtom (x : ℝ) : HKMeasure ℝ := ⟨pointMass x⟩

private theorem unitAtom_contact {s x : ℝ} (hs : 0 < s) (hs' : s < 1) (hx : x ∈ Icc 0 (π / 2)) :
    ∀ᵐ y ∂(unitAtom x).toFiniteMeasure.toMeasure, y ∈ hopfLaxContactSet s initial terminal := by
  change ∀ᵐ y ∂Measure.dirac x, y ∈ hopfLaxContactSet s initial terminal
  simpa only [ae_dirac_eq, eventually_pure] using segment_subset_contactSet hs hs' hx

private theorem restriction_unitAtom_measure {s : ℝ} (hs : 0 < s) (hs' : s < 1) (x t : ℝ) :
    (hopfLaxRestrictionMeasure hs hs' initial_floor (unitAtom x) t).toFiniteMeasure.toMeasure =
      ENNReal.ofReal (hopfLaxCharacteristicGrowth s t initial x ^ 2) •
        Measure.dirac (hopfLaxCharacteristicMap s t initial x) := by
  rw [toMeasure_hopfLaxRestrictionMeasure, transportGrowthMeasure]
  change ((Measure.dirac x).withDensity _).map _ = _
  rw [dirac_withDensity, Measure.map_smul _ aemeasurable_dirac, Measure.map_dirac,
    ENNReal.ofReal_pow (show 0 ≤ hopfLaxCharacteristicGrowth s t initial x from
      hopfLaxCharGrowth_nonneg _ _ _) 2]
  rfl

/-- The unit midpoint atom on the contact segment reaches the two sites with mass two
at each end and has squared speed four. The pure reaction path puts no mass at its source point. -/
theorem moving_midpoint_atom :
    let μ := hopfLaxRestrictionMeasure (s := 1 / 2) (by norm_num) (by norm_num) initial_floor
      (unitAtom (π / 4))
    Sec2.IsGeodesic μ ∧ hkDistance (μ 0) (μ 1) ^ 2 = 4 ∧
      (μ 0).toFiniteMeasure.toMeasure = (2 : ℝ≥0∞) • Measure.dirac 0 ∧
      (μ 1).toFiniteMeasure.toMeasure = (2 : ℝ≥0∞) • Measure.dirac (π / 2) ∧
      (reactionCurve (unitAtom 0) (unitAtom (π / 2)) (1 / 2)).toFiniteMeasure.toMeasure {π / 4} = 0 := by
  intro μ
  have hs : 0 < (1 / 2 : ℝ) := by norm_num
  have hs' : (1 / 2 : ℝ) < 1 := by norm_num
  have hx : π / 4 ∈ Ioo (0 : ℝ) (π / 2) := ⟨by positivity, by linarith [pi_pos]⟩
  have hC := unitAtom_contact hs hs' (Ioo_subset_Icc_self hx)
  obtain ⟨hgeo, hdist⟩ := hopfLaxRestriction_isGeodesic hs hs' initial_floor endpoint_semicontinuity.1
    endpoint_semicontinuity.2 endpoint_admissible (unitAtom (π / 4)) hC
  have hval : (forwardHopfLax (1 / 2) initial (π / 4)).toReal = 0 := by
    rw [(contact_profiles_on_segment hs hs' (Ioo_subset_Icc_self hx)).1, EReal.toReal_coe,
      sin_pi_div_four, div_pow, sq_sqrt (by norm_num)]
    norm_num
  have hgrad : ‖hopfLaxContactGradient (1 / 2) initial (π / 4)‖ = 2 := by
    rw [norm_contactGradient_at_pi_div_four hs hs']
    norm_num
  change hkDistance (μ 0) (μ 1) ^ 2 = ∫ x, _ ∂Measure.dirac (π / 4) at hdist
  rw [integral_dirac, hval, hgrad] at hdist
  have hq (t : ℝ) : hopfLaxCharacteristicGrowth (1 / 2) t initial (π / 4) ^ 2 =
      1 + 4 * (t - 1 / 2) ^ 2 := by
    rw [hopfLaxCharacteristicGrowth, hopfLaxCharGrowth_sq, hval, hgrad, hopfLaxCharFactor]
    ring
  obtain ⟨hT₀, hT₁⟩ := characteristic_endpoints_on_open_segment hs hs' hx
  refine ⟨hgeo, by norm_num at hdist ⊢; exact hdist, ?_, ?_, ?_⟩
  · rw [show (μ 0).toFiniteMeasure.toMeasure = _ from restriction_unitAtom_measure hs hs' _ 0, hT₀, hq]
    norm_num
  · rw [show (μ 1).toFiniteMeasure.toMeasure = _ from restriction_unitAtom_measure hs hs' _ 1, hT₁, hq]
    norm_num
  · have h₀ : (0 : ℝ) ≠ π / 4 := hx.1.ne
    have h₁ : π / 2 ≠ π / 4 := hx.2.ne'
    change (((1 - (1 / 2 : ℝ)).toNNReal ^ 2 • Measure.dirac 0 +
      (1 / 2 : ℝ).toNNReal ^ 2 • Measure.dirac (π / 2)) : Measure ℝ) {π / 4} = 0
    simp [h₀, h₁]

/-- A unit atom at the annihilation site collapses to zero at the terminal endpoint.
Two interior times on the same side of the starting time have squared distance one sixteenth. -/
theorem annihilating_atom {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    let μ := hopfLaxRestrictionMeasure hs hs' initial_floor (unitAtom 0)
    Sec2.IsGeodesic μ ∧ μ s = unitAtom 0 ∧ (μ 1).toFiniteMeasure.toMeasure = 0 ∧
      hkDistance (μ ((1 + s) / 2)) (μ ((3 + s) / 4)) ^ 2 = 1 / 16 := by
  intro μ
  have hC := unitAtom_contact hs hs' (left_mem_Icc.mpr pi_div_two_pos.le)
  obtain ⟨hgeo, hdist⟩ := hopfLaxRestriction_isGeodesic hs hs' initial_floor endpoint_semicontinuity.1
    endpoint_semicontinuity.2 endpoint_admissible (unitAtom 0) hC
  have hann : (0 : ℝ) ∈ hopfLaxAnnihilationSet initial := by simp [hopfLaxAnnihilationSet, initial, well]
  have hval := forwardHopfLax_of_mem_annihilationSet initial_floor hann hs.le hs'
  have hgrad := hopfLaxContactGradient_eq_zero_on_static hs hs' initial_floor endpoint_semicontinuity.2
    endpoint_admissible (Or.inl hann)
  have hq := ((hopfLaxCharacteristic_static_fibres hs hs' (show (1 : ℝ) ∈ Icc 0 1 from
    ⟨zero_le_one, le_rfl⟩) initial_floor endpoint_semicontinuity.2 endpoint_admissible 0).2 hann).2
  have hzero : hopfLaxCharacteristicGrowth s 1 initial 0 = 0 := by simpa using hq
  refine ⟨hgeo, hopfLaxRestrictionMeasure_self hs hs' _ _, ?_, ?_⟩
  · rw [show (μ 1).toFiniteMeasure.toMeasure = _ from restriction_unitAtom_measure hs hs' 0 1, hzero]
    simp
  · change hkDistance (μ 0) (μ 1) ^ 2 = ∫ x, _ ∂Measure.dirac (0 : ℝ) at hdist
    rw [integral_dirac, hval, EReal.toReal_coe, hgrad, norm_zero] at hdist
    have htimes := hgeo.dist_sq (s := (1 + s) / 2) (t := (3 + s) / 4)
      (by constructor <;> linarith) (by constructor <;> linarith)
    change dist (μ _) (μ _) ^ 2 = _ * dist (μ 0) (μ 1) ^ 2 at htimes
    rw [dist_eq_hkDistance, dist_eq_hkDistance, hdist] at htimes
    rw [htimes]
    field_simp [(sub_pos.mpr hs').ne']
    ring

/-- A zero source produces zero measure at every real time and a closed-interval geodesic
of zero speed for every admissible pair of potentials. -/
theorem zero_input_all_times {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ x, ((-1 / 2 : ℝ) : EReal) ≤ u x) (hls : LowerSemicontinuous u)
    (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u) :
    let μ := hopfLaxRestrictionMeasure hs hs' hu (⟨0⟩ : HKMeasure E)
    Sec2.IsGeodesic μ ∧ (∀ t : ℝ, μ t = ⟨0⟩) ∧ hkDistance (μ 0) (μ 1) ^ 2 = 0 := by
  intro μ
  have hC : ∀ᵐ x ∂(0 : Measure E), x ∈ hopfLaxContactSet s u v := by simp
  obtain ⟨hgeo, hdist⟩ := hopfLaxRestriction_isGeodesic hs hs' hu hls hus huv ⟨0⟩ hC
  refine ⟨hgeo, ?_, ?_⟩
  · intro t
    apply HKMeasure.equiv.injective
    apply FiniteMeasure.toMeasure_injective
    change (hopfLaxRestrictionMeasure hs hs' hu ⟨0⟩ t).toFiniteMeasure.toMeasure = (0 : Measure E)
    simp [transportGrowthMeasure]
  · change hkDistance (μ 0) (μ 1) ^ 2 = ∫ x, _ ∂(0 : Measure E) at hdist
    simpa using hdist

#print axioms moving_midpoint_atom
#print axioms annihilating_atom
#print axioms zero_input_all_times

end EVIPaper.HopfLaxRestrictionChecks
