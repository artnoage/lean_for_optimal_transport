/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. Applications at zero and positive tail, and at finite negative recession. -/

open EVIPaper MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

-- A two-atom probability loses half its mass and adds that exact amount back at the kept atom.
private noncomputable def equalAtoms : SHKMeasure ℕ :=
  ⟨(bernoulliMeasure 0 1 ⟨1 / 2, by norm_num⟩).toProbabilityMeasure⟩

example :
    ∃ h : (equalAtoms.toProbabilityMeasure : Measure ℕ) ({1} : Set ℕ)ᶜ < 1,
      ((equalAtoms.normalizedRestrict (measurableSet_singleton 1) h).toProbabilityMeasure :
        Measure ℕ) {1} = 1 ∧
      ((((equalAtoms.normalizedRestrict (measurableSet_singleton 1) h).toProbabilityMeasure :
        Measure ℕ) - (equalAtoms.toProbabilityMeasure : Measure ℕ).restrict {1}) univ).toReal =
          1 / 2 := by
  let m : Measure ℕ := equalAtoms.toProbabilityMeasure
  have hs := measurableSet_singleton (1 : ℕ)
  have ht : (m ({1} : Set ℕ)ᶜ).toReal = 1 / 2 := by
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    change (bernoulliMeasure 0 1 p).real ({1} : Set ℕ)ᶜ = _
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem p hs.compl (by simp) (by simp)]
  have he : m ({1} : Set ℕ)ᶜ < 1 :=
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).1 (by rw [ht]; norm_num)
  refine ⟨he, ?_, ?_⟩
  · exact cond_apply_self (fun hz ↦ he.ne ((prob_compl_eq_one_iff (μ := m) hs).2 hz))
      (measure_ne_top m _)
  · rw [equalAtoms.normalizedRestrict_sub_restrict_mass hs he]
    exact ht

-- Conditioning on the whole space gives the original measure.
example {X : Type*} [MeasurableSpace X] (ν : SHKMeasure X) :
    ((ν.normalizedRestrict MeasurableSet.univ (by simp)).toProbabilityMeasure : Measure X) =
      ν.toProbabilityMeasure := by
  simp [SHKMeasure.normalizedRestrict_toMeasure]

-- The empty restriction of a probability has unit tail, outside the normalization hypothesis.
example {X : Type*} [MeasurableSpace X] (ν : SHKMeasure X) :
    ¬ (ν.toProbabilityMeasure : Measure X) (∅ : Set X)ᶜ < 1 := by simp

-- A strictly positive initial slope gives zero loss for E(c)=c, including a positive tail.
example {X : Type*} [MeasurableSpace X] (reference : Measure X) [SigmaFinite reference]
    (ν : SHKMeasure X) {s : Set X} (hs : MeasurableSet s)
    (ht : (ν.toProbabilityMeasure : Measure X) sᶜ < 1) :
    ∃ hE : Sec2.IsEnergyDensity (fun c : ℝ ↦ c),
      ∃ (hn : energyNegative (fun c ↦ c) reference ν.toHKMeasure ≠ ⊤)
        (hn' : energyNegative (fun c ↦ c) reference (ν.normalizedRestrict hs ht).toHKMeasure ≠ ⊤),
        relaxedEnergy _ hE reference (ν.normalizedRestrict hs ht).toHKMeasure hn' ≤
          relaxedEnergy _ hE reference ν.toHKMeasure hn := by
  have hE : Sec2.IsEnergyDensity (fun c : ℝ ↦ c) :=
    ⟨convexOn_id (convex_Ici _), rfl, continuous_id.continuousWithinAt⟩
  have hl : ((1 : ℝ) : EReal) ≤ Sec2.slopeZero (fun c ↦ c) :=
    Sec2.coe_le_slopeZero_iff.2 (fun _ _ ↦ by simp)
  have hu : Sec2.slopeInf (fun c ↦ c) ≤ ((1 : ℝ) : EReal) :=
    Sec2.slopeInf_le_coe_iff.2 (fun _ _ ↦ by simp)
  refine ⟨hE, energyNegative_ne_top_of_le_slopeZero _ hE.map_zero _ _ hl,
    energyNegative_ne_top_of_le_slopeZero _ hE.map_zero _ _ hl, ?_⟩
  simpa using relaxedEnergy_normalizedRestrict_le hE reference ν hs ht hl hu

-- With zero reference all mass is singular. A negative linear recession slope is sharp.
example (μ : HKMeasure ℕ) :
    ∃ hE : Sec2.IsEnergyDensity (fun c : ℝ ↦ -c),
      relaxedEnergy _ hE (0 : Measure ℕ) μ (by simp [energyNegative]) =
        (-((μ.toFiniteMeasure : Measure ℕ) univ).toReal : ℝ) := by
  have hE : Sec2.IsEnergyDensity (fun c : ℝ ↦ -c) :=
    ⟨(concaveOn_id (convex_Ici _)).neg, by simp, continuous_id.neg.continuousWithinAt⟩
  have hl : ((-1 : ℝ) : EReal) ≤ Sec2.slopeZero (fun c : ℝ ↦ -c) :=
    Sec2.coe_le_slopeZero_iff.2 (fun _ _ ↦ by simp)
  have hu : Sec2.slopeInf (fun c : ℝ ↦ -c) ≤ ((-1 : ℝ) : EReal) :=
    Sec2.slopeInf_le_coe_iff.2 (fun _ _ ↦ by simp)
  refine ⟨hE, le_antisymm ?_ ?_⟩
  · simpa using relaxedEnergy_mass_upper hE (0 : Measure ℕ) μ hu (by simp [energyNegative])
  · simpa using relaxedEnergy_mass_lower hE (0 : Measure ℕ) μ (by simp [energyNegative]) hl

-- The upper bound still applies to a density with infinite negative initial slope.
example {X : Type*} [MeasurableSpace X] (reference : Measure X) [IsFiniteMeasure reference]
    (μ : HKMeasure X) :
    ∃ hE : Sec2.IsEnergyDensity (fun c ↦ -Real.sqrt c),
      relaxedEnergy _ hE reference μ (energyNegative_ne_top_of_finite_reference hE _ _) ≤ 0 := by
  have hE : Sec2.IsEnergyDensity (fun c ↦ -Real.sqrt c) :=
    ⟨Real.strictConcaveOn_sqrt.concaveOn.neg, by simp, Real.continuous_sqrt.neg.continuousWithinAt⟩
  have hu : Sec2.slopeInf (fun c ↦ -Real.sqrt c) ≤ ((0 : ℝ) : EReal) :=
    Sec2.slopeInf_le_coe_iff.2 (fun c _ ↦ by simp)
  refine ⟨hE, ?_⟩
  simpa using relaxedEnergy_mass_upper hE reference μ hu
    (energyNegative_ne_top_of_finite_reference hE _ _)

-- Doubling a finite measure from zero scale allows arbitrary original mass.
example {X : Type*} [MeasurableSpace X] {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [IsFiniteMeasure reference] (μ : HKMeasure X) {L : ℝ}
    (hL : Sec2.slopeInf E ≤ (L : EReal)) :
    relaxedEnergy E hE reference ⟨(2 : ℝ≥0) • μ.toFiniteMeasure⟩
        (energyNegative_ne_top_of_finite_reference hE _ _) ≤
      relaxedEnergy E hE reference ⟨0⟩ (energyNegative_ne_top_of_finite_reference hE _ _) +
        ((L * 2 * ((μ.toFiniteMeasure : Measure X) univ).toReal : ℝ) : EReal) := by
  simpa using relaxedEnergy_smul_le hE reference μ (show (0 : ℝ≥0) ≤ 2 by norm_num) hL
    (energyNegative_ne_top_of_finite_reference hE _ _)
    (energyNegative_ne_top_of_finite_reference hE _ _)

-- On a probability ray the mass factor is one, with the radii squared exactly as in Section 3.
example {X : Type*} [MeasurableSpace X] {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [IsFiniteMeasure reference] (ν : SHKMeasure X) {s r : ℝ≥0}
    (hsr : s ≤ r) {L : ℝ} (hL : Sec2.slopeInf E ≤ (L : EReal)) :
    relaxedEnergy E hE reference ⟨r ^ 2 • ν.toHKMeasure.toFiniteMeasure⟩
        (energyNegative_ne_top_of_finite_reference hE _ _) ≤
      relaxedEnergy E hE reference ⟨s ^ 2 • ν.toHKMeasure.toFiniteMeasure⟩
          (energyNegative_ne_top_of_finite_reference hE _ _) +
        ((L * ((r : ℝ) ^ 2 - (s : ℝ) ^ 2) : ℝ) : EReal) := by
  have hm : ((ν.toHKMeasure.toFiniteMeasure : Measure X) univ).toReal = 1 :=
    by change ((ν.toProbabilityMeasure : Measure X) univ).toReal = 1; simp
  simpa only [hm, NNReal.coe_pow, mul_one] using relaxedEnergy_smul_le hE reference ν.toHKMeasure
    (show s ^ 2 ≤ r ^ 2 by gcongr) hL (energyNegative_ne_top_of_finite_reference hE _ _)
    (energyNegative_ne_top_of_finite_reference hE _ _)
