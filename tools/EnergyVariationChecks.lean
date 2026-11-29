/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. Applications of the signed energy comparison, including common mass,
mutually singular atoms, unequal masses and a negative upper slope. -/

open EVIPaper MeasureTheory Set
open scoped ENNReal

private noncomputable def asHK (m : Measure ℕ) [IsFiniteMeasure m] : HKMeasure ℕ :=
  ⟨⟨m, inferInstance⟩⟩

-- A common finite background cancels, including atoms at either of the two sites.
private theorem moved_atom_parts (common : Measure ℕ) [IsFiniteMeasure common] :
    let j := ((common + Measure.dirac 1).toSignedMeasure -
      (common + Measure.dirac 0).toSignedMeasure).toJordanDecomposition
    j.posPart = Measure.dirac 1 ∧ j.negPart = Measure.dirac 0 := by
  have hsing : (Measure.dirac (1 : ℕ)).MutuallySingular (Measure.dirac 0) :=
    ⟨{0}, measurableSet_singleton _, by simp, by simp⟩
  let parts : JordanDecomposition ℕ := ⟨Measure.dirac 1, Measure.dirac 0, hsing⟩
  have h : (common + Measure.dirac 1).toSignedMeasure -
      (common + Measure.dirac 0).toSignedMeasure = parts.toSignedMeasure := by
    change _ = (Measure.dirac (1 : ℕ)).toSignedMeasure - (Measure.dirac (0 : ℕ)).toSignedMeasure
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    abel
  dsimp only
  rw [SignedMeasure.toJordanDecomposition_eq h]
  exact ⟨rfl, rfl⟩

-- Moving one atom costs at most L−e, independently of the shared background and reference.
example (common reference : Measure ℕ) [IsFiniteMeasure common] [SigmaFinite reference]
    {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E) {e L : ℝ}
    (he : (e : EReal) ≤ Sec2.slopeZero E) (hL : Sec2.slopeInf E ≤ (L : EReal)) :
    relaxedEnergy E hE reference (asHK (common + Measure.dirac 1))
        (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he) -
      relaxedEnergy E hE reference (asHK (common + Measure.dirac 0))
        (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he) ≤ ((L - e : ℝ) : EReal) := by
  have h := relaxedEnergy_sub_le_jordan hE reference
    (asHK (common + Measure.dirac 1)) (asHK (common + Measure.dirac 0)) he hL
  obtain ⟨hp, hn⟩ := moved_atom_parts common
  let j := ((common + Measure.dirac 1).toSignedMeasure -
    (common + Measure.dirac 0).toSignedMeasure).toJordanDecomposition
  change _ ≤ ((L * (j.posPart univ).toReal - e * (j.negPart univ).toReal : ℝ) : EReal) at h
  rw [show j.posPart = Measure.dirac 1 from hp, show j.negPart = Measure.dirac 0 from hn] at h
  simpa using h

-- Adding a unit of purely singular mass at recession slope −1 lowers the energy by one.
example : ∃ hE : Sec2.IsEnergyDensity (fun c : ℝ ↦ -c),
    relaxedEnergy _ hE (0 : Measure ℕ) (asHK (Measure.dirac 1)) (by simp [energyNegative]) -
      relaxedEnergy _ hE (0 : Measure ℕ) (asHK 0) (by simp [energyNegative]) = -1 := by
  have hE : Sec2.IsEnergyDensity (fun c : ℝ ↦ -c) :=
    ⟨(concaveOn_id (convex_Ici _)).neg, by simp, continuous_id.neg.continuousWithinAt⟩
  have he : ((-1 : ℝ) : EReal) ≤ Sec2.slopeZero (fun c : ℝ ↦ -c) :=
    Sec2.coe_le_slopeZero_iff.mpr (fun _ _ ↦ by simp)
  have hL : Sec2.slopeInf (fun c : ℝ ↦ -c) ≤ ((-1 : ℝ) : EReal) :=
    Sec2.slopeInf_le_coe_iff.mpr (fun _ _ ↦ by simp)
  refine ⟨hE, le_antisymm ?_ ?_⟩
  · have h := relaxedEnergy_sub_le_jordan hE (0 : Measure ℕ) (asHK (Measure.dirac 1))
      (asHK 0) he hL
    dsimp only at h
    rw [Measure.toJordanDecomposition_toSignedMeasure_sub,
      Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
      Measure.jordanDecompositionOfToSignedMeasureSub_negPart] at h
    simpa [asHK] using h
  · have hzero : relaxedEnergy _ hE (0 : Measure ℕ) (asHK 0) (by simp [energyNegative]) = 0 := by
      simp [asHK, relaxedEnergy, energyPositive, energyNegative, singularMass]
    rw [hzero, sub_zero]
    simpa [asHK] using relaxedEnergy_mass_lower hE (0 : Measure ℕ) (asHK (Measure.dirac 1))
      (by simp [energyNegative]) he

-- The paper formulation allows the zero pair and has no support or dimension hypothesis.
example {X : Type*} [MeasurableSpace X] (reference : Measure X) [SigmaFinite reference]
    {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E) (hzero : Sec2.slopeZero E ≠ ⊥)
    (hinf : Sec2.slopeInf E ≠ ⊤) :
    let hneg := energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero reference
      (⟨0⟩ : HKMeasure X) hzero
    relaxedEnergy E hE reference ⟨0⟩ hneg - relaxedEnergy E hE reference ⟨0⟩ hneg ≤ 0 := by
  have h := (Sec7.shk_eq_energy_measures hE reference (⟨0⟩ : HKMeasure X) ⟨0⟩ rfl hzero hinf).2
  rw [Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart] at h
  simpa using h
