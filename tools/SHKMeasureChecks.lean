/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. Applications of the probability sphere, its metric cone and radial energy. -/

open EVIPaper MeasureTheory Set
open scoped NNReal ENNReal

-- The empty base admits the angular metric, but cannot represent the zero measure by a ray.
example : Nonempty (MetricSpace (SHKMeasure Empty)) ∧
    ¬ Nonempty (Sec2.MetricCone (SHKMeasure Empty) (HKMeasure Empty)) := by
  refine ⟨⟨inferInstance⟩, ?_⟩
  rintro ⟨K⟩
  obtain ⟨_, ν, _, _⟩ := K.exists_rep ⟨0⟩
  exact not_nonempty_empty (SHKMeasure.nonempty_iff.mp ⟨ν⟩)

section
variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X]

-- Both formulas for the angle in (2.7) and both chord bounds in (2.8).
example (μ ν : SHKMeasure X) :
    let D := hkDistance μ.toHKMeasure ν.toHKMeasure
    dist μ ν = Real.arccos (1 - D ^ 2 / 2) ∧ dist μ ν = 2 * Real.arcsin (D / 2) ∧
      D ≤ dist μ ν ∧ dist μ ν ≤ Real.pi / (2 * Real.sqrt 2) * D ∧ dist μ ν ≤ Real.pi / 2 :=
  ⟨SHKMeasure.dist_eq_arccos μ ν, SHKMeasure.sphere.dist_eq_two_arcsin μ ν,
    SHKMeasure.sphere.dist_toM_le μ ν, SHKMeasure.sphere.dist_le_mul_dist_toM μ ν,
    SHKMeasure.sphere.dist_le_pi_div_two μ ν⟩

-- Zero tail gives exact recovery in SHK for any measurable set of full probability.
example (ν : SHKMeasure X) {s : Set X} (hs : MeasurableSet s)
    (ht : (ν.toProbabilityMeasure : Measure X) sᶜ = 0) :
    ν.normalizedRestrict hs (ht.trans_lt zero_lt_one) = ν := by
  apply Eq.symm
  have bound := (Sec2.prelim_eq_truncSHK ν hs (ht.trans_lt zero_lt_one)).1
  simpa only [ht, ENNReal.toReal_zero, Real.sqrt_zero, Real.arcsin_zero, dist_le_zero] using bound

-- The nonzero normalization formula uses the ordinary normalized finite measure.
example [Nonempty X] (ν : SHKMeasure X) (μ : HKMeasure X) (hm : μ.toFiniteMeasure ≠ 0) :
    let M := ((μ.toFiniteMeasure : Measure X) univ).toReal
    2 * Real.sqrt M * Real.cos (dist ν ⟨μ.toFiniteMeasure.normalize⟩) =
      1 + M - hkDistance ν.toHKMeasure μ ^ 2 := by
  dsimp only
  rw [SHKMeasure.cos_dist_normalize ν μ hm]
  have hp : 0 < ((μ.toFiniteMeasure : Measure X) univ).toReal := by
    change 0 < (μ.toFiniteMeasure.mass : ℝ)
    exact_mod_cast pos_iff_ne_zero.mpr (μ.toFiniteMeasure.mass_nonzero_iff.mpr hm)
  field_simp

-- The polar representation includes zero and yields geodesics along probability rays.
example [Nonempty X] (μ : HKMeasure X) (ν : SHKMeasure X) :
    (∃ (r : ℝ) (η : SHKMeasure X), 0 ≤ r ∧
      (⟨(r ^ 2).toNNReal • η.toHKMeasure.toFiniteMeasure⟩ : HKMeasure X) = μ) ∧
    Sec2.IsGeodesic (fun t : ℝ ↦ SHKMeasure.metricCone.scale (1 + t * (3 - 1)) ν) :=
  ⟨SHKMeasure.metricCone.exists_rep μ,
    SHKMeasure.metricCone.isGeodesic_ray ν (by norm_num) (by norm_num)⟩

-- Radius four corresponds to mass sixteen, whereas four times a probability has squared radius four.
example [Nonempty X] (ν : SHKMeasure X) :
    hkDistance (SHKMeasure.metricCone.scale 4 ν) ⟨0⟩ ^ 2 = 16 ∧
    hkDistance (⟨(4 : ℝ≥0) • ν.toHKMeasure.toFiniteMeasure⟩ : HKMeasure X) ⟨0⟩ ^ 2 = 4 := by
  constructor
  · rw [SHKMeasure.metricCone_scale, hkDistance_zero_right_sq]
    change (((((4 : ℝ) ^ 2).toNNReal) • (ν.toProbabilityMeasure : Measure X)) univ).toReal = 16
    norm_num
  · rw [hkDistance_zero_right_sq]
    change (((4 : ℝ≥0) • (ν.toProbabilityMeasure : Measure X)) univ).toReal = 4
    simp

-- The midpoint formula is conditional only on the supplied geodesic, also on an empty base.
example (γ : ℝ → HKMeasure X) (hγ : Sec2.IsGeodesic γ) :
    (((γ (1 / 2)).toFiniteMeasure : Measure X) univ).toReal =
      ((((γ 0).toFiniteMeasure : Measure X) univ).toReal +
        (((γ 1).toFiniteMeasure : Measure X) univ).toReal) / 2 -
        hkDistance (γ 0) (γ 1) ^ 2 / 4 := by
  rw [Sec2.prelim_eq_mass_measures hγ (t := 1 / 2) (by constructor <;> norm_num)]
  ring
end

-- Removing one of two equally weighted atoms gives the positive-tail distance bound in (2.32).
example :
    let ν : SHKMeasure ℕ := ⟨(ProbabilityTheory.bernoulliMeasure 0 1
      (⟨1 / 2, by norm_num⟩ : unitInterval)).toProbabilityMeasure⟩
    ∃ h : (ν.toProbabilityMeasure : Measure ℕ) ({1} : Set ℕ)ᶜ < 1,
      dist ν (ν.normalizedRestrict (measurableSet_singleton 1) h) ≤
        Real.arcsin (Real.sqrt (1 / 2)) := by
  intro ν
  have hs := measurableSet_singleton (1 : ℕ)
  have ht : ((ν.toProbabilityMeasure : Measure ℕ) ({1} : Set ℕ)ᶜ).toReal = 1 / 2 := by
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    change (ProbabilityTheory.bernoulliMeasure 0 1 p).real ({1} : Set ℕ)ᶜ = 1 / 2
    rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem p hs.compl
      (by simp) (by simp)]
  have hp : (ν.toProbabilityMeasure : Measure ℕ) ({1} : Set ℕ)ᶜ < 1 :=
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mp (by rw [ht]; norm_num)
  exact ⟨hp, by simpa only [ht] using (Sec2.prelim_eq_truncSHK ν hs hp).1⟩

-- Finite reference gives a total energy for E(c) = -√c even at infinite negative initial slope.
example (reference : Measure ℝ) [IsFiniteMeasure reference] :
    ∃ hE : Sec2.IsEnergyDensity (fun c ↦ -Real.sqrt c),
      Sec3.RadialGrowthBound SHKMeasure.metricCone
        (fun μ ↦ relaxedEnergy _ hE reference μ
          (energyNegative_ne_top_of_finite_reference hE reference μ)) 0 := by
  refine ⟨⟨Real.strictConcaveOn_sqrt.concaveOn.neg, by simp,
    Real.continuous_sqrt.neg.continuousWithinAt⟩, ?_⟩
  apply Sec3.radialGrowthBound_relaxedEnergy
  exact Sec2.slopeInf_le_coe_iff.mpr (fun c _ ↦ by simp)

-- A lower slope bound supplies the guard for Lebesgue measure on the full real line.
-- The upper recession bound may be negative.
example : ∃ (hE : Sec2.IsEnergyDensity (fun c : ℝ ↦ -c))
    (hn : ∀ μ : HKMeasure ℝ, energyNegative (fun c ↦ -c) volume μ ≠ ⊤),
    Sec3.RadialGrowthBound SHKMeasure.metricCone
      (fun μ ↦ relaxedEnergy _ hE volume μ (hn μ)) (-1) := by
  have hE : Sec2.IsEnergyDensity (fun c : ℝ ↦ -c) :=
    ⟨(concaveOn_id (convex_Ici _)).neg, by simp, continuous_id.neg.continuousWithinAt⟩
  have hlo : ((-1 : ℝ) : EReal) ≤ Sec2.slopeZero (fun c : ℝ ↦ -c) :=
    Sec2.coe_le_slopeZero_iff.mpr (fun c _ ↦ by simp)
  have hup : Sec2.slopeInf (fun c : ℝ ↦ -c) ≤ ((-1 : ℝ) : EReal) :=
    Sec2.slopeInf_le_coe_iff.mpr (fun c _ ↦ by simp)
  exact ⟨hE, fun μ ↦ energyNegative_ne_top_of_le_slopeZero _ hE.map_zero volume μ hlo,
    Sec3.radialGrowthBound_relaxedEnergy hE volume hup _⟩
