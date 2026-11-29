/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec5.NoUphill
import EVIPaper.Sec5.RecoveryDensityClass

/-! Author: codex. Boundary examples for full HK and SHK recovery in Lemma 5.22. -/

namespace FullRecoveryChecks

open EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 Filter MeasureTheory Set Topology
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompactSpace X] (m : Measure X) [IsFiniteMeasure m] [m.IsOpenPosMeasure]
  {E : ℝ → ℝ} (hE : IsEnergyDensity E)

/-- A unit point mass is singular for an atomless reference. Its energy is infinite exactly
at infinite recession, while every recovering measure has finite energy and finite slope. -/
theorem singular_dirac_recovery [NullSingletonClass m] (x : X) :
    let μ : HKMeasure X := ⟨⟨Measure.dirac x, inferInstance⟩⟩
    let φ := fun v : HKMeasure X ↦ relaxedEnergy E hE m v
      (energyNegative_ne_top_of_finite_reference hE m v)
    μ.toFiniteMeasure.toMeasure ⟂ₘ m ∧
      (Sec2.slopeInf E = ⊤ → φ μ = ⊤) ∧ (Sec2.slopeInf E ≠ ⊤ → φ μ < ⊤) ∧
      ∃ z : ℕ → HKMeasure X, (∀ n, (z n).toFiniteMeasure.toMeasure ≪ m ∧
        φ (z n) < ⊤ ∧ metricSlope φ (z n) < ⊤) ∧
        Tendsto z atTop (𝓝 μ) ∧ Tendsto (fun n ↦ φ (z n)) atTop (𝓝 (φ μ)) := by
  intro μ φ
  have hsing : μ.toFiniteMeasure.toMeasure ⟂ₘ m := mutuallySingular_dirac x m
  refine ⟨hsing, ?_, ?_, ?_⟩
  · intro htop
    have hmass : singularMass m μ = 1 := by
      rw [singularMass, Measure.singularPart_eq_self.mpr hsing]
      exact (measure_univ : Measure.dirac x univ = 1)
    have hn := energyNegative_ne_top_of_finite_reference hE m μ
    have hk : (energyPositive E m μ : EReal) - (energyNegative E m μ : EReal) ≠ ⊥ := by
      simp [sub_eq_add_neg, hn]
    change relaxedEnergy E hE m μ hn = ⊤
    rw [relaxedEnergy, htop, EReal.top_mul_coe_ennreal (by simp [hmass]),
      EReal.add_top_of_ne_bot hk]
  · intro hr
    exact (relaxedEnergy_mass_upper hE m μ (EReal.coe_toReal hr (Sec2.bot_lt_slopeInf E).ne').ge
      _).trans_lt (EReal.coe_lt_top _)
  · obtain ⟨z, hz, hμ, hφ⟩ := cp_recovery_hk m hE μ
    refine ⟨z, fun n ↦ ?_, hμ, hφ⟩
    obtain ⟨j, hj⟩ := (hz n).1
    exact ⟨hj.1, recoveryDensityClass_energy_lt_top m hE hj, (hz n).2⟩

/-- A single upper bound survives at every recovery index. Each recovering density
also has a strictly positive lower bound even if the input vanishes on a set. -/
theorem shk_keeps_upper_bound (μ : SHKMeasure X) (M : ℝ)
    (hac : μ.toProbabilityMeasure.toMeasure ≪ m)
    (hcap : ∀ᵐ x ∂m, measureDensity μ.toHKMeasure m x ≤ M) :
    let φ := fun v : SHKMeasure X ↦ relaxedEnergy E hE m v.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m v.toHKMeasure)
    ∃ z : ℕ → SHKMeasure X, (∀ n, (∃ a : ℝ, 0 < a ∧
        ∀ᵐ x ∂m, a ≤ measureDensity (z n).toHKMeasure m x ∧
          measureDensity (z n).toHKMeasure m x ≤ M) ∧ metricSlope φ (z n) < ⊤) ∧
      Tendsto z atTop (𝓝 μ) ∧ Tendsto (fun n ↦ φ (z n)) atTop (𝓝 (φ μ)) := by
  intro φ
  obtain ⟨z, hz, hμ, hφ⟩ := cp_recovery_shk_density_cap m hE μ hac hcap
  refine ⟨z, fun n ↦ ?_, hμ, hφ⟩
  obtain ⟨j, hj⟩ := (hz n).1
  refine ⟨⟨1 / ((j : ℝ) + 2), by positivity, ?_⟩, (hz n).2.1⟩
  filter_upwards [hj.2, (hz n).2.2] with x hb hc
  exact ⟨hb.1, hc⟩

/-- Full HK recovery also applies on the empty base, where even a full-support reference
has zero total mass and the unique point has metric slope zero. -/
theorem hk_empty_base [IsEmpty X] (μ : HKMeasure X) :
    let φ := fun v : HKMeasure X ↦ relaxedEnergy E hE m v
      (energyNegative_ne_top_of_finite_reference hE m v)
    m univ = 0 ∧ recoveryDensityClass m 0 μ ∧ metricSlope φ μ = 0 ∧
      ∃ z : ℕ → HKMeasure X, (∀ n, z n = μ) ∧ Tendsto z atTop (𝓝 μ) ∧
        Tendsto (fun n ↦ φ (z n)) atTop (𝓝 (φ μ)) := by
  intro φ
  obtain ⟨z, _, hμ, hφ⟩ := cp_recovery_hk m hE μ
  refine ⟨?_, recoveryDensityClass_of_isEmpty m 0 μ,
    metricSlope_relaxedEnergy_eq_zero_of_isEmpty m hE μ, z, ?_, hμ, hφ⟩
  · simp [show m = 0 from Subsingleton.elim _ _]
  · intro n
    exact HKMeasure.equiv.injective (FiniteMeasure.toMeasure_injective (Subsingleton.elim _ _))

#print axioms singular_dirac_recovery
#print axioms shk_keeps_upper_bound
#print axioms hk_empty_base

end FullRecoveryChecks
