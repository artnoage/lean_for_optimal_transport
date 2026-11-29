/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. A directed measurable exhaustion for which both checkpoint 4m
recovery conclusions fail, with Lebesgue reference and the linear energy density. -/

namespace Codex.DirectedExhaustion

open EVIPaper MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Lebesgue probability on the closed unit interval, viewed as a measure on the line. -/
noncomputable def intervalProbability : HKMeasure ℝ :=
  ⟨⟨volume.restrict (Icc 0 1), ⟨by simp [Real.volume_Icc]⟩⟩⟩

theorem interval_mass : (intervalProbability.toFiniteMeasure : Measure ℝ) univ = 1 := by
  simp [intervalProbability, Real.volume_Icc]

/-- Inclusion makes finite subsets a directed set, and their union is the whole line. -/
theorem finite_exhaustion :
    Directed (· ≤ ·) (id : Finset ℝ → Finset ℝ) ∧
    Monotone (fun s : Finset ℝ ↦ (s : Set ℝ)) ∧
    (∀ s : Finset ℝ, MeasurableSet (s : Set ℝ)) ∧
    (⋃ s : Finset ℝ, (s : Set ℝ)) = univ := by
  refine ⟨fun i j ↦ ⟨i ⊔ j, le_sup_left, le_sup_right⟩, fun _ _ h ↦ h,
    fun s ↦ s.finite_toSet.measurableSet, ?_⟩
  exact eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨{x}, by simp⟩

theorem restrict_finite (s : Finset ℝ) :
    intervalProbability.toFiniteMeasure.restrict (s : Set ℝ) = 0 := by
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.restrict_measure_eq, FiniteMeasure.toMeasure_zero]
  apply Measure.restrict_eq_zero.mpr
  change volume.restrict (Icc (0 : ℝ) 1) (s : Set ℝ) = 0
  exact le_zero_iff.mp ((Measure.restrict_le_self (s : Set ℝ)).trans_eq (s.finite_toSet.measure_zero volume))

theorem distance_fails :
    ¬ Tendsto (fun s : Finset ℝ ↦
      hkDistance intervalProbability ⟨intervalProbability.toFiniteMeasure.restrict (s : Set ℝ)⟩)
      atTop (𝓝 0) := by
  intro h
  simp_rw [restrict_finite, hkDistance_zero_right, interval_mass, ENNReal.toReal_one,
    Real.sqrt_one] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

theorem index_not_countably_generated :
    ¬ IsCountablyGenerated (atTop : Filter (Finset ℝ)) := by
  intro h
  let := h
  exact distance_fails (hkDistance_tendsto_restrict intervalProbability
    finite_exhaustion.2.1 finite_exhaustion.2.2.1 finite_exhaustion.2.2.2)

theorem linear_density : Sec2.IsEnergyDensity (fun c : ℝ ↦ c) :=
  ⟨convexOn_id (convex_Ici _), rfl, continuous_id.continuousWithinAt⟩

private theorem one_le_zero_slope :
    ((1 : ℝ) : EReal) ≤ Sec2.slopeZero (fun c : ℝ ↦ c) :=
  Sec2.coe_le_slopeZero_iff.mpr (fun c _ ↦ by simp)

private theorem recession_one : Sec2.slopeInf (fun c : ℝ ↦ c) = ((1 : ℝ) : EReal) := by
  refine le_antisymm (Sec2.slopeInf_le_coe_iff.mpr (fun c _ ↦ by simp)) ?_
  simpa using Sec2.quotient_le_slopeInf (fun c : ℝ ↦ c) one_pos

theorem linear_guard (μ : HKMeasure ℝ) : energyNegative (fun c : ℝ ↦ c) volume μ ≠ ⊤ :=
  energyNegative_ne_top_of_le_slopeZero _ rfl _ _ one_le_zero_slope

theorem linear_energy_is_mass (μ : HKMeasure ℝ) :
    relaxedEnergy (fun c : ℝ ↦ c) linear_density volume μ (linear_guard μ) =
      (((μ.toFiniteMeasure : Measure ℝ) univ).toReal : EReal) := by
  rw [relaxedEnergy_shift linear_density volume μ _ one_le_zero_slope, recession_one]
  rw [← EReal.coe_sub]
  simp [energyPositive]

theorem energy_fails :
    ¬ Tendsto (fun s : Finset ℝ ↦ relaxedEnergy (fun c : ℝ ↦ c) linear_density volume
      ⟨intervalProbability.toFiniteMeasure.restrict (s : Set ℝ)⟩ (linear_guard _)) atTop
      (𝓝 (relaxedEnergy (fun c : ℝ ↦ c) linear_density volume intervalProbability
        (linear_guard _))) := by
  intro h
  simp only [linear_energy_is_mass, restrict_finite, FiniteMeasure.toMeasure_zero,
    Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, EReal.coe_zero, interval_mass,
    ENNReal.toReal_one, EReal.coe_one] at h
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

#print axioms finite_exhaustion
#print axioms restrict_finite
#print axioms distance_fails
#print axioms index_not_countably_generated
#print axioms linear_energy_is_mass
#print axioms energy_fails

end Codex.DirectedExhaustion
