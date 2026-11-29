/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec5.CompactMinimisers
import EVIPaper.Inst.Sec5.NoUphill

/-! codex. Boundary examples for the variational part of Lemma 5.22. -/

namespace RegularRecoveryChecks
open EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MeasureTheory Filter Set Topology

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X] [CompactSpace X] (m : Measure X) [IsFiniteMeasure m]

/-- On HK the negative linear energy allows arbitrarily negative values as the mass grows.
A bounded positive density still admits recovery in both metric and energy. -/
theorem negative_linear_recovery (hm : m univ ≠ 0) (μ : HKMeasure X)
    (hac : μ.toFiniteMeasure.toMeasure ≪ m)
    (hρ : ∀ᵐ x ∂m, 1 / 2 ≤ measureDensity μ m x ∧ measureDensity μ m x ≤ 2) :
    let hE : IsEnergyDensity (fun c : ℝ ↦ -c) :=
      ⟨(concaveOn_id (convex_Ici 0)).neg, neg_zero, continuous_neg.continuousWithinAt⟩
    let φ := fun v : HKMeasure X ↦ relaxedEnergy _ hE m v (energyNegative_ne_top_of_finite_reference hE m v)
    ∃ z : ℕ → HKMeasure X, (∀ n, metricSlope φ (z n) < ⊤) ∧ Tendsto z atTop (𝓝 μ) ∧
      Tendsto (fun n ↦ φ (z n)) atTop (𝓝 (φ μ)) := by
  intro hE φ
  obtain ⟨z, hz, hμ, hEμ⟩ := cp_recovery_hk_from_bounded_densities m hE hm
    (fun _ ↦ μ) (fun _ ↦ 1 / 2) (fun _ ↦ 2) (fun _ ↦ hac) (fun _ ↦ by norm_num)
    (fun _ ↦ hρ) tendsto_const_nhds tendsto_const_nhds
  exact ⟨z, fun n ↦ (hz n).2.2.1, hμ, hEμ⟩

/-- At coincident SHK bounds the complete recovering sequence has the prescribed density. -/
theorem shk_equal_bounds {E : ℝ → ℝ} (hE : IsEnergyDensity E) (μ : SHKMeasure X)
    (hac : μ.toProbabilityMeasure.toMeasure ≪ m)
    (hρ : ∀ᵐ x ∂m, measureDensity μ.toHKMeasure m x = 1) :
    let φ := fun v : SHKMeasure X ↦ relaxedEnergy E hE m v.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m v.toHKMeasure)
    ∃ z : ℕ → SHKMeasure X, (∀ n, (∀ᵐ x ∂m, measureDensity (z n).toHKMeasure m x = 1) ∧
      metricSlope φ (z n) < ⊤) ∧ Tendsto z atTop (𝓝 μ) ∧
      Tendsto (fun n ↦ φ (z n)) atTop (𝓝 (φ μ)) := by
  intro φ
  obtain ⟨z, hz, hμ, hEμ⟩ := cp_recovery_shk_from_bounded_densities m hE
    (fun _ ↦ μ) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ hac) (fun _ ↦ zero_lt_one)
    (fun _ ↦ le_rfl) (fun _ ↦ hρ.mono fun _ h ↦ ⟨h.ge, h.le⟩) tendsto_const_nhds tendsto_const_nhds
  exact ⟨z, fun n ↦ ⟨(hz n).2.1.mono fun _ h ↦ le_antisymm h.2 h.1, (hz n).2.2.1⟩, hμ, hEμ⟩

/-- The explicit HK estimate applies at its stated upper time endpoint. -/
theorem hk_displacement_endpoint {E : ℝ → ℝ} (hE : IsEnergyDensity E)
    (hminor : ∀ c : ℝ, 0 ≤ c → -c ≤ E c) (y : HKMeasure X) :
    let φ := fun v : HKMeasure X ↦ relaxedEnergy _ hE m v (energyNegative_ne_top_of_finite_reference hE m v)
    y ∈ dom φ → ∃ z, IsMMStep φ (1 / 8) y z ∧
      dist y z ^ 2 ≤ (1 / 2) * ((φ y).toReal + 2 * (y.toFiniteMeasure.mass : ℝ)) := by
  intro φ hy
  have hbound (c : ℝ) (hc : 0 ≤ c) : -(1 : ℝ) * c - 0 ≤ E c := by simpa using hminor c hc
  obtain ⟨z, hs⟩ := (cp_exist_hk m hE zero_le_one le_rfl hbound (by norm_num : (0 : ℝ) < 1/8)
    (by norm_num) y).1
  refine ⟨z, hs, ?_⟩
  convert (cp_recovery_displacement_hk m hE zero_le_one le_rfl hbound (by norm_num : (0 : ℝ) < 1/8)
    (by norm_num) hy hs).2 using 1
  ring

#print axioms negative_linear_recovery
#print axioms shk_equal_bounds
#print axioms hk_displacement_endpoint
end RegularRecoveryChecks
