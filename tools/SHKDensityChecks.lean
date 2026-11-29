/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec5.NoUphill
import EVIPaper.Inst.Sec5.CompactMinimisers

/-! codex. Applications of the exact SHK maximum principle to compact minimisers. -/

namespace SHKDensityChecks

open EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MeasureTheory Filter Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X] [CompactSpace X]
  (m : Measure X) [IsFiniteMeasure m]

/-- An actual minimiser of the energy with a kink at density one retains the interval
[1/2,2] at step size 1000. No subgradient is supplied. -/
theorem kink_large_step (μ : SHKMeasure X) (hac : μ.toProbabilityMeasure.toMeasure ≪ m)
    (hρ : ∀ᵐ x ∂m, 1 / 2 ≤ measureDensity μ.toHKMeasure m x ∧ measureDensity μ.toHKMeasure m x ≤ 2) :
    let hE : IsEnergyDensity (fun c : ℝ ↦ max 0 (c - 1)) :=
      ⟨(convexOn_const 0 (convex_Ici 0)).sup ((convexOn_id (convex_Ici 0)).sub (concaveOn_const 1 (convex_Ici 0))),
        by norm_num, (continuous_const.max (continuous_id.sub continuous_const)).continuousWithinAt⟩
    let φ := fun z : SHKMeasure X ↦ relaxedEnergy _ hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)
    ∃ ν, IsMMStep φ 1000 μ ν ∧ ν.toProbabilityMeasure.toMeasure ≪ m ∧
      ∀ᵐ x ∂m, 1 / 2 ≤ measureDensity ν.toHKMeasure m x ∧ measureDensity ν.toHKMeasure m x ≤ 2 := by
  intro hE φ
  have ht : (0 : ℝ) < 1000 := by norm_num
  obtain ⟨ν, hs⟩ := (cp_exist_shk m hE ht μ).1
  exact ⟨ν, hs, cp_density_shk m hE ht hac hs (by norm_num) (by norm_num) hρ⟩

/-- For a probability reference, every minimiser from that reference equals the reference
as a measure, for any admissible energy density and any positive step. -/
theorem probability_reference_fixed [IsProbabilityMeasure m] {E : ℝ → ℝ} (hE : IsEnergyDensity E)
    {τ : ℝ} (hτ : 0 < τ) :
    let μ : SHKMeasure X := ⟨⟨m, inferInstance⟩⟩
    let φ := fun z : SHKMeasure X ↦ relaxedEnergy E hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)
    (∃ ν, IsMMStep φ τ μ ν) ∧ ∀ ν, IsMMStep φ τ μ ν → ν.toProbabilityMeasure.toMeasure = m := by
  intro μ φ
  refine ⟨(cp_exist_shk m hE hτ μ).1, fun ν hs ↦ ?_⟩
  have hρ : ∀ᵐ x ∂m, measureDensity μ.toHKMeasure m x = 1 := by
    filter_upwards [Measure.rnDeriv_self m] with x hx
    change (m.rnDeriv m x).toReal = 1
    simp only [hx, ENNReal.toReal_one]
  obtain ⟨hac, hbounds⟩ := cp_density_shk (μ := μ) m hE hτ (Measure.AbsolutelyContinuous.rfl)
    hs zero_lt_one le_rfl (hρ.mono fun _ h ↦ ⟨h.ge, h.le⟩)
  change ν.toHKMeasure.toFiniteMeasure.toMeasure ≪ m at hac
  have hdec := measureDensity_decomposition ν.toHKMeasure m
  rw [Measure.singularPart_eq_zero_of_ac hac, zero_add] at hdec
  apply hdec.trans
  calc
    _ = m.withDensity (fun _ ↦ (1 : ℝ≥0∞)) := by
      apply withDensity_congr_ae
      filter_upwards [hbounds] with x hx
      rw [le_antisymm hx.2 hx.1, ENNReal.ofReal_one]
    _ = m := by simp

/-- A run may change from a short step to a large one. The initial band and the band
after the second genuine compact minimisation agree. -/
theorem two_sizes {E : ℝ → ℝ} (hE : IsEnergyDensity E) (μ : SHKMeasure X)
    (hac : μ.toProbabilityMeasure.toMeasure ≪ m)
    (hband : ∀ᵐ x ∂m, 1 / 2 ≤ measureDensity μ.toHKMeasure m x ∧ measureDensity μ.toHKMeasure m x ≤ 3) :
    let φ := fun z : SHKMeasure X ↦ relaxedEnergy _ hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)
    ∃ v : ℕ → SHKMeasure X, v 0 = μ ∧ IsMMStep φ (1/100) μ (v 1) ∧ IsMMStep φ 1000 (v 1) (v 2) ∧
      ∀ n ≤ 2, (v n).toProbabilityMeasure.toMeasure ≪ m ∧
        ∀ᵐ x ∂m, 1 / 2 ≤ measureDensity (v n).toHKMeasure m x ∧ measureDensity (v n).toHKMeasure m x ≤ 3 := by
  intro φ
  obtain ⟨ν, hν⟩ := (cp_exist_shk m hE (by norm_num : (0 : ℝ) < 1/100) μ).1
  obtain ⟨η, hη⟩ := (cp_exist_shk m hE (by norm_num : (0 : ℝ) < 1000) ν).1
  let v : ℕ → SHKMeasure X := fun j ↦ if j = 0 then μ else if j = 1 then ν else η
  let τ : ℕ → ℝ := fun j ↦ if j = 0 then 1/100 else 1000
  have ht (j : ℕ) (_ : j < 2) : 0 < τ j := by unfold τ; split <;> norm_num
  have hs (j : ℕ) (hj : j < 2) : IsMMStep φ (τ j) (v j) (v (j+1)) := by
    interval_cases j
    · exact hν
    · exact hη
  exact ⟨v, rfl, hν, hη, cp_density_shk_iter m hE τ ht v hac hs (by norm_num) (by norm_num) hband⟩

#print axioms kink_large_step
#print axioms probability_reference_fixed
#print axioms two_sizes

end SHKDensityChecks
