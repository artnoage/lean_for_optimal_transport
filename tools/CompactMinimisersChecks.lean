/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec5.CompactMinimisers
import EVIPaper.Sec3.ReactionObstruction

/-! Author: codex. Boundary checks for Lemma 5.21 and exact schemes in Theorem 5.24(ii). -/

namespace CompactMinimisersChecks

open EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec5 MeasureTheory

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X] [CompactSpace X]
variable (m : Measure X) [IsFiniteMeasure m]

/-- At slope -1 the printed HK theorem applies all the way up to τ < 1/2, even from zero
or from a measure with singular mass. -/
theorem negative_linear_hk {τ : ℝ} (hτ : 0 < τ) (hhalf : τ < 1 / 2) (y : HKMeasure X) :
    let hE : IsEnergyDensity (fun c : ℝ ↦ -c) :=
      ⟨(concaveOn_id (convex_Ici 0)).neg, neg_zero, continuous_neg.continuousWithinAt⟩
    let φ := fun μ : HKMeasure X ↦ relaxedEnergy _ hE m μ
      (energyNegative_ne_top_of_finite_reference hE m μ)
    ∃ μ, IsMMStep φ τ y μ := by
  intro hE φ
  exact (cp_exist_hk m hE (a := 1) (b := 0) zero_le_one le_rfl
    (fun z _ ↦ by simp) hτ (by linarith) y).1

/-- The compact Section 5 existence field holds for Boltzmann entropy, whose initial slope
is minus infinity. -/
theorem entropy_hk_field :
    let φ := fun μ : HKMeasure X ↦ relaxedEnergy _ isEnergyDensity_mul_log m μ
      (energyNegative_ne_top_of_finite_reference isEnergyDensity_mul_log m μ)
    ∃ τe : ℝ, 0 < τe ∧ ∀ τ, 0 < τ → τ ≤ τe → ∀ y ∈ dom φ, ∃ μ, IsMMStep φ τ y μ := by
  intro φ
  obtain ⟨τe, he, h⟩ := cp_exist_hk_uniform m isEnergyDensity_mul_log
  exact ⟨τe, he, fun τ hτ ht y _ ↦ h τ hτ ht y⟩

/-- For arbitrary positive SHK steps, a finite-energy initial probability gives a minimiser
and every minimiser has energy strictly between the two infinities. -/
theorem finite_entropy_shk {τ : ℝ} (hτ : 0 < τ) (y : SHKMeasure X) :
    let φ := fun ν : SHKMeasure X ↦ relaxedEnergy _ isEnergyDensity_mul_log m ν.toHKMeasure
      (energyNegative_ne_top_of_finite_reference isEnergyDensity_mul_log m ν.toHKMeasure)
    (∃ ν, IsMMStep φ τ y ν) ∧
      (∀ ν, IsMMStep φ τ y ν → y ∈ dom φ → ⊥ < φ ν ∧ φ ν < ⊤) := by
  intro φ
  obtain ⟨hex, hfinite⟩ := cp_exist_shk m isEnergyDensity_mul_log hτ y
  exact ⟨hex, fun ν h hy ↦ ⟨bot_lt_iff_ne_bot.mpr
    (relaxedEnergy_ne_bot _ isEnergyDensity_mul_log m ν.toHKMeasure _), hfinite ν h hy⟩⟩

#print axioms negative_linear_hk
#print axioms entropy_hk_field
#print axioms finite_entropy_shk

/-- At a fixed large SHK time step the entropy scheme stays in the finite-energy domain
for every index, including its prescribed starting value. -/
theorem large_step_entropy_shk (y : SHKMeasure X) :
    let φ := fun ν : SHKMeasure X ↦ relaxedEnergy _ isEnergyDensity_mul_log m ν.toHKMeasure
      (energyNegative_ne_top_of_finite_reference isEnergyDensity_mul_log m ν.toHKMeasure)
    y ∈ dom φ → ∃ U : ℕ → SHKMeasure X, U 0 = y ∧ IsMMScheme φ 17 U ∧
      ∀ n, ⊥ < φ (U n) ∧ φ (U n) < ⊤ := by
  intro φ hy
  have hτ : (0 : ℝ) < 17 := by norm_num
  obtain ⟨U, hstart, hscheme⟩ := cp_scheme_shk m isEnergyDensity_mul_log hτ y hy
  exact ⟨U, hstart, hscheme, fun n ↦ ⟨bot_lt_iff_ne_bot.mpr
    (relaxedEnergy_ne_bot _ isEnergyDensity_mul_log m (U n).toHKMeasure _), hscheme.mem_dom hτ n⟩⟩

#print axioms large_step_entropy_shk

end CompactMinimisersChecks
