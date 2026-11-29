/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec3.RadialEnergy
import EVIPaper.Inst.Sec8.PowerEnergy
import EVIPaper.Sec3.ReactionObstruction

/-! Boundary checks for the reference and slope hypotheses of Lemma 2.10 (`prelim:lsc`). Author: codex. -/

namespace RelaxedEnergyLSCChecks

open EVIPaper MeasureTheory EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec8

/-- The finite-reference theorem really includes a density whose initial slope is minus infinity. -/
theorem boltzmann (m : Measure ℝ) [IsFiniteMeasure m] :
    slopeZero (fun c ↦ c * Real.log c) = ⊥ ∧
    LowerSemicontinuous (fun μ : HKMeasure ℝ ↦ relaxedEnergy _ isEnergyDensity_mul_log m μ
      (energyNegative_ne_top_of_finite_reference isEnergyDensity_mul_log m μ)) ∧
    LowerSemicontinuous (fun ν : SHKMeasure ℝ ↦ relaxedEnergy _ isEnergyDensity_mul_log m ν.toHKMeasure
      (energyNegative_ne_top_of_finite_reference isEnergyDensity_mul_log m ν.toHKMeasure)) := by
  refine ⟨?_, LSC.lowerSemicontinuous_relaxedEnergy_hk_finite m isEnergyDensity_mul_log,
    LSC.lowerSemicontinuous_relaxedEnergy_shk_finite m isEnergyDensity_mul_log⟩
  apply (EReal.eq_bot_iff_forall_lt _).mpr
  intro y
  refine (slopeZero_le_quotient _ (Real.exp_pos (y - 1))).trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
  rw [Real.log_exp, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  linarith

/-- Lebesgue measure on the whole line supplies a genuinely infinite reference, including
mixtures with zero weights, no superlinear term, or no indices. -/
theorem powers_on_the_line {ι : Type*} [Fintype ι] {α p : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i) :
    (volume : Measure ℝ) Set.univ = ⊤ ∧
    LowerSemicontinuous (powerRelaxedEnergy (volume : Measure ℝ) hα hp) :=
  ⟨Real.volume_univ, lowerSemicontinuous_powerRelaxedEnergy_ball volume
    (fun _ _ ↦ measure_closedBall_lt_top.ne) hα hp⟩

/-- Finite-reference lower semicontinuity also applies when the entire base is empty. -/
theorem empty_base {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [IsEmpty X] {E : ℝ → ℝ}
    (hE : IsEnergyDensity E) (m : Measure X) :
    LowerSemicontinuous (fun μ : HKMeasure X ↦
      relaxedEnergy E hE m μ (by simp [energyNegative])) := by
  have : IsFiniteMeasure m := ⟨by simp⟩
  exact LSC.lowerSemicontinuous_relaxedEnergy_hk_finite m hE

/-- Both constants of Theorem 3.8 with Lebesgue reference on the line and exponent two. -/
theorem square_on_the_line
    (hlms : LMSSufficiency 1 (powerE (fun _ : Unit ↦ 1) (fun _ ↦ 2))
      (powerRelaxedEnergy (volume : Measure ℝ) (α := fun _ : Unit ↦ 1) (p := fun _ ↦ 2)
        (by norm_num) (by norm_num)))
    {γ : ℝ → SHKMeasure ℝ} (hγ : IsGeodesic γ) {c : ℝ}
    (h0 : powerRelaxedEnergy volume (α := fun _ : Unit ↦ 1) (p := fun _ ↦ 2)
      (by norm_num) (by norm_num) (γ 0).toHKMeasure ≤ (c : EReal))
    (h1 : powerRelaxedEnergy volume (α := fun _ : Unit ↦ 1) (p := fun _ ↦ 2)
      (by norm_num) (by norm_num) (γ 1).toHKMeasure ≤ (c : EReal)) :
    let F := powerRelaxedEnergy (volume : Measure ℝ) (α := fun _ : Unit ↦ 1) (p := fun _ ↦ 2)
      (by norm_num) (by norm_num)
    (∀ t ∈ Set.Icc (0 : ℝ) 1, F (γ t).toHKMeasure ≤ ((4 * c : ℝ) : EReal)) ∧
      IsLamConvexAlong (fun ν : SHKMeasure ℝ ↦ F ν.toHKMeasure) (-(16 * c)) γ := by
  have h := tr_powers_on_measures_of_lms_ball volume (fun _ _ ↦ measure_closedBall_lt_top.ne)
    (d := 1) le_rfl (by norm_num) (by norm_num) ⟨(), by norm_num, by norm_num⟩
    (P := 2) (by norm_num) hlms hγ h0 h1
  norm_num at h ⊢
  exact h

end RelaxedEnergyLSCChecks

#print axioms RelaxedEnergyLSCChecks.boltzmann
#print axioms RelaxedEnergyLSCChecks.powers_on_the_line
#print axioms RelaxedEnergyLSCChecks.empty_base
#print axioms RelaxedEnergyLSCChecks.square_on_the_line
