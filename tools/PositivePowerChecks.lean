/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec8.PowerEnergy

/-! Author: codex. Boundary and normalization checks for Theorem 3.8. -/

namespace PositivePowerChecks

open EVIPaper EVIPaper.Sec2 EVIPaper.Sec4 EVIPaper.Sec8 MeasureTheory
open scoped ENNReal

theorem empty_mixture {d : ℕ} (hd : 1 ≤ d) : LMSCondition d 0 (fun _ ↦ 0) := by
  simpa using lmsCondition_positivePower_sum (∅ : Finset Unit) hd
    (α := fun _ ↦ 0) (p := fun _ ↦ 1) (by simp) (by simp)

theorem linear_endpoint : LMSCondition 1 0 (fun c : ℝ ↦ c) := by
  simpa using lmsCondition_positivePower (d := 1) le_rfl (p := 1) le_rfl

theorem zero_weight {X : Type*} [MeasurableSpace X] (ref : Measure X) [SigmaFinite ref]
    (μ : HKMeasure X) (q : ℝ) : powerMoment ref 0 q μ = 0 := by
  simp [powerMoment]

private noncomputable def atom : HKMeasure ℝ := ⟨⟨Measure.dirac 0, inferInstance⟩⟩

/-- The singular part forces infinity for a noninteger superlinear power. -/
theorem singular_atom :
    powerRelaxedEnergy (α := fun _ : Unit ↦ (1 : ℝ)) (p := fun _ ↦ (3 : ℝ) / 2)
      (Measure.dirac (1 : ℝ)) (by norm_num) (by norm_num) atom = ⊤ := by
  have hsing : ¬(atom.toFiniteMeasure : Measure ℝ) ≪ Measure.dirac (1 : ℝ) := by
    intro h
    have hzero := h (s := ({0} : Set ℝ)) (by simp)
    change Measure.dirac (0 : ℝ) {0} = 0 at hzero
    simp at hzero
  rw [powerRelaxedEnergy_eq_integral _ _ _ ⟨(), by norm_num, by norm_num⟩]
  simp [hsing]

private noncomputable def weights (i : Bool) : ℝ := if i then 2 else 1
private noncomputable def degrees (i : Bool) : ℝ := if i then 3 / 2 else 2
private theorem weights_nonneg : ∀ i, 0 ≤ weights i := by intro i; cases i <;> norm_num [weights]
private theorem degrees_ge_one : ∀ i, 1 ≤ degrees i := by intro i; cases i <;> norm_num [degrees]

/-- On a unit-density probability, E = 3 and DᵣE = 2(2 + 2·3/2) = 10. -/
theorem mixed_unit_density (ν : SHKMeasure ℝ) :
    let ref : Measure ℝ := ν.toHKMeasure.toFiniteMeasure
    powerRelaxedEnergy ref weights_nonneg degrees_ge_one ν.toHKMeasure = (3 : EReal) ∧
      Sec3.radialDeriv SHKMeasure.metricCone
        (powerRelaxedEnergy ref weights_nonneg degrees_ge_one) ν = (10 : EReal) := by
  let ref : Measure ℝ := ν.toHKMeasure.toFiniteMeasure
  have hactive : ∃ i, 0 < weights i ∧ 1 < degrees i := ⟨false, by norm_num [weights], by norm_num [degrees]⟩
  have moments (a q : ℝ) : powerMoment ref a q ν.toHKMeasure = ENNReal.ofReal a := by
    unfold powerMoment
    calc
      _ = ∫⁻ _ : ℝ, ENNReal.ofReal a ∂ref := by
        apply lintegral_congr_ae
        filter_upwards [Measure.rnDeriv_self ref] with x hx
        change ENNReal.ofReal (a * (ref.rnDeriv ref x).toReal ^ q) = _
        simp [hx]
      _ = _ := by
        have hm : ref Set.univ = 1 := by change (ν.toProbabilityMeasure : Measure ℝ) Set.univ = 1; simp
        simp [hm]
  have he : powerRelaxedEnergy ref weights_nonneg degrees_ge_one ν.toHKMeasure = (3 : EReal) := by
    rw [powerRelaxedEnergy_eq _ _ _ hactive]
    have hs := (singularMass_zero_iff_ac ref ν.toHKMeasure).mpr Measure.AbsolutelyContinuous.rfl
    simp only [ite_eq_left hs, Fintype.sum_bool, moments, weights]
    norm_num
    rfl
  refine ⟨he, ?_⟩
  have hf : ν.toHKMeasure ∈ dom (powerRelaxedEnergy ref weights_nonneg degrees_ge_one) := by
    rw [mem_dom, he]
    exact EReal.coe_lt_top 3
  rw [radialDeriv_powerRelaxedEnergy ref _ _ hactive ν hf]
  simp only [Fintype.sum_bool, moments, weights, degrees]
  norm_num
  rfl

end PositivePowerChecks

#print axioms PositivePowerChecks.empty_mixture
#print axioms PositivePowerChecks.linear_endpoint
#print axioms PositivePowerChecks.zero_weight
#print axioms PositivePowerChecks.singular_atom
#print axioms PositivePowerChecks.mixed_unit_density
