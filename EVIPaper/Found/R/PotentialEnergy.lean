module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.Convexity
public import EVIPaper.Found.R.EnergyNegative

/-! Potential energy by antigravity. The sum with the relaxed internal energy and
its shared foundation are by codex. -/

@[expose] public section
noncomputable section

open MeasureTheory

namespace EVIPaper.E6

open EVIPaper.Sec2

/-- `[on actual measures]` **Extended-real potential energy `𝒱(μ) = ∫ V dμ` on `HKMeasure E`.**
Takes the real integral value when `V` is integrable against `μ`, and `+∞` otherwise (in
particular `NeverBot (potentialEnergy V)` holds unconditionally). -/
def potentialEnergy {X : Type*} [MeasurableSpace X] (V : X → ℝ) (μ : HKMeasure X) : EReal := by
  classical
  exact if Integrable V (μ.toFiniteMeasure : Measure X)
    then ((∫ x, V x ∂(μ.toFiniteMeasure : Measure X) : ℝ) : EReal)
    else ⊤

/-- `[on actual measures]` `potentialEnergy V` never takes the value `-∞` (`NeverBot`). -/
theorem potentialEnergy_ne_bot {X : Type*} [MeasurableSpace X] (V : X → ℝ) :
    NeverBot (potentialEnergy V) := by
  intro μ
  unfold potentialEnergy
  split_ifs
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot

end EVIPaper.E6

namespace EVIPaper.Sec5

open EVIPaper.Sec2

variable {X : Type*} [MeasurableSpace X] {E : ℝ → ℝ}

/-- The relaxed internal energy plus the potential integral, with a finite reference. -/
def relaxedEnergyWithPotential (hE : IsEnergyDensity E) (m : Measure X) [IsFiniteMeasure m]
    (V : X → ℝ) (ν : HKMeasure X) : EReal :=
  relaxedEnergy E hE m ν (energyNegative_ne_top_of_finite_reference hE m ν) +
    E6.potentialEnergy V ν

/-- Finiteness of the total energy implies integrability of the diffuse energy density. -/
theorem relaxedEnergyWithPotential_integrable_density (hE : IsEnergyDensity E) (m : Measure X) [IsFiniteMeasure m]
    {ν : HKMeasure X} {V : X → ℝ} (hi : Integrable V ν.toFiniteMeasure.toMeasure)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤) : Integrable (fun x ↦ E (measureDensity ν m x)) m := by
  have hn := energyNegative_ne_top_of_finite_reference hE m ν
  have hs : slopeInf E * (singularMass m ν : EReal) ≠ ⊥ := by
    rw [EReal.mul_ne_bot]
    exact ⟨Or.inl (bot_lt_slopeInf E).ne', Or.inr (by simp), Or.inr (by positivity),
      Or.inr (by simpa using singularMass_ne_top m ν)⟩
  have hp : energyPositive E m ν ≠ ⊤ := by
    intro ht
    rw [relaxedEnergyWithPotential, E6.potentialEnergy, ite_eq_left hi, relaxedEnergy, ht,
      EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hn, EReal.top_sub_coe,
      EReal.top_add_of_ne_bot hs, EReal.top_add_coe] at hfinite
    exact hfinite.false
  have hm := energyDensity_measurable hE ν m
  have hpos := integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable hp
  have hneg := integrable_toReal_of_lintegral_ne_top hm.neg.ennreal_ofReal.aemeasurable hn
  apply (hpos.sub hneg).congr
  exact ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]

/-- The finite integral terms and the extended singular cost in the total energy. -/
theorem relaxedEnergyWithPotential_eq_integrals_add_singular (hE : IsEnergyDensity E) (m : Measure X) [IsFiniteMeasure m]
    {V : X → ℝ} (ν : HKMeasure X) (hV : Integrable V ν.toFiniteMeasure.toMeasure)
    (hi : Integrable (fun x ↦ E (measureDensity ν m x)) m) :
    relaxedEnergyWithPotential hE m V ν =
      (((∫ x, E (measureDensity ν m x) ∂m) + ∫ x, V x ∂ν.toFiniteMeasure.toMeasure : ℝ) : EReal) +
        slopeInf E * (singularMass m ν : EReal) := by
  have hp : energyPositive E m ν ≠ ⊤ := ne_top_of_le_ne_top hi.hasFiniteIntegral.ne
    (lintegral_mono fun x ↦ Real.ofReal_le_enorm _)
  have hn := energyNegative_ne_top_of_finite_reference hE m ν
  rw [relaxedEnergyWithPotential, E6.potentialEnergy, ite_eq_left hV, relaxedEnergy,
    ← EReal.coe_ennreal_toReal hp, ← EReal.coe_ennreal_toReal hn, ← EReal.coe_sub,
    EReal.coe_add, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, EReal.coe_sub]
  rw [EReal.coe_sub]
  ac_rfl

end EVIPaper.Sec5
