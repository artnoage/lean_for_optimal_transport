module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.RadialTailCutoff
public import EVIPaper.Sec5.FiniteEnergyNodeLimit
public import EVIPaper.Sec6.HKSchemeTightness

/-! # Uniform mass, energy and tail bounds for HK flows

Proposition 6.3 uses one exact mesh per observation time. Narrow continuity applies to
the cutoff integral even when the limiting measure charges the boundary of the ball.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.Sec6

open MeasureTheory Set Sec2 Sec5
open scoped NNReal BoundedContinuousFunction

variable {X : Type*} [MeasurableSpace X]

/-- The three conclusions of Proposition 6.3 on an intrinsic domain. The height can be
the norm of the image in the ambient space, and the outer level includes equality. -/
def HKFlowTightBounds (φ : HKMeasure X → EReal) (e : ℝ)
    (F : ℝ → HKMeasure X → HKMeasure X) [MetricSpace X] : Prop :=
  ∀ x ∈ dom φ, ∀ T t : ℝ, t ∈ Icc 0 T →
    let M : ℝ := x.toFiniteMeasure.mass
    let K := hkTightK e T
    let D := hkTightD e T (φ x).toReal M
    let y := F t x
    (y.toFiniteMeasure.mass : ℝ) ≤ K * M ∧
    ((-max (-e) 0 * K * M : ℝ) : EReal) ≤ φ y ∧ φ y ≤ φ x ∧
    ∀ (g : X → ℝ), LipschitzWith 1 g → ∀ (R₀ ρ : ℝ), 0 < ρ → 2 * R₀ ≤ ρ →
      (∀ᵐ z ∂x.toFiniteMeasure.toMeasure, g z ≤ R₀) →
      y.toFiniteMeasure.toMeasure.real {z | ρ ≤ g z} ≤
        Real.pi * (K ^ 2 * Real.sqrt K) * Real.sqrt (M * T * D) / ρ

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
  (m : Measure X) [SigmaFinite m] {E : ℝ → ℝ} (hE : IsEnergyDensity E)
  {e : ℝ} (he : (e : EReal) ≤ slopeZero E)

local notation "Φ" => (fun μ : HKMeasure X ↦ relaxedEnergy E hE m μ
  (energyNegative_ne_top_of_le_slopeZero E hE.map_zero m μ he))

/-- Passage to the flow in Proposition 6.3. All minimizing steps are admissible, so a
finite-energy initial measure may be used directly. -/
theorem hk_tight_of_finiteEnergyMMFlow {lam : ℝ} {F : ℝ → HKMeasure X → HKMeasure X}
    (hF : FiniteEnergyMMFlow Φ lam F) (hlsc : LowerSemicontinuous Φ)
    {τe : ℝ} (hτe : 0 < τe) (hex : ∀ {τ : ℝ}, 0 < τ → τ ≤ τe → ∀ x ∈ dom Φ,
      ∃ U : ℕ → HKMeasure X, U 0 = x ∧ IsMMScheme Φ τ U) : HKFlowTightBounds Φ e F := by
  intro x hx T t ht
  let a := max (-e) 0
  have ha : 0 ≤ a := le_max_right _ _
  let step := 1 / (10 * (a + 1))
  have hstep : 0 < step := by dsimp [step]; positivity
  have hsmall {τ : ℝ} (hτ : 0 < τ) (hs : τ ≤ step) : τ * a ≤ 1 / 10 := by
    have h := (le_div_iff₀ (by positivity : 0 < 10 * (a + 1))).mp hs
    nlinarith
  have hclosed {C : Set (HKMeasure X)} (hc : IsClosed C)
      (hn : ∀ τ : ℝ, 0 < τ → τ * a ≤ 1 / 10 → ∀ U : ℕ → HKMeasure X, U 0 = x →
        IsMMScheme Φ τ U → ∀ n : ℕ, (n : ℝ) * τ ≤ T → U n ∈ C) : F t x ∈ C :=
    hF.mem_closed_of_scheme_nodes hx hτe (fun _ hτ hτ' ↦ hex hτ hτ' x hx) hstep hc
      (fun τ hτ hs ↦ hn τ hτ (hsmall hτ hs)) ht
  have hm : ((F t x).toFiniteMeasure.mass : ℝ) ≤ hkTightK e T * x.toFiniteMeasure.mass := by
    apply hclosed (C := {z | (z.toFiniteMeasure.mass : ℝ) ≤ hkTightK e T * x.toFiniteMeasure.mass})
    · exact isClosed_le (NNReal.continuous_coe.comp
        (FiniteMeasure.continuous_mass.comp HKMeasure.continuous_toFiniteMeasure)) continuous_const
    · intro τ hτ hs U hu hU n hn
      simpa only [mem_ofPred_eq, hu] using hk_scheme_mass_le m hE he hU hτ hs hn
  have hupper : Φ (F t x) ≤ Φ x := by
    apply hclosed (C := Φ ⁻¹' Iic (Φ x)) (hlsc.isClosed_preimage _)
    intro τ hτ _ U hu hU n _
    simpa only [mem_preimage, mem_Iic, hu] using hU.energy_le_init hτ n
  refine ⟨hm, ?_, hupper, ?_⟩
  · have hlo := relaxedEnergy_mass_lower hE m (F t x)
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero m (F t x) he) he
    rw [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] at hlo
    apply le_trans (EReal.coe_le_coe_iff.mpr ?_) hlo
    calc
      _ = -a * (hkTightK e T * x.toFiniteMeasure.mass)  := by dsimp [a]; ring
      _ ≤ -a * (F t x).toFiniteMeasure.mass := mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr ha)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [a]; linarith [le_max_left (-e) 0])
        (F t x).toFiniteMeasure.mass.coe_nonneg
  · intro g hg R₀ ρ hρ hR hinner
    let f := radialTailCutoff ρ g
    have hinit := integral_radialTailCutoff_eq_zero_of_ae x.toFiniteMeasure.toMeasure hρ
      (hinner.mono (fun _ hz ↦ hz.trans (by linarith : R₀ ≤ ρ / 2)))
    apply hk_eq_tail_scalar hρ (real_outerMass_le_integral_radialTailCutoff _ hρ hg) hinit
    let B := hkTightK e T * (∫ z, f z ∂x.toFiniteMeasure.toMeasure) +
      Real.pi / 2 * (2 / ρ) * (hkTightK e T ^ 2 * Real.sqrt (hkTightK e T)) *
        Real.sqrt (x.toFiniteMeasure.mass * T *
          hkTightD e T (Φ x).toReal x.toFiniteMeasure.mass)
    apply hclosed (C := {z | (∫ w, f w ∂z.toFiniteMeasure.toMeasure) ≤ B})
    · exact isClosed_le ((continuous_integral_radialTailCutoff hρ hg).comp
        HKMeasure.continuous_toFiniteMeasure) continuous_const
    · intro τ hτ hs U hu hU n hn
      have h := hk_scheme_cutoff_le m hE he hU hτ hs hn (radialTailCutoff_lipschitzWith hρ hg)
        (fun w ↦ ⟨radialTailCutoff_nonneg ρ g w, radialTailCutoff_le_one ρ g w⟩)
      simpa only [mem_ofPred_eq, f, B, hu, Real.coe_toNNReal _ (by positivity : 0 ≤ 2 / ρ)] using h

end EVIPaper.Sec6
