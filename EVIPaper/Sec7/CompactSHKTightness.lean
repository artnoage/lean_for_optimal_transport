module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.RadialTailCutoff
public import EVIPaper.Sec5.FiniteEnergyNodeLimit
public import EVIPaper.Sec7.SHKSchemeTightness

/-! # Uniform spherical HK tails on compact domains

The cutoff inequality passes to the actual probabilities on the closed time interval.
The constant is uniform in the initial probability and in the compact domain.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.Sec7

open MeasureTheory Set Sec2 Sec5
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X]

/-- Uniform tails as in Proposition 7.4. The radial variable may be the pullback of an
ambient norm. The bounding constant uses the derivative oscillation and time horizon. -/
def SHKFlowTightBounds (ω : ℝ) (F : ℝ → SHKMeasure X → SHKMeasure X) : Prop :=
  ∀ (x : SHKMeasure X) (T t : ℝ), t ∈ Icc 0 T →
    ∀ (g : X → ℝ), LipschitzWith 1 g → ∀ (R₀ ρ : ℝ), 0 < ρ → 2 * R₀ ≤ ρ →
      (∀ᵐ z ∂(x.toProbabilityMeasure : Measure X), g z ≤ R₀) →
      ((F t x).toProbabilityMeasure : Measure X).real {z | ρ ≤ g z} ≤
        Real.pi * shkTightK ω T ^ 2 * Real.sqrt (T * ω) / ρ

variable [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
  (m : Measure X) [SigmaFinite m] {E : ℝ → ℝ} (hE : IsEnergyDensity E) {e L : ℝ}
  (he : (e : EReal) ≤ slopeZero E) (hL : slopeInf E ≤ (L : EReal))

include hL

/-- The bounded Lipschitz cutoff inequality passes directly to the spherical flow. -/
theorem shk_flow_cutoff_of_finiteEnergyMMFlow {lam : ℝ} {F : ℝ → SHKMeasure X → SHKMeasure X}
    (hF : FiniteEnergyMMFlow (boundedSlopeSHKEnergy hE m he) lam F)
    (hex : ∀ {τ : ℝ}, 0 < τ → ∀ x ∈ dom (boundedSlopeSHKEnergy hE m he),
      ∃ U : ℕ → SHKMeasure X, U 0 = x ∧ IsMMScheme (boundedSlopeSHKEnergy hE m he) τ U)
    (x : SHKMeasure X) {T t : ℝ} (ht : t ∈ Icc 0 T) {f : X → ℝ} {A : ℝ≥0}
    (hA : LipschitzWith A f) (hf : ∀ z, f z ∈ Icc 0 1) :
    (∫ z, f z ∂((F t x).toProbabilityMeasure : Measure X)) ≤
      shkTightK (L - e) T * (∫ z, f z ∂(x.toProbabilityMeasure : Measure X)) +
        Real.pi / 2 * A * shkTightK (L - e) T ^ 2 * Real.sqrt (T * (L - e)) := by
  let ω := L - e
  have hω : 0 ≤ ω :=
    sub_nonneg.mpr (EReal.coe_le_coe_iff.mp (he.trans ((slopeZero_le_slopeInf E).trans hL)))
  let step := 1 / (21 * (ω + 1))
  have hstep : 0 < step := by dsimp [step]; positivity
  have hx := ((shk_energy_bounds_of_bounded_slopes hE m he hL x).2).trans_lt (EReal.coe_lt_top _)
  let cf := BoundedContinuousFunction.ofNormedAddCommGroup f hA.continuous 1 (fun z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf z).1]
    exact (hf z).2)
  let B := shkTightK ω T * (∫ z, f z ∂(x.toProbabilityMeasure : Measure X)) +
    Real.pi / 2 * A * shkTightK ω T ^ 2 * Real.sqrt (T * ω)
  let C := {z : SHKMeasure X | (∫ w, f w ∂(z.toProbabilityMeasure : Measure X)) ≤ B}
  have hc : IsClosed C := isClosed_le ((FiniteMeasure.continuous_integral_boundedContinuousFunction cf).comp
    (HKMeasure.continuous_toFiniteMeasure.comp SHKMeasure.lipschitzWith_toHKMeasure.continuous))
    continuous_const
  apply hF.mem_closed_of_scheme_nodes (C := C) (x := x) hx one_pos
    (fun _ hτ _ ↦ hex hτ x hx) hstep hc _ ht
  intro τ hτ hs U hu hU n hn
  have hτ' := (le_div_iff₀ (by positivity : 0 < 21 * (ω + 1))).mp hs
  have hsmall : 21 * τ * ω ≤ 1 := by nlinarith
  simpa only [C, mem_ofPred_eq, B, ω, hu] using shk_scheme_cutoff_le m hE he hL hU hτ hsmall hn hA hf

/-- Proposition 7.4 for every finite-energy scheme flow of the bounded-slope
probability energy. The energy is finite at every probability, including singular ones. -/
theorem shk_tight_of_finiteEnergyMMFlow {lam : ℝ} {F : ℝ → SHKMeasure X → SHKMeasure X}
    (hF : FiniteEnergyMMFlow (boundedSlopeSHKEnergy hE m he) lam F)
    (hex : ∀ {τ : ℝ}, 0 < τ → ∀ x ∈ dom (boundedSlopeSHKEnergy hE m he),
      ∃ U : ℕ → SHKMeasure X, U 0 = x ∧ IsMMScheme (boundedSlopeSHKEnergy hE m he) τ U) :
    SHKFlowTightBounds (L - e) F := by
  intro x T t ht g hg R₀ ρ hρ hR hinner
  have hinit := integral_radialTailCutoff_eq_zero_of_ae (x.toProbabilityMeasure : Measure X) hρ
    (hinner.mono (fun _ hz ↦ hz.trans (by linarith : R₀ ≤ ρ / 2)))
  apply shk_eq_tight_scalar hρ (real_outerMass_le_integral_radialTailCutoff _ hρ hg) hinit
  simpa only [Real.coe_toNNReal _ (by positivity : 0 ≤ 2 / ρ)] using
    shk_flow_cutoff_of_finiteEnergyMMFlow m hE he hL hF hex x ht (radialTailCutoff_lipschitzWith hρ hg)
      (fun z ↦ ⟨radialTailCutoff_nonneg ρ g z, radialTailCutoff_le_one ρ g z⟩)

end EVIPaper.Sec7
