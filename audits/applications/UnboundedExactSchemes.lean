/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec6.ProperMinimiser
import EVIPaper.Inst.Sec7.SharpFarCut
import EVIPaper.Sec7.Exhaustion

/-! codex. The exact-scheme existence clauses of Theorems 6.7 and 7.9
on a proper base, obtained from the concrete minimiser results. -/

namespace UnboundedExactSchemes

open EVIPaper EVIPaper.Sec2 EVIPaper.Sec6 EVIPaper.Sec7 MeasureTheory

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [ProperSpace X] [SecondCountableTopology X] (m : Measure X) [SigmaFinite m]
    (hball : ∀ (x : X) (r : ℝ), m (Metric.closedBall x r) ≠ ⊤)
    {E : ℝ → ℝ} (hE : IsEnergyDensity E) {e₀ : ℝ} (he : (e₀ : EReal) ≤ slopeZero E)

include hball

/-- From every finite-energy HK datum, the step restriction of Lemma 6.6 suffices. -/
theorem hk_exact_scheme {τ : ℝ} (hτ : 0 < τ) (hstep : 0 < 1 + 2 * τ * e₀) (μ : HKMeasure X) :
    let φ := fun ν : HKMeasure X ↦ relaxedEnergy E hE m ν
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero m ν he)
    μ ∈ dom φ → ∃ U : ℕ → HKMeasure X, U 0 = μ ∧ IsMMScheme φ τ U := by
  intro φ hμ
  exact hk_exists_scheme (tightInterface_measure m hball hE he) hτ hstep hμ

/-- In the bounded-slope SHK case the energy is finite at every probability. -/
theorem shk_exact_scheme {L τ : ℝ} (hL : slopeInf E ≤ (L : EReal)) (hτ : 0 < τ)
    (hstep : 3 * τ * (L - e₀) < 1) (μ : SHKMeasure X) :
    ∃ U : ℕ → SHKMeasure X, U 0 = μ ∧ IsMMScheme (boundedSlopeSHKEnergy hE m he) τ U :=
  shk_exists_scheme (shk_minimiser_measure m hball hE he hL hτ hstep)
    (fun ν ↦ (shk_G1_of_bounded_slopes hE m he hL ν ν).1) μ

#print axioms hk_exact_scheme
#print axioms shk_exact_scheme

end UnboundedExactSchemes
