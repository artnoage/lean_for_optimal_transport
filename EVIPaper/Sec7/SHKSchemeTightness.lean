module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec7.MeasurePlanGrowthNormalization
public import EVIPaper.Sec7.Exhaustion

/-!
# Cutoff estimates for exact spherical HK schemes

The discrete form of Proposition `shk:tight` uses the actual probability measures and
the printed factor `exp (7 ω T)`. Its iteration also applies to energies with bounded
densities when the same one-step estimate and action bound are available.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.Sec7

open MeasureTheory Set EVIPaper.Sec2 EVIPaper.Sec6
open scoped NNReal ENNReal

/-- The growth factor `K_{T,ω}` of `shk:eq-mt`. -/
noncomputable def shkTightK (ω T : ℝ) : ℝ := Real.exp (7 * ω * T)

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X] {U : ℕ → SHKMeasure X} {n : ℕ} {τ T : ℝ}

/-- Iterate the one-step cutoff inequality for probabilities on an arbitrary mesh with
action at most `2τω`. This form also covers powers with `ω = E'(M)` at a density bound. -/
theorem shk_scheme_cutoff_of_onestep {ω : ℝ} (hτ : 0 < τ) (hω : 0 ≤ ω)
    (hsmall : 21 * τ * ω ≤ 1) (hn : (n : ℝ) * τ ≤ T)
    {f : X → ℝ} {A : ℝ≥0} (hf : ∀ x, 0 ≤ f x)
    (hstep : ∀ j < n, let k := (1 - 3 * τ * ω)⁻¹
      (∫ x, f x ∂((U (j + 1)).toProbabilityMeasure : Measure X)) ≤
        k ^ 2 * (∫ x, f x ∂((U j).toProbabilityMeasure : Measure X)) +
          Real.pi / (2 * Real.sqrt 2) * A * Real.sqrt (k ^ 3) * dist (U j) (U (j + 1)))
    (haction : ∑ j ∈ Finset.range n, dist (U j) (U (j + 1)) ^ 2 ≤ 2 * τ * ω) :
    (∫ x, f x ∂((U n).toProbabilityMeasure : Measure X)) ≤
      shkTightK ω T * (∫ x, f x ∂((U 0).toProbabilityMeasure : Measure X)) +
        Real.pi / 2 * A * shkTightK ω T ^ 2 * Real.sqrt (T * ω) := by
  let k := (1 - 3 * τ * ω)⁻¹
  have hT : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg n) hτ.le).trans hn
  have hK : 1 ≤ shkTightK ω T := Real.one_le_exp (by positivity)
  have hm₀ : 0 ≤ ∫ x, f x ∂((U 0).toProbabilityMeasure : Measure X) := integral_nonneg hf
  obtain rfl | hnpos := Nat.eq_zero_or_pos n
  · exact (le_mul_of_one_le_left hm₀ hK).trans (le_add_of_nonneg_right (by positivity))
  have hτT : τ ≤ T :=
    (le_mul_of_one_le_left hτ.le (by exact_mod_cast hnpos : (1 : ℝ) ≤ n)).trans hn
  obtain ⟨hpow, hden⟩ := shk_growth_pow_le hτ hω hsmall hn
  have hk : 0 ≤ k := (inv_pos.mpr hden).le
  have hk₁ : 1 ≤ k := (one_le_inv₀ hden).2 (by nlinarith [mul_nonneg hτ.le hω])
  have hpow₁ := (shk_growth_pow_le (n := 1) hτ hω hsmall (by simpa using hτT)).1
  have hk₃ : k * Real.sqrt k ≤ shkTightK ω T := calc
    _ ≤ k * k := mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (.inr hk₁)) hk
    _ ≤ _ := by simpa only [k, pow_one, Nat.mul_one, sq, shkTightK] using hpow₁
  apply shk_eq_mt (h := fun j ↦ dist (U j) (U (j + 1))) hk A.coe_nonneg hK hω
    _ hm₀ (fun _ _ ↦ dist_nonneg) hpow hk₃ haction hn
  intro j hj
  have hs := hstep j hj
  have hsqrt : Real.sqrt (k ^ 3) = k * Real.sqrt k := by
    rw [show k ^ 3 = k ^ 2 * k by ring, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]
  change _ ≤ k ^ 2 * _ + Real.pi / (2 * Real.sqrt 2) * A * Real.sqrt (k ^ 3) * _ at hs
  simpa only [hsqrt, Real.sqrt_one, mul_one] using hs

variable (m : Measure X) [SigmaFinite m] {E : ℝ → ℝ} (hE : IsEnergyDensity E) {e L : ℝ}
  (he : (e : EReal) ≤ slopeZero E) (hL : slopeInf E ≤ (L : EReal))

include hL

/-- With bounded endpoint slopes the discrete action is at most `2τ(L-e)` for every
exact scheme and every number of steps. -/
theorem shk_scheme_action_le (hU : IsMMScheme (boundedSlopeSHKEnergy hE m he) τ U)
    (hτ : 0 < τ) (n : ℕ) :
    ∑ j ∈ Finset.range n, dist (U j) (U (j + 1)) ^ 2 ≤ 2 * τ * (L - e) := by
  have hbot : NeverBot (boundedSlopeSHKEnergy hE m he) :=
    fun μ ↦ relaxedEnergy_ne_bot E hE m μ.toHKMeasure _
  apply shk_eq_action hU hτ hbot _ _ n
  · intro μ
    have hb := shk_energy_bounds_of_bounded_slopes hE m he hL μ
    exact coe_le_toReal hb.1 (hb.2.trans_lt (EReal.coe_lt_top _))
  · intro μ
    exact toReal_le_of_le_coe hbot (shk_energy_bounds_of_bounded_slopes hE m he hL μ).2

/-- **The discrete cutoff estimate `shk:eq-mt`** for arbitrary exact SHK scheme nodes
with bounded endpoint slopes. It holds at the initial node even if `τ > T`. -/
theorem shk_scheme_cutoff_le (hU : IsMMScheme (boundedSlopeSHKEnergy hE m he) τ U)
    (hτ : 0 < τ) (hsmall : 21 * τ * (L - e) ≤ 1) (hn : (n : ℝ) * τ ≤ T)
    {f : X → ℝ} {A : ℝ≥0} (hA : LipschitzWith A f) (hf : ∀ x, f x ∈ Icc 0 1) :
    (∫ x, f x ∂((U n).toProbabilityMeasure : Measure X)) ≤
      shkTightK (L - e) T * (∫ x, f x ∂((U 0).toProbabilityMeasure : Measure X)) +
        Real.pi / 2 * A * shkTightK (L - e) T ^ 2 * Real.sqrt (T * (L - e)) := by
  have hω : 0 ≤ L - e :=
    sub_nonneg.2 (EReal.coe_le_coe_iff.1 (he.trans ((slopeZero_le_slopeInf E).trans hL)))
  have h3 : 3 * τ * (L - e) < 1 := by linarith
  exact shk_scheme_cutoff_of_onestep hτ hω hsmall hn (fun x ↦ (hf x).1)
    (fun j _ ↦ shk_eq_onestep_uniform_of_bounded_slopes m hE he hL hτ h3 (hU.step j) hA hf)
    (shk_scheme_action_le m hE he hL hU hτ n)

end EVIPaper.Sec7
