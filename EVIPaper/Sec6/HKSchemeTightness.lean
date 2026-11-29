module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec6.MeasurePlanGrowth

/-!
# Uniform HK estimates for exact minimizing-movement schemes

The discrete estimates in Proposition `hk:tight` hold on any complete second-countable
metric base. They use the relaxed energy of the actual measures and apply to every
finite-energy initial measure, including the zero measure.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.Sec6

open MeasureTheory Set EVIPaper.Sec2
open scoped NNReal ENNReal

/-- The uniform mass factor `K_T` of `hk:eq-KD`, for a lower bound `e` on the zero slope. -/
noncomputable def hkTightK (e T : ℝ) : ℝ := Real.exp (5 * max (-e) 0 * T)

/-- The uniform energy-drop bound `D_T` of `hk:eq-KD`, with initial energy and mass. -/
noncomputable def hkTightD (e T E₀ M₀ : ℝ) : ℝ := E₀ + max (-e) 0 * hkTightK e T * M₀

variable {X : Type*} [MeasurableSpace X] (m : Measure X) [SigmaFinite m]
  {E : ℝ → ℝ} (hE : IsEnergyDensity E) {e : ℝ} (he : (e : EReal) ≤ slopeZero E)

local notation "Φ" => (fun μ : HKMeasure X ↦ relaxedEnergy E hE m μ
  (energyNegative_ne_top_of_le_slopeZero E hE.map_zero m μ he))

private theorem mass_lower_at_finite_energy (μ : HKMeasure X) (hμ : μ ∈ dom Φ) :
    e * (μ.toFiniteMeasure.mass : ℝ) ≤ (Φ μ).toReal := by
  have h := relaxedEnergy_mass_lower hE m μ
    (energyNegative_ne_top_of_le_slopeZero E hE.map_zero m μ he) he
  have h' := EReal.toReal_le_toReal h (EReal.coe_ne_bot _) hμ.ne
  simpa only [EReal.toReal_coe, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] using h'

/-- The constants in the discrete estimates are nonnegative even when the initial energy
is negative. -/
theorem hk_scheme_constants (μ : HKMeasure X) (hμ : μ ∈ dom Φ) {T : ℝ} (hT : 0 ≤ T) :
    1 ≤ hkTightK e T ∧ 0 ≤ hkTightD e T (Φ μ).toReal μ.toFiniteMeasure.mass :=
  hk_eq_KD hT μ.toFiniteMeasure.mass.coe_nonneg (mass_lower_at_finite_energy m hE he μ hμ)

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
  {τ T : ℝ} {U : ℕ → HKMeasure X} {n : ℕ}

/-- **Proposition `hk:tight` (i) for exact schemes.** The total mass of every node up to `T`
is at most `K_T` times the initial mass. -/
theorem hk_scheme_mass_le (hU : IsMMScheme Φ τ U) (hτ : 0 < τ)
    (hsmall : τ * max (-e) 0 ≤ 1 / 10) (hn : (n : ℝ) * τ ≤ T) :
    ((U n).toFiniteMeasure.mass : ℝ) ≤ hkTightK e T * (U 0).toFiniteMeasure.mass := by
  let M (j : ℕ) : ℝ := (U j).toFiniteMeasure.mass
  obtain ⟨hpow, hden⟩ := growth_pow_le hτ hsmall hn
  have hm := mass_iterate (m := M) (k := (1 + 2 * τ * e)⁻¹) (n := n)
    (fun j _ ↦ hk_growth_mass_of_step m hE he (hU.step j) hτ hden)
  exact hm.trans (mul_le_mul_of_nonneg_right hpow (U 0).toFiniteMeasure.mass.coe_nonneg)

/-- **Proposition `hk:tight` (ii) for exact schemes.** The two real bounds apply to the
genuine finite energy at each node. -/
theorem hk_scheme_energy_bounds (hU : IsMMScheme Φ τ U) (hτ : 0 < τ)
    (hsmall : τ * max (-e) 0 ≤ 1 / 10) (hn : (n : ℝ) * τ ≤ T) :
    -max (-e) 0 * hkTightK e T * (U 0).toFiniteMeasure.mass ≤ (Φ (U n)).toReal ∧
      (Φ (U n)).toReal ≤ (Φ (U 0)).toReal := by
  have hm := hk_scheme_mass_le m hE he hU hτ hsmall hn
  have hlo := mass_lower_at_finite_energy m hE he (U n) (hU.mem_dom hτ n)
  have he' : -max (-e) 0 ≤ e := by linarith [le_max_left (-e) 0]
  constructor
  · calc
      _ = -max (-e) 0 * (hkTightK e T * (U 0).toFiniteMeasure.mass) := by ring
      _ ≤ -max (-e) 0 * (U n).toFiniteMeasure.mass :=
        mul_le_mul_of_nonpos_left hm (neg_nonpos.2 (le_max_right _ _))
      _ ≤ e * (U n).toFiniteMeasure.mass :=
        mul_le_mul_of_nonneg_right he' (U n).toFiniteMeasure.mass.coe_nonneg
      _ ≤ _ := hlo
  · exact EReal.toReal_le_toReal (hU.energy_le_init hτ n) (relaxedEnergy_ne_bot E hE m (U n) _)
      hU.init_mem_dom.ne

/-- The discrete quadratic action `hk:eq-action` with the printed constant `2τ D_T`. -/
theorem hk_scheme_action_le (hU : IsMMScheme Φ τ U) (hτ : 0 < τ)
    (hsmall : τ * max (-e) 0 ≤ 1 / 10) (hn : (n : ℝ) * τ ≤ T) :
    ∑ j ∈ Finset.range n, dist (U j) (U (j + 1)) ^ 2 ≤
      2 * τ * hkTightD e T (Φ (U 0)).toReal (U 0).toFiniteMeasure.mass := by
  apply hk_eq_action hU hτ (fun μ ↦ relaxedEnergy_ne_bot E hE m μ _)
  simpa only [neg_mul] using (hk_scheme_energy_bounds m hE he hU hτ hsmall hn).1

/-- For every nonempty time mesh reaching `T ≥ τ`, the coefficient `k^(3/2)` in the
one-step estimate is bounded by the same `K_T` as the mass. -/
private theorem growth_three_halves_le {e τ T : ℝ} (hτ : 0 < τ)
    (hsmall : τ * max (-e) 0 ≤ 1 / 10) (hτT : τ ≤ T) :
    let k := (1 + 2 * τ * e)⁻¹
    k * Real.sqrt k ≤ hkTightK e T := by
  intro k
  obtain ⟨hpow, hden⟩ := growth_pow_le (n := 1) hτ hsmall (by simpa using hτT)
  have hk : 0 ≤ k := (inv_pos.mpr hden).le
  rcases le_total k 1 with hk' | hk'
  · have hK : 1 ≤ hkTightK e T := Real.one_le_exp
      (mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (hτ.le.trans hτT))
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg k) hk').trans
      ((Real.sqrt_le_one.mpr hk').trans hK)
  · calc
      k * Real.sqrt k ≤ k * k :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (.inr hk')) hk
      _ ≤ _ := by simpa [k, hkTightK, sq] using hpow

/-- **The cutoff estimate `hk:eq-cutoff` for actual HK scheme nodes.** A zero-length mesh
needs no comparison between the time step and the horizon. -/
theorem hk_scheme_cutoff_le (hU : IsMMScheme Φ τ U) (hτ : 0 < τ)
    (hsmall : τ * max (-e) 0 ≤ 1 / 10) (hn : (n : ℝ) * τ ≤ T)
    {f : X → ℝ} {A : ℝ≥0} (hA : LipschitzWith A f) (hf : ∀ x, f x ∈ Icc 0 1) :
    (∫ x, f x ∂(U n).toFiniteMeasure.toMeasure) ≤
      hkTightK e T * (∫ x, f x ∂(U 0).toFiniteMeasure.toMeasure) +
        Real.pi / 2 * A * (hkTightK e T ^ 2 * Real.sqrt (hkTightK e T)) *
          Real.sqrt ((U 0).toFiniteMeasure.mass * T *
            hkTightD e T (Φ (U 0)).toReal (U 0).toFiniteMeasure.mass) := by
  let k := (1 + 2 * τ * e)⁻¹
  have hT : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg n) hτ.le).trans hn
  obtain ⟨hK, hD⟩ := hk_scheme_constants m hE he (U 0) hU.init_mem_dom hT
  have hm₀ : 0 ≤ ∫ x, f x ∂(U 0).toFiniteMeasure.toMeasure := integral_nonneg (fun x ↦ (hf x).1)
  obtain rfl | hnpos := Nat.eq_zero_or_pos n
  · exact (le_mul_of_one_le_left hm₀ hK).trans (le_add_of_nonneg_right (by positivity))
  have hτT : τ ≤ T :=
    (le_mul_of_one_le_left hτ.le (by exact_mod_cast hnpos : (1 : ℝ) ≤ n)).trans hn
  obtain ⟨hpow, hden⟩ := growth_pow_le hτ hsmall hn
  have hk : 0 ≤ k := (inv_pos.mpr hden).le
  apply hk_eq_cutoff (Mm := fun j ↦ ((U j).toFiniteMeasure.mass : ℝ))
    (h := fun j ↦ dist (U j) (U (j + 1))) hk A.coe_nonneg hK
    (U 0).toFiniteMeasure.mass.coe_nonneg hD _ hm₀ (fun _ _ ↦ dist_nonneg) _ hpow
    (growth_three_halves_le hτ hsmall hτT) (hk_scheme_action_le m hE he hU hτ hsmall hn) hn
  · intro j _
    have hs := hk_eq_onestep_of_step m hE he (hU.step j) hτ hden hA hf
    have hsqrt (M : ℝ) : Real.sqrt (k ^ 3 * M) = k * Real.sqrt k * Real.sqrt M := by
      rw [Real.sqrt_mul (pow_nonneg hk 3), show k ^ 3 = k ^ 2 * k by ring,
        Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]
    change _ ≤ k ^ 2 * _ + Real.pi / (2 * Real.sqrt 2) * A *
      Real.sqrt (k ^ 3 * ((U j).toFiniteMeasure.mass : ℝ)) * _ at hs
    rw [hsqrt] at hs
    simpa only [mul_assoc] using hs
  · intro j hj
    exact hk_scheme_mass_le m hE he hU hτ hsmall
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hτ.le).trans hn)

end EVIPaper.Sec6
