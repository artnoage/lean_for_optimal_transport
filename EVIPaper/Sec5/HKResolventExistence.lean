module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HKRayEnergy
public import EVIPaper.Found.R.EnergyLowerSemicontinuity
public import EVIPaper.Sec5.ResolventRecovery

/-! Author: codex. Coercivity and existence of HK steps from compactness of mass sublevels. -/

@[expose] public section
namespace EVIPaper.Sec5

open MeasureTheory Set EVIPaper.Sec2
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X]
variable (reference : Measure X) [IsFiniteMeasure reference] {E : ℝ → ℝ}

omit [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] in
/-- An affine lower bound for the density gives the same bound for the full relaxed
energy, with the intercept integrated against the finite reference. -/
theorem relaxedEnergy_ge_integrated_minorant (hE : IsEnergyDensity E) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbound : ∀ c : ℝ, 0 ≤ c → -a * c - b ≤ E c)
    (μ : HKMeasure X) :
    ((-a * (μ.toFiniteMeasure.mass : ℝ) - b * (reference univ).toReal : ℝ) : EReal) ≤
      relaxedEnergy E hE reference μ (energyNegative_ne_top_of_finite_reference hE reference μ) := by
  have hlin : ConvexOn ℝ (Ici 0) (fun c : ℝ ↦ a * c) :=
    (convexOn_id (convex_Ici (0 : ℝ))).smul ha
  have hcv : ConvexOn ℝ (Ici 0) (fun c ↦ E c - -a * c - -b) := by
    simpa only [neg_mul, sub_neg_eq_add, Pi.add_def] using (hE.convexOn.add hlin).add_const b
  have hc : ContinuousOn (fun c ↦ E c - -a * c - -b) (Ici 0) :=
    ((hE.convexOn.continuousOn_Ici hE.continuousWithinAt_zero).sub
      (continuous_const.mul continuous_id).continuousOn).sub continuousOn_const
  obtain ⟨p, q, h⟩ := LSC.exists_minorants hcv hc (fun c hc ↦ by linarith [hbound c hc])
  rw [LSC.relaxedEnergy_eq_Fhat reference hE (neg_nonpos.mpr ha) (neg_nonpos.mpr hb)
    (fun c hc ↦ by simpa only [sub_eq_add_neg] using hbound c hc) h μ,
    ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal, neg_mul b, ← sub_eq_add_neg]
  exact le_add_of_nonneg_left (by positivity)

/-- Comparison with zero bounds the mass in an HK step sublevel. The positive coefficient
`1 - 2 * a * τ` is kept throughout, giving the full time-step range of Lemma 5.21. -/
theorem hk_mass_bound_of_step_inequality {M₀ M a D τ : ℝ} (h₀ : 0 ≤ M₀) (hM : 0 ≤ M)
    (hτ : 0 < τ) (hsmall : 2 * a * τ < 1)
    (hsub : -a * M - D + (Real.sqrt M₀ - Real.sqrt M) ^ 2 / (2 * τ) ≤ M₀ / (2 * τ)) :
    M ≤ (4 * M₀ + 4 * (1 - 2 * a * τ) * τ * D) / (1 - 2 * a * τ) ^ 2 := by
  let k := 1 - 2 * a * τ
  have hk : 0 < k := sub_pos.mpr hsmall
  have ht : 0 < 2 * τ := by positivity
  have hmul := (le_div_iff₀ ht).mp hsub
  rw [add_mul, div_mul_cancel₀ _ ht.ne'] at hmul
  have hquad : k * M ≤ 2 * Real.sqrt M₀ * Real.sqrt M + 2 * τ * D := by
    dsimp [k]
    nlinarith only [hmul, Real.sq_sqrt h₀, Real.sq_sqrt hM]
  have hyoung : 4 * k * Real.sqrt M₀ * Real.sqrt M ≤ k ^ 2 * M + 4 * M₀ := by
    calc
      _ ≤ (k * Real.sqrt M) ^ 2 + (2 * Real.sqrt M₀) ^ 2 := by
        nlinarith only [sq_nonneg (k * Real.sqrt M - 2 * Real.sqrt M₀)]
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hM, Real.sq_sqrt h₀]; ring
  apply (le_div_iff₀ (sq_pos_of_pos hk)).2
  nlinarith only [mul_le_mul_of_nonneg_left hquad hk.le, hyoung]

/-- Every real sublevel of the HK step functional has uniformly bounded mass when
`2 * a * τ < 1`, including for an initial measure of infinite energy. -/
theorem hk_step_sublevel_mass_bound (hE : IsEnergyDensity E) {a b τ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbound : ∀ c : ℝ, 0 ≤ c → -a * c - b ≤ E c) (hτ : 0 < τ) (hsmall : 2 * a * τ < 1)
    (y : HKMeasure X) (C : ℝ) :
    let φ := fun μ : HKMeasure X ↦ relaxedEnergy E hE reference μ
      (energyNegative_ne_top_of_finite_reference hE reference μ)
    ∃ R : ℝ≥0, ∀ μ, mmFunctional φ τ y μ ≤ (C : EReal) → μ.toFiniteMeasure.mass ≤ R := by
  intro φ
  let M₀ : ℝ := y.toFiniteMeasure.mass
  let D := b * (reference univ).toReal
  let k := 1 - 2 * a * τ
  refine ⟨((4 * M₀ + 4 * k * τ * (D + C)) / k ^ 2).toNNReal, fun μ hμ ↦ ?_⟩
  let M : ℝ := μ.toFiniteMeasure.mass
  have hdist : (Real.sqrt M₀ - Real.sqrt M) ^ 2 ≤ dist y μ ^ 2 := by
    simpa only [M₀, M, HKMeasure.dist_eq_hkDistance, ← FiniteMeasure.ennreal_mass,
      ENNReal.coe_toReal] using sqrt_mass_sub_sq_le_hkDistance_sq y μ
  have hcost : ((-a * M - D + (Real.sqrt M₀ - Real.sqrt M) ^ 2 / (2 * τ) : ℝ) : EReal) ≤
      mmFunctional φ τ y μ := by
    rw [EReal.coe_add]
    exact add_le_add (relaxedEnergy_ge_integrated_minorant reference hE ha hb hbound μ)
      (EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right hdist (by positivity)))
  have hcap := EReal.coe_le_coe_iff.mp (hcost.trans hμ)
  have h₀ : 0 ≤ M₀ / (2 * τ) := div_nonneg y.toFiniteMeasure.mass.coe_nonneg (by positivity)
  have hmass := hk_mass_bound_of_step_inequality (D := D + C) y.toFiniteMeasure.mass.coe_nonneg
    μ.toFiniteMeasure.mass.coe_nonneg hτ hsmall (by linarith only [hcap, h₀])
  exact_mod_cast hmass.trans (Real.le_coe_toNNReal _)

/-- Lemma 5.21 on finite measures, for any affine density minorant from (5.3).
The initial measure can have infinite energy. -/
theorem exists_hk_step_of_compact_mass_sets (hE : IsEnergyDensity E)
    (hcompact : ∀ R : ℝ≥0, IsCompact {μ : HKMeasure X | μ.toFiniteMeasure.mass ≤ R})
    (hlsc : LowerSemicontinuous (fun μ : HKMeasure X ↦ relaxedEnergy E hE reference μ
      (energyNegative_ne_top_of_finite_reference hE reference μ))) {a b τ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbound : ∀ c : ℝ, 0 ≤ c → -a * c - b ≤ E c) (hτ : 0 < τ) (hsmall : 2 * a * τ < 1)
    (y : HKMeasure X) :
    let φ := fun μ : HKMeasure X ↦ relaxedEnergy E hE reference μ
      (energyNegative_ne_top_of_finite_reference hE reference μ)
    (∃ μ, IsMMStep φ τ y μ) ∧ (∀ μ, IsMMStep φ τ y μ → y ∈ dom φ → μ ∈ dom φ) := by
  intro φ
  let zero : HKMeasure X := ⟨0⟩
  let C := (y.toFiniteMeasure.mass : ℝ) / (2 * τ)
  have hzero : mmFunctional φ τ y zero = (C : EReal) := by
    change relaxedEnergy E hE reference (⟨0⟩ : HKMeasure X) _ +
      ((hkDistance y ⟨0⟩ ^ 2 / (2 * τ) : ℝ) : EReal) = _
    rw [relaxedEnergy_zero reference hE, zero_add, hkDistance_zero_right_sq,
      ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  obtain ⟨R, hsub⟩ := hk_step_sublevel_mass_bound reference hE ha hb hbound hτ hsmall y C
  let K := {μ : HKMeasure X | μ.toFiniteMeasure.mass ≤ R}
  have hK : IsCompact K := hcompact R
  have hzK : zero ∈ K := hsub zero hzero.le
  have hstepLsc := lowerSemicontinuous_mmFunctional hlsc τ y
  obtain ⟨ν, _, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨zero, hzK⟩ hK
    (hstepLsc.lowerSemicontinuousOn K)
  refine ⟨⟨ν, fun μ ↦ ?_⟩, fun _ h hy ↦ h.mem_dom hτ hy⟩
  by_cases hμ : mmFunctional φ τ y μ ≤ (C : EReal)
  · exact hmin (hsub μ hμ)
  · exact (hmin hzK).trans (hzero.le.trans (le_of_not_ge hμ))

/-- The existence field of the compact HK scheme now holds uniformly in the initial measure.
A supporting affine minorant supplies a positive time threshold even for infinite negative
initial slope. -/
theorem exists_uniform_hk_steps_of_compact_mass_sets (hE : IsEnergyDensity E)
    (hcompact : ∀ R : ℝ≥0, IsCompact {μ : HKMeasure X | μ.toFiniteMeasure.mass ≤ R})
    (hlsc : LowerSemicontinuous (fun μ : HKMeasure X ↦ relaxedEnergy E hE reference μ
      (energyNegative_ne_top_of_finite_reference hE reference μ))) :
    let φ := fun μ : HKMeasure X ↦ relaxedEnergy E hE reference μ
      (energyNegative_ne_top_of_finite_reference hE reference μ)
    ∃ τe : ℝ, 0 < τe ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τe → ∀ y, ∃ μ, IsMMStep φ τ y μ := by
  intro φ
  obtain ⟨l, c, hl, hc, hlow⟩ := hE.exists_nonpos_affine_minorant
  let a := -l
  have ha : 0 ≤ a := neg_nonneg.mpr hl
  have hd : 0 < 4 * a + 1 := by linarith
  refine ⟨1 / (4 * a + 1), by positivity, fun τ hτ hτe y ↦ ?_⟩
  have hsmall : 2 * a * τ < 1 := by
    have hmul := (le_div_iff₀ hd).mp hτe
    nlinarith [mul_nonneg ha hτ.le]
  exact (exists_hk_step_of_compact_mass_sets reference hE hcompact hlsc ha (neg_nonneg.mpr hc)
    (fun z hz ↦ by simpa [a] using hlow z hz) hτ hsmall y).1

end EVIPaper.Sec5
