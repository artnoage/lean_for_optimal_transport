module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HKRayEnergy
public import EVIPaper.Sec2.MeasureGeometry
public import EVIPaper.Sec5.Generation
public import EVIPaper.Sec5.HKResolventExistence

/-! Author: codex. Exact compact minimisers (Lemma 5.21) and the schemes of Theorem 5.24(ii). -/

@[expose] public section
namespace EVIPaper.Sec5

open MeasureTheory Set EVIPaper.Sec2
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X] [CompactSpace X]
variable (reference : Measure X) [IsFiniteMeasure reference] {E : ℝ → ℝ}

/-- Lemma 5.21 on probabilities. The base is compact and the time step can be any
positive real number. Comparison with the initial probability controls every minimiser. -/
theorem cp_exist_shk (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ) (y : SHKMeasure X) :
    let φ := fun ν : SHKMeasure X ↦ relaxedEnergy E hE reference ν.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE reference ν.toHKMeasure)
    (∃ ν, IsMMStep φ τ y ν) ∧ (∀ ν, IsMMStep φ τ y ν → y ∈ dom φ → ν ∈ dom φ) := by
  intro φ
  exact ⟨exists_mmStep_of_compact (LSC.lowerSemicontinuous_relaxedEnergy_shk_finite
    reference hE) τ y, fun _ h hy ↦ h.mem_dom hτ hy⟩

omit [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] [CompactSpace X] in
/-- An affine lower bound for the density gives the same bound for the full relaxed
energy, with the intercept integrated against the finite reference. -/
theorem affine_le_relaxedEnergy_finite (hE : IsEnergyDensity E) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbound : ∀ c : ℝ, 0 ≤ c → -a * c - b ≤ E c)
    (μ : HKMeasure X) :
    ((-a * (μ.toFiniteMeasure.mass : ℝ) - b * (reference univ).toReal : ℝ) : EReal) ≤
      relaxedEnergy E hE reference μ (energyNegative_ne_top_of_finite_reference hE reference μ) :=
  relaxedEnergy_ge_integrated_minorant reference hE ha hb hbound μ

omit [CompactSpace X] in
/-- Every real sublevel of the HK step functional has uniformly bounded mass when
`2 * a * τ < 1`, including for an initial measure of infinite energy. -/
theorem cp_exist_hk_bounded_sublevels (hE : IsEnergyDensity E) {a b τ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbound : ∀ c : ℝ, 0 ≤ c → -a * c - b ≤ E c) (hτ : 0 < τ) (hsmall : 2 * a * τ < 1)
    (y : HKMeasure X) (C : ℝ) :
    let φ := fun μ : HKMeasure X ↦ relaxedEnergy E hE reference μ
      (energyNegative_ne_top_of_finite_reference hE reference μ)
    ∃ R : ℝ≥0, ∀ μ, mmFunctional φ τ y μ ≤ (C : EReal) → μ.toFiniteMeasure.mass ≤ R :=
  hk_step_sublevel_mass_bound reference hE ha hb hbound hτ hsmall y C

/-- Lemma 5.21 on finite measures, for any affine density minorant from (5.3).
The initial measure can have infinite energy. -/
theorem cp_exist_hk (hE : IsEnergyDensity E) {a b τ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbound : ∀ c : ℝ, 0 ≤ c → -a * c - b ≤ E c) (hτ : 0 < τ) (hsmall : 2 * a * τ < 1)
    (y : HKMeasure X) :
    let φ := fun μ : HKMeasure X ↦ relaxedEnergy E hE reference μ
      (energyNegative_ne_top_of_finite_reference hE reference μ)
    (∃ μ, IsMMStep φ τ y μ) ∧ (∀ μ, IsMMStep φ τ y μ → y ∈ dom φ → μ ∈ dom φ) :=
  exists_hk_step_of_compact_mass_sets reference hE
    (fun R ↦ (HKMeasure.narrowHomeomorph (X := X)).isCompact_preimage.mpr
      (isCompact_setOfPred_finiteMeasure_le_of_compactSpace X R))
    (LSC.lowerSemicontinuous_relaxedEnergy_hk_finite reference hE) ha hb hbound hτ hsmall y

/-- The existence field of the compact HK scheme now holds uniformly in the initial measure.
A supporting affine minorant supplies a positive time threshold even for infinite negative
initial slope. -/
theorem cp_exist_hk_uniform (hE : IsEnergyDensity E) :
    let φ := fun μ : HKMeasure X ↦ relaxedEnergy E hE reference μ
      (energyNegative_ne_top_of_finite_reference hE reference μ)
    ∃ τe : ℝ, 0 < τe ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τe → ∀ y, ∃ μ, IsMMStep φ τ y μ :=
  exists_uniform_hk_steps_of_compact_mass_sets reference hE
    (fun R ↦ (HKMeasure.narrowHomeomorph (X := X)).isCompact_preimage.mpr
      (isCompact_setOfPred_finiteMeasure_le_of_compactSpace X R))
    (LSC.lowerSemicontinuous_relaxedEnergy_hk_finite reference hE)

omit [CompactSpace X] in
/-- Both HK displacement estimates in the proof of Lemma 5.22. The quadratic estimate
includes the endpoint where the product of the time step and the affine slope is 1/8. -/
theorem cp_recovery_displacement_hk (hE : IsEnergyDensity E) {a b τ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbound : ∀ c : ℝ, 0 ≤ c → -a * c - b ≤ E c)
    (hτ : 0 < τ) (hsmall : a * τ ≤ 1 / 8) {y z : HKMeasure X} :
    let φ := fun v : HKMeasure X ↦ relaxedEnergy E hE reference v
      (energyNegative_ne_top_of_finite_reference hE reference v)
    let M := (y.toFiniteMeasure.mass : ℝ)
    let r := dist y z
    y ∈ dom φ → IsMMStep φ τ y z →
      r ^ 2 / (2 * τ) ≤ (φ y).toReal + a * (Real.sqrt M + r) ^ 2 + b * (reference univ).toReal ∧
      r ^ 2 ≤ 4 * τ * ((φ y).toReal + 2 * a * M + b * (reference univ).toReal) := by
  intro φ M r hy hstep
  let N := (z.toFiniteMeasure.mass : ℝ)
  have hM : 0 ≤ M := y.toFiniteMeasure.mass.coe_nonneg
  have hN : 0 ≤ N := z.toFiniteMeasure.mass.coe_nonneg
  have hr : 0 ≤ r := dist_nonneg
  have hz := hstep.mem_dom hτ hy
  have hbot : NeverBot φ := fun v ↦ relaxedEnergy_ne_bot _ hE reference v _
  have hmin : (φ z).toReal + r ^ 2 / (2 * τ) ≤ (φ y).toReal := by
    simpa [r] using hstep.toReal_le hbot hz hy
  have haff : -a * N - b * (reference univ).toReal ≤ (φ z).toReal := by
    simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal
      (affine_le_relaxedEnergy_finite reference hE ha hb hbound z) (EReal.coe_ne_bot _) hz.ne
  have hroot : |Real.sqrt M - Real.sqrt N| ≤ r := by
    simpa only [M, N, r, HKMeasure.dist_eq_hkDistance, ← FiniteMeasure.ennreal_mass,
      ENNReal.coe_toReal] using abs_sqrt_mass_sub_le_hkDistance y z
  have hsize : Real.sqrt N ≤ Real.sqrt M + r := by linarith [(abs_le.mp hroot).1]
  have hNbound : N ≤ (Real.sqrt M + r) ^ 2 := by
    simpa only [Real.sq_sqrt hN] using pow_le_pow_left₀ (Real.sqrt_nonneg N) hsize 2
  have hfirst : r ^ 2 / (2 * τ) ≤ (φ y).toReal + a * (Real.sqrt M + r) ^ 2 +
      b * (reference univ).toReal := by
    linarith only [hmin, haff, mul_le_mul_of_nonneg_left hNbound ha]
  refine ⟨hfirst, ?_⟩
  have htwo : (Real.sqrt M + r) ^ 2 ≤ 2 * M + 2 * r ^ 2 := by
    nlinarith only [sq_nonneg (Real.sqrt M - r), Real.sq_sqrt hM]
  have hcut := mul_le_mul_of_nonneg_right hsmall (sq_nonneg r)
  have hshort : r ^ 2 / (2 * τ) ≤ (φ y).toReal + a * (2 * M + 2 * r ^ 2) +
      b * (reference univ).toReal := by linarith only [hfirst, mul_le_mul_of_nonneg_left htwo ha]
  nlinarith only [(div_le_iff₀ (by positivity : 0 < 2 * τ)).mp hshort, hcut]

omit [CompactSpace X] in
/-- The SHK displacement estimate in Lemma 5.22 uses the unit mass at every positive step. -/
theorem cp_recovery_displacement_shk (hE : IsEnergyDensity E) {a b τ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbound : ∀ c : ℝ, 0 ≤ c → -a * c - b ≤ E c)
    (hτ : 0 < τ) {y z : SHKMeasure X} :
    let φ := fun v : SHKMeasure X ↦ relaxedEnergy E hE reference v.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE reference v.toHKMeasure)
    y ∈ dom φ → IsMMStep φ τ y z →
      dist y z ^ 2 ≤ 2 * τ * ((φ y).toReal + a + b * (reference univ).toReal) := by
  intro φ hy hstep
  have hz := hstep.mem_dom hτ hy
  have hbot : NeverBot φ := fun v ↦ relaxedEnergy_ne_bot _ hE reference v.toHKMeasure _
  have hmin : (φ z).toReal + dist y z ^ 2 / (2 * τ) ≤ (φ y).toReal := by
    simpa using hstep.toReal_le hbot hz hy
  have hmass : (z.toHKMeasure.toFiniteMeasure.mass : ℝ) = 1 := by
    rw [← ENNReal.coe_toReal, FiniteMeasure.ennreal_mass]
    exact (SHKMeasure.equivMassOne z).2
  have haff := EReal.toReal_le_toReal (affine_le_relaxedEnergy_finite reference hE ha hb hbound
    z.toHKMeasure) (EReal.coe_ne_bot _) hz.ne
  rw [EReal.toReal_coe, hmass, mul_one] at haff
  rw [mul_comm (2 * τ), ← div_le_iff₀ (by positivity : 0 < 2 * τ)]
  change -a - b * (reference univ).toReal ≤ (φ z).toReal at haff
  linarith only [hmin, haff]

/-- The scheme-existence clause of Theorem 5.24(ii) on probabilities.
For each positive step size and finite-energy starting probability the scheme exists at all indices. -/
theorem cp_scheme_shk (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ) (y : SHKMeasure X) :
    let φ := fun ν : SHKMeasure X ↦ relaxedEnergy E hE reference ν.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE reference ν.toHKMeasure)
    y ∈ dom φ → ∃ U : ℕ → SHKMeasure X, U 0 = y ∧ IsMMScheme φ τ U := by
  intro φ hy
  exact exists_scheme_of_invariant (K := dom φ) Subset.rfl
    (fun _ hx _ hstep ↦ hstep.mem_dom hτ hx) (fun x _ ↦ (cp_exist_shk reference hE hτ x).1) hy

/-- The scheme-existence clause of Theorem 5.24(ii) on finite measures.
The same time step works at every index throughout the range of the affine minorant in (5.3). -/
theorem cp_scheme_hk (hE : IsEnergyDensity E) {a b τ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbound : ∀ c : ℝ, 0 ≤ c → -a * c - b ≤ E c) (hτ : 0 < τ) (hsmall : 2 * a * τ < 1)
    (y : HKMeasure X) :
    let φ := fun μ : HKMeasure X ↦ relaxedEnergy E hE reference μ
      (energyNegative_ne_top_of_finite_reference hE reference μ)
    y ∈ dom φ → ∃ U : ℕ → HKMeasure X, U 0 = y ∧ IsMMScheme φ τ U := by
  intro φ hy
  exact exists_scheme_of_invariant (K := dom φ) Subset.rfl
    (fun _ hx _ hstep ↦ hstep.mem_dom hτ hx)
    (fun x _ ↦ (cp_exist_hk reference hE ha hb hbound hτ hsmall x).1) hy

end EVIPaper.Sec5
