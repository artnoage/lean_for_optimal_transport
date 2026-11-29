/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.BorelWeakDuality
import EVIPaper.Found.M.FinitePlans
import EVIPaper.Found.E.Mass

/-! codex. At separation π/2 both endpoints can saturate their dual potential bounds. -/

open EVIPaper MeasureTheory Set
open scoped ENNReal NNReal

namespace WeakDualityChecks

/-- With a zero first endpoint the product constraint is vacuous. The bound still sees every
unit of second-endpoint mass. -/
theorem empty_carrier_lower_bound {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    (ν : HKMeasure X) : (ν.toFiniteMeasure : Measure X) univ ≤ hkCostInf ⟨0⟩ ν := by
  have h := hkCostInf_ennreal_factor_bound_on (X := X) ⟨0⟩ ν
    (A := fun _ ↦ 0) (B := fun _ ↦ 0) (s := ∅) (t := univ) measurable_const measurable_const
    MeasurableSet.empty MeasurableSet.univ (by simp) (by simp) (by simp)
  simpa using h

/-- For a point mass at zero the factors can take values infinity and zero at the same
excluded point. Their product violates the global cosine condition there. -/
theorem null_point_infinite_factor :
    let μ : HKMeasure ℝ := ⟨FiniteMeasureOps.pointMass 0⟩
    let A : ℝ → ℝ≥0∞ := fun x ↦ if x = 0 then 1 else ⊤
    let B : ℝ → ℝ≥0∞ := fun x ↦ if x = 0 then 1 else 0
    ENNReal.ofReal (Real.cos (min (dist (1 : ℝ) 1) (Real.pi / 2)) ^ 2) > A 1 * B 1 ∧
      2 ≤ ((∫⁻ x, A x ∂(μ.toFiniteMeasure : Measure ℝ)) +
        (∫⁻ y, B y ∂(μ.toFiniteMeasure : Measure ℝ))) + hkCostInf μ μ := by
  dsimp only
  let μ : HKMeasure ℝ := ⟨FiniteMeasureOps.pointMass 0⟩
  let A : ℝ → ℝ≥0∞ := fun x ↦ if x = 0 then 1 else ⊤
  let B : ℝ → ℝ≥0∞ := fun x ↦ if x = 0 then 1 else 0
  have hnull : (μ.toFiniteMeasure : Measure ℝ) ({0} : Set ℝ)ᶜ = 0 := by
    change Measure.dirac (0 : ℝ) _ = 0
    simp
  constructor
  · norm_num [min_eq_left (le_of_lt Real.pi_div_two_pos)]
  · have h := hkCostInf_ennreal_factor_bound_on μ μ (A := A) (B := B)
      (measurable_const.ite (measurableSet_singleton _) measurable_const)
      (measurable_const.ite (measurableSet_singleton _) measurable_const)
      (measurableSet_singleton (0 : ℝ)) (measurableSet_singleton _) hnull hnull (by
        rintro x (rfl : x = 0) y (rfl : y = 0) _ _
        norm_num [A, B, min_eq_left (le_of_lt Real.pi_div_two_pos)])
    refine le_trans ?_ h
    change (2 : ℝ≥0∞) ≤ Measure.dirac (0 : ℝ) univ + Measure.dirac (0 : ℝ) univ
    simp [one_add_one_eq_two]

private noncomputable def endpoint (x : ℝ) : HKMeasure ℝ := ⟨FiniteMeasureOps.pointMass x⟩
private noncomputable def source (x : ℝ) : EReal := if x = 0 then ⊥ else ⊤
private noncomputable def target (y : ℝ) : EReal := if y = Real.pi / 2 then ⊤ else ⊥

private theorem source_measurable : Measurable source :=
  Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const measurable_const

private theorem target_measurable : Measurable target :=
  Measurable.ite (measurableSet_singleton (Real.pi / 2)) measurable_const measurable_const

private theorem short_constraint (x y : ℝ) (h : dist x y < Real.pi / 2) :
    target y ≤ source x + ((-Real.log (Real.cos (dist x y)) / 2 : ℝ) : EReal) := by
  by_cases hx : x = 0
  · subst x
    have hy : y ≠ Real.pi / 2 := by
      intro heq
      subst y
      exact (lt_irrefl (Real.pi / 2)) (by
        simpa only [dist_zero_left, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < Real.pi / 2)] using h)
    simp [target, hy]
  · simp [source, hx, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]

private theorem source_int :
    (∫⁻ x, dualSourceFactor 2 (source x) ∂(endpoint 0).toFiniteMeasure.toMeasure) = 0 := by
  change (∫⁻ x, dualSourceFactor 2 (source x) ∂Measure.dirac 0) = 0
  rw [lintegral_dirac]
  rw [source, ite_eq_left rfl, dualSourceFactor, EReal.coe_mul_bot_of_pos (by norm_num : 0 < 2 * (2 : ℝ)), EReal.exp_bot]

private theorem target_int :
    (∫⁻ y, dualTargetFactor 2 (target y) ∂(endpoint (Real.pi / 2)).toFiniteMeasure.toMeasure) = 0 := by
  change (∫⁻ y, dualTargetFactor 2 (target y) ∂Measure.dirac (Real.pi / 2)) = 0
  rw [lintegral_dirac]
  rw [target, ite_eq_left rfl, dualTargetFactor, EReal.coe_mul_top_of_neg (by norm_num : -(2 * (2 : ℝ)) < 0), EReal.exp_bot]

private theorem potentials_at_saturation {τ : ℝ} (h : 0 < τ) :
    dualSourcePotential τ ⊥ = ((-(2 * τ)⁻¹ : ℝ) : EReal) ∧
    dualTargetPotential τ ⊤ = (((2 * τ)⁻¹ : ℝ) : EReal) := by
  have h₂ : (0 : ℝ) < 2 * τ := by positivity
  rw [dualSourcePotential, dualTargetPotential, dualSourceFactor, dualTargetFactor,
    EReal.coe_mul_bot_of_pos h₂, EReal.coe_mul_top_of_neg (neg_lt_zero.mpr h₂)]
  simp

example {τ : ℝ} (h : 0 < τ) :
    dualSourcePotential τ ⊤ = ⊤ ∧ dualTargetPotential τ ⊥ = ⊥ := by
  have h₂ : (0 : ℝ) < 2 * τ := by positivity
  have hi : 0 < (2 * τ)⁻¹ := inv_pos.mpr h₂
  have ht : (⊤ : EReal) - 1 = ⊤ := EReal.top_sub_coe 1
  rw [dualSourcePotential, dualTargetPotential, dualSourceFactor, dualTargetFactor,
    EReal.coe_mul_top_of_pos h₂, EReal.coe_mul_bot_of_neg (neg_lt_zero.mpr h₂)]
  simp only [EReal.exp_top, EReal.coe_ennreal_top, ht,
    EReal.sub_top, EReal.bot_mul_coe_of_pos hi, EReal.top_mul_coe_of_pos hi, and_self]

/-- Unequal masses at a single site give a strictly positive certificate from finite potentials. -/
theorem finite_potentials_unequal_masses :
    1 ≤ hkDistance (endpoint 0) ⟨(4 : ℝ≥0) • (endpoint 0).toFiniteMeasure⟩ ^ 2 := by
  let μ := endpoint 0
  let ν : HKMeasure ℝ := ⟨(4 : ℝ≥0) • μ.toFiniteMeasure⟩
  have h := hk_weak_duality μ ν 2 (f := fun _ ↦ 1 / 4) (g := fun _ ↦ 1 / 8)
    measurable_const measurable_const (integrable_const _) (integrable_const _)
    (by filter_upwards with x; norm_num) (by filter_upwards with y; norm_num)
    (fun x y ↦ by
      let c := Real.cos (min (dist x y) (Real.pi / 2))
      have hc : -1 ≤ c ∧ c ≤ 1 := abs_le.mp (Real.abs_cos_le_one _)
      calc
        c ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) (by linarith [hc.1] : 0 ≤ 1 + c)]
        _ = _ := by norm_num)
  have mμ : (μ.toFiniteMeasure.toMeasure Set.univ).toReal = 1 := by
    change (Measure.dirac (0 : ℝ) Set.univ).toReal = 1
    simp
  have mν : (ν.toFiniteMeasure.toMeasure Set.univ).toReal = 4 := by
    change (((4 : ℝ≥0) • Measure.dirac (0 : ℝ)) Set.univ).toReal = 4
    simp
  simp only [integral_const, smul_eq_mul, Measure.real, mμ, mν] at h
  convert h using 1
  norm_num

/-- At the angular cutoff the two surviving potential values are finite, while their
preimages are the allowed poles. The tested dual pair attains the mass upper bound at τ = 2. -/
theorem cutoff_pair_exact :
    hkDistance (endpoint 0) (endpoint (Real.pi / 2)) ^ 2 = 2 := by
  have lower := (hk_weak_duality_extended (endpoint 0) (endpoint (Real.pi / 2))
    (by norm_num : (0 : ℝ) < 2) source_measurable target_measurable
    (source_int ▸ ENNReal.zero_lt_top) (target_int ▸ ENNReal.zero_lt_top) short_constraint).2.2
  change (∫ y, (dualTargetPotential 2 (target y)).toReal ∂Measure.dirac (Real.pi / 2)) -
    (∫ x, (dualSourcePotential 2 (source x)).toReal ∂Measure.dirac 0) ≤ _ at lower
  have hp := potentials_at_saturation (by norm_num : (0 : ℝ) < 2)
  simp only [integral_dirac, source, target, ite_true, hp.1, hp.2, EReal.toReal_coe] at lower
  have upper := hkDistance_sq_le_mass_add (endpoint 0) (endpoint (Real.pi / 2))
  change _ ≤ (Measure.dirac (0 : ℝ) Set.univ).toReal +
    (Measure.dirac (Real.pi / 2) Set.univ).toReal at upper
  simp only [measure_univ, ENNReal.toReal_one] at upper
  linarith

end WeakDualityChecks

#print axioms WeakDualityChecks.cutoff_pair_exact
#print axioms WeakDualityChecks.finite_potentials_unequal_masses
