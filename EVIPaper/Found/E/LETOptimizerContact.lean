module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETRelaxedCosine

/-! codex. The marginal-density contact equation and the mass of each ordinary
LET minimizer, used in the Borel optimality conditions of LMS23 Theorem 2.14. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory PhysicalCone Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ ν : FiniteMeasure X}

/-- For every minimizing plan its canonical marginal densities have product
equal to the squared truncated cosine on almost every transported pair. -/
theorem ae_rnDeriv_mul_eq_cos_sq_of_minimizes (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    ∀ᵐ z ∂(γ.1 : Measure (X × X)),
      (γ.1 : Measure (X × X)).fst.rnDeriv μ z.1 * (γ.1 : Measure (X × X)).snd.rnDeriv ν z.2 =
        ENNReal.ofReal (Real.cos (min (dist z.1 z.2) (Real.pi / 2)) ^ 2) := by
  let η := (γ.1 : Measure (X × X))
  have h₀ : ∀ᵐ x ∂η.fst, (η.fst.rnDeriv μ x).toReal ≠ 0 :=
    ae_iff.mpr (measure_compl_activeSet γ.2.1)
  have h₁ : ∀ᵐ y ∂η.snd, (η.snd.rnDeriv ν y).toReal ≠ 0 :=
    ae_iff.mpr (measure_compl_activeSet γ.2.2)
  filter_upwards [ae_inversePair_matchedWeight_eq_one γ hmin,
    ae_of_ae_map measurable_fst.aemeasurable h₀, ae_of_ae_map measurable_snd.aemeasurable h₁]
    with z hz hx hy
  let c := Real.cos (min (dist z.1 z.2) (Real.pi / 2))
  change √(inverseWeight η.fst μ z.1) * √(inverseWeight η.snd ν z.2) * c = 1 at hz
  have hs := congrArg (fun r : ℝ ↦ r ^ 2) hz
  simp only [mul_pow, Real.sq_sqrt (inverseWeight_pos _ _ _).le, one_pow] at hs
  rw [inverseWeight, ite_eq_right hx, inverseWeight, ite_eq_right hy] at hs
  field_simp [hx, hy] at hs
  have hc : (η.fst.rnDeriv μ z.1).toReal * (η.snd.rnDeriv ν z.2).toReal = c ^ 2 := by
    linarith only [hs]
  have hxt : η.fst.rnDeriv μ z.1 ≠ ⊤ := fun h ↦ hx (by simp [h])
  have hyt : η.snd.rnDeriv ν z.2 ≠ ⊤ := fun h ↦ hy (by simp [h])
  simpa only [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hxt,
    ENNReal.ofReal_toReal hyt] using congrArg ENNReal.ofReal hc

/-- Squared HK plus twice the mass transported by any ordinary minimizer
equals the sum of the endpoint masses. -/
theorem hkDistance_sq_add_twice_mass_of_minimizes (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 + 2 * (γ.1 : Measure (X × X)).real univ =
      (μ : Measure X).real univ + (ν : Measure X).real univ := by
  let η := (γ.1 : Measure (X × X))
  let pair := inversePair μ ν γ.1
  obtain ⟨hm, hn, hopt⟩ := activeLift_relaxedConeCost_of_minimizes γ hmin
  obtain ⟨hi, _, hv⟩ := relaxedConeCost_add_integral_physicalInteraction hm hn
  have hfin := objective_ne_top_of_minimizes ((minimizes_on_ordinaryPlans_iff γ).mp hmin)
  have hint : ∫ z, physicalInteraction (pair z) ∂η = 2 * η.real univ := by
    calc
      _ = ∫ _, (2 : ℝ) ∂η := by
        apply integral_congr_ae
        filter_upwards [ae_inversePair_matchedWeight_eq_one γ hmin,
          ae_dist_lt_of_objective_ne_top hfin] with z hw hd
        change matchedWeight (radius (pair z).1) (radius (pair z).2) z = 1 at hw
        rw [matchedWeight, min_eq_left hd.le] at hw
        rw [physicalInteraction_eq_cos z.1]
        change 2 * radius (pair z).1 * radius (pair z).2 *
          Real.cos (min (dist z.1 z.2) Real.pi) = 2
        rw [min_eq_left (by linarith [Real.pi_pos] : dist z.1 z.2 ≤ Real.pi)]
        linear_combination 2 * hw
      _ = _ := by simp [mul_comm]
  rw [hopt, FiniteMeasure.toMeasure_map,
    integral_map (measurable_inversePair μ ν γ.1).aemeasurable hi.aestronglyMeasurable] at hv
  rw [show (∫ z, physicalInteraction (inversePair μ ν γ.1 z) ∂(γ.1 : Measure _)) = _
    from hint] at hv
  simpa only [hkDistance, Real.sq_sqrt ENNReal.toReal_nonneg, η, measureReal_def] using hv

/-- The signed integral of the two optimizer density factors has the exact dual value
in the normalization of LMS23 (2.37) for every positive time scale. -/
theorem hkDistance_sq_div_eq_integral_rnDeriv_of_minimizes (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) {τ : ℝ}
    (hτ : 0 < τ) :
    hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 / (2 * τ) =
      (∫ y, (1 - ((γ.1 : Measure (X × X)).snd.rnDeriv ν y).toReal) / (2 * τ) ∂ν.toMeasure) -
      ∫ x, (((γ.1 : Measure (X × X)).fst.rnDeriv μ x).toReal - 1) / (2 * τ) ∂μ.toMeasure := by
  have h₀ := integrable_toReal_of_lintegral_ne_top
    (Measure.measurable_rnDeriv _ _).aemeasurable (Measure.lintegral_rnDeriv_lt_top _ _).ne
    (μ := (μ : Measure X)) (f := (γ.1 : Measure (X × X)).fst.rnDeriv μ)
  have h₁ := integrable_toReal_of_lintegral_ne_top
    (Measure.measurable_rnDeriv _ _).aemeasurable (Measure.lintegral_rnDeriv_lt_top _ _).ne
    (μ := (ν : Measure X)) (f := (γ.1 : Measure (X × X)).snd.rnDeriv ν)
  rw [integral_div, integral_div, integral_sub (integrable_const _) h₁,
    integral_sub h₀ (integrable_const _), Measure.integral_toReal_rnDeriv γ.2.1,
    Measure.integral_toReal_rnDeriv γ.2.2, ← sub_div, div_left_inj' (by positivity : 2 * τ ≠ 0)]
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.fst_univ, Measure.snd_univ]
  have hm := hkDistance_sq_add_twice_mass_of_minimizes γ hmin
  simp only [measureReal_def] at hm
  linarith only [hm]

/-- Equality of the ordinary objective with squared HK directly implies the contact
equation and fixes the mass of the supplied plan. -/
theorem optimizerContact_of_objective_eq_hkDistance_sq {η : FiniteMeasure (X × X)}
    (hη : objective μ ν η = ENNReal.ofReal (hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2)) :
    (∀ᵐ z ∂η.toMeasure,
      η.toMeasure.fst.rnDeriv μ z.1 * η.toMeasure.snd.rnDeriv ν z.2 =
        ENNReal.ofReal (Real.cos (min (dist z.1 z.2) (Real.pi / 2)) ^ 2)) ∧
    hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 + 2 * η.toMeasure.real univ =
      (μ : Measure X).real univ + (ν : Measure X).real univ := by
  let γ : OrdinaryPlan μ ν := ⟨η, marginals_ac_of_objective_ne_top (hη.trans_ne ENNReal.ofReal_ne_top)⟩
  have hmin (π : OrdinaryPlan μ ν) : objective μ ν γ.1 ≤ objective μ ν π.1 :=
    hη.le.trans (hkDistance_sq_le_objective μ ν π.1)
  exact ⟨ae_rnDeriv_mul_eq_cos_sq_of_minimizes γ hmin,
    hkDistance_sq_add_twice_mass_of_minimizes γ hmin⟩

end EVIPaper.LogEntropyTransport
