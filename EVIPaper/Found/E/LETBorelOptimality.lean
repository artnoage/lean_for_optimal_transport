module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.ConeAttainment
public import EVIPaper.Found.E.LETDualUniqueness
public import EVIPaper.Found.E.LETOptimalDensities
public import EVIPaper.Found.E.LETOptimalPotentials
public import EVIPaper.Found.R.DualFactorContact

/-! codex. Repaired LMS23 Theorems 2.12 and 2.14 on the Borel dual problem.
Optimal potentials are constructed on full-measure endpoint sets. Every attaining
pair recovers the same marginal densities and agrees with the cost along transport. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

section FromOptimizer

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ ν : FiniteMeasure X}

/-- The repaired logarithmic potentials can use the same good endpoint sets
as the optimal density theorem, including their specified values on the far parts. -/
theorem exists_logDensity_optimalDualPair (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ A B, IsEndpointDensitySet μ ν γ.1.toMeasure.fst A ∧
      IsEndpointDensitySet ν μ γ.1.toMeasure.snd B ∧
      IsBorelOptimalDualPair μ ν τ
        (logDensitySourcePotential τ A (γ.1.toMeasure.fst.rnDeriv μ))
        (logDensityTargetPotential τ B (γ.1.toMeasure.snd.rnDeriv ν)) := by
  obtain ⟨A,B,hA,hB,hab,_⟩ := exists_optimal_density_sets γ hmin
  refine ⟨A,B,hA,hB,isBorelOptimalDualPair_logDensity_of_minimizes γ hmin hτ
    hA.measurableSet hB.measurableSet hA.conull hB.conull (fun x hx y hy ↦ ?_)⟩
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (hA.finite x hx) (hB.finite y hy)) (hab x hx y hy)
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul, hopfLaxCos] using h

end FromOptimizer

/-- At each positive scale the extended Borel dual of squared HK actually has
a maximizer for every pair of finite measures on a complete separable Borel metric space. -/
theorem exists_borelOptimalDualPair [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    [CompleteSpace X] (μ ν : FiniteMeasure X) {τ : ℝ} (hτ : 0 < τ) :
    ∃ φ₀ φ₁ : X → EReal, IsBorelOptimalDualPair μ ν τ φ₀ φ₁ := by
  obtain ⟨γ,_,hm⟩ := exists_ordinaryPlan_minimizes μ ν
  obtain ⟨_,_,_,_,hp⟩ := exists_logDensity_optimalDualPair γ (fun π ↦ hm π.1) hτ
  exact ⟨_,_,hp⟩

section Converse

variable [PseudoMetricSpace X] {μ ν : FiniteMeasure X} {τ : ℝ}
  {φ₀ φ₁ ψ₀ ψ₁ : X → EReal}

omit [PseudoMetricSpace X] in
private theorem ae_eq_of_toReal_ae_eq {a b : X → ℝ≥0∞} {m : Measure X}
    (ha : ∀ᵐ x ∂m, a x ≠ ⊤) (hb : ∀ᵐ x ∂m, b x ≠ ⊤)
    (he : (fun x ↦ (a x).toReal) =ᵐ[m] (fun x ↦ (b x).toReal)) : a =ᵐ[m] b := by
  filter_upwards [ha, hb, he] with x h₀ h₁ hx
  rw [← ENNReal.ofReal_toReal h₀, ← ENNReal.ofReal_toReal h₁, hx]

/-- The exponential factors of any two Borel maximizers agree at each endpoint
almost everywhere, even when some factor vanishes. -/
theorem IsBorelOptimalDualPair.factors_ae_eq (h : IsBorelOptimalDualPair μ ν τ φ₀ φ₁)
    (hτ : 0 < τ) (k : IsBorelOptimalDualPair μ ν τ ψ₀ ψ₁) :
    (fun x ↦ dualSourceFactor τ (φ₀ x)) =ᵐ[μ.toMeasure] (fun x ↦ dualSourceFactor τ (ψ₀ x)) ∧
    (fun y ↦ dualTargetFactor τ (φ₁ y)) =ᵐ[ν.toMeasure] (fun y ↦ dualTargetFactor τ (ψ₁ y)) := by
  have a := dualFactorsOn_extended ⟨μ⟩ ⟨ν⟩ hτ h.measurable_source h.measurable_target
    h.sourceFactor_lt_top h.targetFactor_lt_top h.admissible
  have b := dualFactorsOn_extended ⟨μ⟩ ⟨ν⟩ hτ k.measurable_source k.measurable_target
    k.sourceFactor_lt_top k.targetFactor_lt_top k.admissible
  have ha := (extended_attains_iff_factor_mass ⟨μ⟩ ⟨ν⟩ hτ h.measurable_source h.measurable_target
    h.sourceFactor_lt_top h.targetFactor_lt_top).1 h.value_eq.symm
  have hb := (extended_attains_iff_factor_mass ⟨μ⟩ ⟨ν⟩ hτ k.measurable_source k.measurable_target
    k.sourceFactor_lt_top k.targetFactor_lt_top).1 k.value_eq.symm
  obtain ⟨hs,ht⟩ := attaining_dualFactors_ae_unique a b ha hb
  exact ⟨ae_eq_of_toReal_ae_eq (a.full_left.mono fun _ hx ↦ hx.ne)
    (b.full_left.mono fun _ hx ↦ hx.ne) hs, ae_eq_of_toReal_ae_eq (a.full_right.mono fun _ hx ↦ hx.ne)
    (b.full_right.mono fun _ hx ↦ hx.ne) ht⟩

variable [BorelSpace X] [SecondCountableTopology X]

/-- An arbitrary attaining Borel pair recovers the canonical marginal densities
of every ordinary minimizing plan. -/
theorem IsBorelOptimalDualPair.factors_ae_eq_rnDeriv (h : IsBorelOptimalDualPair μ ν τ φ₀ φ₁)
    (hτ : 0 < τ) (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    (fun x ↦ dualSourceFactor τ (φ₀ x)) =ᵐ[μ.toMeasure] γ.1.toMeasure.fst.rnDeriv μ ∧
    (fun y ↦ dualTargetFactor τ (φ₁ y)) =ᵐ[ν.toMeasure] γ.1.toMeasure.snd.rnDeriv ν := by
  obtain ⟨A,B,hA,hB,k⟩ := exists_logDensity_optimalDualPair γ hmin hτ
  obtain ⟨hs,ht⟩ := h.factors_ae_eq hτ k
  exact ⟨hs.trans ((show ∀ᵐ x ∂μ.toMeasure, x ∈ A from hA.conull).mono fun _ hx ↦
      dualSourceFactor_logDensitySourcePotential hτ _ hx),
    ht.trans ((show ∀ᵐ y ∂ν.toMeasure, y ∈ B from hB.conull).mono fun _ hy ↦
      dualTargetFactor_logDensityTargetPotential hτ _ hy)⟩

/-- For an admissible Borel pair, equality in weak duality is equivalent to
its exponential factors representing the marginals of any fixed ordinary optimizer. -/
theorem isBorelOptimalDualPair_iff_factors_ae_eq_rnDeriv (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1)
    (hτ : 0 < τ) (m₀ : Measurable φ₀) (m₁ : Measurable φ₁)
    (f₀ : (∫⁻ x, dualSourceFactor τ (φ₀ x) ∂μ.toMeasure) < ⊤)
    (f₁ : (∫⁻ y, dualTargetFactor τ (φ₁ y) ∂ν.toMeasure) < ⊤)
    (hadm : ∀ x y, dist x y < Real.pi / 2 →
      φ₁ y ≤ φ₀ x + ((-Real.log (Real.cos (dist x y)) / τ : ℝ) : EReal)) :
    IsBorelOptimalDualPair μ ν τ φ₀ φ₁ ↔
      (fun x ↦ dualSourceFactor τ (φ₀ x)) =ᵐ[μ.toMeasure] γ.1.toMeasure.fst.rnDeriv μ ∧
      (fun y ↦ dualTargetFactor τ (φ₁ y)) =ᵐ[ν.toMeasure] γ.1.toMeasure.snd.rnDeriv ν := by
  refine ⟨fun h ↦ h.factors_ae_eq_rnDeriv hτ γ hmin, ?_⟩
  rintro ⟨hs,ht⟩
  obtain ⟨i₀,i₁,_⟩ := hk_weak_duality_extended ⟨μ⟩ ⟨ν⟩ hτ m₀ m₁ f₀ f₁ hadm
  refine ⟨m₀,m₁,f₀,f₁,hadm,i₀,i₁,?_⟩
  rw [hkDistance_sq_div_eq_integral_rnDeriv_of_minimizes γ hmin hτ]
  apply congrArg₂ (· - ·)
  · apply integral_congr_ae
    filter_upwards [ht, dualTargetPotential_ae_eq_real ν.toMeasure τ m₁ f₁] with y hy he
    rw [he, EReal.toReal_coe, hy]
  · apply integral_congr_ae
    filter_upwards [hs, dualSourcePotential_ae_eq_real μ.toMeasure τ m₀ f₀] with x hx he
    rw [he, EReal.toReal_coe, hx]

/-- Extended logarithmic identities from (2.46). They apply to the whole endpoint
almost everywhere, with log zero equal to minus infinity. -/
theorem IsBorelOptimalDualPair.ae_log_densities (h : IsBorelOptimalDualPair μ ν τ φ₀ φ₁)
    (hτ : 0 < τ) (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    φ₀ =ᵐ[μ.toMeasure] (fun x ↦ (((2*τ)⁻¹ : ℝ) : EReal) * ENNReal.log (γ.1.toMeasure.fst.rnDeriv μ x)) ∧
    φ₁ =ᵐ[ν.toMeasure] (fun y ↦ (((-(2*τ))⁻¹ : ℝ) : EReal) * ENNReal.log (γ.1.toMeasure.snd.rnDeriv ν y)) := by
  obtain ⟨hs,ht⟩ := h.factors_ae_eq_rnDeriv hτ γ hmin
  constructor
  · filter_upwards [hs] with x hx
    rw [← hx, dualSourceFactor_log_inverse hτ]
  · filter_upwards [ht] with y hy
    rw [← hy, dualTargetFactor_log_inverse hτ]

/-- Near the opposite support the optimal logarithmic potentials equal finite
real logarithms almost everywhere. On the respective far parts their values
are minus infinity at the source and plus infinity at the target. -/
theorem IsBorelOptimalDualPair.ae_near_far_values (h : IsBorelOptimalDualPair μ ν τ φ₀ φ₁)
    (hτ : 0 < τ) (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    (∀ᵐ x ∂μ.toMeasure,
      (x ∈ activeSupport μ ν → φ₀ x = ((Real.log (γ.1.toMeasure.fst.rnDeriv μ x).toReal /
        (2 * τ) : ℝ) : EReal)) ∧ (x ∈ farSupport μ ν → φ₀ x = ⊥)) ∧
    (∀ᵐ y ∂ν.toMeasure,
      (y ∈ activeSupport ν μ → φ₁ y = ((-Real.log (γ.1.toMeasure.snd.rnDeriv ν y).toReal /
        (2 * τ) : ℝ) : EReal)) ∧ (y ∈ farSupport ν μ → φ₁ y = ⊤)) := by
  obtain ⟨A,B,hA,hB,_,_⟩ := exists_optimal_density_sets γ hmin
  obtain ⟨hs,ht⟩ := h.ae_log_densities hτ γ hmin
  constructor
  · filter_upwards [hs, (show ∀ᵐ x ∂μ.toMeasure, x ∈ A from hA.conull)] with x he hx
    constructor
    · intro hn
      rw [he, ENNReal.log_pos_real' (ENNReal.toReal_pos (hA.pos_near x hx hn).ne' (hA.finite x hx)),
        ← EReal.coe_mul]
      congr 1
      ring
    · intro hf
      rw [he, hA.zero_far x hx hf, ENNReal.log_zero, EReal.coe_mul_bot_of_pos (by positivity)]
  · filter_upwards [ht, (show ∀ᵐ y ∂ν.toMeasure, y ∈ B from hB.conull)] with y he hy
    constructor
    · intro hn
      rw [he, ENNReal.log_pos_real' (ENNReal.toReal_pos (hB.pos_near y hy hn).ne' (hB.finite y hy)),
        ← EReal.coe_mul]
      congr 1
      ring
    · intro hf
      rw [he, hB.zero_far y hy hf, ENNReal.log_zero, EReal.coe_mul_bot_of_neg (inv_lt_zero'.mpr (neg_lt_zero.mpr (by positivity : 0 < 2 * τ)))]

/-- Every ordinary optimizer is concentrated on short pairs where both optimal
potentials are real and their difference is the logarithmic cost. -/
theorem IsBorelOptimalDualPair.ae_real_contact (h : IsBorelOptimalDualPair μ ν τ φ₀ φ₁)
    (hτ : 0 < τ) (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    ∀ᵐ z ∂γ.1.toMeasure, dist z.1 z.2 < Real.pi / 2 ∧
      ∃ u v : ℝ, φ₀ z.1 = (u : EReal) ∧ φ₁ z.2 = (v : EReal) ∧
        v - u = -Real.log (Real.cos (dist z.1 z.2)) / τ := by
  obtain ⟨hs,ht⟩ := h.factors_ae_eq_rnDeriv hτ γ hmin
  have fs := Measure.rnDeriv_lt_top γ.1.toMeasure.fst μ.toMeasure
  have ft := Measure.rnDeriv_lt_top γ.1.toMeasure.snd ν.toMeasure
  have hc := ae_dist_lt_of_objective_ne_top
    (objective_ne_top_of_minimizes ((minimizes_on_ordinaryPlans_iff γ).1 hmin))
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (γ.2.1.ae_le (hs.and fs)),
    ae_of_ae_map measurable_snd.aemeasurable (γ.2.2.ae_le (ht.and ft)), hc,
    ae_rnDeriv_mul_eq_cos_sq_of_minimizes γ hmin] with z hx hy hd hprod
  refine ⟨hd, exists_real_dual_contact_of_factor_eq hτ dist_nonneg hd
    (hx.1.trans_ne hx.2.ne) (hy.1.trans_ne hy.2.ne) ?_⟩
  simpa only [hx.1, hy.1, min_eq_left hd.le] using hprod

/-- Along transport, the corrected (2.45b) gives both strict inequalities for the transformed
dual coordinates and identifies the product of the two factors with the squared cosine. -/
theorem IsBorelOptimalDualPair.ae_transformed_contact (h : IsBorelOptimalDualPair μ ν τ φ₀ φ₁)
    (hτ : 0 < τ) (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    ∀ᵐ z ∂γ.1.toMeasure,
      let u := (dualSourcePotential τ (φ₀ z.1)).toReal
      let v := (dualTargetPotential τ (φ₁ z.2)).toReal
      (-u) < 1 / (2 * τ) ∧ v < 1 / (2 * τ) ∧
        (1 + 2 * τ * u) * (1 - 2 * τ * v) = hopfLaxCos (dist z.1 z.2) ^ 2 := by
  obtain ⟨hs,ht⟩ := h.factors_ae_eq_rnDeriv hτ γ hmin
  have h₀ := dualSourcePotential_ae_eq_real μ.toMeasure τ h.measurable_source h.sourceFactor_lt_top
  have h₁ := dualTargetPotential_ae_eq_real ν.toMeasure τ h.measurable_target h.targetFactor_lt_top
  have ha : ∀ᵐ x ∂γ.1.toMeasure.fst, (γ.1.toMeasure.fst.rnDeriv μ x).toReal ≠ 0 :=
    ae_iff.mpr (measure_compl_activeSet γ.2.1)
  have hb : ∀ᵐ y ∂γ.1.toMeasure.snd, (γ.1.toMeasure.snd.rnDeriv ν y).toReal ≠ 0 :=
    ae_iff.mpr (measure_compl_activeSet γ.2.2)
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (γ.2.1.ae_le (h₀.and hs)),
    ae_of_ae_map measurable_snd.aemeasurable (γ.2.2.ae_le (h₁.and ht)),
    ae_of_ae_map measurable_fst.aemeasurable ha, ae_of_ae_map measurable_snd.aemeasurable hb,
    ae_rnDeriv_mul_eq_cos_sq_of_minimizes γ hmin] with z hx hy hxa hya hz
  have hp : 0 < (γ.1.toMeasure.fst.rnDeriv μ z.1).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg hxa.symm
  have hq : 0 < (γ.1.toMeasure.snd.rnDeriv ν z.2).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg hya.symm
  have h₂ : 0 < 2 * τ := by positivity
  have he := congrArg ENNReal.toReal hz
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at he
  dsimp only
  rw [hx.1,hy.1,EReal.toReal_coe,EReal.toReal_coe,hx.2,hy.2]
  refine ⟨?_,?_,?_⟩
  · rw [← neg_div, div_lt_div_iff_of_pos_right h₂]
    linarith
  · rw [div_lt_div_iff_of_pos_right h₂]
    linarith
  · unfold hopfLaxCos
    rw [← he]
    congr 1 <;> field_simp <;> ring

/-- All ordinary LET minimizers have the same two marginals. The optimal joint plan
itself can vary. -/
theorem marginal_eq_of_minimizes (γ π : OrdinaryPlan μ ν)
    (hg : ∀ ζ : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν ζ.1)
    (hp : ∀ ζ : OrdinaryPlan μ ν, objective μ ν π.1 ≤ objective μ ν ζ.1) :
    γ.1.toMeasure.fst = π.1.toMeasure.fst ∧ γ.1.toMeasure.snd = π.1.toMeasure.snd := by
  obtain ⟨_,_,_,_,h⟩ := exists_logDensity_optimalDualPair γ hg (τ := 1) zero_lt_one
  obtain ⟨h₀,h₁⟩ := h.factors_ae_eq_rnDeriv zero_lt_one γ hg
  obtain ⟨k₀,k₁⟩ := h.factors_ae_eq_rnDeriv zero_lt_one π hp
  constructor
  · rw [← Measure.withDensity_rnDeriv_eq _ _ γ.2.1, ← Measure.withDensity_rnDeriv_eq _ _ π.2.1]
    exact withDensity_congr_ae (h₀.symm.trans k₀)
  · rw [← Measure.withDensity_rnDeriv_eq _ _ γ.2.2, ← Measure.withDensity_rnDeriv_eq _ _ π.2.2]
    exact withDensity_congr_ae (h₁.symm.trans k₁)

end Converse
end EVIPaper.LogEntropyTransport
