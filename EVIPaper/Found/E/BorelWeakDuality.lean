module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.DualFactors
public import EVIPaper.Found.E.WeakDuality

/-! codex. The integral normalization and extended Borel weak duality in LMS23 (2.36)–(2.37). -/

@[expose] public section

namespace EVIPaper

open Set MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The extended source Legendre transform in LMS23 (2.31). -/
noncomputable def dualSourcePotential (τ : ℝ) (a : EReal) : EReal :=
  ((dualSourceFactor τ a : EReal) - 1) * (((2 * τ)⁻¹ : ℝ) : EReal)

/-- The extended target Legendre transform in LMS23 (2.31). -/
noncomputable def dualTargetPotential (τ : ℝ) (b : EReal) : EReal :=
  (1 - (dualTargetFactor τ b : EReal)) * (((2 * τ)⁻¹ : ℝ) : EReal)

/-- Finite source exponential integral supplies a finite real representative almost everywhere. -/
theorem dualSourcePotential_ae_eq_real (μ : Measure X) (τ : ℝ) {φ : X → EReal}
    (hφ : Measurable φ) (h : (∫⁻ x, dualSourceFactor τ (φ x) ∂μ) < ∞) :
    (fun x ↦ dualSourcePotential τ (φ x)) =ᵐ[μ] fun x ↦
      ((((dualSourceFactor τ (φ x)).toReal - 1) / (2 * τ) : ℝ) : EReal) := by
  filter_upwards [ae_lt_top ((measurable_dualSourceFactor τ).comp hφ) h.ne] with x hx
  change dualSourceFactor τ (φ x) < ∞ at hx
  simp only [dualSourcePotential, div_eq_mul_inv, EReal.coe_mul, EReal.coe_sub, EReal.coe_one,
    EReal.coe_ennreal_toReal hx.ne]

/-- Finite target exponential integral supplies a finite real representative almost everywhere. -/
theorem dualTargetPotential_ae_eq_real (ν : Measure X) (τ : ℝ) {φ : X → EReal}
    (hφ : Measurable φ) (h : (∫⁻ y, dualTargetFactor τ (φ y) ∂ν) < ∞) :
    (fun y ↦ dualTargetPotential τ (φ y)) =ᵐ[ν] fun y ↦
      (((1 - (dualTargetFactor τ (φ y)).toReal) / (2 * τ) : ℝ) : EReal) := by
  filter_upwards [ae_lt_top ((measurable_dualTargetFactor τ).comp hφ) h.ne] with y hy
  change dualTargetFactor τ (φ y) < ∞ at hy
  simp only [dualTargetPotential, div_eq_mul_inv, EReal.coe_mul, EReal.coe_sub, EReal.coe_one,
    EReal.coe_ennreal_toReal hy.ne]

variable [PseudoMetricSpace X]

/-- Weak duality in exponential factors on a rectangle of full endpoint measure, in the
normalization of LMS23 (2.40). Pairs with an infinite factor need no product constraint. -/
theorem hk_weak_duality_factors_on (μ ν : HKMeasure X) {τ : ℝ} (hτ : 0 < τ)
    {A B : X → ℝ≥0∞} {s t : Set X} (hA : Measurable A) (hB : Measurable B)
    (ms : MeasurableSet s) (mt : MeasurableSet t)
    (hμ : μ.toFiniteMeasure.toMeasure sᶜ = 0) (hν : ν.toFiniteMeasure.toMeasure tᶜ = 0)
    (ha : (∫⁻ x, A x ∂μ.toFiniteMeasure.toMeasure) ≠ ∞)
    (hb : (∫⁻ y, B y ∂ν.toFiniteMeasure.toMeasure) ≠ ∞)
    (hab : ∀ x ∈ s, ∀ y ∈ t, A x ≠ ⊤ → B y ≠ ⊤ →
      ENNReal.ofReal (Real.cos (min (dist x y) (Real.pi / 2)) ^ 2) ≤ A x * B y) :
    Integrable (fun x ↦ ((A x).toReal - 1) / (2 * τ)) μ.toFiniteMeasure.toMeasure ∧
    Integrable (fun y ↦ (1 - (B y).toReal) / (2 * τ)) ν.toFiniteMeasure.toMeasure ∧
    ((∫ y, (1 - (B y).toReal) / (2 * τ) ∂ν.toFiniteMeasure.toMeasure) -
      ∫ x, ((A x).toReal - 1) / (2 * τ) ∂μ.toFiniteMeasure.toMeasure) ≤
        hkDistance μ ν ^ 2 / (2 * τ) := by
  have hmass := hkCostInf_ennreal_factor_bound_on μ ν hA hB ms mt hμ hν hab
  have hiA := integrable_toReal_of_lintegral_ne_top hA.aemeasurable ha
  have hiB := integrable_toReal_of_lintegral_ne_top hB.aemeasurable hb
  refine ⟨(hiA.sub (integrable_const 1)).div_const _, ((integrable_const 1).sub hiB).div_const _, ?_⟩
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ha, hb⟩, hkCostInf_ne_top μ ν⟩) hmass
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ha, hb⟩) (hkCostInf_ne_top μ ν),
    ENNReal.toReal_add ha hb] at hreal
  rw [integral_div, integral_div, integral_sub (integrable_const _) hiB,
    integral_sub hiA (integrable_const _), integral_toReal hA.aemeasurable (ae_lt_top hA ha),
    integral_toReal hB.aemeasurable (ae_lt_top hB hb), ← sub_div,
    div_le_div_iff_of_pos_right (by positivity : 0 < 2 * τ)]
  simp only [integral_const, smul_eq_mul, mul_one, Measure.real, hkDistance,
    Real.sq_sqrt ENNReal.toReal_nonneg]
  linarith

/-- LMS23 (2.36)–(2.37) for extended Borel potentials. Finite exponential integrals give
integrable representatives of both Legendre transforms. Their integral difference bounds squared HK from below after scaling. -/
theorem hk_weak_duality_extended (μ ν : HKMeasure X) {τ : ℝ} (hτ : 0 < τ)
    {φ₀ φ₁ : X → EReal} (m₀ : Measurable φ₀) (m₁ : Measurable φ₁)
    (h₀ : (∫⁻ x, dualSourceFactor τ (φ₀ x) ∂μ.toFiniteMeasure.toMeasure) < ∞)
    (h₁ : (∫⁻ y, dualTargetFactor τ (φ₁ y) ∂ν.toFiniteMeasure.toMeasure) < ∞)
    (hadm : ∀ x y, dist x y < Real.pi / 2 →
      φ₁ y ≤ φ₀ x + ((-Real.log (Real.cos (dist x y)) / τ : ℝ) : EReal)) :
    Integrable (fun x ↦ (dualSourcePotential τ (φ₀ x)).toReal) μ.toFiniteMeasure.toMeasure ∧
    Integrable (fun y ↦ (dualTargetPotential τ (φ₁ y)).toReal) ν.toFiniteMeasure.toMeasure ∧
    ((∫ y, (dualTargetPotential τ (φ₁ y)).toReal ∂ν.toFiniteMeasure.toMeasure) -
      ∫ x, (dualSourcePotential τ (φ₀ x)).toReal ∂μ.toFiniteMeasure.toMeasure) ≤
        hkDistance μ ν ^ 2 / (2 * τ) := by
  have mA : Measurable (fun x ↦ dualSourceFactor τ (φ₀ x)) :=
    (measurable_dualSourceFactor τ).comp m₀
  have mB : Measurable (fun y ↦ dualTargetFactor τ (φ₁ y)) :=
    (measurable_dualTargetFactor τ).comp m₁
  obtain ⟨iA, iB, hob⟩ := hk_weak_duality_factors_on μ ν hτ mA mB
    MeasurableSet.univ MeasurableSet.univ (by simp) (by simp) h₀.ne h₁.ne
    (fun x _ y _ hA hB ↦ ofReal_cos_sq_le_dualFactor_product hτ dist_nonneg hA hB (hadm x y))
  have e₀ := (dualSourcePotential_ae_eq_real μ.toFiniteMeasure.toMeasure τ m₀ h₀).fun_comp
    EReal.toReal
  have e₁ := (dualTargetPotential_ae_eq_real ν.toFiniteMeasure.toMeasure τ m₁ h₁).fun_comp
    EReal.toReal
  exact ⟨iA.congr e₀.symm, iB.congr e₁.symm, (integral_congr_ae e₁).symm ▸
    (integral_congr_ae e₀).symm ▸ hob⟩

end EVIPaper
