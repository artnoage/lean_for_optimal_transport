module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.BorelWeakDuality
import Mathlib.Tactic

/-!
# Uniqueness of attaining Borel factors

codex. The componentwise geometric mean of two feasible factor pairs is feasible on the
intersection of their conull rectangles. Equality in the integrated arithmetic–geometric mean
inequality yields uniqueness of both factors in the endpoint measures.
-/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]

/-- A pair of integrable Borel factors satisfying the dual constraint on its own rectangle
of full endpoint measure. Nonnegativity is only required on the two rectangle factors. -/
structure DualFactorsOn (μ ν : HKMeasure X) (S T : Set X) (A B : X → ℝ) : Prop where
  measurable_left : Measurable A
  measurable_right : Measurable B
  integrable_left : Integrable A μ.toFiniteMeasure.toMeasure
  integrable_right : Integrable B ν.toFiniteMeasure.toMeasure
  measurableSet_left : MeasurableSet S
  measurableSet_right : MeasurableSet T
  full_left : ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure, x ∈ S
  full_right : ∀ᵐ y ∂ν.toFiniteMeasure.toMeasure, y ∈ T
  nonneg_left : ∀ x ∈ S, 0 ≤ A x
  nonneg_right : ∀ y ∈ T, 0 ≤ B y
  product_bound : ∀ x ∈ S, ∀ y ∈ T, Real.cos (min (dist x y) (Real.pi / 2)) ^ 2 ≤ A x * B y

variable {μ ν : HKMeasure X} {S T S' T' : Set X} {A B A' B' : X → ℝ}

/-- Weak duality as a lower bound on the total integrated factors, in the normalization that
does not involve the choice of potential scale. -/
theorem DualFactorsOn.mass_sub_sq_le_integrals (h : DualFactorsOn μ ν S T A B) :
    μ.toFiniteMeasure.toMeasure.real univ + ν.toFiniteMeasure.toMeasure.real univ -
      hkDistance μ ν ^ 2 ≤ (∫ x, A x ∂μ.toFiniteMeasure.toMeasure) +
        ∫ y, B y ∂ν.toFiniteMeasure.toMeasure := by
  have hae := h.full_left.mono h.nonneg_left
  have hbe := h.full_right.mono h.nonneg_right
  have hm := hkCostInf_factor_bound_on μ ν h.measurable_left h.measurable_right
    h.measurableSet_left h.measurableSet_right (ae_iff.mp h.full_left) (ae_iff.mp h.full_right)
    h.nonneg_left h.nonneg_right h.product_bound
  rw [← ofReal_integral_eq_lintegral_ofReal h.integrable_left hae,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable_right hbe] at hm
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩, hkCostInf_ne_top μ ν⟩) hm
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
      (hkCostInf_ne_top μ ν), ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hae),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hbe)] at hr
  rw [hkDistance, Real.sq_sqrt ENNReal.toReal_nonneg]
  exact sub_le_iff_le_add.mpr hr

private noncomputable def geom (a b : ℝ) : ℝ := Real.sqrt a * Real.sqrt b

private theorem geom_nonneg (a b : ℝ) : 0 ≤ geom a b :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem geom_le_avg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : geom a b ≤ (a + b) / 2 := by
  unfold geom
  nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (Real.sqrt a - Real.sqrt b)]

private theorem eq_of_geom_eq_avg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : geom a b = (a + b) / 2) : a = b := by
  unfold geom at h
  have hsq : (Real.sqrt a - Real.sqrt b) ^ 2 = 0 := by
    nlinarith only [h, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hs := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [← Real.sq_sqrt ha, ← Real.sq_sqrt hb, hs]

private theorem geom_product_bound {a b c d k : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : k ≤ a * b) (hcd : k ≤ c * d) : k ≤ geom a c * geom b d := by
  calc
    k = Real.sqrt k * Real.sqrt k := (Real.mul_self_sqrt hk).symm
    _ ≤ Real.sqrt (a * b) * Real.sqrt (c * d) := mul_le_mul (Real.sqrt_le_sqrt hab)
      (Real.sqrt_le_sqrt hcd) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul ha, Real.sqrt_mul hc]; unfold geom; ring

omit [PseudoMetricSpace X] in
private theorem measurable_geom {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ geom (f x) (g x)) :=
  (Real.continuous_sqrt.measurable.comp hf).mul (Real.continuous_sqrt.measurable.comp hg)

omit [PseudoMetricSpace X] in
private theorem integrable_geom {m : Measure X} {f g : X → ℝ} (mf : Measurable f)
    (mg : Measurable g) (hf : Integrable f m) (hg : Integrable g m)
    (h₀ : ∀ᵐ x ∂m, 0 ≤ f x) (h₁ : ∀ᵐ x ∂m, 0 ≤ g x) : Integrable (fun x ↦ geom (f x) (g x)) m := by
  apply ((hf.add hg).div_const 2).mono' (measurable_geom mf mg).aestronglyMeasurable
  filter_upwards [h₀, h₁] with x hx hy
  simpa only [Real.norm_eq_abs, abs_of_nonneg (geom_nonneg _ _), Pi.add_apply] using geom_le_avg hx hy

private theorem factorsOn_geom (h : DualFactorsOn μ ν S T A B) (h' : DualFactorsOn μ ν S' T' A' B') :
    DualFactorsOn μ ν (S ∩ S') (T ∩ T') (fun x ↦ geom (A x) (A' x)) (fun y ↦ geom (B y) (B' y)) :=
  ⟨measurable_geom h.measurable_left h'.measurable_left, measurable_geom h.measurable_right h'.measurable_right,
    integrable_geom h.measurable_left h'.measurable_left h.integrable_left h'.integrable_left
      (h.full_left.mono h.nonneg_left) (h'.full_left.mono h'.nonneg_left),
    integrable_geom h.measurable_right h'.measurable_right h.integrable_right h'.integrable_right
      (h.full_right.mono h.nonneg_right) (h'.full_right.mono h'.nonneg_right),
    h.measurableSet_left.inter h'.measurableSet_left, h.measurableSet_right.inter h'.measurableSet_right,
    h.full_left.and h'.full_left, h.full_right.and h'.full_right, fun _ _ ↦ geom_nonneg _ _,
    fun _ _ ↦ geom_nonneg _ _, fun x hx y hy ↦ geom_product_bound (sq_nonneg _) (h.nonneg_left x hx.1)
      (h'.nonneg_left x hx.2) (h.product_bound x hx.1 y hy.1) (h'.product_bound x hx.2 y hy.2)⟩

omit [PseudoMetricSpace X] in
private theorem integral_geom_le_and_eq {m : Measure X} {f g : X → ℝ}
    (hf : Integrable f m) (hg : Integrable g m) (hi : Integrable (fun x ↦ geom (f x) (g x)) m)
    (h₀ : ∀ᵐ x ∂m, 0 ≤ f x) (h₁ : ∀ᵐ x ∂m, 0 ≤ g x) :
    (∫ x, geom (f x) (g x) ∂m) ≤ ((∫ x, f x ∂m) + ∫ x, g x ∂m) / 2 ∧
      ((∫ x, geom (f x) (g x) ∂m) = ((∫ x, f x ∂m) + ∫ x, g x ∂m) / 2 → f =ᵐ[m] g) := by
  have ha : Integrable (fun x ↦ (f x + g x) / 2) m := (hf.add hg).div_const 2
  have hle : (fun x ↦ geom (f x) (g x)) ≤ᵐ[m] (fun x ↦ (f x + g x) / 2) :=
    (h₀.and h₁).mono fun _ hx ↦ geom_le_avg hx.1 hx.2
  have he : (∫ x, (f x + g x) / 2 ∂m) = ((∫ x, f x ∂m) + ∫ x, g x ∂m) / 2 := by
    rw [integral_div, integral_add hf hg]
  refine ⟨(integral_mono_ae hi ha hle).trans_eq he, fun h ↦ ?_⟩
  have heq := (integral_eq_iff_of_ae_le hi ha hle).mp (h.trans he.symm)
  filter_upwards [h₀, h₁, heq] with x hx hy hz using eq_of_geom_eq_avg hx hy hz

/-- Two feasible Borel factor pairs attaining the HK dual value agree almost everywhere
for each endpoint. The two rectangles of feasibility may be different. -/
theorem attaining_dualFactors_ae_unique (h : DualFactorsOn μ ν S T A B)
    (h' : DualFactorsOn μ ν S' T' A' B')
    (hval : (∫ x, A x ∂μ.toFiniteMeasure.toMeasure) + (∫ y, B y ∂ν.toFiniteMeasure.toMeasure) =
      μ.toFiniteMeasure.toMeasure.real univ + ν.toFiniteMeasure.toMeasure.real univ - hkDistance μ ν ^ 2)
    (hval' : (∫ x, A' x ∂μ.toFiniteMeasure.toMeasure) + (∫ y, B' y ∂ν.toFiniteMeasure.toMeasure) =
      μ.toFiniteMeasure.toMeasure.real univ + ν.toFiniteMeasure.toMeasure.real univ - hkDistance μ ν ^ 2) :
    A =ᵐ[μ.toFiniteMeasure.toMeasure] A' ∧ B =ᵐ[ν.toFiniteMeasure.toMeasure] B' := by
  have hm := factorsOn_geom h h'
  have weak := hm.mass_sub_sq_le_integrals
  obtain ⟨hA, eA⟩ := integral_geom_le_and_eq h.integrable_left h'.integrable_left hm.integrable_left
    (h.full_left.mono h.nonneg_left) (h'.full_left.mono h'.nonneg_left)
  obtain ⟨hB, eB⟩ := integral_geom_le_and_eq h.integrable_right h'.integrable_right hm.integrable_right
    (h.full_right.mono h.nonneg_right) (h'.full_right.mono h'.nonneg_right)
  exact ⟨eA (by linarith only [weak, hA, hB, hval, hval']),
    eB (by linarith only [weak, hA, hB, hval, hval'])⟩

/-- Convert finite-integral extended nonnegative factors to real factors on a conull
rectangle carrying finite representatives and the pointwise product inequality. -/
theorem dualFactorsOn_of_ennreal_rectangle (μ ν : HKMeasure X) {A B : X → ℝ≥0∞}
    {S T : Set X} (mA : Measurable A) (mB : Measurable B)
    (iA : (∫⁻ x, A x ∂μ.toFiniteMeasure.toMeasure) ≠ ⊤)
    (iB : (∫⁻ y, B y ∂ν.toFiniteMeasure.toMeasure) ≠ ⊤)
    (mS : MeasurableSet S) (mT : MeasurableSet T)
    (hS : ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure, x ∈ S) (hT : ∀ᵐ y ∂ν.toFiniteMeasure.toMeasure, y ∈ T)
    (hA : ∀ x ∈ S, A x < ⊤) (hB : ∀ y ∈ T, B y < ⊤) (hab : ∀ x ∈ S, ∀ y ∈ T,
      ENNReal.ofReal (Real.cos (min (dist x y) (Real.pi / 2)) ^ 2) ≤ A x * B y) :
    DualFactorsOn μ ν S T (fun x ↦ (A x).toReal) (fun y ↦ (B y).toReal) := by
  refine ⟨mA.ennreal_toReal, mB.ennreal_toReal, integrable_toReal_of_lintegral_ne_top mA.aemeasurable iA,
    integrable_toReal_of_lintegral_ne_top mB.aemeasurable iB, mS, mT, hS, hT,
    fun _ _ ↦ ENNReal.toReal_nonneg, fun _ _ ↦ ENNReal.toReal_nonneg, ?_⟩
  intro x hx y hy
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top (hA x hx).ne (hB y hy).ne) (hab x hx y hy)
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul] using hle

/-- An admissible pair of extended potentials gives feasible real factors on the respective
sets where the exponentials are finite. The integral hypotheses make both sets conull. -/
theorem dualFactorsOn_extended (μ ν : HKMeasure X) {τ : ℝ} (hτ : 0 < τ)
    {φ₀ φ₁ : X → EReal} (m₀ : Measurable φ₀) (m₁ : Measurable φ₁)
    (h₀ : (∫⁻ x, dualSourceFactor τ (φ₀ x) ∂μ.toFiniteMeasure.toMeasure) < ⊤)
    (h₁ : (∫⁻ y, dualTargetFactor τ (φ₁ y) ∂ν.toFiniteMeasure.toMeasure) < ⊤)
    (hadm : ∀ x y, dist x y < Real.pi / 2 →
      φ₁ y ≤ φ₀ x + ((-Real.log (Real.cos (dist x y)) / τ : ℝ) : EReal)) :
    DualFactorsOn μ ν {x | dualSourceFactor τ (φ₀ x) < ⊤} {y | dualTargetFactor τ (φ₁ y) < ⊤}
      (fun x ↦ (dualSourceFactor τ (φ₀ x)).toReal) (fun y ↦ (dualTargetFactor τ (φ₁ y)).toReal) := by
  have mA : Measurable (fun x ↦ dualSourceFactor τ (φ₀ x)) := (measurable_dualSourceFactor τ).comp m₀
  have mB : Measurable (fun y ↦ dualTargetFactor τ (φ₁ y)) := (measurable_dualTargetFactor τ).comp m₁
  exact dualFactorsOn_of_ennreal_rectangle μ ν mA mB h₀.ne h₁.ne
    (measurableSet_lt mA measurable_const) (measurableSet_lt mB measurable_const)
    (ae_lt_top mA h₀.ne) (ae_lt_top mB h₁.ne) (fun _ hx ↦ hx) (fun _ hy ↦ hy)
    (fun x hx y hy ↦ ofReal_cos_sq_le_dualFactor_product hτ dist_nonneg
      (LT.lt.ne hx) (LT.lt.ne hy) (hadm x y))

/-- Attainment in the extended formulation (2.36) is equivalent to equality in the
factor integral bound. All four integrals use the actual endpoint measures. -/
theorem extended_attains_iff_factor_mass (μ ν : HKMeasure X) {τ : ℝ} (hτ : 0 < τ)
    {φ₀ φ₁ : X → EReal} (m₀ : Measurable φ₀) (m₁ : Measurable φ₁)
    (h₀ : (∫⁻ x, dualSourceFactor τ (φ₀ x) ∂μ.toFiniteMeasure.toMeasure) < ⊤)
    (h₁ : (∫⁻ y, dualTargetFactor τ (φ₁ y) ∂ν.toFiniteMeasure.toMeasure) < ⊤) :
    ((∫ y, (dualTargetPotential τ (φ₁ y)).toReal ∂ν.toFiniteMeasure.toMeasure) -
      ∫ x, (dualSourcePotential τ (φ₀ x)).toReal ∂μ.toFiniteMeasure.toMeasure) =
        hkDistance μ ν ^ 2 / (2 * τ) ↔
      (∫ x, (dualSourceFactor τ (φ₀ x)).toReal ∂μ.toFiniteMeasure.toMeasure) +
        (∫ y, (dualTargetFactor τ (φ₁ y)).toReal ∂ν.toFiniteMeasure.toMeasure) =
          μ.toFiniteMeasure.toMeasure.real univ + ν.toFiniteMeasure.toMeasure.real univ -
            hkDistance μ ν ^ 2 := by
  have mA := (measurable_dualSourceFactor τ).comp m₀
  have mB := (measurable_dualTargetFactor τ).comp m₁
  have iA := integrable_toReal_of_lintegral_ne_top mA.aemeasurable h₀.ne
  have iB := integrable_toReal_of_lintegral_ne_top mB.aemeasurable h₁.ne
  simp only [Function.comp_apply] at iA iB
  have eA := (dualSourcePotential_ae_eq_real μ.toFiniteMeasure.toMeasure τ m₀ h₀).fun_comp EReal.toReal
  have eB := (dualTargetPotential_ae_eq_real ν.toFiniteMeasure.toMeasure τ m₁ h₁).fun_comp EReal.toReal
  simp only [Function.comp_def, EReal.toReal_coe] at eA eB
  rw [integral_congr_ae eA, integral_congr_ae eB, integral_div, integral_div,
    integral_sub (integrable_const (1 : ℝ)) iB, integral_sub iA (integrable_const (1 : ℝ)), ← sub_div,
    div_left_inj' (by positivity : 2 * τ ≠ 0)]
  simp only [integral_const, smul_eq_mul, mul_one]
  constructor <;> intro he <;> linarith only [he]

end EVIPaper.LogEntropyTransport
