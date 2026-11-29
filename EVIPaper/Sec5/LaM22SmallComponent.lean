module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETBallDensityContact
public import EVIPaper.Found.E.Mass
public import EVIPaper.Sec2.MeasureGeometry
import Mathlib.Tactic

/-! codex. The two-sided bounds (E.2) for the small component in F1 §131.2(1). -/

@[expose] public section

open EVIPaper EVIPaper.LogEntropyTransport MeasureTheory Set
open scoped ENNReal

namespace LaM22SmallComponent

private theorem integrate_product_lower {X : Type*} [MeasurableSpace X]
    (μ η : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure η] (hac : η ≪ μ)
    {c w q : ℝ} (hw : 0 ≤ w) (hm : η.real univ ≤ q)
    (hp : ∀ᵐ x ∂μ, c ≤ (η.rnDeriv μ x).toReal * w) : c * μ.real univ ≤ q * w := by
  have hi : Integrable (fun x ↦ (η.rnDeriv μ x).toReal) μ := by
    simpa only [integrableOn_univ] using
      (Measure.integrableOn_toReal_rnDeriv (ν := μ) (measure_ne_top η univ))
  have h := integral_mono_ae (integrable_const c) (hi.mul_const w) hp
  rw [integral_const, smul_eq_mul, integral_mul_const, Measure.integral_toReal_rnDeriv hac] at h
  exact (mul_comm c _ ▸ h).trans (mul_le_mul_of_nonneg_right hm hw)

/-- An optimal LET plan between masses 1 and q², with every cross-support distance at most
R < π/2, has the bounds of (E.2) on Borel sets of full endpoint measure. The same sets
retain the product inequality everywhere and the contact equality on the optimal plan. -/
theorem smallComponent_density_bounds {X : Type*} [MeasurableSpace X] [MetricSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ ν : FiniteMeasure X}
    (γ : OrdinaryPlan μ ν)
    (hopt : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1)
    {q R : ℝ} (hq : 0 < q) (hR : 0 ≤ R) (hRπ : R < Real.pi / 2)
    (hm : μ.toMeasure.real univ = 1) (hn : ν.toMeasure.real univ = q ^ 2)
    (hd : ∀ x ∈ μ.toMeasure.support, ∀ y ∈ ν.toMeasure.support, dist x y ≤ R) :
    let c := Real.cos R ^ 2
    let a := fun x ↦ (γ.1.toMeasure.fst.rnDeriv μ x).toReal
    let b := fun y ↦ (γ.1.toMeasure.snd.rnDeriv ν y).toReal
    ∃ A B : Set X, MeasurableSet A ∧ MeasurableSet B ∧ μ.toMeasure Aᶜ = 0 ∧ ν.toMeasure Bᶜ = 0 ∧
      A ⊆ μ.toMeasure.support ∧ B ⊆ ν.toMeasure.support ∧
      (∀ x ∈ A, q * c ≤ a x ∧ a x ≤ q / c) ∧
      (∀ y ∈ B, c / q ≤ b y ∧ b y ≤ (q * c)⁻¹) ∧
      (∀ x ∈ A, ∀ y ∈ B, hopfLaxCos (dist x y) ^ 2 ≤ a x * b y) ∧
      ∀ᵐ z ∂γ.1.toMeasure, z.1 ∈ A ∧ z.2 ∈ B ∧ a z.1 * b z.2 = hopfLaxCos (dist z.1 z.2) ^ 2 := by
  intro c a b
  have hcos : 0 < Real.cos R := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hRπ⟩
  have hc : 0 < c := sq_pos_of_pos hcos
  obtain ⟨A, B, hA, hB, hprod, heq⟩ := exists_optimal_density_sets γ hopt
  have hmass : γ.1.toMeasure.real univ ≤ q := by
    have h := sqrt_mass_sub_sq_le_hkDistance_sq (⟨μ⟩ : HKMeasure X) ⟨ν⟩
    change (Real.sqrt (μ.toMeasure.real univ) - Real.sqrt (ν.toMeasure.real univ)) ^ 2 ≤ _ at h
    rw [hm, hn, Real.sqrt_one, Real.sqrt_sq hq.le] at h
    have he := hkDistance_sq_add_twice_mass_of_minimizes γ hopt
    rw [hm, hn] at he
    nlinarith only [h, he]
  have prod (x : X) (hx : x ∈ A) (y : X) (hy : y ∈ B) :
      hopfLaxCos (dist x y) ^ 2 ≤ a x * b y := by
    simpa only [a, b, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (hA.finite x hx) (hB.finite y hy)) (hprod x hx y hy)
  have lower (x : X) (hx : x ∈ A) (y : X) (hy : y ∈ B) : c ≤ a x * b y := by
    have hdR := hd x (hA.subset_support hx) y (hB.subset_support hy)
    refine le_trans ?_ (prod x hx y hy)
    rw [hopfLaxCos, min_eq_left (hdR.trans hRπ.le)]
    exact pow_le_pow_left₀ hcos.le (Real.cos_le_cos_of_nonneg_of_le_pi dist_nonneg
      (by linarith [Real.pi_pos]) hdR) 2
  have la (x : X) (hx : x ∈ A) : q * c ≤ a x := by
    have h := integrate_product_lower ν.toMeasure γ.1.toMeasure.snd γ.2.2
      (c := c) (w := a x) ENNReal.toReal_nonneg
      (by simpa only [measureReal_def, Measure.snd_univ] using hmass)
      ((show ∀ᵐ y ∂ν.toMeasure, y ∈ B from hB.conull).mono fun y hy ↦ by
        change c ≤ b y * a x
        rw [mul_comm]
        exact lower x hx y hy)
    rw [hn] at h
    apply (mul_le_mul_iff_right₀ hq).mp
    convert h using 1
    ring
  have lb (y : X) (hy : y ∈ B) : c / q ≤ b y := by
    apply (div_le_iff₀ hq).mpr
    have h := integrate_product_lower μ.toMeasure γ.1.toMeasure.fst γ.2.1
      (c := c) (w := b y) ENNReal.toReal_nonneg
      (by simpa only [measureReal_def, Measure.fst_univ] using hmass)
      ((show ∀ᵐ x ∂μ.toMeasure, x ∈ A from hA.conull).mono fun x hx ↦ lower x hx y hy)
    simpa only [hm, mul_one, mul_comm q] using h
  have aeA : ∀ᵐ x ∂μ.toMeasure, x ∈ A := hA.conull
  have aeB : ∀ᵐ y ∂ν.toMeasure, y ∈ B := hB.conull
  obtain ⟨hac₀, hac₁, _⟩ := density_upper_displacement_of_lower γ hopt
    (lt_min (mul_pos hq hc) (div_pos hc hq))
    (aeA.mono fun x hx ↦ (min_le_left _ _).trans (la x hx))
    (aeB.mono fun y hy ↦ (min_le_right _ _).trans (lb y hy))
  have contact : ∀ᵐ z ∂γ.1.toMeasure, z.1 ∈ A ∧ z.2 ∈ B ∧
      a z.1 * b z.2 = hopfLaxCos (dist z.1 z.2) ^ 2 := by
    filter_upwards [heq] with z hz
    refine ⟨hz.1, hz.2.1, ?_⟩
    simpa only [a, b, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] using
      congrArg ENNReal.toReal hz.2.2
  have upper : ∀ᵐ z ∂γ.1.toMeasure, a z.1 ≤ q / c ∧ b z.2 ≤ (q * c)⁻¹ := by
    filter_upwards [contact] with z hz
    have hu : a z.1 * b z.2 ≤ 1 := hz.2.2.trans_le
      (pow_le_one₀ (hopfLaxCos_nonneg dist_nonneg) (hopfLaxCos_le_one _))
    have ha : a z.1 * (c / q) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (lb z.2 hz.2.1) ENNReal.toReal_nonneg).trans hu
    have hb : b z.2 * (q * c) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (la z.1 hz.1) ENNReal.toReal_nonneg).trans
        ((mul_comm _ _).le.trans hu)
    constructor
    · apply (le_div_iff₀ hc).mpr
      apply (div_le_one hq).mp
      simpa only [mul_div_assoc] using ha
    · simpa only [one_div] using (le_div_iff₀ (mul_pos hq hc)).mpr hb
  have ma : Measurable a := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have mb : Measurable b := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have mua : ∀ᵐ x ∂μ.toMeasure, a x ≤ q / c := hac₀.ae_le <|
    (ae_map_iff measurable_fst.aemeasurable (measurableSet_le ma measurable_const)).mpr
      (upper.mono fun _ h ↦ h.1)
  have nub : ∀ᵐ y ∂ν.toMeasure, b y ≤ (q * c)⁻¹ := hac₁.ae_le <|
    (ae_map_iff measurable_snd.aemeasurable (measurableSet_le mb measurable_const)).mpr
      (upper.mono fun _ h ↦ h.2)
  refine ⟨A ∩ {x | a x ≤ q / c}, B ∩ {y | b y ≤ (q * c)⁻¹},
    hA.measurableSet.inter (measurableSet_le ma measurable_const),
    hB.measurableSet.inter (measurableSet_le mb measurable_const), aeA.and mua, aeB.and nub,
    fun _ hx ↦ hA.subset_support hx.1, fun _ hy ↦ hB.subset_support hy.1,
    fun x hx ↦ ⟨la x hx.1, hx.2⟩, fun y hy ↦ ⟨lb y hy.1, hy.2⟩,
    fun x hx y hy ↦ prod x hx.1 y hy.1, ?_⟩
  exact (contact.and upper).mono fun _ h ↦ ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2.1, h.2.2⟩, h.1.2.2⟩

/-- Every SHK midpoint yields an HK midpoint by multiplying its mass by cos²(d/2).
The factor is at least one half, even at the SHK diameter. This also covers d = 0. -/
theorem shk_midpoint_as_hk_midpoint {X : Type*} [MeasurableSpace X] [MetricSpace X]
    [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] [Nonempty X]
    (μ ν z : SHKMeasure X) (hl : dist μ z = dist μ ν / 2) (hr : dist z ν = dist μ ν / 2) :
    let r := Real.cos (dist μ ν / 2)
    let L := dist μ.toHKMeasure ν.toHKMeasure
    let m := SHKMeasure.metricCone.scale r z
    dist μ.toHKMeasure m = L / 2 ∧ dist m ν.toHKMeasure = L / 2 ∧
      r ^ 2 = 1 - L ^ 2 / 4 ∧ 1 / 2 ≤ r ^ 2 := by
  intro r L m
  let K := SHKMeasure.metricCone (X := X)
  have h1 (u : SHKMeasure X) : K.scale 1 u = u.toHKMeasure := by simp [K]
  have hD := SHKMeasure.sphere.dist_le_pi_div_two μ ν
  have hD₀ := dist_nonneg (x := μ) (y := ν)
  have hr₀ : 0 ≤ r := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hL : L = 2 * Real.sin (dist μ ν / 2) := by
    simpa only [h1, L] using K.dist_unit_eq_two_sin μ ν
  have hs := Real.sin_sq_add_cos_sq (dist μ ν / 2)
  change Real.sin (dist μ ν / 2) ^ 2 + r ^ 2 = 1 at hs
  have hleft := K.dist_sq 1 r μ z zero_le_one hr₀
  have hright := K.dist_sq r 1 z ν hr₀ zero_le_one
  rw [h1, hl] at hleft
  rw [h1, hr] at hright
  change dist μ.toHKMeasure m ^ 2 = 1 ^ 2 + r ^ 2 - 2 * 1 * r * r at hleft
  change dist m ν.toHKMeasure ^ 2 = r ^ 2 + 1 ^ 2 - 2 * r * 1 * r at hright
  have hhalf : 0 ≤ L / 2 := div_nonneg dist_nonneg zero_le_two
  have hrad : r ^ 2 = 1 - L ^ 2 / 4 := by rw [hL]; linarith only [hs]
  refine ⟨(sq_eq_sq₀ dist_nonneg hhalf).mp (by nlinarith only [hleft, hrad]),
    (sq_eq_sq₀ dist_nonneg hhalf).mp (by nlinarith only [hright, hrad]), hrad, ?_⟩
  have hc := Real.cos_nonneg_of_mem_Icc (show dist μ ν ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
    ⟨by linarith [Real.pi_pos], hD⟩)
  have hdouble := Real.cos_two_mul (dist μ ν / 2)
  rw [show 2 * (dist μ ν / 2) = dist μ ν by ring] at hdouble
  change Real.cos (dist μ ν) = 2 * r ^ 2 - 1 at hdouble
  linarith

end LaM22SmallComponent
