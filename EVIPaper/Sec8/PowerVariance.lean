module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib

/-! The variance and Hellinger inequalities in Section 8.7. Author: codex. -/

@[expose] public section

namespace EVIPaper.Sec8

open MeasureTheory ProbabilityTheory Set Real

private theorem convex_rpow_tangent {x q : ℝ} (hx : 0 ≤ x) (hq : 1 ≤ q) :
    1+q*(x-1) ≤ x^q := by
  simpa only [add_sub_cancel] using
    one_add_mul_self_le_rpow_one_add (s := x-1) (by linarith) hq

private theorem concave_rpow_tangent {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    x^q ≤ 1+q*(x-1) := by
  simpa only [add_sub_cancel] using
    rpow_one_add_le_one_add_mul_self (s := x-1) (by linarith) hq hq'

/-- The pointwise power-entropy lower bound by squared Hellinger distance. -/
theorem hellinger_le_power_entropy {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) :
    (p-1)*(√r-1)^2 ≤ r^p-1-p*(r-1) := by
  let s := √r
  have h0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs : s^2 = r := Real.sq_sqrt hr
  have h := mul_le_mul_of_nonneg_left (convex_rpow_tangent h0 (show 1 ≤ 2*p-1 by linarith)) h0
  have he : s*s^(2*p-1) = r^p := by
    calc s*s^(2*p-1) = s^(1+(2*p-1)) := by
           rw [Real.rpow_add_of_nonneg h0 (by norm_num) (by linarith), Real.rpow_one]
         _ = s^((2 : ℝ)*p) := by congr 1; ring
         _ = r^p := by rw [Real.rpow_mul h0, Real.rpow_two, hs]
  change (p-1)*(s-1)^2 ≤ _
  nlinarith only [h, he, hs, congrArg (p * ·) hs]

/-- Lemma 8.16 in probability normalisation, at the level of actual densities. -/
theorem integral_hellinger_le_power_gap {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {p : ℝ} (h : 1 < p) {r : X → ℝ}
    (hr : ∀ᵐ x ∂μ, 0 ≤ r x) (hi : Integrable r μ) (hm : ∫ x, r x ∂μ = 1)
    (hp : Integrable (fun x ↦ r x ^ p) μ) :
    (p-1)*(∫ x, (√(r x)-1)^2 ∂μ) ≤ (∫ x, r x^p ∂μ)-1 := by
  have h₁ : Integrable (fun x ↦ r x^p-1) μ := hp.sub (integrable_const _)
  have h₂ : Integrable (fun x ↦ r x-1) μ := hi.sub (integrable_const _)
  have hu : Integrable (fun x ↦ r x^p-1-p*(r x-1)) μ := h₁.sub (h₂.const_mul _)
  have hle : ∀ᵐ x ∂μ, (p-1)*(√(r x)-1)^2 ≤ r x^p-1-p*(r x-1) :=
    hr.mono fun _ hx ↦ hellinger_le_power_entropy h hx
  have hlow : Integrable (fun x ↦ (p-1)*(√(r x)-1)^2) μ := hu.mono' (by fun_prop) (by
    filter_upwards [hle] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (sq_nonneg _))]
    exact hx)
  have htotal := integral_mono_ae hlow hu hle
  rw [integral_const_mul, integral_sub h₁ (h₂.const_mul _), integral_const_mul,
    integral_sub hi (integrable_const _), integral_sub hp (integrable_const _), hm] at htotal
  simpa using htotal

/-- Homogenised tangent inequality, valid also where `w = 0`. -/
private theorem variance_tangent {m w b : ℝ} (hm : 0 ≤ m) (hw : 0 ≤ w)
    (hb : 0 < b) (hb' : b ≤ 1) :
    (2-b)*m*w - (1-b)*w^2 ≤ m^(2-b)*w^b := by
  obtain rfl | hw := hw.eq_or_lt
  · simp [Real.zero_rpow hb.ne']
  have e : w^(2-b)*w^b = w^2 := by
    rw [← Real.rpow_add hw, sub_add_cancel, Real.rpow_two]
  have ht := convex_rpow_tangent (div_nonneg hm hw.le) (show 1 ≤ 2-b by linarith)
  rw [Real.div_rpow hm hw.le] at ht
  have hmul := (le_div_iff₀ (Real.rpow_pos_of_pos hw _)).mp ht
  have h' := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hw.le b)
  rw [mul_assoc, e] at h'
  calc _ = (1+(2-b)*(m/w-1))*w^2 := by field_simp; ring
       _ ≤ _ := h'

/-- Lemma 8.15 for probability measures. The large-exponent case follows by applying
Bernoulli's inequality to the ratio of the mean and the field, then integrating. -/
theorem power_variance {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 1 < p) {r : X → ℝ} (hr : ∀ᵐ x ∂μ, 0 ≤ r x) (hri : Integrable r μ)
    (hmass : ∫ x, r x ∂μ = 1) (hw : MemLp (fun x ↦ r x^(p-1/2)) 2 μ) :
    let w := fun x ↦ r x^(p-1/2)
    (∫ x, r x^p ∂μ)-1 ≤ max (1/2) (p-1)*(∫ x, (w x-(∫ z, w z ∂μ))^2 ∂μ) := by
  intro w
  let m := ∫ x, w x ∂μ
  let N := ∫ x, w x^2 ∂μ
  have hw' : MemLp w 2 μ := hw
  have hwi := hw'.integrable (by norm_num)
  have hw2 := hw'.integrable_sq
  have hwn : ∀ᵐ x ∂μ, 0 ≤ w x := hr.mono fun _ hx ↦ Real.rpow_nonneg hx _
  have hm : 0 ≤ m := integral_nonneg_of_ae hwn
  have hmean : ∀ᵐ x ∂μ, 2*r x^p ≤ r x + w x^2 := by
    filter_upwards [hr] with x hx
    have he : √(r x)*w x = r x^p := by
      dsimp [w]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add_of_nonneg hx (by norm_num) (by linarith)]
      congr 1; ring
    nlinarith only [sq_nonneg (√(r x)-w x), Real.sq_sqrt hx, he]
  have hInt : Integrable (fun x ↦ 2*r x^p) μ := (hri.add hw2).mono' (by fun_prop) (by
    filter_upwards [hr,hmean] with x hx hb
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hx _))]
    exact hb)
  have hbound := integral_mono_ae hInt (hri.add hw2) hmean
  change (∫ x, 2*r x^p ∂μ) ≤ ∫ x, r x + w x^2 ∂μ at hbound
  rw [integral_const_mul, integral_add hri hw2, hmass] at hbound
  change 2*(∫ x, r x^p ∂μ) ≤ 1+N at hbound
  rw [← variance_eq_integral hw'.aemeasurable, variance_eq_sub hw']
  change (∫ x, r x^p ∂μ)-1 ≤ max (1/2) (p-1)*(N-m^2)
  by_cases hsmall : p ≤ 3/2
  · rw [max_eq_left (by linarith)]
    have ht : ∀ᵐ x ∂μ, w x ≤ (1-(p-1/2)) + (p-1/2)*r x := by
      filter_upwards [hr] with x hx
      exact (concave_rpow_tangent hx (by linarith : 0 ≤ p-1/2) (by linarith)).trans_eq (by ring)
    have h := integral_mono_ae hwi ((integrable_const _).add (hri.const_mul _)) ht
    change m ≤ ∫ x, (1-(p-1/2))+(p-1/2)*r x ∂μ at h
    rw [integral_add (integrable_const (1-(p-1/2))) (hri.const_mul _), integral_const_mul, hmass] at h
    simp at h
    change m ≤ _ at h
    nlinarith only [hbound, mul_nonneg (show 0 ≤ 1-m by linarith) (show 0 ≤ 1+m by linarith)]
  · rw [max_eq_right (by linarith)]
    let b := 1/(p-1/2)
    have hq : 1 < p-1/2 := by linarith
    have hb : 0 < b := one_div_pos.mpr (by linarith)
    have hb' : b ≤ 1 := (div_le_one₀ (by linarith : 0 < p-1/2)).mpr hq.le
    have hcancel : (p-1/2)*b = 1 := by dsimp [b]; exact mul_one_div_cancel (by linarith)
    have ht : ∀ᵐ x ∂μ, ((2-b)*m)*w x - (1-b)*w x^2 ≤ m^(2-b)*r x := by
      filter_upwards [hr] with x hx
      have he : (w x)^b = r x := by dsimp [w]; rw [← Real.rpow_mul hx, hcancel, Real.rpow_one]
      simpa only [he] using variance_tangent (w := w x) hm (Real.rpow_nonneg hx _) hb hb'
    have h := integral_mono_ae ((hwi.const_mul _).sub (hw2.const_mul _)) (hri.const_mul _) ht
    change (∫ x, ((2-b)*m)*w x-(1-b)*w x^2 ∂μ) ≤ ∫ x, m^(2-b)*r x ∂μ at h
    rw [integral_sub (hwi.const_mul _) (hw2.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, hmass, mul_one] at h
    change ((2-b)*m)*m - (1-b)*N ≤ m^(2-b) at h
    have ht' := concave_rpow_tangent (sq_nonneg m) (show 0 ≤ 1-b/2 by linarith) (by linarith)
    rw [← Real.rpow_natCast m 2, ← Real.rpow_mul hm] at ht'
    norm_num only [Nat.cast_ofNat, Real.rpow_two] at ht'
    rw [show (2 : ℝ)*(1-b/2) = 2-b by ring] at ht'
    have hvar : b*(N-1) ≤ (2-b)*(N-m^2) := by linarith only [h, ht']
    have hfactor : 2-b = b*(2*(p-1)) := by linarith only [hcancel]
    rw [hfactor, mul_assoc] at hvar
    have hcancelled := (mul_le_mul_iff_right₀ hb).mp hvar
    linarith only [hbound, hcancelled]

end EVIPaper.Sec8
