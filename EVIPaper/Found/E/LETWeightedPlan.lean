module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.LogEntropyTransport

/-! codex. The entropy of two finite weighted measures and the scalar identity
relating the ordinary logarithmic cost to the half-angle cone cost. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory InformationTheory
open scoped ENNReal

/-- Reference weight times the logarithmic entropy of the relative weight.
When the reference vanishes the lemmas below require the transported weight to vanish. -/
noncomputable def weightedEntropy (u t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (u * klFun (t / u))

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_weightedEntropy {u t : Ω → ℝ} (hu : Measurable u) (ht : Measurable t) :
    Measurable (fun w ↦ weightedEntropy (u w) (t w)) :=
  (hu.mul (measurable_klFun.comp (ht.div hu))).ennreal_ofReal

/-- Relative entropy before projection. Both weighted measures are finite, and
the transported weight vanishes wherever the reference weight does. -/
theorem klDiv_withDensity_weights (α : Measure Ω) {u t : Ω → ℝ}
    (hu : Measurable u) (ht : Measurable t) (hu₀ : ∀ w, 0 ≤ u w)
    (ht₀ : ∀ w, 0 ≤ t w) (hz : ∀ w, u w = 0 → t w = 0)
    [IsFiniteMeasure (α.withDensity (fun w ↦ ENNReal.ofReal (u w)))]
    [IsFiniteMeasure (α.withDensity (fun w ↦ ENNReal.ofReal (t w)))] :
    klDiv (α.withDensity (fun w ↦ ENNReal.ofReal (t w)))
      (α.withDensity (fun w ↦ ENNReal.ofReal (u w))) =
        ∫⁻ w, weightedEntropy (u w) (t w) ∂α := by
  let U := fun w ↦ ENNReal.ofReal (u w)
  let T := fun w ↦ ENNReal.ofReal (t w)
  let f := fun w ↦ ENNReal.ofReal (t w / u w)
  have hf : Measurable f := (ht.div hu).ennreal_ofReal
  have hprod : U * f = T := by
    funext w
    change ENNReal.ofReal (u w) * ENNReal.ofReal (t w / u w) = _
    rw [← ENNReal.ofReal_mul (hu₀ w)]
    congr 1
    by_cases h : u w = 0
    · simp [h, hz w h]
    · field_simp
  have he : (α.withDensity U).withDensity f = α.withDensity T := by
    rw [← withDensity_mul α hu.ennreal_ofReal hf, hprod]
  have hac : α.withDensity T ≪ α.withDensity U := he ▸ withDensity_absolutelyContinuous _ _
  have hd := Measure.rnDeriv_withDensity (α.withDensity U) hf
  rw [he] at hd
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  calc
    _ = ∫⁻ w, ENNReal.ofReal (klFun (t w / u w)) ∂α.withDensity U := by
      apply lintegral_congr_ae
      filter_upwards [hd] with w hw
      rw [hw, ENNReal.toReal_ofReal (div_nonneg (ht₀ w) (hu₀ w))]
    _ = _ := by
      have hm : Measurable (fun w ↦ ENNReal.ofReal (klFun (t w / u w))) :=
        (measurable_klFun.comp (ht.div hu)).ennreal_ofReal
      rw [lintegral_withDensity_eq_lintegral_mul α (show Measurable U from hu.ennreal_ofReal) hm]
      exact lintegral_congr fun w ↦ (ENNReal.ofReal_mul (hu₀ w)).symm

variable {X : Type*} [PseudoMetricSpace X]

/-- The mass sent between two base points by one cone pair of radii r and s. -/
noncomputable def matchedWeight (r s : ℝ) (z : X × X) : ℝ :=
  r * s * Real.cos (min (dist z.1 z.2) (Real.pi / 2))

theorem matchedWeight_nonneg {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (z : X × X) :
    0 ≤ matchedWeight r s z :=
  mul_nonneg (mul_nonneg hr hs) (Real.cos_nonneg_of_mem_Icc
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans (le_min dist_nonneg Real.pi_div_two_pos.le),
      min_le_right _ _⟩)

theorem matchedWeight_le_sq_add_sq {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (z : X × X) :
    matchedWeight r s z ≤ r ^ 2 + s ^ 2 := by
  calc
    _ ≤ r * s * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) (mul_nonneg hr hs)
    _ ≤ _ := by nlinarith [sq_nonneg (r - s), sq_nonneg r, sq_nonneg s]

theorem matchedWeight_of_far (r s : ℝ) {z : X × X} (h : Real.pi / 2 ≤ dist z.1 z.2) :
    matchedWeight r s z = 0 := by
  simp [matchedWeight, min_eq_right h]

private theorem entropy_algebra {r s c : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (hc : c ≠ 0) :
    let t := r * s * c
    r ^ 2 * klFun (t / r ^ 2) + s ^ 2 * klFun (t / s ^ 2) + t * (-2 * Real.log c) =
      r ^ 2 + s ^ 2 - 2 * t := by
  intro t
  have ht : t ≠ 0 := mul_ne_zero (mul_ne_zero hr hs) hc
  have hlog : Real.log (t / r ^ 2) + Real.log (t / s ^ 2) = 2 * Real.log c := by
    rw [Real.log_div ht (pow_ne_zero _ hr), Real.log_div ht (pow_ne_zero _ hs),
      Real.log_pow, Real.log_pow]
    dsimp [t]
    rw [Real.log_mul (mul_ne_zero hr hs) hc, Real.log_mul hr hs]
    ring
  have hterm (a : ℝ) (ha : a ≠ 0) :
      a * klFun (t / a) = t * Real.log (t / a) + a - t := by
    rw [klFun_apply]
    field_simp
  rw [hterm _ (pow_ne_zero _ hr), hterm _ (pow_ne_zero _ hs)]
  linarith only [congrArg (t * ·) hlog]

/-- Exact identity on the cone-pair parameter space. At the cutoff the matching
weight is zero, so the product with the infinite LET cost is zero. -/
theorem weightedEntropy_add_cost {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (z : X × X) :
    let t := matchedWeight r s z
    weightedEntropy (r ^ 2) t + weightedEntropy (s ^ 2) t + ENNReal.ofReal t * cost z =
      ENNReal.ofReal (r ^ 2 + s ^ 2 - 2 * t) := by
  intro t
  by_cases ht : t = 0
  · simp [ht, weightedEntropy, klFun_zero, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  have hnear : dist z.1 z.2 < Real.pi / 2 := lt_of_not_ge fun h ↦ ht (matchedWeight_of_far r s h)
  let c := Real.cos (dist z.1 z.2)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [dist_nonneg (x := z.1) (y := z.2), Real.pi_pos], hnear⟩
  have hm : t = r * s * c := by simp only [t, matchedWeight, min_eq_left hnear.le, c]
  have hr' : r ≠ 0 := fun h ↦ ht (by simp [hm, h])
  have hs' : s ≠ 0 := fun h ↦ ht (by simp [hm, h])
  have ht₀ : 0 ≤ t := matchedWeight_nonneg hr hs z
  have ent (a : ℝ) : 0 ≤ a ^ 2 * klFun (t / a ^ 2) :=
    mul_nonneg (sq_nonneg _) (klFun_nonneg (div_nonneg ht₀ (sq_nonneg _)))
  have hc₀ : 0 ≤ -2 * Real.log c := by linarith [Real.log_nonpos hc.le (Real.cos_le_one _)]
  rw [cost, ite_eq_left hnear, ← ENNReal.ofReal_mul ht₀, weightedEntropy, weightedEntropy,
    ← ENNReal.ofReal_add (ent r) (ent s),
    ← ENNReal.ofReal_add (add_nonneg (ent r) (ent s)) (mul_nonneg ht₀ hc₀)]
  exact congrArg ENNReal.ofReal (hm ▸ entropy_algebra hr' hs' hc.ne')

end EVIPaper.LogEntropyTransport
