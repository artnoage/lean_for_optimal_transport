module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.Scaling
public import EVIPaper.Found.E.Separation
public import EVIPaper.Found.G.Geodesic
public import EVIPaper.Found.R.EnergyNegative
public import EVIPaper.Found.R.LMSCurvature

/-! codex. Step 3′ of LMS23 Theorem 7.2. The convexity of the auxiliary function
on its diagonal gives the radial internal-energy inequality for the genuine HK measure
ray, including zero radius and infinite recession slope. -/

@[expose] public section

namespace EVIPaper

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

private theorem ray_Nfun_diagonal (d : ℕ) (E : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    Sec2.Nfun d 0 E (r, r) = E (r ^ 2) := by
  simp [Sec2.Nfun, hr.ne', pow_add, mul_div_cancel_left₀ _ (pow_ne_zero d hr.ne')]

/-- The diagonal of the LMS auxiliary function gives convexity of the energy as a function
of the radius. Continuity of the normalized density includes radius zero. -/
theorem convexOn_sq_energyDensity {d : ℕ} {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (hN : ConvexOn ℝ Sec2.positiveQuadrant (Sec2.Nfun d 0 E)) :
    ConvexOn ℝ (Ici 0) (fun r : ℝ ↦ E (r ^ 2)) := by
  let F := fun r : ℝ ↦ E (r ^ 2)
  have hF : Continuous F := (hE.convexOn.continuousOn_Ici hE.continuousWithinAt_zero).comp_continuous
    (continuous_pow 2) (fun r ↦ sq_nonneg r)
  have chord {r s a b : ℝ} (hr : 0 < r) (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hab : a + b = 1) : F (a * r + b * s) ≤ a * F r + b * F s := by
    have hpos : 0 < a * r + b * s := (convex_Ioi (0 : ℝ)) hr hs ha hb hab
    have h := hN.2 (x := (r, r)) (y := (s, s)) ⟨hr, hr⟩ ⟨hs, hs⟩ ha hb hab
    change Sec2.Nfun d 0 E (a * r + b * s, a * r + b * s) ≤
      a * Sec2.Nfun d 0 E (r, r) + b * Sec2.Nfun d 0 E (s, s) at h
    simpa only [ray_Nfun_diagonal d E hpos, ray_Nfun_diagonal d E hr,
      ray_Nfun_diagonal d E hs] using h
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hl : Continuous (fun e : ℝ ↦ F (a * (x + e) + b * (y + e))) := by fun_prop
  have hr : Continuous (fun e : ℝ ↦ a * F (x + e) + b * F (y + e)) := by fun_prop
  have hlim := le_of_tendsto_of_tendsto (hl.continuousWithinAt (s := Ioi 0) (x := 0))
    (hr.continuousWithinAt (s := Ioi 0) (x := 0)) (by
      filter_upwards [self_mem_nhdsWithin] with e he
      exact chord (add_pos_of_nonneg_of_pos hx he) (add_pos_of_nonneg_of_pos hy he) ha hb hab)
  simpa only [add_zero, smul_eq_mul] using hlim

/-- Pointwise Step 3′ for every nonnegative density and every interpolation parameter. -/
theorem energyDensity_sq_scale_le {d : ℕ} {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (hN : ConvexOn ℝ Sec2.positiveQuadrant (Sec2.Nfun d 0 E)) {c t : ℝ} (hc : 0 ≤ c)
    (ht : t ∈ Icc (0 : ℝ) 1) : E (t ^ 2 * c) ≤ t * E c := by
  have h := (convexOn_sq_energyDensity hE hN).2 (x := 0) (y := Real.sqrt c)
    (le_refl (0 : ℝ)) (Real.sqrt_nonneg c) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simpa only [smul_eq_mul, mul_zero, zero_add, zero_pow two_ne_zero, hE.map_zero,
    mul_pow, Real.sq_sqrt hc] using h

variable {X : Type*} [MeasurableSpace X] (reference : Measure X) [SigmaFinite reference]

/-- Density scaling holds almost everywhere even at zero radius. -/
theorem measureDensity_scaleRadius (μ : HKMeasure X) (r : ℝ≥0) :
    measureDensity (μ.scaleRadius r) reference =ᵐ[reference]
      fun x ↦ (r : ℝ) ^ 2 * measureDensity μ reference x := by
  filter_upwards [Measure.rnDeriv_smul_left (μ.toFiniteMeasure : Measure X) reference (r ^ 2)]
    with x hx
  simpa only [measureDensity, HKMeasure.scaleRadius, FiniteMeasure.toMeasure_smul, Pi.smul_apply,
    ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_pow]
    using congrArg ENNReal.toReal hx

/-- The singular part scales by the square of the radius. -/
theorem singularMass_scaleRadius (μ : HKMeasure X) (r : ℝ≥0) :
    singularMass reference (μ.scaleRadius r) = (r : ℝ≥0∞) ^ 2 * singularMass reference μ := by
  change (((r ^ 2) • (μ.toFiniteMeasure : Measure X)).singularPart reference) univ = _
  rw [Measure.singularPart_smul, Measure.smul_apply]
  exact congrArg (fun q : ℝ≥0∞ ↦ q * singularMass reference μ) (ENNReal.coe_pow r 2)

/-- The guarded relaxed energy of the scaled measure is bounded by the radius times the
energy of the original measure. The inequality also holds for extended positive energy. -/
theorem relaxedEnergy_scaleRadius_le {d : ℕ} (hd : 1 ≤ d) {E : ℝ → ℝ}
    (hE : Sec2.IsEnergyDensity E) (hN : ConvexOn ℝ Sec2.positiveQuadrant (Sec2.Nfun d 0 E))
    (μ : HKMeasure X) (r : ℝ≥0) (hr : r ≤ 1) (hneg : energyNegative E reference μ ≠ ⊤)
    (hscale : energyNegative E reference (μ.scaleRadius r) ≠ ⊤) :
    relaxedEnergy E hE reference (μ.scaleRadius r) hscale ≤
      ((r : ℝ) : EReal) * relaxedEnergy E hE reference μ hneg := by
  have hpoint : ∀ᵐ x ∂reference, E (measureDensity (μ.scaleRadius r) reference x) ≤
      (r : ℝ) * E (measureDensity μ reference x) := by
    filter_upwards [measureDensity_scaleRadius reference μ r] with x hx
    rw [hx]
    exact energyDensity_sq_scale_le hE hN (measureDensity_nonneg μ reference x) ⟨r.2, hr⟩
  have hp : energyPositive E reference (μ.scaleRadius r) ≤ (r : ℝ≥0∞) * energyPositive E reference μ := by
    unfold energyPositive
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hpoint] with x hx
    rw [← ENNReal.ofReal_coe_nnreal (p := r), ← ENNReal.ofReal_mul r.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hx
  have hn : (r : ℝ≥0∞) * energyNegative E reference μ ≤ energyNegative E reference (μ.scaleRadius r) := by
    unfold energyNegative
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hpoint] with x hx
    rw [← ENNReal.ofReal_coe_nnreal (p := r), ← ENNReal.ofReal_mul r.coe_nonneg, mul_neg]
    exact ENNReal.ofReal_le_ofReal (neg_le_neg hx)
  have hr0 : 0 ≤ ((r : ℝ) : EReal) := EReal.coe_nonneg.mpr r.2
  have hsq : (((r : ℝ≥0∞) ^ 2 : ℝ≥0∞) : EReal) ≤ ((r : ℝ) : EReal) := by
    rw [← ENNReal.coe_pow, EReal.coe_nnreal_eq_coe_real, NNReal.coe_pow, EReal.coe_le_coe_iff]
    simpa only [pow_two, mul_one] using
      mul_le_mul_of_nonneg_left (show (r : ℝ) ≤ 1 from hr) r.coe_nonneg
  unfold relaxedEnergy
  rw [EReal.left_distrib_of_nonneg_of_ne_top hr0 (EReal.coe_ne_top _) _ _,
    EReal.mul_sub_of_nonneg_of_ne_top hr0 (EReal.coe_ne_top _)]
  apply add_le_add
  · apply add_le_add
    · simpa only [EReal.coe_ennreal_mul, EReal.coe_nnreal_eq_coe_real] using
        EReal.coe_ennreal_le_coe_ennreal_iff.mpr hp
    · apply EReal.neg_le_neg_iff.mpr
      simpa only [EReal.coe_ennreal_mul, EReal.coe_nnreal_eq_coe_real] using
        EReal.coe_ennreal_le_coe_ennreal_iff.mpr hn
  · rw [singularMass_scaleRadius, EReal.coe_ennreal_mul]
    calc
      _ ≤ Sec2.slopeInf E * (((r : ℝ) : EReal) * (singularMass reference μ : EReal)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (by positivity))
          (Sec2.LMSCurvature.slopeInf_nonneg hd hN)
      _ = _ := mul_left_comm _ _ _

/-- The zero measure has zero energy, also when the recession slope is infinite. -/
theorem relaxedEnergy_zero {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (hneg : energyNegative E reference (⟨0⟩ : HKMeasure X) ≠ ⊤) :
    relaxedEnergy E hE reference (⟨0⟩ : HKMeasure X) hneg = 0 := by
  have hd : ∀ᵐ x ∂reference, E (measureDensity (⟨0⟩ : HKMeasure X) reference x) = 0 := by
    filter_upwards [Measure.rnDeriv_zero reference] with x hx
    change E (((0 : Measure X).rnDeriv reference x).toReal) = 0
    simp only [hx, Pi.zero_apply, ENNReal.toReal_zero, hE.map_zero]
  have hp : energyPositive E reference (⟨0⟩ : HKMeasure X) = 0 := by
    apply (lintegral_eq_zero_iff' (energyDensity_measurable hE _ reference).ennreal_ofReal.aemeasurable).mpr
    exact hd.mono fun x hx ↦ by simp [hx]
  have hn : energyNegative E reference (⟨0⟩ : HKMeasure X) = 0 := by
    apply (lintegral_eq_zero_iff'
      (energyDensity_measurable hE _ reference).neg.ennreal_ofReal.aemeasurable).mpr
    exact hd.mono fun x hx ↦ by simp [hx]
  simp [relaxedEnergy, hp, hn, singularMass]

/-- Both domain regimes in LMS23 supply the guard for every finite measure. -/
theorem rayEnergy_negative_ne_top {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (hdom : IsFiniteMeasure reference ∨ Sec2.slopeZero E ≠ ⊥) (μ : HKMeasure X) :
    energyNegative E reference μ ≠ ⊤ := by
  rcases hdom with h | h
  · let _ := h
    exact energyNegative_ne_top_of_finite_reference hE reference μ
  · exact energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero reference μ h

private theorem rayEnergy_congr {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E) {μ ν : HKMeasure X}
    (heq : μ = ν) (hμ : energyNegative E reference μ ≠ ⊤)
    (hν : energyNegative E reference ν ≠ ⊤) :
    relaxedEnergy E hE reference μ hμ = relaxedEnergy E hE reference ν hν := by
  subst ν
  rfl

section Geodesic

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    {γ : ℝ → HKMeasure X}

/-- At every time on a geodesic from zero the measure is the squared-radius scaling of
the terminal measure. This follows directly from the HK two-radius distance identity. -/
theorem HKMeasure.eq_scaleRadius_of_geodesic_from_zero (hγ : Sec2.IsGeodesic γ)
    (hz : γ 0 = ⟨0⟩) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ t = (γ 1).scaleRadius t.toNNReal := by
  have hm := hγ.dist_sq (s := 0) Sec2.zero_mem_unit ht
  simp only [HKMeasure.dist_eq_hkDistance, hz, hkDistance_zero_left_sq, sub_zero] at hm
  have hd := hγ.dist_sq ht (t := 1) Sec2.one_mem_unit
  simp only [HKMeasure.dist_eq_hkDistance, hz, hkDistance_zero_left_sq] at hd
  apply (hkDistance_eq_zero_iff _ _).mp
  apply sq_eq_zero_iff.mp
  have h := hkDistance_sq_scaleRadius (γ t) (γ 1) 1 t.toNNReal
  simp only [HKMeasure.scaleRadius_one, NNReal.coe_one, Real.coe_toNNReal _ ht.1] at h
  rw [h, hm, hd]
  ring

/-- A geodesic ending at zero is the reversed measure ray. -/
theorem HKMeasure.eq_scaleRadius_of_geodesic_to_zero (hγ : Sec2.IsGeodesic γ)
    (hz : γ 1 = ⟨0⟩) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ t = (γ 0).scaleRadius (1 - t).toNNReal := by
  have hr : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  simpa using eq_scaleRadius_of_geodesic_from_zero hγ.reverse (by simpa using hz) hr

/-- Step 3′ with guards on just the three measures in the chord. This also allows
extension by zero to an ambient space with infinite reference measure. -/
theorem relaxedEnergy_geodesic_zero_endpoint_of_guards {d : ℕ} (hd : 1 ≤ d) {E : ℝ → ℝ}
    (hE : Sec2.IsEnergyDensity E) (hN : ConvexOn ℝ Sec2.positiveQuadrant (Sec2.Nfun d 0 E))
    (hγ : Sec2.IsGeodesic γ) (hz : γ 0 = ⟨0⟩ ∨ γ 1 = ⟨0⟩) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hn₀ : energyNegative E reference (γ 0) ≠ ⊤) (hn₁ : energyNegative E reference (γ 1) ≠ ⊤)
    (hnt : energyNegative E reference (γ t) ≠ ⊤) :
    relaxedEnergy E hE reference (γ t) hnt ≤
      ((1 - t : ℝ) : EReal) * relaxedEnergy E hE reference (γ 0) hn₀ +
        (t : EReal) * relaxedEnergy E hE reference (γ 1) hn₁ := by
  rcases hz with h | h
  · have he := HKMeasure.eq_scaleRadius_of_geodesic_from_zero hγ h ht
    have hn := show energyNegative E reference ((γ 1).scaleRadius t.toNNReal) ≠ ⊤ from he ▸ hnt
    rw [rayEnergy_congr reference hE h hn₀ (h ▸ hn₀), relaxedEnergy_zero,
      mul_zero, zero_add, rayEnergy_congr reference hE he hnt hn]
    have hr : t.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr ht.2
    simpa only [Real.coe_toNNReal _ ht.1] using
      relaxedEnergy_scaleRadius_le reference hd hE hN (γ 1) t.toNNReal hr hn₁ hn
  · have he := HKMeasure.eq_scaleRadius_of_geodesic_to_zero hγ h ht
    have hn := show energyNegative E reference ((γ 0).scaleRadius (1 - t).toNNReal) ≠ ⊤ from he ▸ hnt
    rw [rayEnergy_congr reference hE h hn₁ (h ▸ hn₁), relaxedEnergy_zero,
      mul_zero, add_zero, rayEnergy_congr reference hE he hnt hn]
    have hr : (1 - t).toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (sub_le_self 1 ht.1)
    simpa only [Real.coe_toNNReal _ (sub_nonneg.mpr ht.2)] using
      relaxedEnergy_scaleRadius_le reference hd hE hN (γ 0) (1 - t).toNNReal hr hn₀ hn

/-- The chord inequality for the entire guarded functional, for example under either
of the hypotheses in `rayEnergy_negative_ne_top`. -/
theorem relaxedEnergy_geodesic_zero_endpoint {d : ℕ} (hd : 1 ≤ d) {E : ℝ → ℝ}
    (hE : Sec2.IsEnergyDensity E) (hN : ConvexOn ℝ Sec2.positiveQuadrant (Sec2.Nfun d 0 E))
    (hneg : ∀ μ : HKMeasure X, energyNegative E reference μ ≠ ⊤) (hγ : Sec2.IsGeodesic γ)
    (hz : γ 0 = ⟨0⟩ ∨ γ 1 = ⟨0⟩) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let F := fun μ ↦ relaxedEnergy E hE reference μ (hneg μ)
    F (γ t) ≤ ((1 - t : ℝ) : EReal) * F (γ 0) + (t : EReal) * F (γ 1) :=
  relaxedEnergy_geodesic_zero_endpoint_of_guards reference hd hE hN hγ hz ht
    (hneg _) (hneg _) (hneg _)

end Geodesic

end EVIPaper
