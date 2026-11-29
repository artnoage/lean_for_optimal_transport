/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Author: codex. The closed-half-line counterexample to dropping the negative-integral
hypothesis in a radial energy proposal. Its reference is Lebesgue measure on
the subtype [0,∞), and its witness is an actual probability measure. -/

namespace Codex.RadialGuardReview

open MeasureTheory Set Filter Topology EVIPaper
open scoped ENNReal

abbrev HalfLine := Ici (0 : ℝ)

noncomputable def reference : Measure HalfLine :=
  (volume : Measure ℝ).comap Subtype.val

instance : SigmaFinite reference :=
  sigmaFinite_subdomainReference measurableSet_Ici (volume : Measure ℝ)

/-- Translating the closed half-line by one sends its Lebesgue measure to the
restriction to (1,∞), since the endpoint has zero Lebesgue mass. -/
private theorem lintegral_translate (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : HalfLine, f ((x : ℝ) + 1) ∂reference) = ∫⁻ y in Ioi (1 : ℝ), f y := by
  have hadd : Measurable (fun x : ℝ ↦ x + 1) := measurable_id.add_const _
  have hset : (fun x : ℝ ↦ x + 1) ⁻¹' Ici 1 = Ici 0 := by
    ext x
    change 1 ≤ x + 1 ↔ 0 ≤ x
    constructor <;> intro h <;> linarith
  have hmap := Measure.restrict_map (μ := (volume : Measure ℝ)) hadd (measurableSet_Ici (a := 1))
  rw [map_add_right_eq_self, hset] at hmap
  rw [reference, lintegral_subtype_comap measurableSet_Ici (fun x : ℝ ↦ f (x + 1)),
    ← lintegral_map hf hadd, ← hmap, restrict_Ioi_eq_restrict_Ici]

noncomputable def density (x : HalfLine) : ℝ := (((x : ℝ) + 1)⁻¹) ^ 2

private theorem measurable_density : Measurable density :=
  ((measurable_subtype_coe.add_const 1).inv).pow_const 2

theorem density_mass_one : (∫⁻ x, ENNReal.ofReal (density x) ∂reference) = 1 := by
  change (∫⁻ x : HalfLine, ENNReal.ofReal ((((x : ℝ) + 1)⁻¹) ^ 2) ∂reference) = 1
  rw [lintegral_translate (fun t : ℝ ↦ ENNReal.ofReal (t⁻¹ ^ 2))
    ((measurable_inv.pow_const 2).ennreal_ofReal)]
  have hp := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := 1) (by norm_num) zero_lt_one
  have hpos : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 1)] fun t : ℝ ↦ t ^ (-2 : ℝ) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := 1))] with t ht
    exact Real.rpow_nonneg (zero_le_one.trans ht.out.le) _
  calc
    _ = ∫⁻ t : ℝ in Ioi 1, ENNReal.ofReal (t ^ (-2 : ℝ)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := 1))] with t ht
      rw [Real.rpow_neg (zero_le_one.trans ht.out.le), Real.rpow_two, inv_pow]
    _ = ENNReal.ofReal (∫ t : ℝ in Ioi 1, t ^ (-2 : ℝ)) :=
      (ofReal_integral_eq_lintegral_ofReal hp hpos).symm
    _ = 1 := by rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]; norm_num

noncomputable def probability : SHKMeasure HalfLine :=
  let m := reference.withDensity (fun x ↦ ENNReal.ofReal (density x))
  letI : IsProbabilityMeasure m := ⟨by
    simp only [m, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, density_mass_one]⟩
  ⟨⟨m, inferInstance⟩⟩

theorem density_ae : measureDensity probability.toHKMeasure reference =ᵐ[reference] density := by
  filter_upwards [Measure.rnDeriv_withDensity reference measurable_density.ennreal_ofReal] with x hx
  change ((reference.withDensity _).rnDeriv reference x).toReal = density x
  rw [hx]
  exact ENNReal.toReal_ofReal (show 0 ≤ density x from sq_nonneg _)

noncomputable def energy (c : ℝ) : ℝ := -Real.sqrt c

theorem energy_admissible : Sec2.IsEnergyDensity energy :=
  ⟨Real.strictConcaveOn_sqrt.concaveOn.neg, by simp [energy],
    Real.continuous_sqrt.neg.continuousWithinAt⟩

theorem recession_slope : Sec2.slopeInf energy = 0 := by
  have hlim : Tendsto (fun c : ℝ ↦ -((Real.sqrt c)⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_zero] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp Real.tendsto_sqrt_atTop).neg
  have hfun : (fun c : ℝ ↦ -((Real.sqrt c)⁻¹)) =ᶠ[atTop] (fun c ↦ energy c / c) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    change -((Real.sqrt c)⁻¹) = -Real.sqrt c / c
    field_simp [hc.ne', (Real.sqrt_pos.mpr hc).ne']
    nlinarith only [Real.sq_sqrt hc.le]
  have hzero := EReal.tendsto_coe.mpr (hlim.congr' hfun)
  simpa only [EReal.coe_zero] using tendsto_nhds_unique energy_admissible.tendsto_quotient_atTop hzero

theorem negative_integral : energyNegative energy reference probability.toHKMeasure = ⊤ := by
  calc
    _ = ∫⁻ x : HalfLine, ENNReal.ofReal (((x : ℝ) + 1)⁻¹) ∂reference := by
      apply lintegral_congr_ae
      filter_upwards [density_ae] with x hx
      have h : 0 ≤ ((x : ℝ) + 1)⁻¹ := inv_nonneg.mpr (by linarith [x.property.out])
      rw [hx, energy, neg_neg, density, Real.sqrt_sq h]
    _ = ∫⁻ t : ℝ in Ioi 1, ENNReal.ofReal t⁻¹ :=
      lintegral_translate (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) measurable_inv.ennreal_ofReal
    _ = ⊤ := by
      by_contra h
      apply (not_integrableOn_Ioi_inv (a := 1))
      refine ⟨measurable_inv.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ?_).mpr
        (lt_top_iff_ne_top.mpr h)⟩
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := 1))] with t ht
      exact inv_nonneg.mpr (zero_le_one.trans ht.out.le)

/-- A normalized convex density with recession slope zero can violate the negative-part
guard even at a probability. Both alternative domain hypotheses fail in this example. -/
theorem halfLine_counterexample :
    Sec2.IsEnergyDensity energy ∧ Sec2.slopeInf energy = 0 ∧ Sec2.slopeZero energy = ⊥ ∧
      ¬IsFiniteMeasure reference ∧ energyNegative energy reference probability.toHKMeasure = ⊤ := by
  refine ⟨energy_admissible, recession_slope, ?_, ?_, negative_integral⟩
  · by_contra hzero
    exact energyNegative_ne_top_of_slopeZero_ne_bot energy energy_admissible.map_zero reference
      probability.toHKMeasure hzero negative_integral
  · intro h
    let _ : IsFiniteMeasure reference := h
    exact energyNegative_ne_top_of_finite_reference energy_admissible reference probability.toHKMeasure
      negative_integral

#print axioms density_mass_one
#print axioms density_ae
#print axioms energy_admissible
#print axioms recession_slope
#print axioms negative_integral
#print axioms halfLine_counterexample

end Codex.RadialGuardReview
