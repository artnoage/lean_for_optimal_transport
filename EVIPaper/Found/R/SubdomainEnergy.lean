module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.Subdomain
public import EVIPaper.Found.R.EnergyShift

/-! Author: codex. The density, singular mass and relaxed energy under extension by zero. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set Filter
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {s : Set X}

/-- The restriction of a sigma-finite reference to a measurable subtype is sigma-finite. -/
theorem sigmaFinite_subdomainReference (hs : MeasurableSet s) (reference : Measure X)
    [SigmaFinite reference] : SigmaFinite (reference.comap (Subtype.val : s → X)) := by
  apply SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable
  rw [map_comap_subtype_coe hs]
  infer_instance

variable (reference : Measure X)

private theorem restrict_mutuallySingular_compl (hs : MeasurableSet s) :
    reference.restrict s ⟂ₘ reference.restrict sᶜ :=
  ⟨sᶜ, hs.compl, by simp [Measure.restrict_apply, hs.compl], by simp [Measure.restrict_apply, hs]⟩

variable [SigmaFinite reference]

/-- Outside the subset the density of an extended measure vanishes almost everywhere. -/
theorem measureDensity_extend_outside (hs : MeasurableSet s) (μ : HKMeasure s) :
    measureDensity μ.extend reference =ᵐ[reference.restrict sᶜ] 0 := by
  have hsing : (μ.extend.toFiniteMeasure : Measure X) ⟂ₘ reference.restrict sᶜ :=
    ⟨sᶜ, hs.compl, (FiniteMeasure.null_iff_toMeasure_null _ _).mp
      (FiniteMeasureOps.extend_supported hs μ.toFiniteMeasure), by simp [Measure.restrict_apply, hs]⟩
  filter_upwards [Measure.rnDeriv_eq_zero_of_mutuallySingular hsing
    (Measure.restrict_le_self (μ := reference) (s := sᶜ)).absolutelyContinuous] with x hx
  exact congrArg ENNReal.toReal hx

variable [SigmaFinite (reference.comap (Subtype.val : s → X))]

/-- Inside the subset the density agrees with the density for the restricted reference. -/
theorem measureDensity_extend_inside (hs : MeasurableSet s) (μ : HKMeasure s) :
    (fun x : s ↦ measureDensity μ.extend reference x) =ᵐ[reference.comap Subtype.val]
      measureDensity μ (reference.comap Subtype.val) := by
  have hlocal := Measure.rnDeriv_add_right_of_mutuallySingular
    (μ := (μ.extend.toFiniteMeasure : Measure X)) (restrict_mutuallySingular_compl reference hs)
  rw [Measure.restrict_add_restrict_compl hs] at hlocal
  have hmap := (MeasurableEmbedding.subtype_coe hs).rnDeriv_map
    (μ.toFiniteMeasure : Measure s) (reference.comap Subtype.val)
  rw [map_comap_subtype_coe hs] at hmap
  filter_upwards [(ae_restrict_iff_subtype hs).mp hlocal, hmap] with x hx hy
  exact congrArg ENNReal.toReal (hx.trans hy)

/-- Any nonnegative density integral whose integrand vanishes at zero is preserved. -/
theorem lintegral_measureDensity_extend (hs : MeasurableSet s) (μ : HKMeasure s)
    (G : ℝ → ℝ≥0∞) (hG : G 0 = 0) :
    (∫⁻ x, G (measureDensity μ.extend reference x) ∂reference) =
      ∫⁻ x, G (measureDensity μ (reference.comap Subtype.val) x) ∂reference.comap Subtype.val := by
  have hzero : (∫⁻ x in sᶜ, G (measureDensity μ.extend reference x) ∂reference) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [measureDensity_extend_outside reference hs μ] with x hx
    exact (congrArg G hx).trans hG
  rw [← lintegral_add_compl _ hs, hzero, add_zero, ← lintegral_subtype_comap hs]
  apply lintegral_congr_ae
  filter_upwards [measureDensity_extend_inside reference hs μ] with x hx using congrArg G hx

theorem energyPositive_extend {E : ℝ → ℝ} (h0 : E 0 = 0) (hs : MeasurableSet s)
    (μ : HKMeasure s) :
    energyPositive E reference μ.extend = energyPositive E (reference.comap Subtype.val) μ :=
  lintegral_measureDensity_extend reference hs μ (fun c ↦ ENNReal.ofReal (E c)) (by simp [h0])

theorem energyNegative_extend {E : ℝ → ℝ} (h0 : E 0 = 0) (hs : MeasurableSet s)
    (μ : HKMeasure s) :
    energyNegative E reference μ.extend = energyNegative E (reference.comap Subtype.val) μ :=
  lintegral_measureDensity_extend reference hs μ (fun c ↦ ENNReal.ofReal (-E c)) (by simp [h0])

/-- Extension preserves the entire singular mass, including atoms on the boundary. -/
theorem singularMass_extend (hs : MeasurableSet s) (μ : HKMeasure s) :
    singularMass reference μ.extend = singularMass (reference.comap Subtype.val) μ := by
  have h := measureDensity_mass_decomposition μ.extend reference
  rw [lintegral_measureDensity_extend reference hs μ ENNReal.ofReal ENNReal.ofReal_zero] at h
  have hm : (μ.extend.toFiniteMeasure : Measure X) univ = (μ.toFiniteMeasure : Measure s) univ :=
    (MeasurableEmbedding.subtype_coe hs).map_apply (μ.toFiniteMeasure : Measure s) univ
  rw [hm, ← measureDensity_mass_decomposition μ (reference.comap Subtype.val)] at h
  exact (ENNReal.add_right_inj (ne_top_of_le_ne_top (measure_ne_top _ univ)
    (measureDensity_lintegral_le μ (reference.comap Subtype.val)))).mp h

/-- The intrinsic energy with the induced reference equals the ambient energy.
A finite negative integral on the subdomain supplies the ambient guard. -/
theorem relaxedEnergy_extend {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E) (hs : MeasurableSet s)
    (μ : HKMeasure s) (hneg : energyNegative E (reference.comap Subtype.val) μ ≠ ⊤) :
    relaxedEnergy E hE reference μ.extend (by rwa [energyNegative_extend reference hE.map_zero hs]) =
      relaxedEnergy E hE (reference.comap Subtype.val) μ hneg := by
  simp only [relaxedEnergy, energyPositive_extend reference hE.map_zero hs,
    energyNegative_extend reference hE.map_zero hs, singularMass_extend reference hs]

omit [SigmaFinite (reference.comap (Subtype.val : s → X))] in
/-- The intrinsic energy on a measurable subtype, with the induced reference and its
negative-part bound supplied by the corresponding ambient measure. -/
noncomputable def subdomainRelaxedEnergy {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (hs : MeasurableSet s) (μ : HKMeasure s) (hneg : energyNegative E reference μ.extend ≠ ⊤) :
    EReal :=
  letI := sigmaFinite_subdomainReference hs reference
  relaxedEnergy E hE (reference.comap Subtype.val) μ
    (by rwa [← energyNegative_extend reference hE.map_zero hs])

omit [SigmaFinite (reference.comap (Subtype.val : s → X))] in
/-- The intrinsic energy with an ambient finiteness guard agrees with the ambient value. -/
theorem subdomainRelaxedEnergy_eq {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (hs : MeasurableSet s) (μ : HKMeasure s) (hneg : energyNegative E reference μ.extend ≠ ⊤) :
    subdomainRelaxedEnergy reference hE hs μ hneg = relaxedEnergy E hE reference μ.extend hneg := by
  let _ := sigmaFinite_subdomainReference hs reference
  exact (relaxedEnergy_extend reference hE hs μ
    (by rwa [← energyNegative_extend reference hE.map_zero hs])).symm

end EVIPaper

namespace EVIPaper

open MeasureTheory Set

/-- The reference induced on a closed subdomain is finite on its closed metric balls
whenever the ambient proper metric space carries a measure finite on compact sets.
Used by the concrete power and internal-energy theorems (codex). -/
theorem subdomainReference_closedBall_ne_top {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (m : Measure X) [IsFiniteMeasureOnCompacts m]
    {Ω : Set X} (hΩ : IsClosed Ω) (x : Ω) (r : ℝ) :
    (m.comap (Subtype.val : Ω → X)) (Metric.closedBall x r) ≠ ⊤ := by
  rw [comap_subtype_coe_apply hΩ.measurableSet]
  apply (measure_mono (t := Metric.closedBall (x : X) r) ?_).trans_lt
    (isCompact_closedBall (x : X) r).measure_lt_top |>.ne
  rintro _ ⟨y, hy, rfl⟩
  exact hy

end EVIPaper
