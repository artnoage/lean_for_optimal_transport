module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.Mass
public import EVIPaper.Found.E.TransportGrowth
public import EVIPaper.Found.M.HKLebesgueParts
public import EVIPaper.Found.R.RelaxedEnergy
import Mathlib.Tactic

/-! The diagonal transport plan bounds HK by Hellinger distance, including for
measures with a singular part. Proof by antigravity, factored out for reuse by codex. -/

@[expose] public section

namespace EVIPaper.E6

open MeasureTheory Set Real Filter
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- Diagonal Hellinger upper bound on `hkDistance γ w ^ 2` for an arbitrary finite Borel reference
measure `γ` and arbitrary `w : HKMeasure X` (including singular `w`). -/
theorem hkDistance_sq_ref_le_hellinger (γ : Measure X) [IsFiniteMeasure γ]
    (w : HKMeasure X) :
    let γ_hk : HKMeasure X := ⟨⟨γ, inferInstance⟩⟩
    hkDistance γ_hk w ^ 2 ≤
      (γ univ).toReal + ((w.toFiniteMeasure : Measure X) univ).toReal -
        2 * ∫ x : X, Real.sqrt (measureDensity w γ x) ∂γ := by
  intro γ_hk
  let γ_fin : FiniteMeasure X := ⟨γ, inferInstance⟩
  let q₀ : X → ℝ≥0 := fun _ ↦ 1
  let q₁ : X → ℝ≥0 := fun x ↦ ⟨Real.sqrt (measureDensity w γ x), Real.sqrt_nonneg _⟩
  have hq₀_meas : Measurable q₀ := measurable_const
  have hq₁_meas : Measurable q₁ := ((measureDensity_measurable w γ).sqrt).subtype_mk
  have hs₀ : Integrable (fun x : X ↦ (q₀ x : ℝ) ^ 2) γ_fin.toMeasure := by
    change Integrable (fun _ : X ↦ (1 : ℝ) ^ 2) γ
    exact integrable_const _
  have hs₁ : Integrable (fun x : X ↦ (q₁ x : ℝ) ^ 2) γ_fin.toMeasure := by
    have heq : (fun x : X ↦ (q₁ x : ℝ) ^ 2) = measureDensity w γ := by
      ext x; exact Real.sq_sqrt (measureDensity_nonneg w γ x)
    rw [heq]
    exact Measure.integrable_toReal_rnDeriv
  have htg_ref : transportGrowth γ_fin id q₀ hs₀ = γ_fin := by
    apply FiniteMeasure.toMeasure_injective
    change transportGrowthMeasure γ id q₀ = γ
    unfold transportGrowthMeasure
    rw [Measure.map_id]
    simp [q₀]
  have htg_ac : transportGrowth γ_fin id q₁ hs₁ = (w.acPart γ).toFiniteMeasure := by
    apply FiniteMeasure.toMeasure_injective
    change transportGrowthMeasure γ id q₁ = γ.withDensity (w.toFiniteMeasure.toMeasure.rnDeriv γ)
    unfold transportGrowthMeasure
    rw [Measure.map_id]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top w.toFiniteMeasure.toMeasure γ] with x hlt
    rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]
    change ENNReal.ofReal (Real.sqrt (measureDensity w γ x) ^ 2) = _
    rw [Real.sq_sqrt (measureDensity_nonneg w γ x)]
    exact ENNReal.ofReal_toReal hlt.ne
  have htg_raw := hkDistance_sq_le_transportGrowth γ_fin measurable_id measurable_id
    hq₀_meas hq₁_meas hs₀ hs₁
  rw [htg_ref, htg_ac] at htg_raw
  have htg : hkDistance γ_hk (w.acPart γ) ^ 2 ≤
      ∫ y : X, ((q₀ y : ℝ) ^ 2 + (q₁ y : ℝ) ^ 2 -
        2 * (q₀ y : ℝ) * (q₁ y : ℝ) * Real.cos (min (dist (id y) (id y)) (Real.pi / 2))) ∂γ :=
    htg_raw
  have hadd := hkDistance_sq_add_le γ_hk (w.acPart γ) ⟨0⟩ (w.singularPart γ)
  have hw_decomp : (⟨(w.acPart γ).toFiniteMeasure + (w.singularPart γ).toFiniteMeasure⟩ : HKMeasure X) = w := by
    apply HKMeasure.equiv.injective
    apply FiniteMeasure.toMeasure_injective
    change γ.withDensity (w.toFiniteMeasure.toMeasure.rnDeriv γ) +
      w.toFiniteMeasure.toMeasure.singularPart γ = _
    exact Measure.rnDeriv_add_singularPart _ γ
  have hγ_add : (⟨γ_fin + 0⟩ : HKMeasure X) = γ_hk := congrArg HKMeasure.mk (add_zero γ_fin)
  rw [hw_decomp, hγ_add, hkDistance_zero_left_sq] at hadd
  have hmass_split :
      ((w.acPart γ).toFiniteMeasure : Measure X).real univ +
      ((w.singularPart γ).toFiniteMeasure : Measure X).real univ =
        ((w.toFiniteMeasure : Measure X) univ).toReal := by
    have h1 := congrArg (fun z : HKMeasure X ↦ ((z.toFiniteMeasure : Measure X) univ).toReal) hw_decomp
    change (((w.acPart γ).toFiniteMeasure : Measure X) univ +
      ((w.singularPart γ).toFiniteMeasure : Measure X) univ).toReal = _ at h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h1
    exact h1
  have hI_ref : ∫ x : X, (q₀ x : ℝ) ^ 2 ∂γ = (γ univ).toReal := by
    change ∫ _ : X, (1 : ℝ) ^ 2 ∂γ = (γ univ).toReal
    rw [integral_const, one_pow, smul_eq_mul, mul_one]; rfl
  have hI_ac : ∫ x : X, (q₁ x : ℝ) ^ 2 ∂γ =
      ((w.acPart γ).toFiniteMeasure : Measure X).real univ := by
    have heq : (fun x : X ↦ (q₁ x : ℝ) ^ 2) = measureDensity w γ := by
      ext x; exact Real.sq_sqrt (measureDensity_nonneg w γ x)
    rw [heq, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (measureDensity_nonneg w γ))
      (measureDensity_measurable w γ).aestronglyMeasurable]
    change (∫⁻ x, ENNReal.ofReal (measureDensity w γ x) ∂γ).toReal =
      ((γ.withDensity (w.toFiniteMeasure.toMeasure.rnDeriv γ)) univ).toReal
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top w.toFiniteMeasure.toMeasure γ] with x hlt
    exact ENNReal.ofReal_toReal hlt.ne
  have hs₀' : Integrable (fun x : X ↦ (q₀ x : ℝ) ^ 2) γ := hs₀
  have hs₁' : Integrable (fun x : X ↦ (q₁ x : ℝ) ^ 2) γ := hs₁
  have hs01 : Integrable (fun x : X ↦ (q₀ x : ℝ) ^ 2 + (q₁ x : ℝ) ^ 2) γ := hs₀'.add hs₁'
  have hI_cross : Integrable (fun x : X ↦ 2 * Real.sqrt (measureDensity w γ x)) γ := by
    refine hs01.mono'
      (((measureDensity_measurable w γ).sqrt).const_mul 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ 2 * Real.sqrt (measureDensity w γ x) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hq0 : (q₀ x : ℝ) = 1 := rfl
    have hq1 : (q₁ x : ℝ) = Real.sqrt (measureDensity w γ x) := rfl
    change 2 * (q₁ x : ℝ) ≤ (q₀ x : ℝ) ^ 2 + (q₁ x : ℝ) ^ 2
    rw [hq0]
    nlinarith [sq_nonneg ((1 : ℝ) - (q₁ x : ℝ))]
  have htg_eval : ∫ y : X, ((q₀ y : ℝ) ^ 2 + (q₁ y : ℝ) ^ 2 -
      2 * (q₀ y : ℝ) * (q₁ y : ℝ) * Real.cos (min (dist (id y) (id y)) (Real.pi / 2))) ∂γ =
      (γ univ).toReal + ((w.acPart γ).toFiniteMeasure : Measure X).real univ -
        2 * ∫ x : X, Real.sqrt (measureDensity w γ x) ∂γ := by
    have hcongr : (fun y : X ↦ (q₀ y : ℝ) ^ 2 + (q₁ y : ℝ) ^ 2 -
        2 * (q₀ y : ℝ) * (q₁ y : ℝ) * Real.cos (min (dist (id y) (id y)) (Real.pi / 2))) =
        fun y : X ↦ ((q₀ y : ℝ) ^ 2 + (q₁ y : ℝ) ^ 2) -
          2 * Real.sqrt (measureDensity w γ y) := by
      ext y
      simp only [id_eq, dist_self, min_eq_left (by positivity : (0 : ℝ) ≤ Real.pi / 2),
        Real.cos_zero, mul_one]
      change _ = _ - 2 * (q₁ y : ℝ)
      have hq0 : (q₀ y : ℝ) = 1 := rfl
      rw [hq0]; ring
    rw [hcongr, integral_sub hs01 hI_cross, integral_add hs₀' hs₁', hI_ref, hI_ac,
      integral_const_mul]
  rw [htg_eval] at htg
  simp only [Measure.real] at htg hmass_split
  linarith

end EVIPaper.E6
