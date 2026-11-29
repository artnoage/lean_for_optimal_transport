module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HKRayEnergy
public import EVIPaper.Found.R.EnergyShift
public import EVIPaper.Found.E.Separation
public import EVIPaper.Sec2.EVI

/-! Author: codex. Remark 5.6 for the actual relaxed energy of a linear density.
The completed-square identity identifies every minimiser, including for zero initial mass. -/

@[expose] public section

namespace EVIPaper.Sec5.AffineHKStep

open Set MeasureTheory EVIPaper EVIPaper.Sec2
open scoped NNReal

theorem linearDensity (e : ℝ) : IsEnergyDensity (fun c : ℝ ↦ e * c) := by
  refine ⟨⟨convex_Ici _, ?_⟩, by simp, by fun_prop⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  exact le_of_eq (by ring)

theorem endpointSlopes (e : ℝ) :
    slopeZero (fun c : ℝ ↦ e * c) = (e : EReal) ∧
      slopeInf (fun c : ℝ ↦ e * c) = (e : EReal) := by
  have hq (c : Ioi (0 : ℝ)) : e * (c : ℝ) / c = e := by
    exact mul_div_cancel_right₀ _ c.property.ne'
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, by norm_num⟩⟩
  simp [slopeZero, slopeInf, hq]

variable {X : Type*} [MeasurableSpace X]
variable (reference : Measure X) [SigmaFinite reference]

noncomputable def energy (e : ℝ) (μ : HKMeasure X) : EReal :=
  relaxedEnergy (fun c : ℝ ↦ e * c) (linearDensity e) reference μ
    (energyNegative_ne_top_of_le_slopeZero _ (mul_zero e) reference μ (endpointSlopes e).1.ge)

theorem energy_eq (e : ℝ) (μ : HKMeasure X) : energy reference e μ = ((e * μ.toFiniteMeasure.toMeasure.real univ : ℝ) : EReal) := by
  unfold energy
  rw [relaxedEnergy_shift (linearDensity e) reference μ _ (endpointSlopes e).1.ge,
    (endpointSlopes e).2]
  simp [energyPositive, Measure.real]

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]

noncomputable def factor (τ e : ℝ) : ℝ≥0 := ((1 + 2 * τ * e)⁻¹).toNNReal

theorem coe_factor {τ e : ℝ} (h : 0 < 1 + 2 * τ * e) :
    (factor τ e : ℝ) = (1 + 2 * τ * e)⁻¹ := Real.coe_toNNReal _ (inv_pos.mpr h).le

/-- The objective of any competitor is its squared distance to the proposed minimiser,
with positive coefficient, plus a term independent of the competitor. -/
theorem cp_rem_sharp_objective {τ e : ℝ} (hτ : 0 < τ) (h : 0 < 1 + 2 * τ * e)
    (μ ν : HKMeasure X) :
    mmFunctional (energy reference e) τ μ ν =
      ((((1 + 2 * τ * e) / (2 * τ)) * dist (μ.scaleRadius (factor τ e)) ν ^ 2 +
        e / (1 + 2 * τ * e) * μ.toFiniteMeasure.toMeasure.real univ : ℝ) : EReal) := by
  have hscale : dist (μ.scaleRadius (factor τ e)) ν ^ 2 =
      (factor τ e : ℝ) * dist μ ν ^ 2 +
      ((factor τ e : ℝ) ^ 2 - (factor τ e : ℝ)) * μ.toFiniteMeasure.toMeasure.real univ +
      (1 - (factor τ e : ℝ)) * ν.toFiniteMeasure.toMeasure.real univ := by
    simpa [HKMeasure.dist_eq_hkDistance, Measure.real] using
      hkDistance_sq_scaleRadius μ ν (factor τ e) 1
  rw [mmFunctional, energy_eq, ← EReal.coe_add, hscale, coe_factor h]
  apply congrArg (fun u : ℝ ↦ (u : EReal))
  generalize hv : 1 + 2 * τ * e = v at h ⊢
  field_simp [h.ne', hτ.ne']
  rw [← hv]
  ring

theorem step_iff {τ e : ℝ} (hτ : 0 < τ) (h : 0 < 1 + 2 * τ * e)
    (μ ν : HKMeasure X) :
    IsMMStep (energy reference e) τ μ ν ↔ ν = μ.scaleRadius (factor τ e) := by
  have hc : 0 < (1 + 2 * τ * e) / (2 * τ) := div_pos h (by positivity)
  constructor
  · intro hmin
    have hcomp := hmin (μ.scaleRadius (factor τ e))
    rw [cp_rem_sharp_objective reference hτ h, cp_rem_sharp_objective reference hτ h, dist_self] at hcomp
    have hreal := EReal.coe_le_coe_iff.mp hcomp
    have hd : dist (μ.scaleRadius (factor τ e)) ν = 0 := by
      by_contra hne
      have hp := mul_pos hc (sq_pos_of_ne_zero hne)
      linarith
    exact (dist_eq_zero.mp hd).symm
  · rintro rfl W
    rw [cp_rem_sharp_objective reference hτ h, cp_rem_sharp_objective reference hτ h, dist_self]
    apply EReal.coe_le_coe_iff.mpr
    linarith [mul_nonneg hc.le (sq_nonneg (dist (μ.scaleRadius (factor τ e)) W))]

/-- The measure itself is the square of the radius multiplier times the old measure. -/
theorem cp_rem_sharp_step_iff_measure {τ e : ℝ} (hτ : 0 < τ) (h : 0 < 1 + 2 * τ * e)
    (μ ν : HKMeasure X) :
    IsMMStep (energy reference e) τ μ ν ↔
      ν.toFiniteMeasure = (factor τ e) ^ 2 • μ.toFiniteMeasure := by
  rw [step_iff reference hτ h]
  exact ⟨fun heq ↦ congrArg HKMeasure.toFiniteMeasure heq,
    fun heq ↦ congrArg HKMeasure.mk heq⟩

/-- For constant initial density the lower bound (5.5) in Proposition 5.5
is an equality at every threshold at least the density of the minimiser. -/
theorem cp_rem_sharp_density {τ e c b : ℝ} (hτ : 0 < τ) (he : 0 ≤ e)
    {μ ν : HKMeasure X} (hmin : IsMMStep (energy reference e) τ μ ν)
    (hμ : ∀ᵐ x ∂reference, measureDensity μ reference x = c)
    (hb : c / (1 + 2 * τ * e) ^ 2 ≤ b) :
    ∀ᵐ x ∂reference,
      measureDensity ν reference x = min b (c / (1 + 2 * τ * max e 0) ^ 2) := by
  have h : 0 < 1 + 2 * τ * e := by positivity
  rw [(step_iff reference hτ h μ ν).mp hmin]
  filter_upwards [measureDensity_scaleRadius reference μ (factor τ e), hμ] with x hx hcx
  rw [hx, hcx, coe_factor h, max_eq_left he, min_eq_right hb]
  rw [div_eq_mul_inv, inv_pow, mul_comm]

end EVIPaper.Sec5.AffineHKStep
